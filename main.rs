use std::io::Write;
use std::net::TcpStream;
use std::time::{Duration, Instant};
use std::sync::Arc;
use std::sync::atomic::{AtomicU64, AtomicBool, Ordering};
use rustls::{ClientConfig, RootCertStore, ServerName, client::Resumption, ClientConnection};
use bytes::Bytes;
use mimalloc::MiMalloc;
use arc_swap::ArcSwap;
use socket2::{Socket, Domain, Type, Protocol};
use once_cell::sync::Lazy;
use chrono::Timelike;
use hpack::Encoder;
use itoa;
use simd_json::prelude::*;
use futures_util::{StreamExt, SinkExt};
use notify::Watcher;
use tokio_tungstenite::{connect_async_with_config, tungstenite::{Message, protocol::WebSocketConfig}};

#[global_allocator]
static GLOBAL: MiMalloc = MiMalloc;

const TOKEN: &str = "";
const LISTENER_TOKENS: &[&str] = &[
"listener1"];
const VANITY_PATH: &str = "/api/v9/guilds/1484220443882815739/vanity-url";
const EDGE_IPS: [&str; 4] = ["162.159.137.232","162.159.136.232", "162.159.135.232", "162.159.138.232"];
const X_SUPER_PROPERTIES: &str = "eyJicm93c2VyIjoiTW82IiwiYnJvd3Nlcl91c2VyX2FnZW50IjoiTW82IiwiY2xpZW50YnVpbGRfbnVtYmVyIjozNTU2MjR9";
const GWS: &[&str] = &[
    "wss://gateway.discord.gg/?v=6&encoding=json"
];

const B_GU: &[u8] = b"\"GUILD_UPDATE\"";
const B_ID_FULL: &[u8] = b"\"id\":\"";
const B_VK_FULL: &[u8] = b"\"vanity_url_code\":";

const CLAIM_COUNT: usize = 1;
const POOL_SIZE: usize = 1;
const DIRECT_SIZE: usize = 1 << 16;
static IS_FOCUS_MODE: AtomicBool = AtomicBool::new(false);
static BLAST_STATE: BlastState = BlastState { combined: AtomicU64::new(0) };
static GLOBAL_SEQ: std::sync::atomic::AtomicU32 = std::sync::atomic::AtomicU32::new(1);

struct DirectIdxTable {
    slots: Box<[AtomicU64]>,
}

#[inline(always)]
fn make_fp(gid: u64) -> u16 {
    let fp = (gid ^ (gid >> 32)) as u16;
    if fp == 0 { 1 } else { fp }
}

#[inline(always)]
fn pack(fp: u16, idx: u32) -> u64 {
    ((fp as u64) << 48) | (idx as u64)
}

const EMPTY_SLOT: u64 = 0;
const IDX_NONE: u32 = u32::MAX;

impl DirectIdxTable {
    fn new() -> Self {
        let slots: Box<[AtomicU64]> = (0..DIRECT_SIZE)
            .map(|_| AtomicU64::new(EMPTY_SLOT))
            .collect();
        DirectIdxTable { slots }
    }

    #[inline(always)]
    fn lookup(&self, gid: u64) -> i32 {
        let fp = make_fp(gid);
        let mut s = gid as usize & (DIRECT_SIZE - 1);
        loop {
            let raw = self.slots[s].load(Ordering::Relaxed);
            if raw == EMPTY_SLOT { return -1; }           
            if (raw >> 48) as u16 == fp {
                let idx = raw as u32;
                if idx != IDX_NONE { return idx as i32; }
            }
            s = (s + 1) & (DIRECT_SIZE - 1);
        }
    }

    fn insert(&self, gid: u64, idx: i32) {
        let fp = make_fp(gid);
        let mut s = gid as usize & (DIRECT_SIZE - 1);
        loop {
            let raw = self.slots[s].load(Ordering::Relaxed);
            if raw == EMPTY_SLOT || (raw >> 48) as u16 == fp {
                self.slots[s].store(pack(fp, idx as u32), Ordering::Release);
                return;
            }
            s = (s + 1) & (DIRECT_SIZE - 1);
        }
    }

    fn clear(&self) {
        for i in 0..DIRECT_SIZE {
            self.slots[i].store(EMPTY_SLOT, Ordering::Relaxed);
        }
    }
}

unsafe impl Sync for DirectIdxTable {}
unsafe impl Send for DirectIdxTable {}

static DIRECT_IDX: once_cell::sync::Lazy<DirectIdxTable> =
    once_cell::sync::Lazy::new(DirectIdxTable::new);

#[repr(align(64))]
struct BlastState {
    combined: AtomicU64,
}

#[repr(align(64))]
#[derive(Clone)]
struct GuildEntry {
    vanity_str: String,
    h1_full: Bytes,
    h2_full_template: Vec<u8>,
    h2_h_len: usize,
}

#[repr(align(64))]
struct GuildState {
    entries: Vec<GuildEntry>,
    raw_list: Vec<(u64, String)>,
}

static VANITY_HASHES: Lazy<ArcSwap<Box<[AtomicU64]>>> = Lazy::new(|| {
    ArcSwap::from_pointee(Box::new([]) as Box<[AtomicU64]>)
});

#[repr(align(64))]
struct PooledConnection {
    conn: ClientConnection,
    stream: TcpStream,
    last_used: Instant,
    healthy: bool,
}

#[repr(align(64))]
struct ConnectionPool {
    h1_connections: Vec<PooledConnection>,
    h2_connections: Vec<PooledConnection>,
    h2_sids: Vec<u32>,
    h2_encoders: Vec<Encoder<'static>>,
    last_warmup: Instant,
    last_health_check: Instant,
}

impl ConnectionPool {
    fn new(size: usize) -> Self {
        ConnectionPool {
            h1_connections: Vec::with_capacity(size),
            h2_connections: Vec::with_capacity(size),
            h2_sids: vec![1u32; size],
            h2_encoders: (0..size).map(|_| Encoder::new()).collect(),
            last_warmup: Instant::now(),
            last_health_check: Instant::now(),
        }
    }

    fn do_warmup(&mut self) {
        if self.last_warmup.elapsed() < Duration::from_secs(15) { return; }
        for s in 0..POOL_SIZE {
            if self.h1_connections[s].healthy {
                let conn = &mut self.h1_connections[s];
                let _ = conn.conn.writer().write_all(b"GET /api/v9/gateway HTTP/1.1\r\nHost: canary.discord.com\r\n\r\n");
                let _ = conn.conn.write_tls(&mut conn.stream);
            }
            if self.h2_connections[s].healthy {
                let conn = &mut self.h2_connections[s];
                let h_warmup = self.h2_encoders[s].encode(vec![(b":method" as &[u8], b"GET" as &[u8]),(b":path" as &[u8], b"/api/v9/gateway" as &[u8]),(b":scheme" as &[u8], b"https" as &[u8]),(b":authority" as &[u8], b"canary.discord.com" as &[u8])]);
                let mut w2 = conn.conn.writer();
                let _ = w2.write_all(&h2_frame_header(0x1, 0x5, self.h2_sids[s], h_warmup.len() as u32));
                let _ = w2.write_all(&h_warmup);
                let _ = conn.conn.write_tls(&mut conn.stream);
                self.h2_sids[s] = self.h2_sids[s].wrapping_add(2);
                if self.h2_sids[s] > 0x7FFFFFFF - 100 { self.h2_sids[s] = 1; }
            }
        }
        self.last_warmup = Instant::now();
    }
}

static TLS_CONFIG: Lazy<Arc<ClientConfig>> = Lazy::new(|| {
    let mut root_store = RootCertStore::empty();
    root_store.add_trust_anchors(webpki_roots::TLS_SERVER_ROOTS.iter().map(|ta| {
        rustls::OwnedTrustAnchor::from_subject_spki_name_constraints(ta.subject, ta.spki, ta.name_constraints)
    }));
    let mut config = ClientConfig::builder().with_safe_defaults().with_root_certificates(root_store).with_no_client_auth();
    config.resumption = Resumption::in_memory_sessions(1024);
    config.alpn_protocols = vec![b"h2".to_vec()];
    Arc::new(config)
});

static TLS_CONFIG_H1: Lazy<Arc<ClientConfig>> = Lazy::new(|| {
    let mut root_store = RootCertStore::empty();
    root_store.add_trust_anchors(webpki_roots::TLS_SERVER_ROOTS.iter().map(|ta| {
        rustls::OwnedTrustAnchor::from_subject_spki_name_constraints(ta.subject, ta.spki, ta.name_constraints)
    }));
    let mut config = ClientConfig::builder().with_safe_defaults().with_root_certificates(root_store).with_no_client_auth();
    config.alpn_protocols = vec![b"http/1.1".to_vec()];
    Arc::new(config)
});

static GUILD_STATE: Lazy<ArcSwap<GuildState>> = Lazy::new(|| {
    ArcSwap::from_pointee(GuildState { entries: Vec::new(), raw_list: Vec::new() })
});

#[inline(always)]
fn fast_u64(bytes: &[u8]) -> u64 {
    if bytes.is_empty() { return 0; }
    let mut tmp = [0u8; 8];
    let len = bytes.len().min(8);
    tmp[..len].copy_from_slice(&bytes[..len]);
    u64::from_le_bytes(tmp)
}

fn get_current_mfa() -> String {
    std::fs::read_to_string("mfa.txt").map(|s| s.trim().to_string()).unwrap_or_default()
}

fn create_stable_socket(ip: &str) -> std::io::Result<TcpStream> {
    let socket = Socket::new(Domain::IPV4, Type::STREAM, Some(Protocol::TCP))?;
    socket.set_nodelay(true)?;
    let _ = socket.set_keepalive(true);
    socket.set_send_buffer_size(128 * 1024)?;
    socket.set_recv_buffer_size(128 * 1024)?;
    let addr = format!("{}:443", ip).parse::<std::net::SocketAddr>().unwrap();
    socket.connect_timeout(&addr.into(), Duration::from_secs(5))?;
    Ok(socket.into())
}

#[inline(always)]
fn h2_frame_header(f_type: u8, flags: u8, sid: u32, len: u32) -> [u8; 9] {
    let mut h = [0u8; 9];
    h[0] = (len >> 16) as u8; h[1] = (len >> 8) as u8; h[2] = len as u8;
    h[3] = f_type; h[4] = flags;
    h[5..9].copy_from_slice(&sid.to_be_bytes());
    h
}

fn initialize_pool(pool: &mut ConnectionPool, ip: &str) -> bool {
    let size = POOL_SIZE;
    for _ in 0..size {
        if let (Ok(mut t1), Ok(mut t2)) = (create_stable_socket(ip), create_stable_socket(ip)) {
            let s_name = match ServerName::try_from("canary.discord.com") { Ok(s) => s, Err(_) => continue };
            let c1_res = ClientConnection::new(TLS_CONFIG_H1.clone(), s_name.clone());
            let c2_res = ClientConnection::new(TLS_CONFIG.clone(), s_name);
            if let (Ok(mut c1), Ok(mut c2)) = (c1_res, c2_res) {
                let mut success = true;
                while c1.is_handshaking() || c2.is_handshaking() {
                    if c1.is_handshaking() { if c1.complete_io(&mut t1).is_err() { success = false; break; } }
                    if c2.is_handshaking() { if c2.complete_io(&mut t2).is_err() { success = false; break; } }
                }
                if !success { continue; }
                let _ = t1.set_nonblocking(true);
                let _ = t2.set_nonblocking(true);
                pool.h1_connections.push(PooledConnection { conn: c1, stream: t1, last_used: Instant::now(), healthy: true });
                pool.h2_connections.push(PooledConnection { conn: c2, stream: t2, last_used: Instant::now(), healthy: true });
            }
        }
    }
    if pool.h1_connections.len() == size && pool.h2_connections.len() == size {
        for i in 0..size {
            let conn = &mut pool.h2_connections[i];
            let _ = conn.conn.writer().write_all(b"PRI * HTTP/2.0\r\n\r\nSM\r\n\r\n");
            let _ = conn.conn.writer().write_all(&h2_frame_header(0x4, 0x0, 0, 0));
            let _ = conn.conn.write_tls(&mut conn.stream);
        }
        true
    } else {
        false
    }
}

fn health_check_pool(pool: &mut ConnectionPool, ip: &str) {
    if pool.last_health_check.elapsed() < Duration::from_secs(5) { return; }
    let mut dead = false;
    for conn in &mut pool.h1_connections {
        match conn.conn.read_tls(&mut conn.stream) {
            Ok(0) => dead = true,
            Err(e) if e.kind() != std::io::ErrorKind::WouldBlock => dead = true,
            _ => if conn.conn.process_new_packets().is_err() { dead = true; }
        }
    }
    for conn in &mut pool.h2_connections {
        match conn.conn.read_tls(&mut conn.stream) {
            Ok(0) => dead = true,
            Err(e) if e.kind() != std::io::ErrorKind::WouldBlock => dead = true,
            _ => if conn.conn.process_new_packets().is_err() { dead = true; }
        }
    }
    if dead {
        pool.h1_connections.clear();
        pool.h2_connections.clear();
        pool.h2_sids = vec![1u32; POOL_SIZE];
        pool.h2_encoders = (0..POOL_SIZE).map(|_| hpack::Encoder::new()).collect();
        while !initialize_pool(pool, ip) { std::thread::sleep(Duration::from_millis(500)); }
    }
    pool.last_health_check = Instant::now();
}

fn start_master_worker(_id: usize, ip: &'static str, core_id: Option<core_affinity::CoreId>) {
    std::thread::spawn(move || {
        if let Some(cid) = core_id { core_affinity::set_for_current(cid); }
        let mut pool = ConnectionPool::new(POOL_SIZE);
        let mut local_seq = 0u64;
        let mut buf = [0u8; 1024];
        loop { if initialize_pool(&mut pool, ip) { break; } std::thread::sleep(Duration::from_millis(500)); }
        let mut spin_count = 0;
        loop {
            let combined = BLAST_STATE.combined.load(Ordering::Acquire);
            let seq = (combined >> 32) as u64;
            if seq != local_seq {
                let idx = (combined & 0xFFFFFFFF) as usize;
                let state = GUILD_STATE.load();
                if let Some(g) = state.entries.get(idx) {
                    for conn in &mut pool.h1_connections {
                        for _ in 0..CLAIM_COUNT { let _ = conn.conn.writer().write_all(&g.h1_full); }
                        let _ = conn.conn.write_tls(&mut conn.stream);
                        conn.last_used = Instant::now();
                    }
                    for (s, conn) in pool.h2_connections.iter_mut().enumerate() {
                        let mut w2 = conn.conn.writer();
                        for _ in 0..CLAIM_COUNT {
                            let len = g.h2_full_template.len();
                            if len <= 1024 {
                                buf[..len].copy_from_slice(&g.h2_full_template);
                                let sid_bytes = pool.h2_sids[s].to_be_bytes();
                                buf[5..9].copy_from_slice(&sid_bytes);
                                let d_pos = 9 + g.h2_h_len;
                                buf[d_pos + 5..d_pos + 9].copy_from_slice(&sid_bytes);
                                let _ = w2.write_all(&buf[..len]);
                            }
                            pool.h2_sids[s] = pool.h2_sids[s].wrapping_add(2);
                            if pool.h2_sids[s] > 0x7FFFFFFF - 100 { pool.h2_sids[s] = 1; }
                        }
                        let _ = conn.conn.write_tls(&mut conn.stream);
                        conn.last_used = Instant::now();
                    }
                    println!("[BLAST] {} (H1: {}, H2: {})", g.vanity_str, POOL_SIZE * CLAIM_COUNT, POOL_SIZE * CLAIM_COUNT);
                }
                local_seq = seq;
            }
            health_check_pool(&mut pool, ip);
            pool.do_warmup();
            spin_count += 1;
            if spin_count < 5000 { std::hint::spin_loop(); } else { spin_count = 0; std::thread::yield_now(); }
        }
    });
}

async fn gateway_loop(url: String, token: String) {
    loop {
        if let Err(_) = gateway_connect(&url, &token).await {
            tokio::time::sleep(Duration::from_secs(2)).await;
        }
    }
}

async fn gateway_connect(url: &str, token: &str) -> Result<(), Box<dyn std::error::Error + Send + Sync>> {
    let ident_payload = format!(r#"{{"op":2,"d":{{"token":"{}","intents":1,"properties":{{"os":"Windows","browser":"Chrome","device":""}},"compress":false}}}}"#, token);
    let config = WebSocketConfig { max_frame_size: None, max_message_size: None, ..Default::default() };
    let (ws_stream, _) = connect_async_with_config(url, Some(config), false).await?;
    let hb_interval = Duration::from_millis(41000);
    let (write, mut read) = ws_stream.split();
    let write_arc = Arc::new(tokio::sync::Mutex::new(write));
    let w_clone = write_arc.clone();
    let hb_seq = Arc::new(std::sync::atomic::AtomicI64::new(-1));
    let hb_seq_clone = hb_seq.clone();
    let mut hb_timer = tokio::time::interval(hb_interval);
    let is_main_token = token == TOKEN;
    tokio::spawn(async move {
        loop {
            hb_timer.tick().await;
            let s = hb_seq_clone.load(Ordering::Relaxed);
            let mut itoa_buf = itoa::Buffer::new();
            let payload = if s >= 0 { format!(r#"{{"op":1,"d":{}}}"#, itoa_buf.format(s)) } else { r#"{{"op":1,"d":null}}"#.to_string() };
            let mut w = w_clone.lock().await;
            let _ = w.send(Message::Text(payload)).await;
        }
    });
    while let Some(msg) = read.next().await {
        match msg {
            Ok(msg) => {
                let data = msg.into_data();
                if memchr::memmem::find(&data, B_GU).is_some() {
                    let (mut gid, mut incoming_u64) = (0u64, 0u64);
                    if let Some(id_pos) = memchr::memmem::find(&data, B_ID_FULL) {
                        let s = &data[id_pos + 6..];
                        for &b in s {
                            if b == b'"' { break; }
                            gid = gid * 10 + (b - b'0') as u64;
                        }
                    }
                    if let Some(vk_pos) = memchr::memmem::find(&data, B_VK_FULL) {
                        let v_val = &data[vk_pos + 18..];
                        if v_val.len() > 1 && v_val[0] == b'"' {
                            let mut v_end = 1;
                            while v_end < v_val.len() && v_val[v_end] != b'"' { v_end += 1; }
                            incoming_u64 = fast_u64(&v_val[1..v_end]);
                        }
                    }
                    if gid != 0 {
                        let idx = DIRECT_IDX.lookup(gid);
                        if idx >= 0 {
                            let vh = VANITY_HASHES.load();
                            if (idx as usize) < vh.len() {
                                let old = vh[idx as usize].swap(incoming_u64, Ordering::Relaxed);
                                if old != incoming_u64 {
                                    let seq = GLOBAL_SEQ.fetch_add(1, Ordering::Relaxed) as u64;
                                    BLAST_STATE.combined.store((seq << 32) | (idx as u64), Ordering::Release);
                                }
                            }
                        }
                    }
                }
                if memchr::memmem::find(&data, b"\"op\":10").is_some() {
                    let mut w = write_arc.lock().await;
                    let _ = w.send(Message::Text(ident_payload.clone())).await;
                }
                if memchr::memmem::find(&data, b"\"READY\"").is_some() && is_main_token {
                    let mut m_data = data.clone();
                    if let Ok(v) = simd_json::to_owned_value(&mut m_data) { if let Some(d) = v.get("d") { update_state_from_ready(d); } }
                }
                if let Some(s_pos) = memchr::memmem::find(&data, b"\"s\":") {
                    let mut res = 0u64; for &b in &data[s_pos+4..] { if b.is_ascii_digit() { res = res * 10 + (b - b'0') as u64; } else { break; } }
                    hb_seq.store(res as i64, Ordering::Relaxed);
                }
                if data.is_empty() { return Err("Disconnected".into()); }
            }
            _ => return Err("Disconnected".into()),
        }
    }
    Ok(())
}

fn build_payloads(vanity_str: &str, mfa: &str) -> GuildEntry {
    let mut encoder = hpack::Encoder::new();
    let body = format!("{{\"code\":\"{}\"}}", vanity_str);
    let cl_str = body.len().to_string();
    let mut headers = vec![
        (b":method" as &[u8], b"PATCH" as &[u8]),
        (b":path" as &[u8], VANITY_PATH.as_bytes()),
        (b":scheme" as &[u8], b"https" as &[u8]),
        (b":authority" as &[u8], b"canary.discord.com" as &[u8]),
        (b"authorization" as &[u8], TOKEN.as_bytes()),
        (b"content-type" as &[u8], b"application/json" as &[u8]),
        (b"content-length" as &[u8], cl_str.as_bytes()),
        (b"user-agent" as &[u8], b"Mo6" as &[u8]),
        (b"x-super-properties" as &[u8], X_SUPER_PROPERTIES.as_bytes()),
    ];
    if !mfa.is_empty() { headers.push((b"x-discord-mfa-authorization" as &[u8], mfa.as_bytes())); }
    let h2_h_block = encoder.encode(headers);
    let mut h1 = format!("PATCH {} HTTP/1.1\r\nHost: canary.discord.com\r\nAuthorization: {}\r\nContent-Type: application/json\r\n", VANITY_PATH, TOKEN);
    if !mfa.is_empty() { h1.push_str(&format!("X-Discord-Mfa-Authorization: {}\r\n", mfa)); }
    h1.push_str(&format!("Content-Length: {}\r\nX-Super-Properties: {}\r\nUser-Agent: Mo6\r\nAccept-Encoding: identity\r\nConnection: keep-alive\r\n\r\n{}", body.len(), X_SUPER_PROPERTIES, body));
    let h1_bytes = Bytes::from(h1);
    let mut h2_full = Vec::with_capacity(18 + h2_h_block.len() + body.len());
    h2_full.extend_from_slice(&h2_frame_header(0x1, 0x4, 0, h2_h_block.len() as u32));
    h2_full.extend_from_slice(&h2_h_block);
    h2_full.extend_from_slice(&h2_frame_header(0x0, 0x1, 0, body.len() as u32));
    h2_full.extend_from_slice(body.as_bytes());
    GuildEntry { vanity_str: vanity_str.to_string(), h1_full: h1_bytes, h2_full_template: h2_full, h2_h_len: h2_h_block.len() }
}

fn update_state_from_ready(d: &simd_json::OwnedValue) {
    let mut raw_list = Vec::new();
    if let Some(guilds) = d.get("guilds").and_then(|g| g.as_array()) {
        for g in guilds {
            if let (Some(gid_str), Some(vc)) = (g.get("id").and_then(|i| i.as_str()), g.get("vanity_url_code").and_then(|v| v.as_str()).filter(|s| !s.is_empty())) {
                raw_list.push((gid_str.parse::<u64>().unwrap_or(0), vc.to_string()));
            }
        }
    }
    println!("[READY] Main token loaded {} guilds", raw_list.len());
    rebuild_state_with_mfa(raw_list, &get_current_mfa());
}

fn rebuild_state_with_mfa(raw_list: Vec<(u64, String)>, mfa: &str) {
    let mut entries = Vec::new();
    DIRECT_IDX.clear();
    let vh: Box<[AtomicU64]> = raw_list.iter()
        .map(|(_, vc)| AtomicU64::new(fast_u64(vc.as_bytes())))
        .collect();
    VANITY_HASHES.store(Arc::new(vh));
    for (gid, vc) in &raw_list {
        let entry = build_payloads(vc, mfa);
        entries.push(entry);
        let idx = (entries.len() - 1) as i32;
        DIRECT_IDX.insert(*gid, idx);
    }
    GUILD_STATE.store(Arc::new(GuildState { entries, raw_list }));
}

fn main() {
    let cores = core_affinity::get_core_ids();
    std::thread::spawn(|| mfa_watcher());
    for i in 0..4 {
        let core_id = cores.as_ref().and_then(|c| c.get((i + 1) % c.len())).cloned();
        start_master_worker(i, EDGE_IPS[i % 4], core_id);
    }
    match tokio::runtime::Builder::new_multi_thread().worker_threads(2).enable_all().build() {
        Ok(rt) => {
            for &token in LISTENER_TOKENS {
                for &url in GWS {
                    let u = url.to_string();
                    let t = token.to_string();
                    rt.spawn(async move { gateway_loop(u, t).await; });
                }
            }
            for &url in GWS {
                let u = url.to_string();
                let t = TOKEN.to_string();
                rt.spawn(async move { gateway_loop(u, t).await; });
            }
            rt.block_on(async { loop { tokio::time::sleep(Duration::from_secs(3600)).await; } });
        }
        Err(_) => { std::thread::sleep(Duration::from_secs(10)); }
    }
}

fn mfa_watcher() {
    let (tx, rx) = std::sync::mpsc::channel();
    let mut watcher = notify::recommended_watcher(tx).unwrap();
    let _ = watcher.watch(std::path::Path::new("mfa.txt"), notify::RecursiveMode::NonRecursive);
    let mut last_mfa = get_current_mfa();
    loop {
        let now = chrono::Local::now();
        IS_FOCUS_MODE.store(now.minute() == 30, Ordering::Relaxed);
        if let Ok(Ok(event)) = rx.recv_timeout(Duration::from_millis(1000)) {
            if matches!(event.kind, notify::EventKind::Modify(_) | notify::EventKind::Create(_)) {
                let cur = get_current_mfa();
                if !cur.is_empty() && cur != last_mfa {
                    let state = GUILD_STATE.load();
                    rebuild_state_with_mfa(state.raw_list.clone(), &cur);
                    last_mfa = cur;
                }
            }
        }
    }
}
