//! Public, bounded broadcast feed. GET never consumes a packet.
use std::collections::VecDeque;
use std::sync::{Mutex, OnceLock};
use std::time::Instant;

const PACKET: usize = 1176;
const SLOTS: usize = 32;
struct Feed {
    epoch: [u8; 16],
    total: u64,
    packets: VecDeque<Vec<u8>>,
    start: Instant,
    writes: usize,
    reads: usize,
}

impl Feed {
    fn new() -> Self {
        let mut epoch = [0; 16];
        getrandom::fill(&mut epoch).expect("mailbox epoch");
        Self {
            epoch,
            total: 0,
            packets: VecDeque::new(),
            start: Instant::now(),
            writes: 0,
            reads: 0,
        }
    }

    fn handle(&mut self, method: &str, body: &[u8]) -> (u16, Vec<u8>) {
        if self.start.elapsed().as_secs() >= 60 {
            self.start = Instant::now();
            self.writes = 0;
            self.reads = 0;
        }
        match method {
            "POST" if body.len() == PACKET => {
                if self.writes >= 120 {
                    return (429, vec![]);
                }
                self.writes += 1;
                if self.packets.len() == SLOTS {
                    self.packets.pop_front();
                }
                self.packets.push_back(body.to_vec());
                self.total += 1;
                (200, vec![])
            }
            "GET" if body.is_empty() => {
                if self.reads >= 600 {
                    return (429, vec![]);
                }
                self.reads += 1;
                let mut page = self.epoch.to_vec();
                page.extend_from_slice(&self.total.to_le_bytes());
                for p in &self.packets {
                    page.extend_from_slice(p);
                }
                page.resize(24 + SLOTS * PACKET, 0);
                (200, page)
            }
            _ => (400, vec![]),
        }
    }
}

pub fn serve(method: &str, body: &[u8]) -> (u16, Vec<u8>) {
    static FEED: OnceLock<Mutex<Feed>> = OnceLock::new();
    FEED.get_or_init(|| Mutex::new(Feed::new()))
        .lock()
        .unwrap()
        .handle(method, body)
}

#[test]
fn bounded_mailbox() {
    let mut f = Feed::new();
    assert_eq!(f.handle("GET", &[]).1.len(), 37656);
    assert_eq!(f.handle("POST", &[0; 1175]).0, 400);
    for i in 0..120 {
        assert_eq!(f.handle("POST", &[i; 1176]).0, 200);
    }
    assert_eq!(f.handle("POST", &[1; 1176]).0, 429);
    let (_, page) = f.handle("GET", &[]);
    assert_eq!(f.handle("GET", &[]).1, page);
    assert_eq!(page[24], 88);
    assert_eq!(page.last(), Some(&119));
}
