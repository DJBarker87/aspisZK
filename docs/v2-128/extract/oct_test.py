"""Print a standalone differential test for the two Rust octary walkers."""
from pathlib import Path
import sys

def function(s, name):
    start = s.index('fn ' + name + '<')
    return s[start:s.index('\n}', start) + 2]


old, new = [Path(p).read_text() for p in sys.argv[1:]]
print(next(line for line in Path(sys.argv[2]).with_name('f5_format.rs').read_text().splitlines()
           if line.startswith('pub const QUERIES:')))
print(function(old, 'oct_parents_f5').replace('oct_parents_f5', 'original'))
for name in ('oct_parents_f5', 'oct_level', 'oct_digest', 'segment'):
    print(function(new, name))
print(r'''
use std::cell::RefCell;
#[derive(PartialEq, Debug)]
enum Error { Parse, Merkle }
trait Digest32: Copy { fn digest_into(self, parts: &[&[u8]], out: &mut [u8; 32]); }
type Log = Vec<Vec<Vec<u8>>>;
impl Digest32 for &RefCell<Log> {
    fn digest_into(self, parts: &[&[u8]], out: &mut [u8; 32]) {
        let mut log = self.borrow_mut();
        log.push(parts.iter().map(|s| s.to_vec()).collect());
        *out = [log.len() as u8; 32];
    }
}

fn main() {
    let nodes: Vec<u8> = (0..2048).map(|i| (i * 31 + i / 256) as u8).collect();
    let mut cases = 0;
    for mask in 1..256u32 {
        let slots: Vec<u32> = (0..8).filter(|i| mask & (1 << i) != 0).collect();
        let used = (8 - slots.len() + 7 * 7) * 32;
        for len in (0..used).step_by(32).chain([used-1, used, used+8]) {
            let run = |reference: bool| {
                let mut ix = [0; QUERIES];
                ix[..slots.len()].copy_from_slice(&slots);
                let mut val = std::array::from_fn(|i| [i as u8 + 20; 32]);
                let log = RefCell::new(Log::new());
                let result = if reference {
                    original(&log, &[8; 32], &mut ix, &mut val, slots.len(), &nodes[..len])
                } else {
                    oct_parents_f5(&log, &[8; 32], &mut ix, &mut val, slots.len(), &nodes[..len])
                };
                (result, log.into_inner(), ix, val)
            };
            let expected = run(true);
            assert_eq!(expected.0.is_ok(), len == used);
            assert_eq!(expected, run(false), "mask={mask} len={len}");
            cases += 1;
        }
    }
    println!("{cases} comparisons passed across 255 nonempty slot masks");
}
''')
