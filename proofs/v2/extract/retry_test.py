"""Compare both Rust entry bodies with controlled entropy and attempt outcomes.

Generate a standalone Rust test only. Neither tree nor its LLBC uses these stubs.
"""
from pathlib import Path
import sys

print(r'''
use std::cell::Cell;
type PairForestTerminalStatement24 = Plan;
type Trace24 = ();
type HashFn = fn(&[&[u8]]) -> [u8; 32];
#[derive(Debug, Clone, Copy, PartialEq)]
enum Error { Semantic, Entropy, Rejected, Transcript, AttemptsExhausted }
#[derive(PartialEq, Clone, Copy)]
enum Variant { S2, Other }
struct SharedLoPoints;
const STREAM_BLOCK: usize = 1024;
const SUBTREE_LEAVES: usize = 256;
impl SharedLoPoints {
    fn new(_: usize) -> Result<Self, Error> { Ok(Self) }
}
thread_local! {
    static FAIL: Cell<bool> = Cell::new(false);
    static FILLS: Cell<u8> = Cell::new(0);
}
mod getrandom {
    use super::*;
    pub fn fill(seed: &mut [u8; 32]) -> Result<(), ()> {
        FILLS.set(FILLS.get() + 1);
        if FAIL.get() { return Err(()); }
        *seed = [99; 32];
        Ok(())
    }
}
fn test_hash(parts: &[&[u8]]) -> [u8; 32] {
    assert_eq!(parts.len(), 3);
    assert_eq!(parts[0], b"UNPROVED:V2:F5W24:RETRY");
    assert_eq!(parts[1], &[99; 32]);
    assert_eq!(parts[2].len(), 1);
    [parts[2][0]; 32]
}
#[derive(Clone, Copy)]
struct Host;
impl Host {
    fn digest(&self, parts: &[&[u8]]) -> [u8; 32] { test_hash(parts) }
}
#[allow(non_snake_case)]
fn LegacyHashFn(_: HashFn) -> Host { Host }
struct Plan { stop: u8, terminal: bool, calls: Cell<u8> }
type Output = Result<(Vec<u8>, [usize; 4], u8), Error>;
''')

for name, root in zip(('original', 'translated'), sys.argv[1:], strict=True):
    src = (Path(root) / 'crates/aspis-r1-cost-probe/src/f5w24_prover.rs').read_text()
    assert 'const MAX_ATTEMPTS: u8 = 8;' in src
    start = src.index('fn prove_f5w24_with_master_seed(')
    end = src.index('\n}', src.index('pub fn prove_f5w24_with_ranks(', start)) + 2
    print('mod ' + name + ' { use super::*; const MAX_ATTEMPTS: u8 = 8;')
    print(src[start:end])
    print('fn prove_f5w24_attempt(p: &Plan, _: &(), _: &SharedLoPoints, _: &SharedLoPoints, _: Host,')
    if name == 'original':
        print('_: HashFn,')
    print(r'''
        seed: &[u8; 32]) -> Result<(Vec<u8>, [usize; 4]), Error> {
        let i = p.calls.get();
        assert_eq!(seed, &[if i == 0 { 99 } else { i }; 32]);
        p.calls.set(i + 1);
        if i < p.stop { Err(Error::Rejected) }
        else if p.terminal { Err(Error::Transcript) }
        else { Ok((vec![i], [i as usize; 4])) }
    }
    pub(super) fn run(p: &Plan, v: Variant) -> Output {
        FILLS.set(0);
        p.calls.set(0);
        let r = prove_f5w24_with_ranks(p, &(), v,''')
    print('test_hash' if name == 'original' else '')
    print('); assert_eq!(FILLS.get(), 1); r } }')

print(r'''
fn check(v: Variant, stop: u8, terminal: bool, count: u8, expected: Output) {
    let p = Plan { stop, terminal, calls: Cell::new(0) };
    for run in [original::run, translated::run] {
        assert_eq!(run(&p, v), expected);
        assert_eq!(p.calls.get(), count);
    }
}
fn main() {
    FAIL.set(true);
    check(Variant::S2, 0, false, 0, Err(Error::Entropy));
    FAIL.set(false);
    check(Variant::Other, 0, false, 0, Err(Error::Semantic));
    for i in 0..8 {
        check(Variant::S2, i, false, i + 1, Ok((vec![i], [i as usize; 4], i)));
        check(Variant::S2, i, true, i + 1, Err(Error::Transcript));
    }
    check(Variant::S2, 8, false, 8, Err(Error::AttemptsExhausted));
    println!("19 scripted entry cases agreed");
}
''')
