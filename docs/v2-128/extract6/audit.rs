// Compare the chronological proof input to the complete event stream.
// First occurrence matters for the Merkle index, last for the transcript.
mod coherence;
use std::collections::HashMap;
use std::io::{BufReader, Read};
use std::{env, fs};

fn visit(path: &str, mut event: impl FnMut(&[u8], [u8; 32])) -> usize {
    let file = fs::File::open(path).unwrap();
    let mut left = file.metadata().unwrap().len();
    let mut input = BufReader::with_capacity(1 << 20, file);
    let mut buffer = [0u8; 4096];
    let mut count = 0;
    while left > 0 {
        let mut len = [0; 4];
        input.read_exact(&mut len).unwrap();
        let n = u32::from_le_bytes(len) as usize;
        let mut answer = [0; 32];
        input.read_exact(&mut buffer[..n]).unwrap();
        input.read_exact(&mut answer).unwrap();
        event(&buffer[..n], answer);
        count += 1;
        left -= n as u64 + 36;
    }
    count
}

fn main() {
    let args: Vec<_> = env::args().collect();
    let mut keys = HashMap::new();
    let mut digests = HashMap::new();
    let n = visit(&args[1], |k, d| {
        let index = keys.len();
        assert!(keys.insert(k.to_vec(), d).is_none());
        assert!(digests.insert(d, (index, k.to_vec())).is_none());
    });
    assert_eq!(n, 1762);
    let (mut next, mut repeated, mut leaves) = (0, 0, 0);
    let total = visit(&args[2], |k, d| {
        if let Some(want) = keys.get(k) {
            assert_eq!(*want, d);
        }
        if let Some((i, msg)) = digests.get(&d) {
            assert_eq!(msg, k);
            if *i < next {
                repeated += 1;
            } else {
                assert_eq!(*i, next);
                next += 1;
            }
        }
        if matches!((k.len(), k.get(..2)), (546, Some([16, 113])) | (194, Some([16, 241 | 114]))) {
            for word in k[2..k.len() - 32].chunks_exact(4) {
                assert!(u32::from_le_bytes(word.try_into().unwrap()) < 2147483647);
            }
            leaves += 1;
        }
    });
    assert_eq!(next, n);
    assert_eq!(total, 18_937_114);
    assert!(leaves >= 3 * (1 << 21));
    println!("queries {total} first {next} repeated {repeated} canonical leaves {leaves}");
    coherence::check(&args[2]);
}
