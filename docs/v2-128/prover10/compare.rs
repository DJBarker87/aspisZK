
// Sort callback offsets by the full input. Digest equality alone would
// collapse distinct inputs in the event of a collision.
fn entry(src: &[u8], off: u32) -> (&[u8], &[u8]) {
    let start = off as usize;
    let end = start + 4 + word(&src[start..]);
    (&src[start+4..end], &src[end..end+32])
}

fn compare(src: &[u8], calls: usize) {
    use std::collections::{BTreeMap, HashMap};
    assert_eq!(src.len(), 3289815025);
    assert_eq!(calls, 18937114);
    let mut selected = HashMap::new();
    let mut answers = std::collections::HashSet::new();
    let data = include_bytes!("selected.bin");
    let mut i = 0;
    while i < data.len() {
        let (k, v) = entry(data, i.try_into().unwrap());
        assert!(selected.insert(k, v).is_none());
        answers.insert(v);
        i += 36 + k.len();
    }
    assert_eq!(selected.len(), 15267);
    let mut offsets = Vec::with_capacity(calls);
    let mut p = 0;
    while p < src.len() {
        let offset = u32::try_from(p).unwrap();
        let (k, _) = entry(src, offset);
        offsets.push(offset);
        p += 36 + k.len();
    }
    assert_eq!(offsets.len(), calls);
    assert_eq!(p, src.len());
    offsets.sort_unstable_by(|a,b| entry(src,*a).0.cmp(entry(src,*b).0));
    let mut groups = BTreeMap::<&str, [usize; 3]>::new();
    let mut prev = None;
    let mut distinct = 0;
    let mut first_missing = u32::MAX;
    for off in offsets {
        let (k, v) = entry(src, off);
        let group = match (k.len(), k[0]) {
            (36, 0xb6 | 0xb5 | 0x75) => "salt",
            (546 | 194, 16) => "leaf",
            (66, 0x52) if k[1] == 2 => "parent",
            _ => "other",
        };
        let counts = groups.entry(group).or_default();
        counts[0] += 1;
        if let Some((last, reply)) = prev {
            if last == k {
                assert_eq!(reply, v);
                continue;
            }
        }
        prev = Some((k, v));
        counts[1] += 1;
        distinct += 1;
        if let Some(w) = selected.remove(k) {
            assert_eq!(w, v);
            counts[2] += 1;
        } else {
            first_missing = first_missing.min(off);
            // For the omitted keys the range of Events.combined consists
            // only of the zero block and replies already in the selection.
            assert_ne!(group, "other");
            assert!(!answers.contains(v) && v != [0u8; 32]);
        }
    }
    assert!(selected.is_empty());
    let (key, reply) = entry(src, first_missing);
    println!("group calls distinct selected");
    for (label, [n,u,s]) in groups {
        println!("{label} {n} {u} {s}");
    }
    println!("total {calls} {distinct} 15267");
    println!("repeats {} missing {}", calls-distinct, distinct-15267);
    for (label, bytes) in [("first_missing", key), ("reply", reply)] {
        println!("{label} {}", bytes.iter().map(|b|format!("{b:02x}")).collect::<String>());
    }
}
