//! Differential measurement entry point. Input is the 440-byte public-challenge
//! encoding used by the existing guard tests; one process handles one tuple.
use super::*;
use std::time::Instant;

fn decode(b: &[u8]) -> R1PublicChallenges {
    assert_eq!(b.len(), 440, "expected a 440-byte challenge tuple");
    let alpha = core::array::from_fn(|i| K::from_le_bytes(&b[16*i..16*i+16]).unwrap());
    let z = core::array::from_fn(|i| core::array::from_fn(|j|
        K::from_le_bytes(&b[160+32*i+16*j..176+32*i+16*j]).unwrap()));
    let wide = |i: usize| E::from_le_bytes(&b[224+32*i..256+32*i]).unwrap();
    let queries = b[352..].chunks_exact(4)
        .map(|x| u32::from_le_bytes(x.try_into().unwrap())).collect();
    R1PublicChallenges { alpha, z, gamma:wide(0), kappa:wide(1),
        alpha0:wide(2), alpha1:wide(3), queries }
}

fn outcome<T>(f: impl FnOnce() -> T) -> (Result<T, ()>, f64) {
    let start = Instant::now();
    let result = std::panic::catch_unwind(std::panic::AssertUnwindSafe(f)).map_err(|_| ());
    (result, start.elapsed().as_secs_f64())
}
fn label(value: &Result<bool, ()>) -> &'static str {
    match value { Ok(true) => "PASS", Ok(false) => "REJECT", Err(()) => "PANIC" }
}

/// Set GUARDDIFF_INPUT to a public tuple file and GUARDDIFF_SAMPLE=1 to
/// run the public check for a rejected guard. Output records panics separately.
#[test]
#[ignore]
fn measure_one() {
    let path = std::env::var("GUARDDIFF_INPUT").expect("GUARDDIFF_INPUT");
    let ch = decode(&std::fs::read(path).expect("read input"));
    std::thread::Builder::new().stack_size(32 * 1024 * 1024).spawn(move || {
        let points = ch.z.map(|p| aspis_core::circle::SecureCirclePoint { x:p[0], y:p[1] });
        let queries: [u32;22] = ch.queries.clone().try_into().unwrap();
        let (setup, setup_s) = outcome(|| {
            let w = Weights::new(Variant::S2, &ch.alpha, &points).map_err(|_| ())?;
            let weights = w.materialize(ch.kappa).map_err(|_| ())?;
            Ok::<_, ()>((w, weights))
        });
        let (w, weights) = match setup {
            Ok(Ok(pair)) => pair,
            _ => { std::println!("GUARDDIFF\tSETUP_FAILED\t{setup_s:.6}"); return; }
        };
        let (t, ts) = outcome(|| trace_guard(&w, &ch.alpha, &queries).is_ok());
        let (g, gs) = outcome(|| guard4::check(&w, &ch.alpha, &weights,
            ch.gamma, ch.alpha0, ch.alpha1, &queries));
        let sample = std::env::var("GUARDDIFF_SAMPLE").as_deref() == Ok("1");
        let (p, ps) = if (matches!(t, Ok(true)) && matches!(g, Ok(true))) || sample {
            let (p, ps) = outcome(|| r1p_verdict_core(&ch));
            (label(&p), ps)
        } else { ("NOT_RUN", 0.0) };
        if std::env::var("GUARDDIFF_DIAGNOSTIC").as_deref() == Ok("1") {
            let (verdict, times) = aspis_z4b_probe::p_r1_check(&ch);
            std::println!("GUARDDIFF_STAGE\t{}\t{:.9}\t{:.9}\t{:.9}\t{:.9}",
                verdict, times.public_data, times.emit, times.builders, times.check);
        }
        std::println!("GUARDDIFF\t{}\t{}\t{}\t{ts:.6}\t{gs:.6}\t{ps:.6}\t{setup_s:.6}",
            label(&t), label(&g), p);
    }).unwrap().join().unwrap();
}

/// Replays only the two guards and the candidate check on the recorded tuples.
#[cfg(feature="quick-check")]
#[test]
fn recorded_quick_check() {
    use alloc::{borrow::ToOwned, format, string::String};
    use std::collections::HashMap;
    use std::path::{Path, PathBuf};
    fn rows(path: &Path) -> Vec<Vec<String>> {
        std::fs::read_to_string(path).unwrap().lines().skip(1)
            .map(|line| line.split('\t').map(str::to_owned).collect()).collect()
    }
    std::thread::Builder::new().stack_size(32 * 1024 * 1024).spawn(|| {
        let root = PathBuf::from(env!("CARGO_MANIFEST_DIR")).join("../../evidence");
        let old = root.join("guarddiff-20261125");
        let mut inputs = HashMap::new();
        for (dir, manifest) in [("control", "manifest.tsv"), ("families-generated", "manifest.tsv"),
            ("shape", "manifest-a.tsv"), ("shape", "manifest-b.tsv")] {
            let base = old.join("inputs").join(dir);
            for row in rows(&base.join(manifest)) {
                assert!(inputs.insert((row[0].clone(), row[1].clone()), base.join(&row[2])).is_none());
            }
        }
        let mut cases = Vec::new();
        for row in rows(&old.join("RESULTS.tsv")) {
            let path = inputs.remove(&(row[0].clone(), row[1].clone())).expect("first-run tuple");
            cases.push((std::fs::read(path).unwrap(), row));
        }
        assert_eq!(cases.len(), 431);
        for part in 1..=4 {
            let base = root.join(format!("quickprover-20261126/inputs/overnight/part{part}"));
            let mut table: HashMap<_, _> = rows(&old.join(format!("overnight/overnight-part{part}.tsv")))
                .into_iter().map(|row| ((row[0].clone(),row[1].clone()),row)).collect();
            let tuples = std::fs::read(base.join("tuples.bin")).unwrap();
            let manifest = rows(&base.join("manifest.tsv"));
            assert_eq!(tuples.len(), manifest.len() * 440);
            for (index, row) in manifest.into_iter().enumerate() {
                let record = table.remove(&(row[0].clone(), row[1].clone())).expect("overnight record");
                cases.push((tuples[index * 440..(index + 1) * 440].to_vec(), record));
            }
            assert!(table.is_empty());
        }
        assert_eq!(cases.len(), 2131);
        let (mut agree, mut disagree) = (0, 0);
        for (bytes, row) in cases {
            let ch = decode(&bytes);
            let points = ch.z.map(|p| aspis_core::circle::SecureCirclePoint { x:p[0], y:p[1] });
            let queries: [u32;22] = ch.queries.clone().try_into().unwrap();
            let w = Weights::new(Variant::S2, &ch.alpha, &points).unwrap();
            let weights = w.materialize(ch.kappa).unwrap();
            let t = trace_guard(&w, &ch.alpha, &queries).is_ok();
            let g = guard4::check(&w, &ch.alpha, &weights, ch.gamma, ch.alpha0, ch.alpha1, &queries);
            assert_eq!(t, row[2] == "PASS", "trace guard: {} {}", row[0], row[1]);
            assert_eq!(g, row[3] == "PASS", "guard4: {} {}", row[0], row[1]);
            let quick = NonDegenerateCheck.accepted(&ch);
            if t && g {
                assert!(row[4] == "PASS" || row[4] == "REJECT");
                if quick == (row[4] == "PASS") { agree += 1; } else { disagree += 1; }
            }
        }
        std::println!("QUICK_RECORDED agreements={agree} disagreements={disagree}");
        assert_eq!(disagree, 0);
        assert_eq!(agree + disagree, 1529);
    }).unwrap().join().unwrap();
}
