"""Overlay for a disposable copy of the deterministic PIN-5 chain harness."""
from pathlib import Path
import hashlib
import sys

tree = Path(sys.argv[1])
chain = tree / "stage/proofs/emission/r1-cost-probe/src/bin/v2_pin5_chain_fixtures.rs"
prover = tree / "crates/aspis-r1-cost-probe/src/f5w24_prover.rs"
for path, sha in [
    (chain, "341a3cb4cc764e55d661feab580f9de8ed482ba67a5f009f74a928721149ea1d"),
    (prover, "12d59c2dbbad3487f6d4998a621b895b71949c7ace9acf8921af61c355ac19c6"),
]:
    if hashlib.sha256(path.read_bytes()).hexdigest() != sha:
        raise ValueError(path)

# Passing a different function pointer selects the prover's generic Digest32
# branch, including salt derivation, subtree reduction and opening recomputation.
src = chain.read_text()
for n, name in enumerate(("transfer", "withdrawal"), 1):
    start = src.index(f"    let (proof_{n}, joint_ranks_{n}, attempt_{n}) =")
    end = src.index("?;", start) + 2
    call = src[start:end]
    assert call.count("        HOST_HASH,") == 1
    src = (src[:start] + f'''    aspis_r1_cost_probe::speed_kernels::set_num_threads(1);
    QUERY_LOG.with(|f| *f.borrow_mut() = Some(std::io::BufWriter::with_capacity(
        1 << 20, std::fs::File::create_new(out_dir.join("{name}.ro")).unwrap())));
''' + call.replace("        HOST_HASH,", "        recorded_hash,") + '''
    QUERY_LOG.with(|f| std::io::Write::flush(&mut f.borrow_mut().take().unwrap()).unwrap());
''' + src[end:])
chain.write_text(src + """
thread_local! {
    static QUERY_LOG: std::cell::RefCell<Option<std::io::BufWriter<std::fs::File>>> =
        const { std::cell::RefCell::new(None) };
}

fn recorded_hash(inputs: &[&[u8]]) -> [u8; 32] {
    use std::io::Write;
    let answer = HOST_HASH(inputs);
    QUERY_LOG.with(|f| {
        let mut lock = f.borrow_mut();
        let out = lock.as_mut().expect("single-threaded fixture");
        let size: usize = inputs.iter().map(|s| s.len()).sum();
        out.write_all(&u32::try_from(size).unwrap().to_le_bytes()).unwrap();
        for input in inputs { out.write_all(input).unwrap(); }
        out.write_all(&answer).unwrap();
    });
    answer
}
""")
