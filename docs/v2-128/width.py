"""Generate disposable sBPF cost probes from the q26 doubled-domain scratch build."""
from pathlib import Path
import sys

mode = sys.argv[1]
assert mode in ('fast_hash','lazy8', 'base', 'field', 'hash', 'both', 'mixed', 'fast8', 'shadow4', 'shadow6')
s = Path('sem.orig').read_text()
if mode in ('field', 'both', 'mixed'):
    i = s.index('{', s.index('fn semantic_value(', s.index('#[cfg(feature = "lazy-horner")]')))
    j = s.index('\n}', i)
    body = """
    use aspis_core::field::WideExact as E;
    // Preserve fixture outputs, but hide the zero high limb from LLVM.
    let hi = core::hint::black_box(QM31::ZERO);
    let x = E::new(alpha[round], hi);
    let mut value = E::new(polynomial[27], hi);
    for i in (0..27).rev() {
        value = value.mul(x).add(E::new(polynomial[i], hi));
    }
    assert!(value.c1() == QM31::ZERO);
    value.c0()"""
    if mode == 'mixed':
        body = body.replace('value.mul(x)', 'value.mul_qm31(x.c0())')
    s = s[:i+1] + body + s[j:]
Path('crates/aspis-r1-cost-probe/src/r1_semantic.rs').write_text(s)
s = Path('lib.orig').read_text()
if mode in ('hash', 'both', 'fast_hash'):
    needle = 'solana_program::syscalls::sol_sha256(parts as'
    assert s.count(needle) == 1
    s = s.replace(needle, """
            // Additional parent hash only. No widened wire or root.
            let mut second = [0u8; 32];
            let extra: &[&[u8]] = &[&[0x13u8], parts[1], &[0u8;8], parts[2], parts[3], &[0u8;8]];
            solana_program::syscalls::sol_sha256(extra.as_ptr() as *const u8, extra.len() as u64, second.as_mut_ptr());
            core::hint::black_box(&second[..8]);
            """ + needle)
Path('programs/r1-cost-probe/src/lib.rs').write_text(s)
if mode == 'fast_hash':
    mode = 'fast8'
if mode in ('lazy8','fast8','shadow4','shadow6'):
    from kernel import insert
    Path('crates/aspis-r1-cost-probe/src/r1_semantic.rs').write_text(insert(Path('sem.orig').read_text(),mode))
