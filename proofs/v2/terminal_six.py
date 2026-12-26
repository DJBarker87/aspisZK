"""Sample six coordinates of the eight-limb field for the final seven draws."""
from pathlib import Path
import runpy
runpy.run_path('terminal.py')
import terminal_digits

root = Path('crates/aspis-r1-cost-probe/src')
p = root/'one_tx.rs'
s = p.read_text().replace('ROW_CLAIMS: u8 = 49;', 'ROW_CLAIMS: u8 = 57;').replace('ROW_ROUND: u8 = 50;', 'ROW_ROUND: u8 = 58;')
for row, payload in [('ROW_CLAIMS','&claims_bytes(claim, rhs2)'),('ROW_ROUND + b as u8','bytes'),('ROW_ROUND + b as u8','&out[64 * b..64 * b + 64]')]:
    old = f't.scalar({row}, {payload}, false)'
    assert old in s
    s = s.replace(old, f'crate::sampler::six(&t.block({row}, {payload}))')
i=s.index('fn final_sumcheck_checks<')
j=s.index('fn query_weight_mle_pairs(',i)
part=s[i:j].replace('.mul(r[b])','.mul_six(r[b])').replace('.mul(lambda)', '.mul_six(lambda)').replace('let ab = a.mul(b);','let ab = a.mul_six(b);')
s=s[:i]+part+s[j:]
p.write_text(s)

p = root/'sampler.rs'
digits = terminal_digits.emit(6).replace('([d0, d1, d2, d3, d4, d5], carry as u32)', 'decode8([d0, d1, d2, d3, d4, d5, 0, 0])')
p.write_text(p.read_text()+'\npub fn six(block: &[u8;32]) -> WideExact {\n'+digits+'\n}\n')
p = Path('crates/aspis-core/src/field/wide_exact.rs')
s=p.read_text()
i=s.index('    /// Frozen schoolbook')
p.write_text(s[:i]+'''    #[inline(always)]
    pub fn mul_six(self, rhs: Self) -> Self {
        debug_assert!(rhs.c1.c1 == CM31::ZERO);
        self.mul(Self { c0:rhs.c0, c1:QM31 {c0:rhs.c1.c0, c1:CM31::ZERO} })
    }
'''+s[i:])
