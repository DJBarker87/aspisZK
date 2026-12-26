"""Apply once to the experimental 17-query tree. Synthetic fixtures only."""
from pathlib import Path
src = Path("crates/aspis-r1-cost-probe/src")

def edit(file, *pairs):
    f = src / file
    s = f.read_text()
    for old, new in pairs:
        assert old in s, old
        s = s.replace(old, new)
    f.write_text(s)

edit("compact.rs", ("1 + 10 * 28 + (87 + 29)", "1 + (87 + 29)"),
     ("426 && COMPACT_SEMANTIC == 7015", "146 && COMPACT_SEMANTIC == 11495"),
     ("24199 && MAX_PROOF == 95687", "28679 && MAX_PROOF == 100167"),
     ("    row >= 14\n", "    row == 14 || row >= 25\n"))
edit("one_tx.rs", ("== 96411", "== 100891"))
edit("verifier.rs", ("==95687", "==100167"))
edit("../../../programs/r1-cost-probe/src/lib.rs", ("==95687", "==100167"))

# Preserve the low coordinates for the original helper interface. Both parties
# use the full twelve values below when evaluating the terminal expression.
edit("r1_wire.rs",
     ("if x.c1() != QM31::ZERO {", "if !(15..=24).contains(&row) && x.c1() != QM31::ZERO {"),
     ("if self.row < 14 {", "if self.row < 14 || (15..=24).contains(&self.row) {"),
     ("pub struct SemanticTranscript<H: Digest32> {", """pub struct SemanticTranscript<H: Digest32> {
    pub(crate) wide: alloc::boxed::Box<[WideExact; 12]>,"""),
     ("state: hash.digest(&[DOMAIN, &[0]", """wide: alloc::boxed::Box::new([WideExact::ZERO; 12]),
            state: hash.digest(&[DOMAIN, b"v2-sem12", &[0]"""),
     ("self.next_row += 1;", """if (3..=14).contains(&row) {
            self.wide[(row-3) as usize] = crate::sampler::ordinary_sample(&block);
        }
        self.next_row += 1;"""))

edit("../../aspis-statement/src/pool_v1/pair_forest_semantic_terminal.rs",
     ("        pub fn terminal_qm31(", """        #[inline(never)]
        pub fn terminal_v2(self, claims: &[[QM31;29];3], alpha: &[QM31;10],
            c: &Challenges, wide: &[aspis_core::field::WideExact;12])
            -> Result<aspis_core::field::WideExact,Error> {
            use aspis_core::field::WideExact as E;
            let selected = core::array::from_fn(|i| claims[i / 28][i % 28]);
            let (composition, _, _, _, h, active) = super::composition_parts(
                self.semantic(), &selected, alpha, c.lambda, c.chi, c.theta)
                .map_err(|_| Error::Public)?;
            let mut eq = E::ONE;
            for i in 0..10 {
                let x = alpha[i];
                let factor = E::from_qm31(QM31::ONE.sub(x))
                    .add(wide[i].mul_qm31(x.add(x).sub(QM31::ONE)));
                eq = eq.mul(factor);
            }
            let mu = wide[10];
            Ok(eq.mul_qm31(composition).add(mu.mul_qm31(h))
                .add(mu.mul(mu).mul_qm31(QM31::ONE.sub(active).mul(h))))
        }
        pub fn terminal_qm31("""))

edit("host_semantic.rs",
     ("let (alpha, _) = crate::host_sumcheck::prove_sumcheck_folded(", """let wide = *transcript.wide;
        let (alpha, _) = crate::host_sumcheck::prove_sumcheck_folded("""),
     ("public.terminal_qm31(claims, point, &challenges)", "public.terminal_v2(claims, point, &challenges, &wide)"),
     ("Ok(mask.add(eta.mul(terminal)).add(extra(&dc,point[8],point[9])))\n            },\n        )?;\n        let claims = point_claims",
      """Ok(WideExact::from_qm31(mask.add(extra(&dc,point[8],point[9]))).add(wide[11].mul(terminal)))
            },
        )?;
        let claims = point_claims"""))
f = src / "host_sumcheck.rs"
s = f.read_text()
i, j = s.index("    pub fn prove_sumcheck_folded"), s.index("    fn folded_claims")
body = s[i:j].replace("Result<QM31, Error>", "Result<WideExact, Error>").replace("10], QM31), Error>", "10], WideExact), Error>")
body = body.replace("mut running = initial_claim;", "mut running = WideExact::from_qm31(initial_claim);").replace("running: QM31", "running: WideExact")
body = body.replace("[QM31; 28]", "[WideExact; 28]").replace("[QM31::ZERO; 28]", "[WideExact::ZERO; 28]").replace("let mut value = QM31::ZERO;", "let mut value = WideExact::ZERO;")
body = body.replace("let polynomial = interpolate(values);", """let lo = interpolate(&values.map(|x|x.c0()));
        let hi = interpolate(&values.map(|x|x.c1()));
        let polynomial: [WideExact;28] = core::array::from_fn(|i|WideExact::new(lo[i], hi[i]));""")
body = body.replace("state_only_boundary_sum(&polynomial)", "WideExact::new(state_only_boundary_sum(&lo), state_only_boundary_sum(&hi))").replace("&wide_values(&polynomial)", "&polynomial")
body = body.replace("Ok(evaluate_state_only_polynomial(&polynomial, point[round as usize]))", """let x = point[round as usize];
        Ok(WideExact::new(evaluate_state_only_polynomial(&lo,x), evaluate_state_only_polynomial(&hi,x)))""")
f.write_text(s[:i]+body+s[j:])
f = src / "r1_semantic.rs"
s = f.read_text().replace("use alloc::boxed::Box;", "use alloc::boxed::Box;\nuse aspis_core::field::WideExact as E;")
i = s.index('#[cfg(not(feature = "lazy-horner"))]')
j = s.index('#[cfg(not(feature = "prover"))]', i)
s = s[:i]+"""
#[inline(never)]
fn wide_round(row:u8, bytes:&[u8], running:E, alpha:QM31)->Result<E,Error>{
    // The caller has a validated record. Load each limb once in Horner order.
    let mut p = [[0u64;8];28];
    let mut sums = [0u64;8];
    for (i, b) in bytes.chunks_exact(32).enumerate() {
        let load = |at:usize| u32::from_le_bytes(b[at..at+4].try_into().unwrap()) as u64;
        p[i] = [load(0),load(4),load(16),load(20),load(8),load(12),load(24),load(28)];
        for k in 0..8 { sums[k] += p[i][k]; }
    }
    let order = |q:E| {
        let [a,b,c,d,e,f,g,h] = q.to_limbs();
        [a,b,e,f,c,d,g,h].map(u64::from)
    };
    let want = order(running);
    for k in 0..8 {
        if aspis_core::field::M31::reduce_u64(sums[k]+p[0][k]).0 as u64 != want[k] {
            return Err(Error::Boundary {round:(row-15) as usize});
        }
    }
    let [a,b,e,f,c,d,g,h] = horner8(order(E::from_qm31(alpha)), &p);
    E::from_limbs([a,b,c,d,e,f,g,h].map(|x|x as u32)).ok_or(Error::Public)
}

"""+s[j:]
s = s.replace("running: QM31", "running: E").replace("Result<(QM31, [QM31; 10]", "Result<(E, [QM31; 10]").replace("[[QM31; 3]; 10]", "[[E; 3]; 10]").replace("[[QM31::ZERO; 3]; 10]", "[[E::ZERO; 3]; 10]")
s = s.replace("running = prefix.validated_record(14)?.decode_k::<1>(0)?[0];","running = E::from_qm31(prefix.validated_record(14)?.decode_k::<1>(0)?[0]);")
s = s.replace("""        let polynomial = prefix.validated_record(row)?.decode_k::<28>(0)?;
        let boundary = semantic_boundary(&polynomial);
        if boundary != running {
            return Err(Error::Boundary { round });
        }
        alpha[round] = transcript.semantic_validated(prefix.validated_record(row)?)?;
        let value = semantic_value(&polynomial, &alpha, round);""","""        let record = prefix.validated_record(row)?;
        alpha[round] = transcript.semantic_validated(record)?;
        let value = wide_round(row,record.payload(),running,alpha[round])?;""").replace("[running, boundary, value]", "[running, running, value]")
s = s.replace("terminal: QM31,", "terminal: E,").replace(".terminal_qm31(&claims, &alpha, &original_challenges)",".terminal_v2(&claims, &alpha, &original_challenges, &transcript.wide)")
s = s.replace("mask.add(challenges.eta.mul(terminal)).add(extra[28])", "E::from_qm31(mask.add(extra[28])).add(transcript.wide[11].mul(terminal))")
for x in ("*x","terminal","masked_terminal"):
    s = s.replace("aspis_core::field::WideExact::from_qm31("+x+")",x)
f.write_text(s)
