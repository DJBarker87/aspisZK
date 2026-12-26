"""Apply to the twelve-challenge V2 tree. Use the S2 verifier only."""
from pathlib import Path
src = Path("crates/aspis-r1-cost-probe/src")

def edit(file, *pairs):
    f = src / file
    s = f.read_text()
    for old, new in pairs:
        assert old in s, old
        s = s.replace(old,new)
    f.write_text(s)

edit("compact.rs", ("1 + (87 + 29)", "(87 + 29)"),
     ("146 && COMPACT_SEMANTIC == 11495", "145 && COMPACT_SEMANTIC == 11511"),
     ("28679 && MAX_PROOF == 100167", "28695 && MAX_PROOF == 100183"),
     ("row == 14 || row >= 25", "row >= 25"))
edit("one_tx.rs", ("== 100891","== 100907"))
for name in ("verifier.rs","../../../programs/r1-cost-probe/src/lib.rs"):
    edit(name,("==100167","==100183"))
edit("r1_wire.rs", ('b"v2-sem12"', 'b"v2-mask10"'),
     ("(15..=24).contains(&row)", "(14..=24).contains(&row)"),
     ("self.row < 14 || (15..=24).contains(&self.row)", "self.row < 25"))
edit("host_sumcheck.rs", ("initial_claim: QM31,\n        columns:", "initial_claim: WideExact,\n        columns:"),
     ("let mut running = WideExact::from_qm31(initial_claim);","let mut running = initial_claim;"))

f = src / "host_semantic.rs"
s = f.read_text()
i = s.index("        let mut mask_sum = rows_mask_sum")
j = s.index("        let eta =",i)
s = s[:i]+"""        let gc = variant.coefficients(g);
        let mask_sum = WideExact::new(cube_sum(&dc),cube_sum(&gc));
"""+s[j:]
s = s.replace("&WideExact::from_qm31(mask_sum).to_le_bytes()", "&mask_sum.to_le_bytes()", 1)
i = s.index("                let mask = ",s.index("let wide = *transcript.wide"))
j = s.index("            },",i)
s = s[:i]+"""                let mask = WideExact::new(mask_at(&dc,point),mask_at(&gc,point));
                Ok(mask.add(wide[11].mul(terminal)))
"""+s[j:]
s = s.replace("let extras = column_extras(&columns, variant, alpha[8], alpha[9]);","""let extras = core::array::from_fn(|l| {
            let rows:&[QM31;1024] = columns[l].as_slice().try_into().unwrap();
            mask_at(&variant.coefficients(rows),&alpha)
        });""",1)
s += """
fn cube_sum(c:&[QM31;1024]) -> QM31 {
    let mut sum = QM31::ZERO;
    for i in 0..10 {
        sum = sum.add(c[32*i]);
        for j in 0..28 { sum = sum.add(c[32*i+j]); }
    }
    sum.mul_m31(M31(512))
}
fn mask_at(c:&[QM31;1024], point:&[QM31;10]) -> QM31 {
    let mut sum = QM31::ZERO;
    for i in 0..10 {
        let mut value = c[32*i+27];
        for j in (0..27).rev() { value = value.mul(point[i]).add(c[32*i+j]); }
        sum = sum.add(value);
    }
    sum
}
"""
f.write_text(s)
f = src / "r1_semantic.rs"
s = f.read_text().replace("E::from_qm31(prefix.validated_record(14)?.decode_k::<1>(0)?[0])","wire::decode_values::<1>(14,prefix.validated_record(14)?.payload())?[0]")
for _ in range(2):
    i = s.index("    let mask = aspis_core::state_only_hiding::state_only_selected_mask_value(")
    j = s.index("    let extra =",i)
    s = s[:i]+s[j:]
s = s.replace("E::from_qm31(mask.add(extra[28]))","E::new(extra[28],extra[27])")
f.write_text(s)

f = src / "weights.rs"
s = f.read_text()
s = s.replace("4=>if j<56 { self.extra[j/28].pow((j%28) as u64) } else {K::ZERO},",
              "4=>if j<320 && j%32<28 { self.points[0][j/32].pow((j%32) as u64) } else {K::ZERO},",1)
i = s.index("            let libra=if self.variant")
j = s.index("\n        }",i)
s = s[:i]+"""            if self.variant != Variant::S2 {return Err(Error::Parse);}
            for j in 0..20 {parts[4]=parts[4].add(field(f,j).mul(self.dual_raw(4,j,alpha)));}"""+s[j:]
s = s.replace("""        let libra=factored_s2_libra_weights(&ap0,&ap1,self.extra);
        parts[4]=libra_at(&libra,eq)?;""","""        parts[4]=mask_weight(&ap0,&ap1,&self.points[0],eq);""")
s = s.replace("""        let libra=factored_s2_libra_weights(&ap0,&ap1,self.extra);
        for j in 0..4 {parts[4]=parts[4].add(field(f,j).mul(libra[j]));}""","""        for j in 0..20 {parts[4]=parts[4].add(field(f,j).mul(self.dual_raw(4,j,alpha)));}""")
s += """
// Two aligned blocks per coordinate. In the second block only 12 entries are live.
#[inline(never)]
fn mask_weight(a:&[E;4], b:&[E;4], point:&[K;10], eq:&[E;64])->E {
    let mut sum=E::ZERO;
    for i in 0..10 {
        let x=point[i];
        let x2=x.square();
        let x4=x2.square();
        let x8=x4.square();
        let low=a[PERM[0]].add(a[PERM[1]].mul_qm31(x))
            .add(a[PERM[2]].add(a[PERM[3]].mul_qm31(x)).mul_qm31(x2));
        let first=b[PERM[0]].add(b[PERM[1]].mul_qm31(x4)).add(b[PERM[2]].mul_qm31(x8));
        let all=first.add(b[PERM[3]].mul_qm31(x4.mul(x8)));
        let pair=eq[2*i].mul(all).add(eq[2*i+1].mul(first).mul_qm31(x8.square()));
        sum=sum.add(low.mul(pair));
    }
    sum.mul_m31(QUARTER.mul(QUARTER))
}
"""
f.write_text(s)
