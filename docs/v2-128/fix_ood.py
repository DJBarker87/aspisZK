"""Repair 1: Sample OOD circle points from E = F_(p^8) with counter-based redraw.

Apply after opening_frames.py, opening_opt.py, opening_sparse.py.
Keeps the frozen R1 K-valued circle sampler untouched and adds new E-valued functions.
"""
from pathlib import Path


def replace_once(path: Path, old: str, new: str) -> None:
    text = path.read_text()
    count = text.count(old)
    assert count == 1, (str(path), count, old[:80])
    path.write_text(text.replace(old, new, 1))


def main() -> None:
    # 1. crates/aspis-core/src/circle.rs: add WideCirclePoint and E-valued OOD map.
    p = Path("crates/aspis-core/src/circle.rs")
    replace_once(
        p,
        "use crate::field::{CM31, QM31};",
        "use crate::field::{CM31, QM31, WideExact};",
    )
    with p.open("a") as f:
        f.write(
            """
/// A point `(x, y)` on `x^2 + y^2 = 1` over `WideExact` (`E = F_{p^8}`).
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct WideCirclePoint {
    pub x: WideExact,
    pub y: WideExact,
}

/// Apply the rational circle parameterization over `E = F_{p^8}`:
/// `x = (1 - t^2)/(1 + t^2), y = 2t/(1 + t^2)`.
/// Rejects the two singular parameters `t = ±i` (`1 + t^2 = 0`).
pub fn wide_circle_point_from_parameter(
    parameter: WideExact,
) -> Result<WideCirclePoint, CirclePointError> {
    let square = parameter.square();
    let inverse_denominator = match WideExact::ONE.add(square).try_inv() {
        Some(v) => v,
        None => return Err(CirclePointError::SingularParameter),
    };
    Ok(WideCirclePoint {
        x: WideExact::ONE.sub(square).mul(inverse_denominator),
        y: parameter.add(parameter).mul(inverse_denominator),
    })
}

/// Apply the rational circle map under the V2 E-valued OOD policy.
/// Rejects every parameter in the `CM31` subfield (`p^2` values, including
/// `±i` and the entire `M31` evaluation circle).
pub fn wide_ood_circle_point_from_parameter(
    parameter: WideExact,
) -> Result<WideCirclePoint, CirclePointError> {
    let point = wide_circle_point_from_parameter(parameter)?;
    if parameter.c1() == QM31::ZERO && parameter.c0().c1 == CM31::ZERO {
        return Err(CirclePointError::ParameterInCm31Subfield);
    }
    Ok(point)
}

/// Circle/line basis map `pi(x) = 2x^2 - 1` over `E = F_{p^8}`.
#[inline(always)]
pub fn double_x_wide(x: WideExact) -> WideExact {
    let square = x.square();
    square.add(square).sub(WideExact::ONE)
}
"""
        )

    src = Path("crates/aspis-r1-cost-probe/src")

    # 2. sampler.rs: add counter-based E-valued OOD sampler with no fixed fallback.
    with (src / "sampler.rs").open("a") as f:
        f.write(
            """
/// Maximum number of deterministic counter attempts for an E-valued OOD point.
pub const OOD_MAX_ATTEMPTS: u8 = 16;

/// Deterministic counter-based E-valued OOD circle sampler without fallback.
/// Hashes `(absorbed, [1, counter])` for `counter = 0..OOD_MAX_ATTEMPTS` and
/// returns the first point whose parameter lies in `E \\ CM31` together with
/// `counter` so the caller binds `counter` into the next transcript state.
pub fn wide_circle_sample<H: aspis_core::Digest32>(
    hash: H,
    absorbed: &[u8; 32],
) -> Option<(aspis_core::circle::WideCirclePoint, u8)> {
    let mut counter = 0u8;
    while counter < OOD_MAX_ATTEMPTS {
        let block = hash.digest(&[absorbed, &[1, counter]]);
        if let Ok(point) = aspis_core::circle::wide_ood_circle_point_from_parameter(
            ordinary_sample(&block),
        ) {
            return Some((point, counter));
        }
        counter += 1;
    }
    None
}
"""
        )

    # 3. r1_wire.rs: allow full WideExact limbs in row 26; bump domain; add wide OOD method.
    p = src / "r1_wire.rs"
    replace_once(p, "if row>=26 {c|d}", "if row>=27 {c|d}")
    replace_once(p, 'b"v2-point-five"', 'b"v2-point-ood8"')
    with p.open("a") as f:
        f.write(
            """
impl<H: Digest32> SemanticTranscript<H> {
    pub(crate) fn challenge_wide_circle_point(
        &mut self,
        row: u8,
        framed: &[u8],
    ) -> Result<aspis_core::circle::WideCirclePoint, Error> {
        if row != 25 && row != 26 {
            return Err(Error::InvalidRow);
        }
        if row != self.next_row {
            return Err(Error::RowOrder {
                expected: self.next_row,
                actual: row,
            });
        }
        parse_record(row, framed)?;
        let absorbed = self.hash.digest(&[&self.state, &[0, 0xa0 + row], framed]);
        let Some((point, counter)) = crate::sampler::wide_circle_sample(self.hash, &absorbed)
        else {
            return Err(Error::Public);
        };
        self.state = self.hash.digest(&[&absorbed, &[2, counter]]);
        self.next_row += 1;
        Ok(point)
    }
}
"""
        )

    # 4. point_verify.rs: match updated V2 domain label.
    replace_once(src / "point_verify.rs", 'b"v2-point-five"', 'b"v2-point-ood8"')

    # 5. compact.rs: both OOD endpoint vectors (row 26 and y1) now lie in E (+928 bytes).
    p = src / "compact.rs"
    replace_once(p, 'b"V2P5CB17"', 'b"V2E8CB17"')
    replace_once(
        p,
        "pub const SEMANTIC_COMPACT_VALUES: usize = 29;",
        "pub const SEMANTIC_COMPACT_VALUES: usize = 0;",
    )
    replace_once(
        p,
        "pub const COMPACT_Y1: usize = 29 * 16;",
        "pub const COMPACT_Y1: usize = 29 * 32;",
    )
    replace_once(
        p,
        "assert!(SEMANTIC_COMPACT_VALUES == 29 && COMPACT_SEMANTIC == 13367);",
        "assert!(SEMANTIC_COMPACT_VALUES == 0 && COMPACT_SEMANTIC == 13831);",
    )
    replace_once(
        p,
        "assert!(FIXED == 30551 && MAX_PROOF == 102039);",
        "assert!(FIXED == 31479 && MAX_PROOF == 102967);",
    )
    replace_once(
        p,
        "fn compact_row(row: u8) -> bool {\n    row >= 26\n}",
        "fn compact_row(row: u8) -> bool {\n    row >= 27\n}",
    )

    # 6. host_semantic.rs: sample E-valued z0, z1 and evaluate endpoints in E.
    p = src / "host_semantic.rs"
    s = p.read_text()
    start = s.index("// BEGIN POINT EXPERIMENT")
    head, tail = s[:start], s[start:]
    old_ood = """        let record=wire::record(25,&payload)?;
        let z0=transcript.challenge_reference_circle_point(25,&record)?;
        bytes.extend_from_slice(&record);
        let endpoint=endpoint_values(&columns,variant,Point{x:z0.x,y:z0.y});
        let framed=wire::record(26,&wire::encode_value_slice(&endpoint))?;
        let z1=transcript.challenge_reference_circle_point(26,&framed)?;
        if z0==z1 {return Err(Error::EqualCirclePoints);}
        bytes.extend_from_slice(&framed);
        Ok(PointSemantics{bytes,z:[z0,z1],transcript,alpha})
    }
pub(crate) struct PointSemantics<H:Digest32>{
    pub bytes:Vec<u8>,
    pub z:[aspis_core::circle::SecureCirclePoint;2],
    pub transcript:SemanticTranscript<H>,
    pub alpha:[WideExact;10],
}"""
    new_ood = """        let record=wire::record(25,&payload)?;
        let z0=transcript.challenge_wide_circle_point(25,&record)?;
        bytes.extend_from_slice(&record);
        let endpoint=endpoint_values_wide(&columns,variant,Point{x:z0.x,y:z0.y});
        let framed=wire::record(26,&wire::encode_value_slice(&endpoint))?;
        let z1=transcript.challenge_wide_circle_point(26,&framed)?;
        if z0==z1 {return Err(Error::EqualCirclePoints);}
        bytes.extend_from_slice(&framed);
        Ok(PointSemantics{bytes,z:[z0,z1],transcript,alpha})
    }
fn endpoint_values_wide(
    columns: &[Vec<QM31>; 29],
    variant: crate::transport::Variant,
    z: Point<WideExact>,
) -> [WideExact; 29] {
    let mut out = [WideExact::default(); 29];
    let mut l = 0;
    while l < 29 {
        let slice: &[QM31] = &columns[l];
        let message: &[QM31; 1024] = slice.try_into().unwrap();
        let coefficients = variant.coefficients(message).map(WideExact::from_qm31);
        out[l] = eval_message(&coefficients, z);
        l += 1;
    }
    out
}
pub(crate) struct PointSemantics<H:Digest32>{
    pub bytes:Vec<u8>,
    pub z:[aspis_core::circle::WideCirclePoint;2],
    pub transcript:SemanticTranscript<H>,
    pub alpha:[WideExact;10],
}"""
    assert tail.count(old_ood) == 1
    p.write_text(head + tail.replace(old_ood, new_ood, 1))

    # 7. prover.rs: publish full 32-byte y1 values and pass E-valued z1 directly.
    p = src / "prover.rs"
    replace_once(
        p,
        "    compact::compact_values(l.y1,&mut out).map_err(|_|Error::Semantic)?;",
        "    if compact::COMPACT_Y1==compact::LOGICAL_Y1 {out.extend_from_slice(l.y1);} else {compact::compact_values(l.y1,&mut out).map_err(|_|Error::Semantic)?;}",
    )
    s = p.read_text()
    start = s.index("// BEGIN POINT EXPERIMENT")
    head, tail = s[:start], s[start:]
    old_z1 = "    let z1=Point{x:E::from_qm31(sem.z[1].x),y:E::from_qm31(sem.z[1].y)};"
    new_z1 = "    let z1=Point{x:sem.z[1].x,y:sem.z[1].y};"
    assert tail.count(old_z1) == 1
    p.write_text(head + tail.replace(old_z1, new_z1, 1))

    # 8. weights.rs: update PointWeights to evaluate E-valued circle factors on the heap.
    p = src / "weights.rs"
    s = p.read_text()
    marker = "pub struct PointWeights {"
    idx = s.index(marker)
    old_pw = s[idx:]
    assert "pub fn at_table(" in old_pw and "pub fn dual_raw(" in old_pw
    # Replace PointWeights struct, new, raw, and parts[5+k] inside at_table.
    old_head = """pub struct PointWeights {
    base:Box<Weights>,
    points:[[E;10];3],
}
impl PointWeights {
    pub fn new(alpha:[E;10],z:&[SecureCirclePoint;2])->Result<Self,Error> {
        use aspis_statement::pool_v1::point_poseidon::{successor_point,xor12_point};
        Ok(Self {
            base:Weights::new(Variant::S2,&[K::ZERO;10],z)?,
            points:[alpha,successor_point(&alpha),xor12_point(&alpha)],
        })
    }
    pub fn raw(&self,kind:usize,j:usize)->E {
        match kind {
            1..=3 => {
                let row=Variant::S2.row(j);
                self.points[kind-1].iter().enumerate().fold(E::ONE,|p,(i,x)|{
                    p.mul(if row&(512>>i)==0 {E::ONE.sub(*x)} else {*x})
                })
            }
            4 => {
                if j%16>=14 {return E::ZERO;}
                let i=match j {64..=319=>(j-64)/32,960..=1023=>8+(j-960)/32,_=>return E::ZERO};
                self.points[0][i].pow((j%16+14*((j/16)%2)) as u64)
            }
            _ => E::from_qm31(self.base.raw(kind,j))
        }
    }"""
    new_head = """pub struct PointWeights {
    wide_factors:Vec<E>,
    points:[[E;10];3],
}
impl PointWeights {
    #[inline(never)]
    pub fn new(alpha:[E;10],z:&[aspis_core::circle::WideCirclePoint;2])->Result<Self,Error> {
        use aspis_core::circle::double_x_wide;
        use aspis_statement::pool_v1::point_poseidon::{successor_point,xor12_point};
        let mut wide_factors=aspis_core::r0::heap::filled(40,E::ZERO).map_err(|_|Error::Allocation)?;
        for k in 0..2 {
            let base=20*k;
            wide_factors[base]=E::ONE;
            wide_factors[base+1]=z[k].y;
            wide_factors[base+2]=z[k].x;
            wide_factors[base+3]=z[k].x.mul(z[k].y);
            let mut x=double_x_wide(z[k].x);
            for d in 1..5 {
                let y=double_x_wide(x);
                let off=base+4*d;
                wide_factors[off]=E::ONE;
                wide_factors[off+1]=x;
                wide_factors[off+2]=y;
                wide_factors[off+3]=x.mul(y);
                x=double_x_wide(y);
            }
        }
        Ok(Self {
            wide_factors,
            points:[alpha,successor_point(&alpha),xor12_point(&alpha)],
        })
    }
    pub fn raw(&self,kind:usize,j:usize)->E {
        match kind {
            0 => if aspis_core::r0::opening::inactive(Variant::S2.row(j)).unwrap() {E::ONE} else {E::ZERO},
            1..=3 => {
                let row=Variant::S2.row(j);
                self.points[kind-1].iter().enumerate().fold(E::ONE,|p,(i,x)|{
                    p.mul(if row&(512>>i)==0 {E::ONE.sub(*x)} else {*x})
                })
            }
            4 => {
                if j%16>=14 {return E::ZERO;}
                let i=match j {64..=319=>(j-64)/32,960..=1023=>8+(j-960)/32,_=>return E::ZERO};
                self.points[0][i].pow((j%16+14*((j/16)%2)) as u64)
            }
            5..=6 => {
                let base=20*(kind-5);
                let mut v=E::ONE;
                for d in 0..5 {
                    v=v.mul(self.wide_factors[base+4*d+((j>>(2*d))&3)]);
                }
                v
            }
            _ => E::ZERO,
        }
    }"""
    assert old_pw.count(old_head) == 1
    new_pw = old_pw.replace(old_head, new_head, 1)
    old_circle_eval = """        for k in 0..2 {
            let f=&self.base.factors[3+k];
            parts[5+k]=Weights::scalar_factor(&f[0],&a).mul(Weights::scalar_factor(&f[1],&b))
                .mul(self.base.row_product(3+k,digits)?);
        }"""
    new_circle_eval = """        for k in 0..2 {
            let base=20*k;
            let s0=a[PERM[0]]
                .add(a[PERM[1]].mul(self.wide_factors[base+1]))
                .add(a[PERM[2]].mul(self.wide_factors[base+2]))
                .add(a[PERM[3]].mul(self.wide_factors[base+3]))
                .mul_m31(QUARTER);
            let s1=b[PERM[0]]
                .add(b[PERM[1]].mul(self.wide_factors[base+5]))
                .add(b[PERM[2]].mul(self.wide_factors[base+6]))
                .add(b[PERM[3]].mul(self.wide_factors[base+7]))
                .mul_m31(QUARTER);
            let mut prod=s0.mul(s1);
            for d in 0..3 {
                let off=base+4*(d+2);
                let dot=digits[d][0]
                    .add(digits[d][1].mul(self.wide_factors[off+1]))
                    .add(digits[d][2].mul(self.wide_factors[off+2]))
                    .add(digits[d][3].mul(self.wide_factors[off+3]));
                prod=prod.mul(dot);
            }
            parts[5+k]=prod;
        }"""
    assert new_pw.count(old_circle_eval) == 1
    new_pw = new_pw.replace(old_circle_eval, new_circle_eval, 1)
    p.write_text(s[:idx] + new_pw)

    # 9. verifier.rs: add wide_z to Prepared, use wide_circle_sample, full E endpoint batching.
    p = src / "verifier.rs"
    replace_once(p, "PROOF_BYTES==102039", "PROOF_BYTES==102967")
    replace_once(
        p,
        "pub point_alpha:Option<Box<[E;10]>>,pub semantic_alpha:[K;10]",
        "pub point_alpha:Option<Box<[E;10]>>,pub wide_z:Option<[aspis_core::circle::WideCirclePoint;2]>,pub semantic_alpha:[K;10]",
    )
    replace_once(
        p,
        "queries,point_alpha:None,semantic_alpha:sem.alpha",
        "queries,point_alpha:None,wide_z:None,semantic_alpha:sem.alpha",
    )
    replace_once(
        p,
        "queries,point_alpha:None,semantic_alpha,z,claim",
        "queries,point_alpha:None,wide_z:None,semantic_alpha,z,claim",
    )
    old_from_point = """        use crate::sampler::{circle_sample,CircleRow};
        let semantic=v.semantic;
        if semantic.len()!=SEMANTIC_BYTES {return Err(Error::Parse);}
        let end=SEMANTIC_BYTES-5-29*32;
        let (point,values,mut state)=crate::point_verify::read_state(public,&semantic[..end],hash).map_err(|_|Error::Semantic)?;
        let end25=5+116*32;
        let r25=&semantic[end-end25..end];
        let r26=&semantic[end..];
        let endpoint=wire::parse_record(26,r26).map_err(|_|Error::Semantic)?;
        let mut sample=|row:u8,framed:&[u8],kind:CircleRow| {
            let absorbed=hash.digest(&[&state,&[0,0xa0+row],framed]);
            state=hash.digest(&[&absorbed,&[2]]);
            circle_sample(&hash.digest(&[&absorbed,&[1]]),kind)
        };
        let z=[sample(25,r25,CircleRow::First),sample(26,r26,CircleRow::Second)];
        if z[0]==z[1] {return Err(Error::Semantic);}"""
    new_from_point = """        use crate::sampler::wide_circle_sample;
        let semantic=v.semantic;
        if semantic.len()!=SEMANTIC_BYTES {return Err(Error::Parse);}
        let end=SEMANTIC_BYTES-5-29*32;
        let (point,values,mut state)=crate::point_verify::read_state(public,&semantic[..end],hash).map_err(|_|Error::Semantic)?;
        let end25=5+116*32;
        let r25=&semantic[end-end25..end];
        let r26=&semantic[end..];
        let endpoint=wire::parse_record(26,r26).map_err(|_|Error::Semantic)?;
        let mut sample=|row:u8,framed:&[u8]| -> Result<aspis_core::circle::WideCirclePoint,Error> {
            let absorbed=hash.digest(&[&state,&[0,0xa0+row],framed]);
            let (pt,counter)=wide_circle_sample(hash,&absorbed).ok_or(Error::Semantic)?;
            state=hash.digest(&[&absorbed,&[2,counter]]);
            Ok(pt)
        };
        let wide_z=[sample(25,r25)?,sample(26,r26)?];
        if wide_z[0]==wide_z[1] {return Err(Error::Semantic);}
        let z=[aspis_core::circle::SecureCirclePoint{x:K::ZERO,y:K::ZERO};2];"""
    replace_once(p, old_from_point, new_from_point)
    replace_once(
        p,
        "for j in 0..29 {parts[5+i]=parts[5+i].add(g[j].mul_qm31(field(bytes,j).c0()));}",
        "for j in 0..29 {parts[5+i]=parts[5+i].add(g[j].mul(field(bytes,j)));}",
    )
    replace_once(
        p,
        "point_alpha:Some(Box::new(point)),semantic_alpha:point.map(|x|x.c0()),z,claim,state:t.state",
        "point_alpha:Some(Box::new(point)),wide_z:Some(wide_z),semantic_alpha:point.map(|x|x.c0()),z,claim,state:t.state",
    )

    # 10. one_tx.rs: update magic, proof length, full y1 copy, and pass wide_z to PointWeights.
    p = src / "one_tx.rs"
    replace_once(p, "PROOF_BYTES == 102763", "PROOF_BYTES == 103691")
    replace_once(p, 'b"ASPIS5P1"', 'b"ASPIS5E1"')
    replace_once(
        p,
        "    compact::expand_values(&proof[compact::OFF_Y1..compact::OFF_INACTIVE], y1)?;",
        "    y1.copy_from_slice(&proof[compact::OFF_Y1..compact::OFF_INACTIVE]);",
    )
    replace_once(
        p,
        "let dual_weights=crate::weights::PointWeights::new(**p.point_alpha.as_ref().ok_or(Error::Parse)?,&p.z)?;",
        "let dual_weights=crate::weights::PointWeights::new(**p.point_alpha.as_ref().ok_or(Error::Parse)?,p.wide_z.as_ref().ok_or(Error::Parse)?)?;",
    )
    replace_once(
        p,
        "let weights=crate::weights::PointWeights::new(**p.point_alpha.as_ref().ok_or(Error::Parse)?,&p.z)?;",
        "let weights=crate::weights::PointWeights::new(**p.point_alpha.as_ref().ok_or(Error::Parse)?,p.wide_z.as_ref().ok_or(Error::Parse)?)?;",
    )

    # 11. programs/r1-cost-probe/src/lib.rs: update compact proof length assertion.
    replace_once(
        Path("programs/r1-cost-probe/src/lib.rs"),
        "PROOF_BYTES==102039",
        "PROOF_BYTES==102967",
    )


if __name__ == "__main__":
    main()
