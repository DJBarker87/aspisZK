"""Repair 2: Add two K mask coefficients (d[448], g[448]) with weight v in E.

Apply after opening_frames.py, opening_opt.py, opening_sparse.py, and fix_ood.py.
Index 448 = 16*28 + 0 lies in all-inactive spare block 28 (outside the 214 active
copy rows and the existing 280 mask indices). Setting w_4[448] = v adds the
constant term v*(d[448] + v*g[448]) = u*g[448] + v*d[448] to M(x), leaving the
round-message image at rank 542 while raising the stacked rank of (R, D(alpha),
G(alpha)) from 542 to 544 unconditionally for every alpha in E^10.
"""
from pathlib import Path


def replace_once(path: Path, old: str, new: str) -> None:
    text = path.read_text()
    count = text.count(old)
    assert count == 1, (str(path), count, old[:80])
    path.write_text(text.replace(old, new, 1))


def main() -> None:
    src = Path("crates/aspis-r1-cost-probe/src")

    # 1. Domain separation for the repaired mask + E-OOD protocol.
    replace_once(src / "r1_wire.rs", 'b"v2-point-ood8"', 'b"v2-point-fix2"')
    replace_once(src / "point_verify.rs", 'b"v2-point-ood8"', 'b"v2-point-fix2"')
    replace_once(src / "compact.rs", 'b"V2E8CB17"', 'b"V2F2CB17"')
    replace_once(src / "one_tx.rs", 'b"ASPIS5E1"', 'b"ASPIS5F2"')

    # 2. host_semantic.rs: include v*(d[448] + v*g[448]) in mask_sum, mask(x), and extras[l].
    p = src / "host_semantic.rs"
    s = p.read_text()
    start = s.index("// BEGIN POINT EXPERIMENT")
    head, tail = s[:start], s[start:]

    old_sum = "        let mask_sum = WideExact::new(cube_sum(&dc),cube_sum(&gc));"
    new_sum = (
        "        let mask_extra = WideExact::V.mul(WideExact::new(dc[448], gc[448]));\n"
        "        let mask_sum = WideExact::new(cube_sum(&dc),cube_sum(&gc)).add(mask_extra.mul_m31(M31(1024)));"
    )
    assert tail.count(old_sum) == 1
    tail = tail.replace(old_sum, new_sum, 1)

    old_mask = """        let mask=|x:&[E;10]| {
            let mut sum=E::ZERO;"""
    new_mask = """        let mask=|x:&[E;10]| {
            let mut sum=mask_extra;"""
    assert tail.count(old_mask) == 1
    tail = tail.replace(old_mask, new_mask, 1)

    old_extras = """        let extras:[E;29]=core::array::from_fn(|l|{
            let coefficients=variant.coefficients(columns[l].as_slice().try_into().unwrap());
            let mut sum=E::ZERO;"""
    new_extras = """        let extras:[E;29]=core::array::from_fn(|l|{
            let coefficients=variant.coefficients(columns[l].as_slice().try_into().unwrap());
            let mut sum=E::V.mul_qm31(coefficients[448]);"""
    assert tail.count(old_extras) == 1
    tail = tail.replace(old_extras, new_extras, 1)

    p.write_text(head + tail)

    # 3. weights.rs: set PointWeights::raw(4, 448) = E::V and add E::V * eq[28] in point_mask_weight.
    p = src / "weights.rs"
    replace_once(
        p,
        """            4 => {
                if j%16>=14 {return E::ZERO;}""",
        """            4 => {
                if j==448 {return E::V;}
                if j%16>=14 {return E::ZERO;}""",
    )
    replace_once(
        p,
        """        let slot=if i<8 {4+2*i} else {44+2*i};
        let pair=eq[slot].add(eq[slot+1].mul(x12.mul(x2)));
        sum=sum.add(block.mul(pair));
    }
    sum.mul_m31(QUARTER.mul(QUARTER))""",
        """        let slot=if i<8 {4+2*i} else {44+2*i};
        let pair=eq[slot].add(eq[slot+1].mul(x12.mul(x2)));
        sum=sum.add(block.mul(pair));
    }
    sum=sum.add(E::V.mul(eq[28]));
    sum.mul_m31(QUARTER.mul(QUARTER))""",
    )


if __name__ == "__main__":
    main()
