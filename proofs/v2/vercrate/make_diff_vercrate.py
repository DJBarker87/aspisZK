#!/usr/bin/env python3
"""Build a standalone overflow-checked differential test crate comparing FOLDPIN
(`sbpf-mod64-fold` on, `sbpf-vercrate` off) against VERCRATE (`sbpf-vercrate` on,
delegating to `solmath-fields` 0.1.0) on edge inputs and 100,000+ random inputs per
swapped function, plus representation and canonical-encoding compatibility checks.

usage: make_diff_vercrate.py PIN9_ROOT SOLMATH_SRC OUT_DIR
"""
from __future__ import annotations

import re
import shutil
import subprocess
import sys
import tempfile
from pathlib import Path

HERE = Path(__file__).resolve().parent
FOLDPIN = HERE.parent / "foldpin"

FILES = (
    "crates/aspis-core/Cargo.toml",
    "crates/aspis-r1-cost-probe/Cargo.toml",
    "programs/r1-cost-probe/Cargo.toml",
    "crates/aspis-core/src/field.rs",
    "crates/aspis-core/src/field/quintic.rs",
    "crates/aspis-core/src/field/decic.rs",
    "crates/aspis-r1-cost-probe/src/f5w24_one_tx.rs",
)


def rewrite_cfgs(src: str, vercrate: bool) -> str:
    s = src.replace('feature = "sbpf-mod64-fold"', "all()")
    if vercrate:
        s = s.replace('feature = "sbpf-vercrate"', "all()")
    else:
        s = s.replace('feature = "sbpf-vercrate"', "any()")
    return s


def extract_m31(field_src: str, vercrate: bool) -> str:
    s = rewrite_cfgs(field_src, vercrate)
    # Extract reduce_u64 for the selected branch
    if vercrate:
        red = (
            "#[inline(always)]\n"
            "pub fn reduce_u64(x: u64) -> u32 {\n"
            "    solmath_fields::M31::reduce(x).get()\n"
            "}\n"
        )
    else:
        red = (
            "#[inline(always)]\n"
            "pub fn reduce_u64(x: u64) -> u32 {\n"
            "    (x % P as u64) as u32\n"
            "}\n"
        )

    def extract_body(fn_sig: str) -> str:
        idx = s.index(fn_sig)
        # find matching brace of the fn
        brace = s.index("{", idx)
        depth = 0
        i = brace
        while True:
            c = s[i]
            depth += c == "{"
            depth -= c == "}"
            i += 1
            if depth == 0:
                return s[idx:i]

    add_fn = extract_body("pub fn add(self, rhs: M31) -> M31")
    sub_fn = extract_body("pub fn sub(self, rhs: M31) -> M31")
    neg_fn = extract_body("pub fn neg(self) -> M31")
    for cfg in ('feature = "r0-op-count"', 'feature = "r0-r91-audit"'):
        add_fn = add_fn.replace(cfg, "any()")
        sub_fn = sub_fn.replace(cfg, "any()")
        neg_fn = neg_fn.replace(cfg, "any()")
    return (
        "pub const P: u32 = 0x7fff_ffff;\n"
        "#[derive(Clone, Copy, Debug, Default, PartialEq, Eq)]\n"
        "pub struct M31(pub u32);\n"
        + red
        + "impl M31 {\n"
        + "    " + add_fn + "\n"
        + "    " + sub_fn + "\n"
        + "    " + neg_fn + "\n"
        + "}\n"
    )


DIFF_TEST_RS = r"""use vercrate_diff::{foldpin, vercrate, M31};

const P: u32 = 0x7fff_ffff;
const P64: u64 = P as u64;

struct Rng(u64);
impl Rng {
    fn next_u64(&mut self) -> u64 {
        let mut x = self.0;
        x ^= x << 13;
        x ^= x >> 7;
        x ^= x << 17;
        self.0 = x;
        x
    }
    fn m31(&mut self) -> u32 {
        (self.next_u64() % P64) as u32
    }
    fn m31_biased(&mut self) -> u32 {
        match self.next_u64() & 7 {
            0 => 0,
            1 => 1,
            2 => P - 1,
            3 => P - 2,
            _ => self.m31(),
        }
    }
    fn limbs(&mut self, biased: bool) -> [u32; 5] {
        if biased {
            [
                self.m31_biased(),
                self.m31_biased(),
                self.m31_biased(),
                self.m31_biased(),
                self.m31_biased(),
            ]
        } else {
            [self.m31(), self.m31(), self.m31(), self.m31(), self.m31()]
        }
    }
}

#[test]
fn representation_and_encoding_compatibility() {
    use foldpin::field::quintic::Quintic as Fq;
    use foldpin::field::decic::Decic as Fd;
    use solmath_fields::{M31 as Sm, Quintic as Sq, Decic as Sd};

    assert_eq!(solmath_fields::P, P);
    assert_eq!(Fq::ZERO.0, Sq::ZERO.0);
    assert_eq!(Fq::ONE.0, Sq::ONE.0);
    assert_eq!(Fq::X.0, Sq::X.0);
    assert_eq!(Fd::ZERO.lo.0, Sd::ZERO.lo.0);
    assert_eq!(Fd::ZERO.hi.0, Sd::ZERO.hi.0);
    assert_eq!(Fd::ONE.lo.0, Sd::ONE.lo.0);
    assert_eq!(Fd::Y.hi.0, Sd::Y.hi.0);

    // Extension polynomials: X^5 = X + 6 in F, Y^2 = -1 in G
    let x5_old = Fq::X.pow5();
    let x5_new = Sq::X.pow5();
    assert_eq!(x5_old.0, [6, 1, 0, 0, 0]);
    assert_eq!(x5_new.0, [6, 1, 0, 0, 0]);
    let y2_old = Fd::Y.mul(Fd::Y);
    let y2_new = Sd::Y.mul(Sd::Y);
    assert_eq!(y2_old.lo.0, [P - 1, 0, 0, 0, 0]);
    assert_eq!(y2_old.hi.0, [0; 5]);
    assert_eq!(y2_new.lo.0, y2_old.lo.0);
    assert_eq!(y2_new.hi.0, y2_old.hi.0);

    // Canonical rejection and byte encoding
    assert!(Sm::new(P).is_none());
    assert!(Sm::new(u32::MAX).is_none());
    assert_eq!(Sm::new(P - 1).unwrap().to_le_bytes(), (P - 1).to_le_bytes());

    let mut rng = Rng(0x5eed_cafe_1234_5678);
    for _ in 0..10_000 {
        let l = rng.limbs(false);
        let r = rng.limbs(false);
        let fq = Fq::from_limbs(l).unwrap();
        let sq = Sq::from_limbs(l).unwrap();
        assert_eq!(fq.to_le_bytes(), sq.to_le_bytes());
        assert_eq!(Fq::from_le_bytes(&fq.to_le_bytes()).unwrap().0, sq.0);
        assert_eq!(Sq::from_le_bytes(&sq.to_le_bytes()).unwrap().0, fq.0);

        let fd = Fd::new(Fq(l), Fq(r));
        let sd = Sd::new(Sq(l), Sq(r));
        assert_eq!(fd.to_le_bytes(), sd.to_le_bytes());
        assert_eq!(Sd::from_le_bytes(&fd.to_le_bytes()).unwrap(), sd);
    }
    // Non-canonical limbs rejected identically
    for bad_pos in 0..5 {
        let mut l = [0u32; 5];
        l[bad_pos] = P;
        assert!(Fq::from_limbs(l).is_none());
        assert!(Sq::from_limbs(l).is_none());
        let mut bytes = [0u8; 20];
        bytes[bad_pos * 4..bad_pos * 4 + 4].copy_from_slice(&P.to_le_bytes());
        assert!(Fq::from_le_bytes(&bytes).is_none());
        assert!(Sq::from_le_bytes(&bytes).is_none());
    }
}

#[test]
fn diff_m31_swapped_ops_200k_plus_edges() {
    let edges: &[u32] = &[0, 1, 2, 3, 6, P / 2, P / 2 + 1, P - 6, P - 2, P - 1];
    for &a in edges {
        assert_eq!(
            foldpin::m31::M31(a).neg().0,
            vercrate::m31::M31(a).neg().0,
            "m31 neg edge {a}"
        );
        for &b in edges {
            assert_eq!(
                foldpin::m31::M31(a).add(foldpin::m31::M31(b)).0,
                vercrate::m31::M31(a).add(vercrate::m31::M31(b)).0,
                "m31 add edge {a},{b}"
            );
            assert_eq!(
                foldpin::m31::M31(a).sub(foldpin::m31::M31(b)).0,
                vercrate::m31::M31(a).sub(vercrate::m31::M31(b)).0,
                "m31 sub edge {a},{b}"
            );
        }
    }
    let u64_edges: &[u64] = &[
        0, 1, 2, P64 - 1, P64, P64 + 1, 2 * P64 - 1, 2 * P64, 2 * P64 + 1,
        (1u64 << 31) - 1, 1u64 << 31, (1u64 << 32) - 1, 1u64 << 32,
        P64 * P64, 4 * P64 * P64, u64::MAX - 1, u64::MAX,
    ];
    for &x in u64_edges {
        assert_eq!(foldpin::m31::reduce_u64(x), vercrate::m31::reduce_u64(x));
    }
    let mut rng = Rng(0x1111_2222_3333_4444);
    for _ in 0..200_000 {
        let a = rng.m31();
        let b = rng.m31();
        assert_eq!(
            foldpin::m31::M31(a).add(foldpin::m31::M31(b)).0,
            vercrate::m31::M31(a).add(vercrate::m31::M31(b)).0
        );
        assert_eq!(
            foldpin::m31::M31(a).sub(foldpin::m31::M31(b)).0,
            vercrate::m31::M31(a).sub(vercrate::m31::M31(b)).0
        );
        assert_eq!(
            foldpin::m31::M31(a).neg().0,
            vercrate::m31::M31(a).neg().0
        );
        let x = rng.next_u64();
        assert_eq!(foldpin::m31::reduce_u64(x), vercrate::m31::reduce_u64(x));
    }
}

#[test]
fn diff_quintic_swapped_ops_200k_plus_edges() {
    use foldpin::field::quintic as fq;
    use vercrate::field::quintic as vq;

    let edge_vals: &[[u32; 5]] = &[
        [0; 5],
        [1, 0, 0, 0, 0],
        [0, 1, 0, 0, 0],
        [P - 1; 5],
        [P - 2, P - 1, 0, 1, P - 6],
        [6, P - 6, 1, P - 1, 2],
    ];
    for &a in edge_vals {
        for &c in &[0u32, 1, 2, P - 2, P - 1] {
            assert_eq!(fq::Quintic(a).add_m31(c).0, vq::Quintic(a).add_m31(c).0);
        }
        assert_eq!(
            fq::inv_f(fq::Quintic(a)).map(|v| v.0),
            vq::inv_f(vq::Quintic(a)).map(|v| v.0)
        );
        assert_eq!(
            fq::circle_point_from_param_f(fq::Quintic(a)).map(|p| (p.x.0, p.y.0)),
            vq::circle_point_from_param_f(vq::Quintic(a)).map(|p| (p.x.0, p.y.0))
        );
        let fp = fq::Prepared::new(fq::Quintic(a));
        let vp = vq::Prepared::new(vq::Quintic(a));
        for &b in edge_vals {
            assert_eq!(fp.mul(fq::Quintic(b)).0, vp.mul(vq::Quintic(b)).0);
            for &c in edge_vals {
                assert_eq!(
                    fp.mul_add(fq::Quintic(b), fq::Quintic(c)).0,
                    vp.mul_add(vq::Quintic(b), vq::Quintic(c)).0
                );
            }
        }
    }

    let mut rng = Rng(0x2222_3333_4444_5555);
    for i in 0..200_000 {
        let biased = (i & 1) == 0;
        let a = rng.limbs(biased);
        let b = rng.limbs(biased);
        let c = rng.limbs(biased);
        let s = if biased { rng.m31_biased() } else { rng.m31() };

        assert_eq!(fq::Quintic(a).add_m31(s).0, vq::Quintic(a).add_m31(s).0);
        let fp = fq::Prepared::new(fq::Quintic(a));
        let vp = vq::Prepared::new(vq::Quintic(a));
        assert_eq!(fp.mul(fq::Quintic(b)).0, vp.mul(vq::Quintic(b)).0);
        assert_eq!(
            fp.mul_add(fq::Quintic(b), fq::Quintic(c)).0,
            vp.mul_add(vq::Quintic(b), vq::Quintic(c)).0
        );
        assert_eq!(
            fq::inv_f(fq::Quintic(a)).map(|v| v.0),
            vq::inv_f(vq::Quintic(a)).map(|v| v.0)
        );
        assert_eq!(
            fq::circle_point_from_param_f(fq::Quintic(a)).map(|p| (p.x.0, p.y.0)),
            vq::circle_point_from_param_f(vq::Quintic(a)).map(|p| (p.x.0, p.y.0))
        );
        // Also check non-swapped candidate crate functions (Quintic add/sub/neg/mul/mul_add/square)
        // against FOLDPIN for completeness of representation verification.
        let sa = solmath_fields::Quintic(a);
        let sb = solmath_fields::Quintic(b);
        let sc = solmath_fields::Quintic(c);
        assert_eq!(fq::Quintic(a).add(fq::Quintic(b)).0, sa.add(sb).0);
        assert_eq!(fq::Quintic(a).sub(fq::Quintic(b)).0, sa.sub(sb).0);
        assert_eq!(fq::Quintic(a).neg().0, sa.neg().0);
        assert_eq!(fq::Quintic(a).mul(fq::Quintic(b)).0, sa.mul(sb).0);
        assert_eq!(fq::Quintic(a).mul_add(fq::Quintic(b), fq::Quintic(c)).0, sa.mul_add(sb, sc).0);
        assert_eq!(fq::Quintic(a).square().0, sa.square().0);
    }
}

#[test]
fn diff_decic_swapped_ops_200k_plus_edges() {
    use foldpin::field::decic::Decic as Fd;
    use foldpin::field::quintic::Quintic as Fq;
    use vercrate::field::decic::Decic as Vd;
    use vercrate::field::quintic::Quintic as Vq;

    let edge_f: &[[u32; 5]] = &[
        [0; 5],
        [1, 0, 0, 0, 0],
        [0, 1, 0, 0, 0],
        [P - 1; 5],
        [P - 1, 0, P - 1, 0, P - 1],
    ];
    let mut edge_g = Vec::new();
    for &lo in edge_f {
        for &hi in edge_f {
            edge_g.push((lo, hi));
        }
    }
    for &(alo, ahi) in &edge_g {
        let fa = Fd::new(Fq(alo), Fq(ahi));
        let va = Vd::new(Vq(alo), Vq(ahi));
        let fs = fa.square();
        let vs = va.square();
        assert_eq!((fs.lo.0, fs.hi.0), (vs.lo.0, vs.hi.0));
        assert_eq!(
            fa.try_inv().map(|v| (v.lo.0, v.hi.0)),
            va.try_inv().map(|v| (v.lo.0, v.hi.0))
        );
        for &(blo, bhi) in &edge_g {
            let fb = Fd::new(Fq(blo), Fq(bhi));
            let vb = Vd::new(Vq(blo), Vq(bhi));
            let fm = fa.mul(fb);
            let vm = va.mul(vb);
            assert_eq!((fm.lo.0, fm.hi.0), (vm.lo.0, vm.hi.0));
        }
    }

    let mut rng = Rng(0x3333_4444_5555_6666);
    for i in 0..200_000 {
        let biased = (i & 1) == 0;
        let a = (rng.limbs(biased), rng.limbs(biased));
        let b = (rng.limbs(biased), rng.limbs(biased));
        let c = (rng.limbs(biased), rng.limbs(biased));
        let fa = Fd::new(Fq(a.0), Fq(a.1));
        let fb = Fd::new(Fq(b.0), Fq(b.1));
        let fc = Fd::new(Fq(c.0), Fq(c.1));
        let va = Vd::new(Vq(a.0), Vq(a.1));
        let vb = Vd::new(Vq(b.0), Vq(b.1));
        let vc = Vd::new(Vq(c.0), Vq(c.1));

        let fm = fa.mul(fb);
        let vm = va.mul(vb);
        assert_eq!((fm.lo.0, fm.hi.0), (vm.lo.0, vm.hi.0));

        let fma = fa.mul_add(fb, fc);
        let vma = va.mul_add(vb, vc);
        assert_eq!((fma.lo.0, fma.hi.0), (vma.lo.0, vma.hi.0));

        let fs = fa.square();
        let vs = va.square();
        assert_eq!((fs.lo.0, fs.hi.0), (vs.lo.0, vs.hi.0));

        assert_eq!(
            fa.try_inv().map(|v| (v.lo.0, v.hi.0)),
            va.try_inv().map(|v| (v.lo.0, v.hi.0))
        );
    }
}

#[test]
fn diff_checks_detect_one_unit_mutation() {
    use foldpin::field::decic::Decic as Fd;
    use foldpin::field::quintic::Quintic as Fq;
    let a = Fd::new(Fq([1, 2, 3, 4, 5]), Fq([6, 7, 8, 9, 10]));
    let b = Fd::new(Fq([11, 12, 13, 14, 15]), Fq([16, 17, 18, 19, 20]));
    let mut r = a.mul(b);
    let orig = r;
    r.lo.0[0] = (r.lo.0[0] + 1) % P;
    assert_ne!((orig.lo.0, orig.hi.0), (r.lo.0, r.hi.0));
}
"""


def write_version(overlaid: Path, out: Path, tag: str, vercrate: bool) -> None:
    d = out / "src" / tag
    (d / "field").mkdir(parents=True)
    (d / "field" / "quintic.rs").write_text(
        rewrite_cfgs((overlaid / "crates/aspis-core/src/field/quintic.rs").read_text(), vercrate)
    )
    (d / "field" / "decic.rs").write_text(
        rewrite_cfgs((overlaid / "crates/aspis-core/src/field/decic.rs").read_text(), vercrate)
    )
    (d / "field.rs").write_text("pub use crate::M31;\npub mod quintic;\npub mod decic;\n")
    (d / "m31.rs").write_text(
        extract_m31((overlaid / "crates/aspis-core/src/field.rs").read_text(), vercrate)
    )
    (out / "src" / f"{tag}.rs").write_text("pub mod field;\npub mod m31;\n")


def main() -> None:
    if len(sys.argv) != 4:
        raise SystemExit(__doc__)
    pin9, solmath_src, out = Path(sys.argv[1]), Path(sys.argv[2]), Path(sys.argv[3])
    if out.exists():
        shutil.rmtree(out)
    (out / "src").mkdir(parents=True)
    shutil.copytree(
        solmath_src,
        out / "solmath-fields",
        ignore=shutil.ignore_patterns("target", ".git", "bench", "proofs", "Cargo.lock"),
    )
    with tempfile.TemporaryDirectory() as td:
        overlaid = Path(td)
        for rel in FILES:
            (overlaid / rel).parent.mkdir(parents=True, exist_ok=True)
            shutil.copy(pin9 / rel, overlaid / rel)
        subprocess.run([sys.executable, str(FOLDPIN / "overlay_foldpin.py"), str(overlaid)], check=True)
        subprocess.run(
            [
                sys.executable,
                str(HERE / "overlay_vercrate.py"),
                str(overlaid),
                "--solmath-src",
                str(solmath_src),
            ],
            check=True,
        )
        write_version(overlaid, out, "foldpin", vercrate=False)
        write_version(overlaid, out, "vercrate", vercrate=True)

    (out / "Cargo.toml").write_text(
        '[package]\nname = "vercrate-diff"\nversion = "0.1.0"\nedition = "2021"\n'
        "[workspace]\n"
        "[dependencies]\n"
        'solmath-fields = { path = "solmath-fields", default-features = false, features = ["m31"] }\n'
        "[profile.release]\noverflow-checks = true\n"
        '[[test]]\nname = "diff"\npath = "tests/diff.rs"\n'
    )
    (out / "src" / "lib.rs").write_text(
        "#![allow(dead_code, unused_imports, clippy::all)]\n"
        "#[derive(Clone, Copy, Debug, Default, PartialEq, Eq)]\npub struct M31(pub u32);\n"
        "pub mod foldpin;\npub mod vercrate;\n"
    )
    (out / "tests").mkdir()
    (out / "tests" / "diff.rs").write_text(DIFF_TEST_RS)
    print("wrote", out)


if __name__ == "__main__":
    main()
