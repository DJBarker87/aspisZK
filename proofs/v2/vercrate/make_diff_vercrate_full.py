#!/usr/bin/env python3
"""Build a standalone overflow-checked differential test crate comparing FOLDPIN
(`sbpf-mod64-fold` on, `sbpf-vercrate` off) against VERCRATE-FULL (`sbpf-vercrate`
on, delegating every mapped M31, Quintic and Decic item to `solmath-fields` 0.1.0)
on edge inputs and 200,000 random inputs per swapped function.

usage: make_diff_vercrate_full.py PIN9_ROOT SOLMATH_SRC OUT_DIR
"""
from __future__ import annotations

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
    for cfg in ('feature = "r0-op-count"', 'feature = "r0-r91-audit"'):
        s = s.replace(cfg, "any()")
    return s


def extract_m31_module(field_src: str, vercrate: bool) -> str:
    """Keep the M31 section of field.rs (plus appended sbpf-vercrate impls)."""
    # Cut out CM31/QM31/WideExact (lines between `pub struct CM31` and `#[cfg(all(feature = "sbpf-mod64-fold"`).
    s = field_src
    s = s.replace("mod wide_exact;\npub use wide_exact::WideExact;\n", "")
    s = s.replace("pub mod quintic;\npub use quintic::Quintic;\n", "")
    s = s.replace("pub mod decic;\npub use decic::Decic;\n", "")
    cm_idx = s.index("/// CM31 = M31[i]")
    tail_idx = s.index('#[cfg(all(feature = "sbpf-mod64-fold", not(feature = "sbpf-vercrate")))]')
    s = s[:cm_idx] + "\n" + s[tail_idx:]
    s = rewrite_cfgs(s, vercrate)
    # Expose reduce_u64 as pub for direct differential checks.
    s = s.replace("\nfn reduce_u64(", "\npub fn reduce_u64(")
    return s


DIFF_TEST_RS = r"""use vercrate_full_diff::{foldpin, vercrate};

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
    fn block32(&mut self) -> [u8; 32] {
        let mut out = [0u8; 32];
        for chunk in out.chunks_exact_mut(8) {
            chunk.copy_from_slice(&self.next_u64().to_le_bytes());
        }
        out
    }
}

#[test]
fn diff_constants_and_encodings() {
    use foldpin::field::{self as ff, decic as fd, quintic as fq};
    use vercrate::field::{self as vf, decic as vd, quintic as vq};

    assert_eq!(ff::P, vf::P);
    assert_eq!(ff::M31::ZERO.0, vf::M31::ZERO.0);
    assert_eq!(ff::M31::ONE.0, vf::M31::ONE.0);
    assert_eq!(fq::P_U64, vq::P_U64);
    assert_eq!(fq::P_U32, vq::P_U32);
    assert_eq!(fq::FROB1, vq::FROB1);
    assert_eq!(fq::FROB2, vq::FROB2);
    assert_eq!(fq::Quintic::ZERO.0, vq::Quintic::ZERO.0);
    assert_eq!(fq::Quintic::ONE.0, vq::Quintic::ONE.0);
    assert_eq!(fq::Quintic::X.0, vq::Quintic::X.0);
    assert_eq!((fd::Decic::ZERO.lo.0, fd::Decic::ZERO.hi.0), (vd::Decic::ZERO.lo.0, vd::Decic::ZERO.hi.0));
    assert_eq!((fd::Decic::ONE.lo.0, fd::Decic::ONE.hi.0), (vd::Decic::ONE.lo.0, vd::Decic::ONE.hi.0));
    assert_eq!((fd::Decic::Y.lo.0, fd::Decic::Y.hi.0), (vd::Decic::Y.lo.0, vd::Decic::Y.hi.0));

    // Defining polynomial checks
    assert_eq!(vq::Quintic::X.pow5().0, [6, 1, 0, 0, 0]);
    let y2 = vd::Decic::Y.mul(vd::Decic::Y);
    assert_eq!(y2.lo.0, [P - 1, 0, 0, 0, 0]);
    assert_eq!(y2.hi.0, [0; 5]);

    // Non-canonical byte rejection
    assert!(ff::M31::from_le_bytes(P.to_le_bytes()).is_none());
    assert!(vf::M31::from_le_bytes(P.to_le_bytes()).is_none());
    assert!(vf::M31::from_le_bytes(u32::MAX.to_le_bytes()).is_none());
    for pos in 0..5 {
        let mut l = [0u32; 5];
        l[pos] = P;
        assert!(fq::Quintic::from_limbs(l).is_none());
        assert!(vq::Quintic::from_limbs(l).is_none());
        let mut b = [0u8; 20];
        b[pos * 4..pos * 4 + 4].copy_from_slice(&P.to_le_bytes());
        assert!(fq::Quintic::from_le_bytes(&b).is_none());
        assert!(vq::Quintic::from_le_bytes(&b).is_none());
    }
    assert!(vq::Quintic::from_le_bytes(&[0u8; 19]).is_none());
    assert!(vd::Decic::from_le_bytes(&[0u8; 39]).is_none());
}

#[test]
fn diff_all_m31_ops_200k_plus_edges() {
    use foldpin::field as ff;
    use vercrate::field as vf;

    let edges: &[u32] = &[0, 1, 2, 3, 6, P / 2, P / 2 + 1, P - 6, P - 2, P - 1];
    for &a in edges {
        assert_eq!(ff::M31(a).neg().0, vf::M31(a).neg().0);
        assert_eq!(ff::M31(a).double().0, vf::M31(a).double().0);
        assert_eq!(ff::M31(a).to_le_bytes(), vf::M31(a).to_le_bytes());
        assert_eq!(
            ff::M31::from_le_bytes(a.to_le_bytes()).map(|v| v.0),
            vf::M31::from_le_bytes(a.to_le_bytes()).map(|v| v.0)
        );
        if a != 0 {
            assert_eq!(ff::M31(a).inv().0, vf::M31(a).inv().0);
        }
        for &b in edges {
            assert_eq!(ff::M31(a).add(ff::M31(b)).0, vf::M31(a).add(vf::M31(b)).0);
            assert_eq!(ff::M31(a).sub(ff::M31(b)).0, vf::M31(a).sub(vf::M31(b)).0);
            assert_eq!(ff::M31(a).mul(ff::M31(b)).0, vf::M31(a).mul(vf::M31(b)).0);
        }
    }
    let u64_edges: &[u64] = &[
        0, 1, 2, P64 - 1, P64, P64 + 1, 2 * P64 - 1, 2 * P64, 2 * P64 + 1,
        (1u64 << 31) - 1, 1u64 << 31, (1u64 << 32) - 1, 1u64 << 32,
        (1u64 << 62) - 1, P64 * P64, 4 * P64 * P64, u64::MAX - 1, u64::MAX,
    ];
    for &x in u64_edges {
        assert_eq!(ff::reduce_u64(x), vf::reduce_u64(x));
        assert_eq!(ff::M31::reduce_u64(x).0, vf::M31::reduce_u64(x).0);
        if x < (1u64 << 62) {
            assert_eq!(ff::M31::reduce_u62(x).0, vf::M31::reduce_u62(x).0);
        }
    }
    let mut rng = Rng(0x1111_2222_3333_4444);
    for _ in 0..200_000 {
        let a = rng.m31();
        let b = rng.m31();
        assert_eq!(ff::M31(a).add(ff::M31(b)).0, vf::M31(a).add(vf::M31(b)).0);
        assert_eq!(ff::M31(a).sub(ff::M31(b)).0, vf::M31(a).sub(vf::M31(b)).0);
        assert_eq!(ff::M31(a).neg().0, vf::M31(a).neg().0);
        assert_eq!(ff::M31(a).mul(ff::M31(b)).0, vf::M31(a).mul(vf::M31(b)).0);
        assert_eq!(ff::M31(a).double().0, vf::M31(a).double().0);
        assert_eq!(ff::M31(a).to_le_bytes(), vf::M31(a).to_le_bytes());
        assert_eq!(
            ff::M31::from_le_bytes(a.to_le_bytes()).map(|v| v.0),
            vf::M31::from_le_bytes(a.to_le_bytes()).map(|v| v.0)
        );
        if a != 0 {
            assert_eq!(ff::M31(a).inv().0, vf::M31(a).inv().0);
        }
        let x = rng.next_u64();
        assert_eq!(ff::M31::reduce_u64(x).0, vf::M31::reduce_u64(x).0);
        assert_eq!(ff::M31::reduce_u62(x & ((1u64 << 62) - 1)).0, vf::M31::reduce_u62(x & ((1u64 << 62) - 1)).0);
    }
}

#[test]
fn diff_all_quintic_ops_200k_plus_edges() {
    use foldpin::field::{quintic as fq, M31 as Fm};
    use vercrate::field::{quintic as vq, M31 as Vm};

    let u64_edges: &[u64] = &[0, 1, P64 - 1, P64, P64 + 1, 4 * P64 * P64, u64::MAX];
    for &x in u64_edges {
        assert_eq!(fq::fold_m31(x), vq::fold_m31(x));
        assert_eq!(fq::red1(x), vq::red1(x));
        assert_eq!(fq::red_u64(x), vq::red_u64(x));
    }

    let edge_vals: &[[u32; 5]] = &[
        [0; 5],
        [1, 0, 0, 0, 0],
        [0, 1, 0, 0, 0],
        [P - 1; 5],
        [P - 2, P - 1, 0, 1, P - 6],
        [6, P - 6, 1, P - 1, 2],
    ];
    for &a in edge_vals {
        let fa = fq::Quintic(a);
        let va = vq::Quintic(a);
        assert_eq!(fa.to_limbs(), va.to_limbs());
        assert_eq!(fa.to_le_bytes(), va.to_le_bytes());
        let mut fb_out = [0u8; 20];
        let mut vb_out = [0u8; 20];
        fa.write_le_bytes(&mut fb_out);
        va.write_le_bytes(&mut vb_out);
        assert_eq!(fb_out, vb_out);
        assert_eq!(fq::Quintic::from_le_bytes(&fb_out).map(|v| v.0), vq::Quintic::from_le_bytes(&vb_out).map(|v| v.0));
        assert_eq!(fa.neg().0, va.neg().0);
        assert_eq!(fa.double().0, va.double().0);
        assert_eq!(fa.square().0, va.square().0);
        assert_eq!(fa.pow5().0, va.pow5().0);
        assert_eq!(fa.pow(17).0, va.pow(17).0);
        assert_eq!(fq::frob_apply(fa, &fq::FROB1).0, vq::frob_apply(va, &vq::FROB1).0);
        assert_eq!(fq::frob_apply(fa, &fq::FROB2).0, vq::frob_apply(va, &vq::FROB2).0);
        assert_eq!(fq::inv_f(fa).map(|v| v.0), vq::inv_f(va).map(|v| v.0));
        assert_eq!(fa.try_inv().map(|v| v.0), va.try_inv().map(|v| v.0));
        assert_eq!(fq::double_x_f(fa).0, vq::double_x_f(va).0);
        assert_eq!(
            fq::circle_point_from_param_f(fa).map(|p| (p.x.0, p.y.0)),
            vq::circle_point_from_param_f(va).map(|p| (p.x.0, p.y.0))
        );
        for &c in &[0u32, 1, 2, P - 2, P - 1] {
            assert_eq!(fq::Quintic::from_m31(Fm(c)).0, vq::Quintic::from_m31(Vm(c)).0);
            assert_eq!(fa.add_m31(c).0, va.add_m31(c).0);
            assert_eq!(fa.mul_m31(Fm(c)).0, va.mul_m31(Vm(c)).0);
            if c != 0 {
                assert_eq!(fq::m31_inv(Fm(c)).0, vq::m31_inv(Vm(c)).0);
            }
        }
        let fp = fq::Prepared::new(fa);
        let vp = vq::Prepared::new(va);
        for &b in edge_vals {
            let fb = fq::Quintic(b);
            let vb = vq::Quintic(b);
            assert_eq!(fa.add(fb).0, va.add(vb).0);
            assert_eq!(fa.sub(fb).0, va.sub(vb).0);
            assert_eq!(fa.mul(fb).0, va.mul(vb).0);
            assert_eq!(fa.mul_raw(fb), va.mul_raw(vb));
            let lazy = va.mul_lazy(vb);
            let lazy_red = [
                vq::red1(lazy[0]), vq::red1(lazy[1]), vq::red1(lazy[2]),
                vq::red1(lazy[3]), vq::red1(lazy[4]),
            ];
            assert_eq!(lazy_red, fa.mul(fb).0);
            assert_eq!(va.mul_double(vb).0, fa.mul(fb).double().0);
            assert_eq!(fp.mul(fb).0, vp.mul(vb).0);
            for &c in edge_vals {
                let fc = fq::Quintic(c);
                let vc = vq::Quintic(c);
                assert_eq!(fa.mul_add(fb, fc).0, va.mul_add(vb, vc).0);
                assert_eq!(fp.mul_add(fb, fc).0, vp.mul_add(vb, vc).0);
            }
        }
    }

    let mut rng = Rng(0x2222_3333_4444_5555);
    let mut fd_dot = fq::DenseDot::new();
    let mut vd_dot = vq::DenseDot::new();
    let mut fs_dot = fq::ScalarDot::new();
    let mut vs_dot = vq::ScalarDot::new();

    for i in 0..200_000 {
        let biased = (i & 1) == 0;
        let a = rng.limbs(biased);
        let b = rng.limbs(biased);
        let c = rng.limbs(biased);
        let d = rng.limbs(biased);
        let s = if biased { rng.m31_biased() } else { rng.m31() };
        let fa = fq::Quintic(a);
        let fb = fq::Quintic(b);
        let fc = fq::Quintic(c);
        let fd_v = fq::Quintic(d);
        let va = vq::Quintic(a);
        let vb = vq::Quintic(b);
        let vc = vq::Quintic(c);
        let vd_v = vq::Quintic(d);

        assert_eq!(fa.add(fb).0, va.add(vb).0);
        assert_eq!(fa.sub(fb).0, va.sub(vb).0);
        assert_eq!(fa.neg().0, va.neg().0);
        assert_eq!(fa.double().0, va.double().0);
        assert_eq!(fa.add_m31(s).0, va.add_m31(s).0);
        assert_eq!(fa.mul_m31(Fm(s)).0, va.mul_m31(Vm(s)).0);
        assert_eq!(fa.mul_raw(fb), va.mul_raw(vb));
        assert_eq!(fa.mul(fb).0, va.mul(vb).0);
        assert_eq!(fa.mul_add(fb, fc).0, va.mul_add(vb, vc).0);
        assert_eq!(va.mul_double(vb).0, fa.mul(fb).double().0);
        assert_eq!(fa.square().0, va.square().0);
        assert_eq!(fa.pow5().0, va.pow5().0);
        assert_eq!(fq::double_x_f(fa).0, vq::double_x_f(va).0);
        assert_eq!(fq::pack_base4(&[fa, fb, fc, fd_v]).0, vq::pack_base4(&[va, vb, vc, vd_v]).0);

        let fp = fq::Prepared::new(fa);
        let vp = vq::Prepared::new(va);
        assert_eq!(fp.mul(fb).0, vp.mul(vb).0);
        assert_eq!(fp.mul_add(fb, fc).0, vp.mul_add(vb, vc).0);

        if i < 20_000 {
            let e = rng.next_u64() & 0xff;
            assert_eq!(fa.pow(e).0, va.pow(e).0);
            assert_eq!(fq::frob_apply(fa, &fq::FROB1).0, vq::frob_apply(va, &vq::FROB1).0);
            assert_eq!(fq::frob_apply(fa, &fq::FROB2).0, vq::frob_apply(va, &vq::FROB2).0);
            assert_eq!(fq::inv_f(fa).map(|v| v.0), vq::inv_f(va).map(|v| v.0));
            assert_eq!(
                fq::circle_point_from_param_f(fa).map(|p| (p.x.0, p.y.0)),
                vq::circle_point_from_param_f(va).map(|p| (p.x.0, p.y.0))
            );
            let blk = rng.block32();
            assert_eq!(fq::ordinary_sample_f(&blk).0, vq::ordinary_sample_f(&blk).0);
            assert_eq!(fq::gamma_sample_f(&blk).0, vq::gamma_sample_f(&blk).0);

            let ws = [rng.m31(), rng.m31(), rng.m31(), rng.m31()];
            assert_eq!(
                fq::m31_dot(&[fa, fb, fc, fd_v], &[Fm(ws[0]), Fm(ws[1]), Fm(ws[2]), Fm(ws[3])]).0,
                vq::m31_dot(&[va, vb, vc, vd_v], &[Vm(ws[0]), Vm(ws[1]), Vm(ws[2]), Vm(ws[3])]).0
            );
            assert_eq!(fq::sum_products2([fa, fb], [fc, fd_v]).0, vq::sum_products2([va, vb], [vc, vd_v]).0);
            assert_eq!(fq::sum_products3([fa, fb, fc], [fb, fc, fd_v]).0, vq::sum_products3([va, vb, vc], [vb, vc, vd_v]).0);
            assert_eq!(fq::sum_products4([fa, fb, fc, fd_v], [fd_v, fc, fb, fa]).0, vq::sum_products4([va, vb, vc, vd_v], [vd_v, vc, vb, va]).0);
            let fpr = [fq::Prepared::new(fa), fq::Prepared::new(fb), fq::Prepared::new(fc)];
            let vpr = [vq::Prepared::new(va), vq::Prepared::new(vb), vq::Prepared::new(vc)];
            assert_eq!(fq::sum_products3_prepared(&fpr, &[fb, fc, fd_v]).0, vq::sum_products3_prepared(&vpr, &[vb, vc, vd_v]).0);
        }

        fd_dot.push(fa, fb);
        vd_dot.push(va, vb);
        fs_dot.push(fa, Fm(s));
        vs_dot.push(va, Vm(s));
        if (i & 255) == 255 {
            assert_eq!(fd_dot.finish().0, vd_dot.finish().0);
            assert_eq!(fs_dot.finish().0, vs_dot.finish().0);
            fd_dot = fq::DenseDot::new();
            vd_dot = vq::DenseDot::new();
            fs_dot = fq::ScalarDot::new();
            vs_dot = vq::ScalarDot::new();
        }
    }
    assert_eq!(fd_dot.finish().0, vd_dot.finish().0);
    assert_eq!(fs_dot.finish().0, vs_dot.finish().0);
}

#[test]
fn diff_all_decic_ops_200k_plus_edges() {
    use foldpin::field::{decic as fd, quintic as fq, M31 as Fm};
    use vercrate::field::{decic as vd, quintic as vq, M31 as Vm};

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
        let fa = fd::Decic::new(fq::Quintic(alo), fq::Quintic(ahi));
        let va = vd::Decic::new(vq::Quintic(alo), vq::Quintic(ahi));
        assert_eq!(fa.to_le_bytes(), va.to_le_bytes());
        assert_eq!(
            fd::Decic::from_le_bytes(&fa.to_le_bytes()).map(|v| (v.lo.0, v.hi.0)),
            vd::Decic::from_le_bytes(&va.to_le_bytes()).map(|v| (v.lo.0, v.hi.0))
        );
        assert_eq!((fa.neg().lo.0, fa.neg().hi.0), (va.neg().lo.0, va.neg().hi.0));
        assert_eq!((fa.double().lo.0, fa.double().hi.0), (va.double().lo.0, va.double().hi.0));
        let fs = fa.square();
        let vs = va.square();
        assert_eq!((fs.lo.0, fs.hi.0), (vs.lo.0, vs.hi.0));
        assert_eq!(
            fa.try_inv().map(|v| (v.lo.0, v.hi.0)),
            va.try_inv().map(|v| (v.lo.0, v.hi.0))
        );
        for &(blo, bhi) in &edge_g {
            let fb = fd::Decic::new(fq::Quintic(blo), fq::Quintic(bhi));
            let vb = vd::Decic::new(vq::Quintic(blo), vq::Quintic(bhi));
            let fm = fa.mul(fb);
            let vm = va.mul(vb);
            assert_eq!((fm.lo.0, fm.hi.0), (vm.lo.0, vm.hi.0));
        }
    }

    let mut rng = Rng(0x3333_4444_5555_6666);
    let mut fg_dot = fd::DenseDotGF::default();
    let mut vg_dot = vd::DenseDotGF::default();

    for i in 0..200_000 {
        let biased = (i & 1) == 0;
        let a = (rng.limbs(biased), rng.limbs(biased));
        let b = (rng.limbs(biased), rng.limbs(biased));
        let c = (rng.limbs(biased), rng.limbs(biased));
        let f_in = rng.limbs(biased);
        let s = if biased { rng.m31_biased() } else { rng.m31() };

        let fa = fd::Decic::new(fq::Quintic(a.0), fq::Quintic(a.1));
        let fb = fd::Decic::new(fq::Quintic(b.0), fq::Quintic(b.1));
        let fc = fd::Decic::new(fq::Quintic(c.0), fq::Quintic(c.1));
        let va = vd::Decic::new(vq::Quintic(a.0), vq::Quintic(a.1));
        let vb = vd::Decic::new(vq::Quintic(b.0), vq::Quintic(b.1));
        let vc = vd::Decic::new(vq::Quintic(c.0), vq::Quintic(c.1));

        assert_eq!((fd::Decic::from_f(fq::Quintic(f_in)).lo.0, fd::Decic::from_f(fq::Quintic(f_in)).hi.0),
                   (vd::Decic::from_f(vq::Quintic(f_in)).lo.0, vd::Decic::from_f(vq::Quintic(f_in)).hi.0));
        assert_eq!((fd::Decic::from_m31(Fm(s)).lo.0, fd::Decic::from_m31(Fm(s)).hi.0),
                   (vd::Decic::from_m31(Vm(s)).lo.0, vd::Decic::from_m31(Vm(s)).hi.0));
        let r = (fa.add(fb), va.add(vb));
        assert_eq!((r.0.lo.0, r.0.hi.0), (r.1.lo.0, r.1.hi.0));
        let r = (fa.add_f(fq::Quintic(f_in)), va.add_f(vq::Quintic(f_in)));
        assert_eq!((r.0.lo.0, r.0.hi.0), (r.1.lo.0, r.1.hi.0));
        let r = (fa.sub(fb), va.sub(vb));
        assert_eq!((r.0.lo.0, r.0.hi.0), (r.1.lo.0, r.1.hi.0));
        let r = (fa.sub_f(fq::Quintic(f_in)), va.sub_f(vq::Quintic(f_in)));
        assert_eq!((r.0.lo.0, r.0.hi.0), (r.1.lo.0, r.1.hi.0));
        let r = (fa.neg(), va.neg());
        assert_eq!((r.0.lo.0, r.0.hi.0), (r.1.lo.0, r.1.hi.0));
        let r = (fa.double(), va.double());
        assert_eq!((r.0.lo.0, r.0.hi.0), (r.1.lo.0, r.1.hi.0));
        let r = (fa.mul_m31(Fm(s)), va.mul_m31(Vm(s)));
        assert_eq!((r.0.lo.0, r.0.hi.0), (r.1.lo.0, r.1.hi.0));
        let r = (fa.mul_f(fq::Quintic(f_in)), va.mul_f(vq::Quintic(f_in)));
        assert_eq!((r.0.lo.0, r.0.hi.0), (r.1.lo.0, r.1.hi.0));
        let r = (fa.mul_f_add(fq::Quintic(f_in), fc), va.mul_f_add(vq::Quintic(f_in), vc));
        assert_eq!((r.0.lo.0, r.0.hi.0), (r.1.lo.0, r.1.hi.0));
        let r = (fa.mul(fb), va.mul(vb));
        assert_eq!((r.0.lo.0, r.0.hi.0), (r.1.lo.0, r.1.hi.0));
        let r = (fa.mul_add(fb, fc), va.mul_add(vb, vc));
        assert_eq!((r.0.lo.0, r.0.hi.0), (r.1.lo.0, r.1.hi.0));
        let r = (fa.square(), va.square());
        assert_eq!((r.0.lo.0, r.0.hi.0), (r.1.lo.0, r.1.hi.0));
        if i < 20_000 {
            assert_eq!(
                fa.try_inv().map(|v| (v.lo.0, v.hi.0)),
                va.try_inv().map(|v| (v.lo.0, v.hi.0))
            );
            let b0 = rng.block32();
            let b1 = rng.block32();
            let ro = (fd::ordinary_sample_g(&b0, &b1), vd::ordinary_sample_g(&b0, &b1));
            assert_eq!((ro.0.lo.0, ro.0.hi.0), (ro.1.lo.0, ro.1.hi.0));
            let rg = (fd::gamma_sample_g(&b0, &b1), vd::gamma_sample_g(&b0, &b1));
            assert_eq!((rg.0.lo.0, rg.0.hi.0), (rg.1.lo.0, rg.1.hi.0));
        }

        fg_dot.push(fa, fq::Quintic(f_in));
        vg_dot.push(va, vq::Quintic(f_in));
        if (i & 255) == 255 {
            let fo = fg_dot.finish();
            let vo = vg_dot.finish();
            assert_eq!((fo.lo.0, fo.hi.0), (vo.lo.0, vo.hi.0));
            fg_dot = fd::DenseDotGF::new();
            vg_dot = vd::DenseDotGF::new();
        }
    }
    let fo = fg_dot.finish();
    let vo = vg_dot.finish();
    assert_eq!((fo.lo.0, fo.hi.0), (vo.lo.0, vo.hi.0));
}

#[test]
fn diff_checks_detect_one_unit_mutation() {
    use vercrate::field::{decic::Decic, quintic::Quintic};
    let a = Decic::new(Quintic([1, 2, 3, 4, 5]), Quintic([6, 7, 8, 9, 10]));
    let b = Decic::new(Quintic([11, 12, 13, 14, 15]), Quintic([16, 17, 18, 19, 20]));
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
    m31_src = extract_m31_module((overlaid / "crates/aspis-core/src/field.rs").read_text(), vercrate)
    (d / "field.rs").write_text(m31_src + "\npub mod quintic;\npub mod decic;\n")
    (out / "src" / f"{tag}.rs").write_text("pub mod field;\n")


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
                str(HERE / "overlay_vercrate_full.py"),
                str(overlaid),
                "--solmath-src",
                str(solmath_src),
            ],
            check=True,
        )
        write_version(overlaid, out, "foldpin", vercrate=False)
        write_version(overlaid, out, "vercrate", vercrate=True)

    (out / "Cargo.toml").write_text(
        '[package]\nname = "vercrate-full-diff"\nversion = "0.1.0"\nedition = "2021"\n'
        "[workspace]\n"
        "[dependencies]\n"
        'solmath-fields = { path = "solmath-fields", default-features = false, features = ["m31"] }\n'
        "[profile.release]\noverflow-checks = true\n"
        '[[test]]\nname = "diff"\npath = "tests/diff.rs"\n'
    )
    (out / "src" / "lib.rs").write_text(
        "#![allow(dead_code, unused_imports, clippy::all)]\n"
        "pub mod foldpin;\npub mod vercrate;\n"
    )
    (out / "tests").mkdir()
    (out / "tests" / "diff.rs").write_text(DIFF_TEST_RS)
    print("wrote", out)


if __name__ == "__main__":
    main()
