import Carry
namespace V2.Refine
open Aeneas Aeneas.Std AspisV2 V2.Sound
noncomputable section
open V2.Sound.RO V2.Sound.RO.Exchange V2.Sound.RO.Exchange.Strict.Sequential
open AspisV2.aspis_r1_cost_probe.f5w24_one_tx AspisV2.aspis_r1_cost_probe.f5w24_verify
open AspisV2.aspis_r1_cost_probe.f5w24_format

open AspisV2.aspis_core.field.quintic

structure WideWords where
  w0 : U64
  w1 : U64
  w2 : U64
  w3 : U64
  w4 : U64
  w5 : U64
  w6 : U64
  w7 : U64

def SmallWords (x : WideWords) :=
  x.w0.val < 2^32 ∧
  x.w1.val < 2^32 ∧
  x.w2.val < 2^32 ∧
  x.w3.val < 2^32 ∧
  x.w4.val < 2^32 ∧
  x.w5.val < 2^32 ∧
  x.w6.val < 2^32 ∧
  x.w7.val < 2^32

def number (x : WideWords) :=
  x.w0.val + 4294967296 * (x.w1.val + 4294967296 * (x.w2.val + 4294967296 * (x.w3.val + 4294967296 * (x.w4.val + 4294967296 * (x.w5.val + 4294967296 * (x.w6.val + 4294967296 * (x.w7.val)))))))

def row0 (x : WideWords) :=
  U64.wrapping_add (U64.wrapping_add (U64.wrapping_add (U64.wrapping_add (U64.wrapping_add (U64.wrapping_add (U64.wrapping_add x.w0
    (U64.wrapping_mul 2#u64 x.w1))
    (U64.wrapping_mul 4#u64 x.w2))
    (U64.wrapping_mul 8#u64 x.w3))
    (U64.wrapping_mul 16#u64 x.w4))
    (U64.wrapping_mul 32#u64 x.w5))
    (U64.wrapping_mul 64#u64 x.w6))
    (U64.wrapping_mul 128#u64 x.w7)

def binomial0 (x : WideWords) := 1 * x.w0.val + 2 * x.w1.val + 4 * x.w2.val + 8 * x.w3.val + 16 * x.w4.val + 32 * x.w5.val + 64 * x.w6.val + 128 * x.w7.val

theorem row0_val (x : WideWords) (h : SmallWords x) :
    (row0 x).val = binomial0 x := by
  obtain ⟨h0,h1,h2,h3,h4,h5,h6,h7⟩ := h
  unfold row0 binomial0
  simp only [U64.wrapping_add_val_eq,U64.wrapping_mul_val_eq,UScalar.ofNatCore_val_eq,
    UScalar.size_def,show 2^UScalarTy.U64.numBits = 18446744073709551616 by rfl]
  omega

def row1 (x : WideWords) (c : U64) :=
  U64.wrapping_add (U64.wrapping_add (U64.wrapping_add (U64.wrapping_add (U64.wrapping_add (U64.wrapping_add (U64.wrapping_add (c)
    (U64.wrapping_mul 2#u64 x.w1))
    (U64.wrapping_mul 8#u64 x.w2))
    (U64.wrapping_mul 24#u64 x.w3))
    (U64.wrapping_mul 64#u64 x.w4))
    (U64.wrapping_mul 160#u64 x.w5))
    (U64.wrapping_mul 384#u64 x.w6))
    (U64.wrapping_mul 896#u64 x.w7)

def binomial1 (x : WideWords) := 2 * x.w1.val + 8 * x.w2.val + 24 * x.w3.val + 64 * x.w4.val + 160 * x.w5.val + 384 * x.w6.val + 896 * x.w7.val

theorem row1_val (x : WideWords) (h : SmallWords x) (c : U64) (hc : c.val < 2^18) :
    (row1 x c).val = c.val + binomial1 x := by
  obtain ⟨h0,h1,h2,h3,h4,h5,h6,h7⟩ := h
  unfold row1 binomial1
  simp only [U64.wrapping_add_val_eq,U64.wrapping_mul_val_eq,UScalar.ofNatCore_val_eq,
    UScalar.size_def,show 2^UScalarTy.U64.numBits = 18446744073709551616 by rfl]
  omega

def row2 (x : WideWords) (c : U64) :=
  U64.wrapping_add (U64.wrapping_add (U64.wrapping_add (U64.wrapping_add (U64.wrapping_add (U64.wrapping_add (c)
    (U64.wrapping_mul 4#u64 x.w2))
    (U64.wrapping_mul 24#u64 x.w3))
    (U64.wrapping_mul 96#u64 x.w4))
    (U64.wrapping_mul 320#u64 x.w5))
    (U64.wrapping_mul 960#u64 x.w6))
    (U64.wrapping_mul 2688#u64 x.w7)

def binomial2 (x : WideWords) := 4 * x.w2.val + 24 * x.w3.val + 96 * x.w4.val + 320 * x.w5.val + 960 * x.w6.val + 2688 * x.w7.val

theorem row2_val (x : WideWords) (h : SmallWords x) (c : U64) (hc : c.val < 2^18) :
    (row2 x c).val = c.val + binomial2 x := by
  obtain ⟨h0,h1,h2,h3,h4,h5,h6,h7⟩ := h
  unfold row2 binomial2
  simp only [U64.wrapping_add_val_eq,U64.wrapping_mul_val_eq,UScalar.ofNatCore_val_eq,
    UScalar.size_def,show 2^UScalarTy.U64.numBits = 18446744073709551616 by rfl]
  omega

def row3 (x : WideWords) (c : U64) :=
  U64.wrapping_add (U64.wrapping_add (U64.wrapping_add (U64.wrapping_add (U64.wrapping_add (c)
    (U64.wrapping_mul 8#u64 x.w3))
    (U64.wrapping_mul 64#u64 x.w4))
    (U64.wrapping_mul 320#u64 x.w5))
    (U64.wrapping_mul 1280#u64 x.w6))
    (U64.wrapping_mul 4480#u64 x.w7)

def binomial3 (x : WideWords) := 8 * x.w3.val + 64 * x.w4.val + 320 * x.w5.val + 1280 * x.w6.val + 4480 * x.w7.val

theorem row3_val (x : WideWords) (h : SmallWords x) (c : U64) (hc : c.val < 2^18) :
    (row3 x c).val = c.val + binomial3 x := by
  obtain ⟨h0,h1,h2,h3,h4,h5,h6,h7⟩ := h
  unfold row3 binomial3
  simp only [U64.wrapping_add_val_eq,U64.wrapping_mul_val_eq,UScalar.ofNatCore_val_eq,
    UScalar.size_def,show 2^UScalarTy.U64.numBits = 18446744073709551616 by rfl]
  omega

def row4 (x : WideWords) (c : U64) :=
  U64.wrapping_add (U64.wrapping_add (U64.wrapping_add (U64.wrapping_add (c)
    (U64.wrapping_mul 16#u64 x.w4))
    (U64.wrapping_mul 160#u64 x.w5))
    (U64.wrapping_mul 960#u64 x.w6))
    (U64.wrapping_mul 4480#u64 x.w7)

def binomial4 (x : WideWords) := 16 * x.w4.val + 160 * x.w5.val + 960 * x.w6.val + 4480 * x.w7.val

theorem row4_val (x : WideWords) (h : SmallWords x) (c : U64) (hc : c.val < 2^18) :
    (row4 x c).val = c.val + binomial4 x := by
  obtain ⟨h0,h1,h2,h3,h4,h5,h6,h7⟩ := h
  unfold row4 binomial4
  simp only [U64.wrapping_add_val_eq,U64.wrapping_mul_val_eq,UScalar.ofNatCore_val_eq,
    UScalar.size_def,show 2^UScalarTy.U64.numBits = 18446744073709551616 by rfl]
  omega

theorem binomial_bounds (x : WideWords) (h : SmallWords x) :
    binomial0 x < 2^48 ∧ binomial1 x + 2^18 < 2^48 ∧ binomial2 x + 2^18 < 2^48 ∧
    binomial3 x + 2^18 < 2^48 ∧ binomial4 x + 2^18 < 2^48 := by
  obtain ⟨h0,h1,h2,h3,h4,h5,h6,h7⟩ := h
  unfold binomial0 binomial1 binomial2 binomial3 binomial4
  omega

#print axioms row0_val
#print axioms row1_val
#print axioms row2_val
#print axioms row3_val
#print axioms row4_val
#print axioms binomial_bounds
end
end V2.Refine
