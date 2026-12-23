import Stores
noncomputable section
namespace V2.ClientProof.Buffer
open Aeneas Aeneas.Std AspisV2Client f5w24_prover speed_kernels.m31_simd
open V2.ClientProof.Interval (inc number more ended returned Channels Pack reversals)
open V2.ClientProof.Matrix (pick Range plus)
open Domain (both Shape)
set_option autoImplicit false
set_option maxRecDepth 4096
set_option maxHeartbeats 600000
set_option pp.maxSteps 200

open f5w24_format

private theorem usize_mul_ok (a b c : Usize) (h : a.val * b.val = c.val) (hmax : c.val ≤ 2 ^ 31) :
    a * b = Result.ok c := by
  change UScalar.tryMk .Usize (a.val * b.val) = Result.ok c
  have hcb : UScalar.check_bounds .Usize (a.val * b.val) = true := by
    unfold UScalar.check_bounds; simp only [decide_eq_true_eq]
    rw [h]; exact V2.ClientProof.Interval.usize_lt_pow_w _ hmax
  simp only [UScalar.tryMk, UScalar.tryMkOpt, hcb, ↓reduceDIte, Result.ofOption]
  apply congrArg Result.ok; apply UScalar.val_eq_imp; exact h

private theorem usize_add_ok (a b c : Usize) (h : a.val + b.val = c.val) (hmax : c.val ≤ 2 ^ 31) :
    a + b = Result.ok c := by
  change UScalar.tryMk .Usize (a.val + b.val) = Result.ok c
  have hcb : UScalar.check_bounds .Usize (a.val + b.val) = true := by
    unfold UScalar.check_bounds; simp only [decide_eq_true_eq]
    rw [h]; exact V2.ClientProof.Interval.usize_lt_pow_w _ hmax
  simp only [UScalar.tryMk, UScalar.tryMkOpt, hcb, ↓reduceDIte, Result.ofOption]
  apply congrArg Result.ok; apply UScalar.val_eq_imp; exact h


theorem pt1 : C1_POINT_BYTES = .ok 128#usize := by
  unfold C1_POINT_BYTES BASE_COLS F_BYTES
  rw [usize_mul_ok 27#usize 4#usize 108#usize (by decide) (by decide),bind_ok]
  exact usize_add_ok _ _ _ (by decide) (by decide)
theorem pt2 : C2_POINT_BYTES = .ok 40#usize := by
  unfold C2_POINT_BYTES F_BYTES
  exact usize_mul_ok _ _ _ (by decide) (by decide)
theorem leaf1 : C1_LEAF_BYTES = .ok 512#usize := by
  unfold C1_LEAF_BYTES
  rw [pt1,bind_ok]
  exact usize_mul_ok _ _ _ (by decide) (by decide)
theorem leaf2 : C2_LEAF_BYTES = .ok 160#usize := by
  unfold C2_LEAF_BYTES
  rw [pt2,bind_ok]
  exact usize_mul_ok _ _ _ (by decide) (by decide)
theorem foldedWidth : FOLDED_LEAF_BYTES = .ok 160#usize := by
  unfold FOLDED_LEAF_BYTES G_BYTES
  exact usize_mul_ok _ _ _ (by decide) (by decide)

theorem product {x y : Usize} (h : x.val*y.val ≤ 524288) :
    (Usize.wrapping_mul x y).val = x.val*y.val := by
  have sz : 524288 < UScalar.size .Usize := UScalar.hSize 524288#usize
  rw [Usize.wrapping_mul_val_eq,Nat.mod_eq_of_lt (by omega)]

theorem sum {x y : Usize} (h : x.val+y.val ≤ 524288) :
    (Usize.wrapping_add x y).val = x.val+y.val := by
  have sz : 524288 < UScalar.size .Usize := UScalar.hSize 524288#usize
  rw [Usize.wrapping_add_val_eq,Nat.mod_eq_of_lt (by omega)]

def positions (w off len i j : Nat) :=
  j%w < off ∨ j/(4*w) < i ∧ j%w < off+len

theorem cover (w off len i j : Nat) (width : w = 128 ∨ w = 40)
    (h : positions w off len (i+1) j) :
    positions w off len i j ∨
    (4*w*i+off ≤ j ∧ j < 4*w*i+off+len) ∨
    (4*w*i+off+w ≤ j ∧ j < 4*w*i+off+w+len) ∨
    (4*w*i+off+2*w ≤ j ∧ j < 4*w*i+off+2*w+len) ∨
    (4*w*i+off+3*w ≤ j ∧ j < 4*w*i+off+3*w+len) := by
  unfold positions at *
  rcases width with rfl|rfl <;> omega

theorem extend {n : Nat} {P : Nat → Prop} {x y : Bytes}
    (h : EqualOn n P x y) (a : Usize) (k : Usize) (bound : a.val+k.val ≤ n)
    (cap : n ≤ 524288) (op : Bytes → Result Bytes) (ok : Overwrites k.val op) :
    ∃ u v f g z, mutablePart x a (Usize.wrapping_add a k) = .ok (u,f) ∧
      mutablePart y a (Usize.wrapping_add a k) = .ok (v,g) ∧ op u = .ok z ∧ op v = .ok z ∧
      EqualOn n (fun j => P j ∨ a.val ≤ j ∧ j < a.val+k.val) (f z) (g z) := by
  have eq := sum (x := a) (y := k) (by omega)
  have good : Overwrites ((Usize.wrapping_add a k).val-a.val) op := by rw [eq,Nat.add_sub_cancel_left]; exact ok
  obtain ⟨_,_,_,_,_,l,r,p,q,e⟩ := splice h a _ (by rw [eq]; omega) (by rw [eq]; exact bound) _ good
  rw [eq] at e
  exact ⟨_,_,_,_,_,l,r,p,q,e⟩

end V2.ClientProof.Buffer
