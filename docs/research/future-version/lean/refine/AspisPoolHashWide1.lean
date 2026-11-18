import AspisPoolHashField1

/-! Scalar-expression interval certificates for the emitted lazy layers.
Only these finite expression trees are checked, never an emitted round. -/
set_option autoImplicit false
namespace AspisRefine.PoolHash1.Wide
open Aeneas Aeneas.Std
open AspisRefine.PoolHash1

inductive Expr where
  | word (i : Nat)
  | lit (x : U64)
  | add (a b : Expr)
  | sub (a b : Expr)
  | mul (a b : Expr)
  | shl (a : Expr) (s : U32)

mutual
  def lo : Expr → Nat
    | .word _ => 0
    | .lit x => x.val
    | .add a b => lo a + lo b
    | .sub a b => lo a - hi b
    | .mul a b => lo a * lo b
    | .shl a s => lo a * 2^s.val
  def hi : Expr → Nat
    | .word _ => 2147483646
    | .lit x => x.val
    | .add a b => hi a + hi b
    | .sub a b => hi a - lo b
    | .mul a b => hi a * hi b
    | .shl a s => hi a * 2^s.val
end

def evalN (xs : Nat → U32) : Expr → Nat
  | .word i => (xs i).val
  | .lit x => x.val
  | .add a b => evalN xs a + evalN xs b
  | .sub a b => evalN xs a - evalN xs b
  | .mul a b => evalN xs a * evalN xs b
  | .shl a s => evalN xs a * 2^s.val

def evalU (xs : Nat → U32) : Expr → U64
  | .word i => UScalar.cast .U64 (xs i)
  | .lit x => x
  | .add a b => U64.wrapping_add (evalU xs a) (evalU xs b)
  | .sub a b => U64.wrapping_sub (evalU xs a) (evalU xs b)
  | .mul a b => U64.wrapping_mul (evalU xs a) (evalU xs b)
  | .shl a s => U64.wrapping_shl (evalU xs a) s

/-- Every operation has its own arithmetic bound, including subtraction order
and shift count; the test is independent of all field input values. -/
def Safe : Expr → Prop
  | .word _ => True
  | .lit _ => True
  | .add a b => Safe a ∧ Safe b ∧ hi a + hi b < 2^62
  | .sub a b => Safe a ∧ Safe b ∧ hi b ≤ lo a
  | .mul a b => Safe a ∧ Safe b ∧ hi a * hi b < 2^62
  | .shl a s => Safe a ∧ s.val < 64 ∧ hi a * 2^s.val < 2^62

instance safeDec (e : Expr) : Decidable (Safe e) :=
  match e with
  | .word _ => isTrue True.intro
  | .lit _ => isTrue True.intro
  | .add a b | .sub a b | .mul a b => by
    haveI : Decidable (Safe a) := safeDec a
    haveI : Decidable (Safe b) := safeDec b
    unfold Safe
    infer_instance
  | .shl a _ => by
    haveI : Decidable (Safe a) := safeDec a
    unfold Safe
    infer_instance

theorem interval (e : Expr) (xs : Nat → U32) (hc : ∀ i, Canon (xs i)) :
    lo e ≤ evalN xs e ∧ evalN xs e ≤ hi e := by
  induction e with
  | word i => have h := hc i; dsimp [Canon] at h; simp only [lo,hi,evalN]; omega
  | lit x => exact ⟨Nat.le_refl _,Nat.le_refl _⟩
  | add a b ha hb => dsimp only [lo,hi,evalN]; omega
  | sub a b ha hb => dsimp only [lo,hi,evalN]; omega
  | mul a b ha hb => exact ⟨Nat.mul_le_mul ha.1 hb.1,Nat.mul_le_mul ha.2 hb.2⟩
  | shl a s ha => exact ⟨Nat.mul_le_mul_right _ ha.1,Nat.mul_le_mul_right _ ha.2⟩

theorem sub_value (x y : U64) (h : y.val ≤ x.val) :
    (U64.wrapping_sub x y).val = x.val-y.val := by
  rw [U64.wrapping_sub_val_eq, UScalar.size_def]
  change (x.val + (18446744073709551616-y.val)) % 18446744073709551616 = _
  have hx := U64.le_max x
  have hy := U64.le_max y
  have he : x.val + (18446744073709551616-y.val) =
      (x.val-y.val)+18446744073709551616 := by omega
  rw [he,Nat.add_mod]
  have hb : x.val-y.val < 18446744073709551616 := by omega
  simp only [Nat.mod_self,Nat.add_zero,Nat.mod_eq_of_lt hb]

theorem shl_value (x : U64) (s : U32) (hs : s.val < 64)
    (hb : x.val*2^s.val < 2^62) :
    (U64.wrapping_shl x s).val = x.val*2^s.val := by
  change (x.bv.shiftLeft (s.val % 64)).toNat = _
  rw [BitVec.shiftLeft_eq,BitVec.toNat_shiftLeft,Nat.shiftLeft_eq,Nat.mod_eq_of_lt hs]
  apply Nat.mod_eq_of_lt
  change x.val * 2^s.val < 2^64
  omega

/-- Checked intervals prove exact natural arithmetic at every wrapping node. -/
theorem correct (e : Expr) (hs : Safe e) (xs : Nat → U32)
    (hc : ∀ i, Canon (xs i)) : (evalU xs e).val = evalN xs e := by
  induction e with
  | word i => exact U32.cast_U64_val_eq _
  | lit x => rfl
  | add a b ha hb =>
    obtain ⟨sa,sb,bound⟩ := hs
    have ia := interval a xs hc
    have ib := interval b xs hc
    simp only [evalU,evalN]
    rw [AspisRefine.u64_add_no_wrap,ha sa,hb sb]
    rw [ha sa,hb sb]
    omega
  | sub a b ha hb =>
    obtain ⟨sa,sb,bound⟩ := hs
    have ia := interval a xs hc
    have ib := interval b xs hc
    simp only [evalU,evalN]
    rw [sub_value,ha sa,hb sb]
    rw [ha sa,hb sb]
    omega
  | mul a b ha hb =>
    obtain ⟨sa,sb,bound⟩ := hs
    have hmul := Nat.mul_le_mul (interval a xs hc).2 (interval b xs hc).2
    simp only [evalU,evalN]
    rw [AspisRefine.u64_mul_no_wrap,ha sa,hb sb]
    rw [ha sa,hb sb]
    omega
  | shl a s ha =>
    obtain ⟨sa,count,bound⟩ := hs
    have hmul := Nat.mul_le_mul_right (2^s.val) (interval a xs hc).2
    simp only [evalU,evalN]
    rw [shl_value _ _ count,ha sa]
    rw [ha sa]
    omega

theorem bounded (e : Expr) (hs : Safe e) (hb : hi e < 2^62)
    (xs : Nat → U32) (hc : ∀ i, Canon (xs i)) :
    (evalU xs e).val = evalN xs e ∧ (evalU xs e).val < 2^62 := by
  rw [correct e hs xs hc]
  exact ⟨rfl,lt_of_le_of_lt (interval e xs hc).2 hb⟩

#print axioms interval
#print axioms sub_value
#print axioms shl_value
#print axioms correct
#print axioms bounded
end AspisRefine.PoolHash1.Wide
