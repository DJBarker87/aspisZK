import ProverAspis.Funs
import SourcePortScalars
/-! Authored M31 add/sub lemmas ported from the client-side evidence listed
in field-ports.json. The binding import here is the fixed guard emission.
Only symbolic scalar bounds are reduced. No historical client object is reused. -/
namespace PVSourcePort.M31
open Aeneas Aeneas.Std Result ProverAspis
abbrev F := aspis_core.field.M31
abbrev P : Nat := 2147483647
def Canonical (x : F) : Prop := x.val < P

private theorem p_value : aspis_core.field.P.val = P := by
  unfold aspis_core.field.P
  rfl

/-- The mathematical single-subtraction reducer on a word. -/
def reduceWord (n : U32) : U32 :=
  if n ≥ aspis_core.field.P then U32.wrapping_sub n aspis_core.field.P else n

theorem add_eq (a b : F) : aspis_core.field.M31.add a b =
    ok (reduceWord (U32.wrapping_add a b)) := by
  simp only [aspis_core.field.M31.add, lift, bind_tc_ok, bind_ok, reduceWord]
  split <;> rfl

theorem sub_eq (a b : F) : aspis_core.field.M31.sub a b =
    ok (reduceWord (U32.wrapping_sub (U32.wrapping_add a aspis_core.field.P) b)) := by
  simp only [aspis_core.field.M31.sub, lift, bind_tc_ok, bind_ok, reduceWord]
  split <;> rfl

theorem wrap_sub_val (a b : U32) (h : b.val ≤ a.val) :
    (U32.wrapping_sub a b).val = a.val - b.val := by
  rw [U32.wrapping_sub_val_eq]
  have ha : a.val < UScalar.size .U32 := by
    rw [UScalar.size_def]; exact a.bv.isLt
  have hb : b.val < UScalar.size .U32 := by
    rw [UScalar.size_def]; exact b.bv.isLt
  have he : a.val + (UScalar.size .U32 - b.val) =
      (a.val - b.val) + UScalar.size .U32 := by omega
  rw [he, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]

theorem reduce_mod (n : U32) (hn : n.val < 2 * P) :
    (reduceWord n).val = n.val % P ∧ Canonical (reduceWord n) := by
  have branch : (n ≥ aspis_core.field.P) ↔ P ≤ n.val := by
    change aspis_core.field.P.val ≤ n.val ↔ P ≤ n.val
    rw [p_value]
  by_cases h : P ≤ n.val
  · have hs : n.val - P < P := by omega
    have hw := wrap_sub_val n aspis_core.field.P (by rw [p_value]; exact h)
    rw [p_value] at hw
    simp only [reduceWord, branch, h, if_true, Canonical, hw]
    rw [Nat.mod_eq_sub_mod h, Nat.mod_eq_of_lt hs]
    exact ⟨rfl, hs⟩
  · have hs : n.val < P := Nat.lt_of_not_ge h
    simp only [reduceWord, branch, h, if_false, Canonical,
      Nat.mod_eq_of_lt hs]
    exact ⟨True.intro, hs⟩

theorem add_canonical (PlatformWord64 : System.Platform.numBits = 64)
    (a b : F) (ha : Canonical a) (hb : Canonical b) :
    ∃ z, aspis_core.field.M31.add a b = ok z ∧
      z.val = (a.val + b.val) % P ∧ Canonical z := by
  have hab : a.val + b.val < UScalar.size .U32 := by
    rw [UScalar.size_def]; change a.val + b.val < 4294967296
    unfold Canonical P at *; omega
  have hs : (U32.wrapping_add a b).val = a.val + b.val := by
    rw [U32.wrapping_add_val_eq, Nat.mod_eq_of_lt hab]
  obtain ⟨hv, hc⟩ := reduce_mod (U32.wrapping_add a b) (by
    rw [hs]; unfold Canonical at *; omega)
  refine ⟨reduceWord (U32.wrapping_add a b), ?_, ?_, hc⟩
  · simp only [aspis_core.field.M31.add, lift, bind_tc_ok, bind_ok, reduceWord]
    split <;> rfl
  · simpa only [hs] using hv

theorem sub_canonical (PlatformWord64 : System.Platform.numBits = 64)
    (a b : F) (ha : Canonical a) (hb : Canonical b) :
    ∃ z, aspis_core.field.M31.sub a b = ok z ∧
      z.val = (a.val + P - b.val) % P ∧ Canonical z := by
  have hab : a.val + aspis_core.field.P.val < UScalar.size .U32 := by
    rw [p_value, UScalar.size_def]; change a.val + P < 4294967296
    unfold Canonical P at *; omega
  have hi : (U32.wrapping_add a aspis_core.field.P).val = a.val + P := by
    rw [U32.wrapping_add_val_eq, Nat.mod_eq_of_lt hab, p_value]
  have hs : (U32.wrapping_sub (U32.wrapping_add a aspis_core.field.P) b).val =
      a.val + P - b.val := by
    rw [wrap_sub_val _ _ (by rw [hi]; unfold Canonical at *; omega), hi]
  obtain ⟨hv, hc⟩ := reduce_mod
    (U32.wrapping_sub (U32.wrapping_add a aspis_core.field.P) b) (by
      rw [hs]; unfold Canonical at *; omega)
  refine ⟨reduceWord (U32.wrapping_sub (U32.wrapping_add a aspis_core.field.P) b), ?_, ?_, hc⟩
  · simp only [aspis_core.field.M31.sub, lift, bind_tc_ok, bind_ok, reduceWord]
    split <;> rfl
  · simpa only [hs] using hv

#print axioms p_value
#print axioms p_value
#print axioms add_eq
#print axioms sub_eq
#print axioms wrap_sub_val
#print axioms reduce_mod
#print axioms add_canonical
#print axioms sub_canonical
end PVSourcePort.M31
