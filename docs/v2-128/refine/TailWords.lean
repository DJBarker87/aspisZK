import WideGuard
import RowTail
namespace V2.Refine
open Aeneas Aeneas.Std AspisV2 V2.Sound V2.Sound.RO.Exchange
open AspisV2.aspis_core.field.quintic AspisV2.aspis_r1_cost_probe
open V2.Sound.RO.Exchange.Strict.Sequential
noncomputable section

theorem tail_words (r : U8) (hr : r.val < 27) (last : Usize) (data : Slice U8)
    (len : (bytes data.val).length = (tagged r).2.val) (old : Quintic)
    (next : Block) (t : Quintic) (j : Usize) (z : Block) (a u : Quintic)
    (run : tailValue r last data old next t = Result.ok (.Ok (j,z,a,u))) (ne : r.val ≠ 4) :
    wordsOK (bytes data.val) (tagged r).2.val := by
  unfold tailValue at run
  split at run
  · rename_i early
    change r.val < 16 at early
    have e : (tagged r).2.val = 0 := by rw [tagged,ite_eq_left (by omega)]; rfl
    exact ⟨len,fun i hi => by omega⟩
  rename_i late
  change ¬ r.val < 16 at late
  split at run
  · rename_i eq
    subst r
    obtain ⟨v,dec,repr,_⟩ := f_decode data
    rw [dec,bind_ok] at run
    cases v with
    | none => simp at run
    | some _ =>
      change wordsOK (bytes data.val) 20
      by_contra bad
      simp [bad] at repr
  rename_i diff
  have ne16 : r.val ≠ 16 := fun e => diff (UScalar.val_eq_imp _ _ e)
  have e : (tagged r).2.val = 540 := by
    rw [tagged,ite_eq_right (by omega),ite_eq_right ne,ite_eq_right ne16,ite_eq_left (by omega)]
    rfl
  rw [e]
  by_contra bad
  rw [wide_invalid _ _ _ bad,bind_ok] at run
  simp at run

#print axioms tail_words
end
end V2.Refine
