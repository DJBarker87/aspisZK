import AspisRR244Paid
import AspisRR247FirstWeight

set_option autoImplicit false
noncomputable section
namespace AspisRR.Round248
open FS FS2 AspisV8PairedCommitment AspisR1
open AspisV8R19.DuplexFrames AspisV8R19.SourceDuplexStep
open AspisV8R19.MemoizedProgramLaw AspisV8R19.OracleProgramOps
open AspisRR.Operational AspisRR.VisitTrace OraclePortStoredExperimentC4
open AspisRR.Round226 AspisRR.Round227 AspisRR.Round228
attribute [local instance] Classical.propDecidable

/-- An explicitly identified first entry of the actual campaign log contributes
its origin's weight, and all later entries of that address have zero count. -/
theorem genNK_first_entry_weight {n k : Nat} (tape : Nat → State) (C : CampNK n k)
    (D : LiteralByteProtocol.Decoder) (H : Bytes → State) (wA wV : ℚ)
    (hA : 0 ≤ wA) (hV : 0 ≤ wV) (pre post : List Ent) (e : Ent)
    (split : (run H (genNK tape C D)).1.zip (run H (genNK tape C D)).2.2.1 =
      pre ++ e :: post) (fresh : entAddr e ∉ pre.map entAddr) :
    wK wA wV e ≤ kScore wA wV
      ((run H (genNK tape C D)).1, (run H (genNK tape C D)).2.2.1) ∧
    fcount entAddr (entAddr e) (pre.reverse.map entAddr) [e] = 1 ∧
    fcount entAddr (entAddr e) ((pre ++ [e]).reverse.map entAddr) post = 0 := by
  have h := Round247.first_weight_and_later_zero entAddr (wK wA wV)
    (wK_nonneg wA wV hA hV) pre e post fresh
  simpa only [kScore, split] using h

/-- Every address in a finite entry list has a first occurrence. -/
theorem first_entry_split {A E : Type} [DecidableEq A] (addr : E → A)
    (a : A) (xs : List E) (mem : a ∈ xs.map addr) :
    ∃ pre e post, xs = pre ++ e :: post ∧ addr e = a ∧ a ∉ pre.map addr := by
  induction xs with
  | nil => simp at mem
  | cons x xs ih =>
    by_cases hx : addr x = a
    · exact ⟨[], x, xs, rfl, hx, by simp⟩
    · have mt : a ∈ xs.map addr := by simpa [hx, Ne.symm hx] using mem
      obtain ⟨pre, e, post, eq, he, fresh⟩ := ih mt
      refine ⟨x :: pre, e, post, ?_, he, ?_⟩
      · simp only [List.cons_append, eq]
      · simp [hx, Ne.symm hx, fresh]

/-- Every address in the aligned campaign log has one first entry, whose
weight is included in the score; later occurrences carry no count. -/
theorem genNK_address_first_charge {n k : Nat} (tape : Nat → State) (C : CampNK n k)
    (D : LiteralByteProtocol.Decoder) (H : Bytes → State) (wA wV : ℚ)
    (hA : 0 ≤ wA) (hV : 0 ≤ wV) (a : Bytes)
    (mem : a ∈ ((run H (genNK tape C D)).1.zip
      (run H (genNK tape C D)).2.2.1).map entAddr) :
    ∃ pre e post, (run H (genNK tape C D)).1.zip (run H (genNK tape C D)).2.2.1 =
      pre ++ e :: post ∧ entAddr e = a ∧ a ∉ pre.map entAddr ∧
      wK wA wV e ≤ kScore wA wV
        ((run H (genNK tape C D)).1, (run H (genNK tape C D)).2.2.1) ∧
      fcount entAddr a (pre.reverse.map entAddr) [e] = 1 ∧
      fcount entAddr a ((pre ++ [e]).reverse.map entAddr) post = 0 := by
  obtain ⟨pre, e, post, split, he, fresh⟩ := first_entry_split entAddr a _ mem
  have h := genNK_first_entry_weight tape C D H wA wV hA hV pre post e split (by simpa [he] using fresh)
  refine ⟨pre, e, post, split, he, fresh, ?_⟩
  simpa [he] using h

#print axioms first_entry_split
#print axioms genNK_first_entry_weight
#print axioms genNK_address_first_charge
end AspisRR.Round248
end
