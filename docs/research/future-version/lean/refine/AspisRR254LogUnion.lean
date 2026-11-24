import AspisRR253AddressUnion

set_option autoImplicit false
noncomputable section
namespace AspisRR.Round254
open FS FS2 AspisV8PairedCommitment AspisR1
open AspisV8R19.DuplexFrames AspisV8R19.SourceDuplexStep
open AspisV8R19.MemoizedProgramLaw AspisV8R19.OracleProgramOps
open AspisV8R19.CausalFirstHitUnionBound
open AspisRR.Operational AspisRR.VisitTrace
open AspisRR.Round226 AspisRR.Round228
attribute [local instance] Classical.propDecidable

/-- A hit witnessed at any logged answer is included in the union over the
    distinct addresses in the campaign log, evaluated at the shared oracle. -/
theorem logged_hit_address_union {n k : Nat} (tape : Nat → State) (C : CampNK n k)
    (D : LiteralByteProtocol.Decoder) (H : Bytes → State) (hit : Bytes → State → Prop) :
    indicator (∃ a u, (a,u) ∈ (run H (genNK tape C D)).1 ∧ hit a u) ≤
      ∑ a ∈ (((run H (genNK tape C D)).1.zip (run H (genNK tape C D)).2.2.1).map entAddr).toFinset, indicator (hit a (H a)) := by
  apply le_trans (b := indicator (∃ a ∈ ((run H (genNK tape C D)).1.zip (run H (genNK tape C D)).2.2.1).map entAddr, hit a (H a)))
  · apply indicator_mono
    rintro ⟨a,u,mem,hu⟩
    have consistent : u = H a := by
      have h := FS.eval_consistent H (erase (genNK tape C D))
      rw [← run_projection H (genNK tape C D)] at h
      exact h (a,u) mem
    obtain ⟨bs, lg, og, _, _, _, _, _⟩ := genNK_blocks tape C D H
    have lens : (run H (genNK tape C D)).1.length = (run H (genNK tape C D)).2.2.1.length := by
      rw [lg, og, flat_orig_lengthK]
    obtain ⟨i, hi⟩ := List.mem_iff_getElem?.mp mem
    have ib : i < (run H (genNK tape C D)).2.2.1.length := by
      rw [← lens]; exact (List.getElem?_eq_some_iff.mp hi).1
    let o := (run H (genNK tape C D)).2.2.1[i]
    have ho : (run H (genNK tape C D)).2.2.1[i]? = some o := by simp [o]
    have hz : ((run H (genNK tape C D)).1.zip (run H (genNK tape C D)).2.2.1)[i]? =
        some ((a,u),o) := List.getElem?_zip_eq_some.mpr ⟨hi, ho⟩
    exact ⟨a, List.mem_map.mpr ⟨((a,u),o), List.mem_of_getElem? hz, rfl⟩,
      by simpa [consistent] using hu⟩
  · exact Round253.address_union_indicator _ _

#print axioms logged_hit_address_union
end AspisRR.Round254
end
