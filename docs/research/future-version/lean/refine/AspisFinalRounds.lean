import AspisFinalRoundsLoop

namespace AspisRefine
open Aeneas Aeneas.Std AspisX1 AspisV8R15.ExactTowerBase
open AspisV8R19.DuplexFrames AspisV8R19.SourceDuplexStep
open AspisFuture.StageD
open aspis_r1_cost_probe.verifier.candidate.one_tx

/-- Complete actual final_rounds on every certificate byte slice, pointwise
under dig H. The sole premise is the running claim's canonical field domain.
The schedule uses existing decodePairS, exact rows 34..39 and dig H's source
continuations. A short later row aborts only if earlier rows did not already
reject. On success, all six array entries and finalClaim are connected. -/
theorem final_rounds_refines (H : Oracle) (s : State) (certificate : Slice U8)
    (current : aspis_core.field.wide_exact.WideExact) (hc : CanonE current) :
    match finalRoundSchedule H certificate 6 0 s with
    | .abort => final_rounds (dig H) ⟨bytesOf s,()⟩ certificate current = Result.fail .panic
    | .parse s' => final_rounds (dig H) ⟨bytesOf s,()⟩ certificate current =
        Result.ok (.Err aspis_r1_cost_probe.verifier.Error.Parse,⟨bytesOf s',()⟩)
    | .done rs s' =>
      ∃ z r, final_rounds (dig H) ⟨bytesOf s,()⟩ certificate current =
          Result.ok (.Ok (z,r),⟨bytesOf s',()⟩) ∧
        CanonE z ∧ finalRoundCanon r ∧ rs.length = 6 ∧
        absE z = finalClaim (algebraMap QM31Exact AspisWideTower.WideExact) rs (absE current) ∧
        ∀ k : Fin 6, absQM31 (r.val[k.val]'(by simp)) = (rs.map Prod.fst).getD k.val 0 := by
  let r0 : RoundArray := Array.repeat 6#usize aspis_core.field.QM31.ZERO
  have cr : finalRoundCanon r0 := by
    intro k
    have hr : r0.val[k.val]'(by simp) = aspis_core.field.QM31.ZERO := by
      simp only [r0,Array.repeat_val,List.getElem_replicate]
    rw [hr]; exact qm31_zero_canon
  have h := final_rounds_loop_refines H certificate 6 ⟨0#usize,6#usize⟩ s current r0 rfl (by simp) hc cr
  change finalRoundAgreement H certificate ⟨0#usize,6#usize⟩ s current r0
    (finalRoundSchedule H certificate 6 0 s) at h
  cases hr : finalRoundSchedule H certificate 6 0 s with
  | abort =>
    simp only [hr,finalRoundAgreement] at h ⊢
    simpa only [final_rounds,r0] using h
  | parse s' =>
    simp only [hr,finalRoundAgreement] at h ⊢
    simpa only [final_rounds,r0] using h
  | done rs s' =>
    simp only [hr,finalRoundAgreement] at h ⊢
    obtain ⟨z,r,hz,cz,cr,ez,ep,es⟩ := h
    refine ⟨z,r,?_,cz,cr,final_round_schedule_length H certificate 6 0 s s' rs hr,ez,?_⟩
    · simpa only [final_rounds,r0] using hz
    · intro k
      simpa only [UScalar.ofNatCore_val_eq,Nat.sub_zero] using es k (by simp)

#print axioms final_rounds_refines
end AspisRefine
