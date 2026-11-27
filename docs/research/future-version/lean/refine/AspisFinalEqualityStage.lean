import AspisFinalEqualityLoop

namespace AspisRefine
open Aeneas Aeneas.Std AspisX1 AspisV8R15.ExactTowerBase
open AspisFuture.StageD
open aspis_r1_cost_probe.verifier.candidate.one_tx

noncomputable def finalEqStage (rs : List QM31Exact) (k : Nat) : QM31Exact :=
  if k < 2^rs.length then eqw (RingHom.id QM31Exact) rs k else 0

/-- One whole emitted stage adds exactly the next highest bit to eqw. -/
theorem final_equality_stage (r : FinalChallenges) (a : FinalEqTable)
    (n b : Usize) (rs : List QM31Exact)
    (hn : n.val = 2^rs.length) (hs : rs.length < 6) (hb : b.val < 6)
    (ca : ∀ k : Fin 64, CanonQM31 (finalEqAt a k.val))
    (cr : CanonQM31 (finalChallengeAt r b.val))
    (ea : ∀ k : Fin 64, absQM31 (finalEqAt a k.val) = finalEqStage rs k.val) :
    ∃ out, equality_tables_loop0_loop0 ⟨0#usize,n⟩ r a n b = Result.ok out ∧
      (∀ k : Fin 64, CanonQM31 (finalEqAt out k.val)) ∧
      ∀ k : Fin 64, absQM31 (finalEqAt out k.val) =
        finalEqStage (rs ++ [absQM31 (finalChallengeAt r b.val)]) k.val := by
  have hpow : 2^rs.length ≤ 32 := by
    exact (Nat.pow_le_pow_right (by decide : 1 ≤ (2:Nat)) (by omega : rs.length ≤ 5))
  have hpos : 0 < n.val := by rw [hn]; positivity
  obtain ⟨out,ho,co,eo⟩ := final_equality_inner r a n b ⟨0#usize,n⟩ ⟨hpos,by omega⟩ hb rfl
    (by simp) ca cr (finalEqStage rs) (by intro k; simpa [finalEqPartial,show ¬(n.val ≤ k.val ∧ k.val < n.val) by omega] using ea k)
  refine ⟨out,ho,co,?_⟩
  intro k
  rw [eo]
  let t := absQM31 (finalChallengeAt r b.val)
  have hlen : 2^(rs ++ [t]).length = 2*n.val := by simp [hn,pow_succ']
  unfold finalEqPartial
  simp only [finalEqStage,List.length_append,List.length_singleton,pow_succ',← hn]
  by_cases hk : k.val < n.val
  · have hl := final_eqw_low (RingHom.id QM31Exact) rs t k.val (by omega)
    simp only [RingHom.id_apply] at hl
    simp only [hk,ite_true,show k.val < 2*n.val by omega,hl,t]
  · by_cases hk2 : k.val < 2*n.val
    · have hd : k.val-n.val < 2^rs.length := by omega
      have he : k.val-n.val+n.val = k.val := by omega
      have hl := final_eqw_high (RingHom.id QM31Exact) rs t (k.val-n.val) hd
      simp only [RingHom.id_apply,← hn,he] at hl
      simp only [hk,ite_false,hk2,ite_true,show n.val ≤ k.val by omega,
        show k.val < n.val+n.val by omega, and_self,show k.val-n.val < n.val by omega,hl,t]
    · simp only [hk,ite_false,hk2,show ¬k.val < n.val+n.val by omega,and_false]

#print axioms final_equality_stage
end AspisRefine
