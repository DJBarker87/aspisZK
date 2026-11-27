import AspisFinalEqualityStage

set_option maxHeartbeats 600000
namespace AspisRefine
open Aeneas Aeneas.Std AspisX1 AspisV8R15.ExactTowerBase
open AspisFuture.StageD
open aspis_r1_cost_probe.verifier.candidate.one_tx

/-- The six-bit table-producing loop. No field-operation or loop invariant
is retained as a hypothesis of this constructor theorem. -/
theorem final_equality_outer (r : FinalChallenges)
    (cr : ∀ k : Fin 6, CanonQM31 (finalChallengeAt r k.val)) :
    ∃ out, (do
      let a ← Array.update (Array.repeat 64#usize aspis_core.field.QM31.ZERO)
        0#usize aspis_core.field.QM31.ONE
      equality_tables_loop0 ⟨0#usize,6#usize⟩ r a 1#usize) = Result.ok out ∧
      (∀ k : Fin 64, CanonQM31 (finalEqAt out k.val)) ∧
      ∀ k : Fin 64, absQM31 (finalEqAt out k.val) =
        eqw (RingHom.id QM31Exact) (r.val.map absQM31) k.val := by
  have aux (rem : Nat) : ∀ (it : core.ops.range.Range Usize) (a : FinalEqTable) (n : Usize),
      it.end = 6#usize → it.start.val+rem = 6 → n.val = 2^it.start.val →
      (∀ k : Fin 64, CanonQM31 (finalEqAt a k.val)) →
      (∀ k : Fin 64, absQM31 (finalEqAt a k.val) =
        finalEqStage ((r.val.take it.start.val).map absQM31) k.val) →
      ∃ out, equality_tables_loop0 it r a n = Result.ok out ∧
        (∀ k : Fin 64, CanonQM31 (finalEqAt out k.val)) ∧
        ∀ k : Fin 64, absQM31 (finalEqAt out k.val) =
          eqw (RingHom.id QM31Exact) (r.val.map absQM31) k.val := by
    induction rem with
    | zero =>
      intro it a n he hj hn ca ea
      have hb : it.start.val = 6 := by omega
      have hx := Final.range_next_none it (by simp [he,hb])
      refine ⟨a,?_,ca,?_⟩
      · unfold equality_tables_loop0
        rw [loop]
        simp [equality_tables_loop0.body,hx]
      · intro k
        have hrlen : r.val.length = 6 := by simp
        have : (r.val.map absQM31).length = 6 := by simp
        have etake : r.val.take 6 = r.val := List.take_of_length_le (by omega)
        simpa only [hb,etake,finalEqStage,List.length_map,hrlen,show k.val < 2^6 from k.isLt,ite_true] using ea k
    | succ rem ih =>
      intro it a n he hj hn ca ea
      have hb : it.start.val < 6 := by omega
      obtain ⟨it',hx,hs,he'⟩ := Final.range_next_some it (by simpa [he] using hb)
      let rs := (r.val.take it.start.val).map absQM31
      have hl : rs.length = it.start.val := by simp [rs,Nat.min_eq_left (by simpa using (Nat.le_of_lt hb))]
      obtain ⟨a',ha',ca',ea'⟩ := final_equality_stage r a n it.start rs
        (by simpa [hl] using hn) (by omega) hb ca (cr ⟨_,hb⟩) ea
      let n' := Usize.wrapping_mul n 2#usize
      have hnlim : n.val ≤ 32 := by
        rw [hn]
        exact Nat.pow_le_pow_right (by decide : 1 ≤ (2:Nat)) (by omega : it.start.val ≤ 5)
      have en' : n'.val = n.val*2 := by apply geometry_small_mul; change n.val*2 < 4294967296; omega
      have hn' : n'.val = 2^it'.start.val := by rw [en',hs,pow_succ,←hn]
      have ers : (r.val.take it'.start.val).map absQM31 = rs ++ [absQM31 (finalChallengeAt r it.start.val)] := by
        rw [hs,List.take_succ_eq_append_getElem (by simpa using hb),List.map_append]
        simp [rs,finalChallengeAt,List.getD,hb]
      obtain ⟨out,ho,co,eo⟩ := ih it' a' n' (he'.trans he) (by omega) hn' ca'
        (by simpa only [ers] using ea')
      refine ⟨out,?_,co,eo⟩
      unfold equality_tables_loop0 at ho ⊢
      rw [loop]
      simpa [equality_tables_loop0.body,hx,ha',n',bind_lift] using ho
  let a := (Array.repeat 64#usize aspis_core.field.QM31.ZERO).set 0#usize aspis_core.field.QM31.ONE
  have ha : Array.update (Array.repeat 64#usize aspis_core.field.QM31.ZERO) 0#usize
      aspis_core.field.QM31.ONE = Result.ok a := by
    simp [Array.update,Aeneas.Std.Array.set,a,Array.repeat]
  have eaval (k : Fin 64) : finalEqAt a k.val =
      if k.val = 0 then aspis_core.field.QM31.ONE else aspis_core.field.QM31.ZERO := by
    simp only [a,finalEqAt,Array.set_val_eq,Array.repeat_val,List.getD,UScalar.ofNatCore_val_eq]
    by_cases hk : k.val = 0
    · simp only [hk,List.getElem?_set_self,show (0:Nat) < (List.replicate 64 aspis_core.field.QM31.ZERO).length by simp,ite_true,Option.getD_some]
    · simp only [List.getElem?_set,show (0#usize).val = 0 by rfl, hk,Ne.symm hk,ite_false, List.getElem?_replicate,k.isLt,ite_true,Option.getD_some]
  have ca (k : Fin 64) : CanonQM31 (finalEqAt a k.val) := by
    rw [eaval]; split <;> first | exact qm31_one_canon | exact qm31_zero_canon
  have ea (k : Fin 64) : absQM31 (finalEqAt a k.val) = finalEqStage [] k.val := by
    rw [eaval]
    by_cases hk : k.val = 0
    · simp [hk,finalEqStage,eqw,absQM31_one]
    · simp [hk,finalEqStage,show ¬k.val < 1 by omega,absQM31_zero]
  obtain ⟨out,ho,co,eo⟩ := aux 6 ⟨0#usize,6#usize⟩ a 1#usize rfl (by simp) (by simp) ca
    (by simpa using ea)
  exact ⟨out,by simpa only [ha,bind_ok,bind_tc_ok] using ho,co,eo⟩

#print axioms final_equality_outer
end AspisRefine
