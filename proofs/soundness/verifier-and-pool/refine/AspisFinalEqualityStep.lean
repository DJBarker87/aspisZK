import AspisFinalRange
import AspisQM31MulRefine

namespace AspisRefine
open Aeneas Aeneas.Std AspisX1
open AspisV8R15.ExactTowerBase
open aspis_r1_cost_probe.verifier.candidate.one_tx

abbrev FinalEqTable := Array aspis_core.field.QM31 64#usize
abbrev FinalChallenges := Array aspis_core.field.QM31 6#usize

def finalEqAt (a : FinalEqTable) (j : Nat) : aspis_core.field.QM31 :=
  a.val.getD j aspis_core.field.QM31.ZERO

def finalChallengeAt (r : FinalChallenges) (j : Nat) : aspis_core.field.QM31 :=
  r.val.getD j aspis_core.field.QM31.ZERO

/-- One actual emitted table update. The bounds are the inner-loop domain;
the high write and low write have distinct addresses. -/
theorem final_equality_step (r : FinalChallenges) (a : FinalEqTable)
    (n b : Usize) (it : core.ops.range.Range Usize)
    (hn : 0 < n.val ∧ n.val ≤ 32) (hb : b.val < 6)
    (he : it.end = n) (hj : it.start.val < n.val)
    (ca : ∀ k : Fin 64, CanonQM31 (finalEqAt a k.val))
    (cr : CanonQM31 (finalChallengeAt r b.val)) :
    ∃ it' a', equality_tables_loop0_loop0.body r n b it a =
        Result.ok (ControlFlow.cont (it',a')) ∧
      it'.start.val = it.start.val+1 ∧ it'.end = n ∧
      (∀ k : Fin 64, CanonQM31 (finalEqAt a' k.val)) ∧
      ∀ k : Fin 64, absQM31 (finalEqAt a' k.val) =
        if k.val = it.start.val then
          absQM31 (finalEqAt a it.start.val) -
            absQM31 (finalEqAt a it.start.val) * absQM31 (finalChallengeAt r b.val)
        else if k.val = it.start.val+n.val then
          absQM31 (finalEqAt a it.start.val) * absQM31 (finalChallengeAt r b.val)
        else absQM31 (finalEqAt a k.val) := by
  obtain ⟨it',hit',hs',he'⟩ := Final.range_next_some it (by simpa [he] using hj)
  have hja : it.start.val < 64 := by omega
  obtain ⟨high,hh,ch,eh⟩ := qm31_mul_refines (finalEqAt a it.start.val)
    (finalChallengeAt r b.val) (ca ⟨_,hja⟩) cr
  obtain ⟨low,hl,cl,el⟩ := qm31_sub_refines (finalEqAt a it.start.val) high (ca ⟨_,hja⟩) ch
  let idx := Usize.wrapping_add it.start n
  have eidx : idx.val = it.start.val+n.val := by
    apply geometry_small_add
    omega
  have hib : idx.val < 64 := by omega
  have hne : idx.val ≠ it.start.val := by omega
  let a' := (a.set idx high).set it.start low
  have hrj : Array.index_usize a it.start = Result.ok (finalEqAt a it.start.val) := by
    simp [Array.index_usize,finalEqAt,List.getD,hja]
  have hrb : Array.index_usize r b = Result.ok (finalChallengeAt r b.val) := by
    simp [Array.index_usize,finalChallengeAt,List.getD,hb]
  have hu1 : Array.update a idx high = Result.ok (a.set idx high) := by
    simp [Array.update,Aeneas.Std.Array.set,hib]
  have hr2 : Array.index_usize (a.set idx high) it.start =
      Result.ok (finalEqAt a it.start.val) := by
    simp [Array.index_usize,finalEqAt,List.getD,hja,hne]
  have hu2 : Array.update (a.set idx high) it.start low = Result.ok a' := by
    simp [Array.update,Aeneas.Std.Array.set,a',hja]
  refine ⟨it',a',?_,hs',he'.trans he,?_,?_⟩
  · simp [equality_tables_loop0_loop0.body,hit',bind_tc_ok,hrj,hrb,hh,
      bind_lift,show Usize.wrapping_add it.start n = idx by rfl,hu1,hr2,hl,hu2]
  · intro k
    by_cases hk : k.val = it.start.val
    · simpa [finalEqAt,a',List.getD,hk,hja] using cl
    · by_cases hk1 : k.val = idx.val
      · simpa [finalEqAt,a',List.getD,hk,hk1,hib,hne,Ne.symm hne] using ch
      · simpa [finalEqAt,a',List.getD,hk,hk1,Ne.symm hk,Ne.symm hk1] using ca k
  · intro k
    by_cases hk : k.val = it.start.val
    · simp [hk,finalEqAt,a',List.getD,hja,el,eh]
    · by_cases hk1 : k.val = idx.val
      · simp [hk,hk1,← eidx,finalEqAt,a',List.getD,hib,eh,hne,Ne.symm hne,Ne.symm hk]
      · simp [hk,show k.val ≠ it.start.val+n.val by omega,
          finalEqAt,a',List.getD,hk1,Ne.symm hk,Ne.symm hk1]

#print axioms final_equality_step
end AspisRefine
