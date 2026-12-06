import AspisFinalPairCapture
import AspisGeometryValue
import AspisFinalQueryExtension

set_option maxHeartbeats 600000
namespace AspisRefine
open Aeneas Aeneas.Std AspisX1 AspisV8R15.ExactTowerBase
open aspis_r1_cost_probe.verifier.candidate.one_tx

noncomputable def finalPairFactor (r s : QM31Exact) (n : M31Exact) : QM31Exact :=
  (1+r*algebraMap M31Exact QM31Exact (n-1))*
    (1+s*algebraMap M31Exact QM31Exact ((2*n^2-1)-1))

/-- Expanded symbolic source step, without unfolding any recurrence term. -/
theorem final_line_expanded (x : aspis_core.field.M31) (hx : CanonM31 x) :
    ∃ s d z, aspis_core.field.M31.mul x x = Result.ok s ∧
      aspis_core.field.M31.double s = Result.ok d ∧
      aspis_core.field.M31.sub d aspis_core.field.M31.ONE = Result.ok z ∧
      CanonM31 z ∧ absM31 z = 2*absM31 x^2-1 := by
  obtain ⟨s,hs,cs,es⟩ := m31_mul_refines x x hx hx
  obtain ⟨d,hd,cd,ed⟩ := m31_double_refines s cs
  obtain ⟨z,hz,cz,ez⟩ := m31_sub_refines d _ cd m31_one_canon
  refine ⟨s,d,z,hs,hd,hz,cz,?_⟩
  rw [ez,ed,es,absM31_one]
  ring

/-- One actual pair-expansion iteration. The last iteration advances the
node once, while the first two advance twice; the overwritten q=0 product
is reflected exactly. Capture invariants are proved by final_pair_capture. -/
theorem final_pair_step (r : FinalChallenges) (pairs : PairTable)
    (it : core.ops.range.Range Usize) (node : aspis_core.field.M31) (product : aspis_core.field.QM31)
    (he : it.end = 3#usize) (hq : it.start.val < 3)
    (cr : ∀ k : Fin 6, CanonQM31 (finalChallengeAt r k.val))
    (capture : ∀ q : Fin 3, finalPairRow r q.val (pairs.val[q.val]'(by simp)))
    (cn : CanonM31 node) (cp : CanonQM31 product) :
    ∃ it' node' product', query_weight_mle_pairs_loop0_loop0.body pairs it node product =
        Result.ok (ControlFlow.cont (it',node',product')) ∧
      it'.start.val = it.start.val+1 ∧ it'.end = 3#usize ∧
      CanonM31 node' ∧ CanonQM31 product' ∧
      absM31 node' = (if it.start.val < 2 then 2*(2*absM31 node^2-1)^2-1 else 2*absM31 node^2-1) ∧
      absQM31 product' = (if it.start.val = 0 then
        finalPairFactor (absQM31 (finalChallengeAt r (2*it.start.val)))
          (absQM31 (finalChallengeAt r (2*it.start.val+1))) (absM31 node)
        else absQM31 product * finalPairFactor (absQM31 (finalChallengeAt r (2*it.start.val)))
          (absQM31 (finalChallengeAt r (2*it.start.val+1))) (absM31 node)) := by
  obtain ⟨it',hi,hs,he'⟩ := Final.range_next_some it (by simpa [he] using hq)
  obtain ⟨xy,cxy,exy,erow⟩ := capture ⟨it.start.val,hq⟩
  let x := finalChallengeAt r (2*it.start.val)
  let y := finalChallengeAt r (2*it.start.val+1)
  have cx : CanonQM31 x := cr ⟨_,by omega⟩
  have cy : CanonQM31 y := cr ⟨_,by omega⟩
  have hrow : Array.index_usize pairs it.start =
      Result.ok (Array.make 3#usize [finalPairLimbs x,finalPairLimbs y,finalPairLimbs xy]) := by
    simpa [Array.index_usize,hq,x,y] using congrArg Result.ok erow
  obtain ⟨a0,ha0,ca0,ea0⟩ := m31_sub_refines node _ cn m31_one_canon
  obtain ⟨s0,d0,n1,hs0,hd0,hn1,cn1,en1⟩ := final_line_expanded node cn
  obtain ⟨a1,ha1,ca1,ea1⟩ := m31_sub_refines n1 _ cn1 m31_one_canon
  obtain ⟨s1,d1,n2,hs1,hd1,hn2,cn2,en2⟩ := final_line_expanded n1 cn1
  obtain ⟨ab,hab,cab,eab⟩ := m31_mul_refines a0 a1 ca0 ca1
  obtain ⟨factor,hfactor,cf,ef⟩ := final_pair_factor_raw_refines x y xy a0 a1 ab cx cy cxy ca0 ca1 cab
  have epair : absQM31 factor = finalPairFactor (absQM31 x) (absQM31 y) (absM31 node) := by
    rw [ef,eab,exy,ea0,ea1,en1,absM31_one]
    simp only [map_mul]
    unfold finalPairFactor
    ring
  obtain ⟨prod,hprod,cprod,eprod⟩ := qm31_mul_refines product factor cp cf
  let node' := if it.start.val < 2 then n2 else n1
  let product' := if it.start.val = 0 then factor else prod
  have hfactor' := hfactor
  simp only [finalPairFactorRaw,finalPairWord,final_u64_zero_add,x,y] at hfactor'
  refine ⟨it',node',product',?_,hs,he'.trans he,?_,?_,?_,?_⟩
  · simp only [Array.index_usize] at hrow
    have hzval : it.start.val = 0 ↔ it.start = 0#usize := by
      constructor
      · intro h; apply UScalar.val_eq_imp; exact h
      · intro h; rw [h]; rfl
    by_cases hl : it.start.val ≤ 1 <;> by_cases hz : it.start = 0#usize
    all_goals try (have hzero : it.start.val = 0 := hzval.mpr hz; omega)
    all_goals simp [hz] at erow hfactor'
    all_goals simp [query_weight_mle_pairs_loop0_loop0.body,hi,ha0,hs0,hd0,hn1,ha1,
      hs1,hd1,hn2,hab,hrow,hq,erow,Array.index_usize,hfactor',hprod,node',product',bind_lift,hl,hz,hzval]
  · dsimp only [node']; split_ifs <;> assumption
  · dsimp only [product']; split_ifs <;> assumption
  · simp only [node']; split_ifs <;> simp [en2,en1]
  · simp only [product']; split_ifs <;> simp [epair,eprod,x,y]

#print axioms final_line_expanded
#print axioms final_pair_step
end AspisRefine
