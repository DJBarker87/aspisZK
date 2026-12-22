import Guard8
import HidingRankRefine

noncomputable section
namespace V2.Coupling.R3.Lower7
open Aeneas Aeneas.Std AspisV2Prover Sound Sound.RO ZK3 ZK3.Concrete ZK3.Honest
open ProverRefine2 ProverRefine4
open scoped Classical V2.Sound.Concrete
set_option autoImplicit false
set_option maxRecDepth 4096
set_option maxHeartbeats 400000
attribute [local irreducible] baseEntry Concrete.full Concrete.freeMap inactive Concrete.blocks

variable (p : Points)
private theorem adjustEq (r : ℕ) :
    adjust p r = fun i : Fin 119 => baseEntry p i.val r -
      if inactive r then baseEntry p i.val 1023 else 0 := by
  funext i
  unfold adjust
  split <;> rfl

theorem balanced : fullBalancedTraceRank p = Module.finrank M (span p) := by
  unfold fullBalancedTraceRank span
  apply congrArg (fun s : Set Obs => Module.finrank M (Submodule.span M s))
  ext y
  simp only [Set.mem_ofPred_eq]
  apply exists_congr
  intro r
  rw [adjustEq]

theorem allowedRank (c : Fin 27) : freeColTraceRank p c = Module.finrank M (allowed p c) := by
  unfold freeColTraceRank allowed
  apply congrArg (fun s : Set Obs => Module.finrank M (Submodule.span M s))
  ext y
  simp only [Set.mem_ofPred_eq]
  apply exists_congr
  intro r
  rw [adjustEq]

theorem rawRank : fullRawTraceRank p = Module.finrank M (unrestricted p) := by
  have e : {v : Obs | ∃ j < 1024, v = raw p j} = Set.range (fun j : Fin 1024 => raw p j.val) := by
    ext v
    constructor
    · rintro ⟨j,h,rfl⟩; exact ⟨⟨j,h⟩,rfl⟩
    · rintro ⟨j,rfl⟩; exact ⟨_,j.isLt,rfl⟩
  unfold unrestricted
  rw [← e]; rfl

theorem equality :
    fullBalancedTraceRank p = fullRawTraceRank p ↔ ¬indicator p := by
  rw [balanced,rawRank]
  constructor
  · intro eq flag
    have same := Submodule.eq_of_le_of_finrank_eq (subset p) eq
    apply (criterion p).mpr flag
    rw [same]
    exact Submodule.subset_span ⟨(1023 : Fin 1024),rfl⟩
  · intro h
    have inc : unrestricted p ≤ span p := by
      apply Submodule.span_le.mpr
      rintro _ ⟨j,rfl⟩
      exact rawMembership p h j
    rw [le_antisymm inc (subset p)]

def strict := Module.finrank M (observations p) = Module.finrank M (LinearMap.range (Concrete.full p))
theorem exactTest : strict p ↔ passes p ∧ ¬indicator p := by
  rw [strict,observations,trace_guard_iff_strict_trace,equality]
  simp only [allowedRank,balanced,passes]

theorem indicatorOrder (σ : Equiv.Perm (Fin 21)) : indicator (permute p σ) ↔ indicator p := by
  constructor
  · rintro ⟨f,h⟩
    exact ⟨f.comp (reorder σ).toLinearMap,fun j => by
      rw [LinearMap.comp_apply,LinearEquiv.coe_coe,← rawOrder]; exact h j⟩
  · rintro ⟨f,h⟩
    exact ⟨f.comp (reorder σ).symm.toLinearMap,fun j => by
      rw [LinearMap.comp_apply,rawOrder,LinearEquiv.coe_coe,LinearEquiv.symm_apply_apply]; exact h j⟩

theorem traceDecision (rev : U32ReverseBitsExactSpec)
    (zs : Fin 3 → F × F)
    (hz : ∀ k, zs k = ((1 - p.t k ^ 2) / (1 + p.t k ^ 2), 2 * p.t k / (1 + p.t k ^ 2)))
    (w : f5w24_weights.PointWeightsF5W24) (hw : PointWeightsInv p.x zs w)
    (qs : Slice U32) (len : qs.val.length = 21)
    (lt : ∀ j : Fin 21, (qs.val[j.val]'(by omega)).val < 2097152)
    (node : ∀ j : Fin 21,
      2 * (Trial.Domain.factored (qs.val[j.val]'(by omega)).val).1 ^ 2 - 1 = p.node j)
    (σ : Equiv.Perm (Fin 21)) :
    let r := f5w24_rank.trace_guard_w24 w qs 3#usize
    (r = .ok (.Err .Rejected) ∧ ¬ strict (permute p σ)) ∨
    (∃ y, r = .ok (.Ok y) ∧ (strict (permute p σ) ↔ ¬indicator p)) := by
  intro r
  rw [exactTest,(invariant p σ).1,indicatorOrder]
  rcases trace_guard_w24_refines rev p zs hz w hw qs len lt node with
    ⟨ok,b,c,run,_⟩ | ⟨⟨j,ltj⟩,rej⟩
  · have h : passes p := by simpa only [passes,allowedRank,balanced] using ok
    exact .inr ⟨_,run,and_iff_right h⟩
  · rw [allowedRank,balanced] at ltj
    exact .inl ⟨rej,fun h => ltj.ne (h.1 j)⟩

#print axioms balanced
#print axioms allowedRank
#print axioms rawRank
#print axioms equality
#print axioms exactTest
#print axioms indicatorOrder
#print axioms traceDecision
end V2.Coupling.R3.Lower7
