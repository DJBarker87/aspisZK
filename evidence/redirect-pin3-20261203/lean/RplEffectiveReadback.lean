import RplFiniteReadback
import RplCallBlocked
import RplOracleStateLaws

/-! Readback on the call-time EFFECTIVE oracle. Freshness against installed
patches is derived from the finite blocked set, rather than ignored. -/
noncomputable section
open Classical
namespace ManySpend.Rpl
open V1Close ManySpend.RplCoupling ManySpend.RplOrdered ManySpend.FiniteTree ManySpend.TraceFold
open HonestCall HonestCall.Rev2 HonestCall.RevPublic
open PVSim.Prelude AspisV8R19.SourceDuplexStep AspisV8R19.DuplexFrames
set_option autoImplicit false
set_option maxHeartbeats 800000

theorem finiteTaskSwap_readTasks_effective
    (D : Finset Bytes) (C : Finset Slot) (blocked : Finset ↥D)
    (tasks : List Task) (targets : ∀ a ∈ tasks, a.target ∈ C)
    (cover : ∀ a ∈ tasks, ∀ tr : ↥C → State, taskAddress a (finiteSeed C tr) ∈ D)
    (outside : Bytes → State) (s : OracleState Bytes State)
    (patchCover : ∀ q : ↥D, ∀ b owner, (q.val,b,owner) ∈ s.patches → q ∈ blocked)
    (t : FiniteTable D C) (ordered : Triangular Task.target taskAddress tasks)
    (coherent : TargetCoherent tasks)
    (distinct : (tasks.dedup.map (fun a => taskAddress a (finiteSeed C (seedPart t)))).Nodup)
    (fresh : ∀ a ∈ tasks, taskAddress a (finiteSeed C (seedPart t)) ∉ blocked.image Subtype.val) :
    let m := finiteTaskSwap D C blocked tasks.dedup
      (fun a ha => targets a (List.mem_dedup.mp ha))
      (fun a ha => cover a (List.mem_dedup.mp ha)) t
    evalProgram (effective s.patches (extendTable D outside (oraclePart m)))
      (readTasks tasks (curryReader (finiteSeed C (seedPart m)))) =
        curryReader (finiteSeed C (seedPart t)) := by
  have unique : (tasks.dedup.map Task.target).Nodup := by
    apply (List.nodup_map_iff_inj_on (List.nodup_dedup tasks)).2
    intro a ha b hb heq
    exact coherent a (List.mem_dedup.mp ha) b (List.mem_dedup.mp hb) heq
  apply readTasks_reconstruct _ tasks _ _ ordered
  · have ho := finiteTaskSwap_outside D C blocked tasks.dedup
      (fun a ha => targets a (List.mem_dedup.mp ha))
      (fun a ha => cover a (List.mem_dedup.mp ha)) t
    intro c hc
    exact ho c (fun hm => hc (by
      obtain ⟨a,ha,heq⟩ := List.mem_map.mp hm
      exact List.mem_map.mpr ⟨a,List.mem_dedup.mp ha,heq⟩))
  · intro a ha
    have hp : findPatch s.patches (taskAddress a (finiteSeed C (seedPart t))) = none := by
      apply (patch_none s.patches _).mpr
      rintro ⟨q,b,owner⟩ hz heq
      dsimp only at heq
      subst q
      exact fresh a ha (Finset.mem_image.mpr
        ⟨⟨_,cover a ha (seedPart t)⟩, patchCover _ b owner hz, rfl⟩)
    simp only [effective,hp]
    exact finiteTaskSwap_install D C blocked tasks.dedup
      (fun a ha => targets a (List.mem_dedup.mp ha))
      (fun a ha => cover a (List.mem_dedup.mp ha)) outside t
      (ordered.sublist (List.dedup_sublist tasks)) unique distinct
      (fun a ha => fresh a (List.mem_dedup.mp ha)) a (List.mem_dedup.mpr ha)

end ManySpend.Rpl
end
#print axioms ManySpend.Rpl.finiteTaskSwap_readTasks_effective
