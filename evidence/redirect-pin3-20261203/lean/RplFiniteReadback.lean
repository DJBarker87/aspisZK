import RplFiniteStepLaws
import RplTaskReindexCore

/-! Exact readback for finiteTaskSwap. Address collisions and old-history hits
remain explicit off-bad conditions; target coherence is structural. -/
noncomputable section
open Classical
namespace ManySpend.Rpl
open PVSim.Prelude
open V1Close ManySpend.RplCoupling ManySpend.RplOrdered ManySpend.FiniteTree ManySpend.TraceFold
open HonestCall AspisV8R19.SourceDuplexStep AspisV8R19.DuplexFrames
set_option autoImplicit false
set_option maxHeartbeats 800000

variable (D : Finset Bytes) (C : Finset Slot) (blocked : Finset ↥D)
    (tasks : List Task) (targets : ∀ a ∈ tasks, a.target ∈ C)
    (cover : ∀ a ∈ tasks, ∀ tr : ↥C → State, taskAddress a (finiteSeed C tr) ∈ D)

/-- All full-reader coordinates outside the target set are unchanged. -/
theorem finiteTaskSwap_outside (t : FiniteTable D C) :
    AgreesOutside Task.target tasks
      (finiteSeed C (seedPart (finiteTaskSwap D C blocked tasks targets cover t)))
      (finiteSeed C (seedPart t)) := by
  have h := reverseApply_outside
    (fun a : {a // a ∈ tasks} => finiteTaskStep D C blocked a.val
      (targets a.val a.property) (cover a.val a.property))
    (fun a => a.val.target) (fun x => finiteSeed C (seedPart x))
    (fun a x c hc => finiteTaskStep_seed_other D C blocked a.val
      (targets a.val a.property) (cover a.val a.property) x c hc) tasks.attach t
  intro c hc
  exact h c (by simpa only [List.attach_map_val] using hc)

/-- Every original seed label is installed at its original full address. -/
theorem finiteTaskSwap_install (outside : Bytes → State) (t : FiniteTable D C)
    (ordered : Triangular Task.target taskAddress tasks)
    (unique : (tasks.map Task.target).Nodup)
    (distinct : (tasks.map (fun a => taskAddress a (finiteSeed C (seedPart t)))).Nodup)
    (fresh : ∀ a ∈ tasks, taskAddress a (finiteSeed C (seedPart t)) ∉ blocked.image Subtype.val) :
    ∀ a ∈ tasks,
      extendTable D outside (oraclePart (finiteTaskSwap D C blocked tasks targets cover t))
        (taskAddress a (finiteSeed C (seedPart t))) = finiteSeed C (seedPart t) a.target := by
  have ho : Triangular (fun a : {a // a ∈ tasks} => a.val.target)
      (fun a => taskAddress a.val) tasks.attach :=
    Triangular.reindex Task.target taskAddress Subtype.val tasks.attach
      (by simpa only [List.attach_map_val, List.attach_map_subtype_val] using ordered)
  have h := reverseApply_install
    (fun a : {a // a ∈ tasks} => finiteTaskStep D C blocked a.val
      (targets a.val a.property) (cover a.val a.property))
    (fun a => a.val.target) (fun a => taskAddress a.val)
    (fun x => finiteSeed C (seedPart x)) (fun x => extendTable D outside (oraclePart x))
    (fun q => q ∈ blocked.image Subtype.val)
    (fun a x c hc => finiteTaskStep_seed_other D C blocked a.val
      (targets a.val a.property) (cover a.val a.property) x c hc)
    (fun a x q hq => finiteTaskStep_oracle_other D C blocked a.val
      (targets a.val a.property) (cover a.val a.property) outside x q hq)
    (fun a x hf => finiteTaskStep_install D C blocked a.val
      (targets a.val a.property) (cover a.val a.property) outside x hf)
    tasks.attach t ho (by simpa only [List.attach_map_val, List.attach_map_subtype_val] using unique)
    (by simpa only [List.attach_map_val, List.attach_map_subtype_val] using distinct)
    (fun a _ => fresh a.val a.property)
  intro a ha
  exact h ⟨a,ha⟩ (List.mem_attach _ _)

/-- The program retains repeated shared-slot reads; only the coupling deduplicates. -/
theorem finiteTaskSwap_readTasks (outside : Bytes → State) (t : FiniteTable D C)
    (ordered : Triangular Task.target taskAddress tasks)
    (coherent : TargetCoherent tasks)
    (distinct : (tasks.dedup.map (fun a => taskAddress a (finiteSeed C (seedPart t)))).Nodup)
    (fresh : ∀ a ∈ tasks, taskAddress a (finiteSeed C (seedPart t)) ∉ blocked.image Subtype.val) :
    let m := finiteTaskSwap D C blocked tasks.dedup
      (fun a ha => targets a (List.mem_dedup.mp ha))
      (fun a ha => cover a (List.mem_dedup.mp ha)) t
    evalProgram (extendTable D outside (oraclePart m))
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
    exact finiteTaskSwap_install D C blocked tasks.dedup
      (fun a ha => targets a (List.mem_dedup.mp ha))
      (fun a ha => cover a (List.mem_dedup.mp ha)) outside t
      (ordered.sublist (List.dedup_sublist tasks)) unique distinct
      (fun a ha => fresh a (List.mem_dedup.mp ha)) a (List.mem_dedup.mpr ha)

end ManySpend.Rpl
end
#print axioms ManySpend.Rpl.finiteTaskSwap_outside
#print axioms ManySpend.Rpl.finiteTaskSwap_install
#print axioms ManySpend.Rpl.finiteTaskSwap_readTasks
