import RplB2cObjects

/-! Sparse tree layout: no task writes an unopened coordinate. -/
noncomputable section
open Classical
set_option autoImplicit false
set_option maxHeartbeats 800000
namespace ManySpend.Rpl.B2c
open PVSim PVSim.Causal PVSim.Prelude
open PTOP.ComposeReplayX PTOP.ComposeReadback49cP PTOP.ComposeFactor33P
open V1Close
open AspisV8R19.DuplexFrames AspisV8R19.SourceDuplexStep
attribute [local irreducible] PModel.offset

theorem slot_zero (n k : Nat) :
    treeSlot 0 n k = (.prefixTranscript, PModel.offset treeHeightX n + k) := by
  simp [treeSlot, rootValueSlots, treeHeightX]

theorem slot_one (n k : Nat) :
    treeSlot 1 n k = (.prefixTranscript, (2*2^18+6) + PModel.offset treeHeightX n + k) := by
  simp [treeSlot, rootValueSlots, treeHeightX]

theorem slot_two (n k : Nat) :
    treeSlot 2 n k = (.opening, (10+2*2^18) + PModel.offset treeHeightX n + k) := by
  simp [treeSlot, rootValueSlots, treeHeightX]

theorem slot_injective (t u : Fin 3) (n m k j : Nat)
    (hn : n ≤ treeHeightX) (hm : m ≤ treeHeightX)
    (hk : k < PModel.width treeHeightX n) (hj : j < PModel.width treeHeightX m)
    (same : treeSlot t n k = treeSlot u m j) : t = u ∧ n = m ∧ k = j := by
  by_cases ht : t = u
  · subst u
    have hs := congrArg Prod.snd same
    dsimp only [treeSlot] at hs
    exact ⟨rfl, offset_inj49 treeHeightX n m k j hk hj (by omega)⟩
  · exfalso
    have hkn := offset_lt49 n k hn hk
    have hjm := offset_lt49 m j hm hj
    have cap := PTOP.ComposeSeparation36sP.height18_count36s
    fin_cases t <;> fin_cases u <;>
      simp [treeSlot, rootValueSlots, treeHeightX] at ht same <;> omega

theorem quotient_width (j n : Nat) (hn : n ≤ treeHeightX) (hj : j < 2^treeHeightX) :
    j / 2^n < PModel.width treeHeightX n := by
  unfold PModel.width
  rw [Nat.div_lt_iff_lt_mul (by positivity), ← pow_add, Nat.sub_add_cancel hn]
  exact hj

/-- A target comes from an opened position at the task's actual level. -/
theorem task_target (pub : PVSim.Causal.Publication) (task : Task) (ht : task ∈ treeTasks pub) :
    ∃ t n j, n < treeHeightX ∧ j ∈ positions pub t ∧ task.target = treeSlot t n (j/2^n) := by
  simp only [treeTasks, List.mem_append] at ht
  rcases ht with ht | ht
  · obtain ⟨q,hq,ht⟩ := List.mem_flatMap.mp ht
    obtain ⟨t,_,rfl⟩ := List.mem_map.mp ht
    exact ⟨t,0,(opening q t).position,by decide,List.mem_map.mpr ⟨q,hq,rfl⟩,by simp [Task.target]⟩
  · obtain ⟨l,hl,ht⟩ := List.mem_flatMap.mp ht
    obtain ⟨q,hq,ht⟩ := List.mem_flatMap.mp ht
    obtain ⟨t,_,rfl⟩ := List.mem_map.mp ht
    exact ⟨t,l+1,(opening q t).position,by have := List.mem_range.mp hl; change l+1 < 18; change l < 17 at this; omega,
      List.mem_map.mpr ⟨q,hq,rfl⟩,rfl⟩

theorem unopened_slot_unwritten (pub : PVSim.Causal.Publication)
    (bounded : ∀ t j, j ∈ positions pub t → j < 2^treeHeightX)
    (t : Fin 3) (n j : Nat) (hn : n < treeHeightX) (hj : j ∈ positions pub t)
    (empty : occupied (positions pub t) n (sibling (j / 2^n)) = false) :
    ∀ task ∈ treeTasks pub, task.target ≠ treeSlot t n (sibling (j / 2^n)) := by
  intro task ht same
  obtain ⟨u,m,i,hm,hi,hslot⟩ := task_target pub task ht
  have hs := slot_injective u t m n (i/2^m) (sibling (j/2^n)) (Nat.le_of_lt hm)
    (Nat.le_of_lt hn) (quotient_width i m (Nat.le_of_lt hm) (bounded u i hi))
    (sib_lt49 j n hn (bounded t j hj)) (hslot.symm.trans same)
  obtain ⟨rfl,rfl,eq⟩ := hs
  have yes : occupied (positions pub u) m (sibling (j/2^m)) = true := by
    simp only [occupied, decide_eq_true_eq]
    exact ⟨i,hi,eq⟩
  rw [empty] at yes
  cases yes

theorem provider_frontier (K : Bytes → State)
    (before : TreeReader) (pub : PVSim.Causal.Publication) (t : Fin 3)
    (nonempty : positions pub t ≠ [])
    (bounded : ∀ u j, j ∈ positions pub u → j < 2^treeHeightX) :
    let after := (execute K (treeTasks pub) before).1
    AspisRR.BlitzB2cW3.ProviderFrontier (subtree after pub t 0) (subtree after pub t 1)
      (initialTargets before pub t) := by
  apply provider_frontier_of_slot_separation K before pub t nonempty (bounded t)
  intro n hn j hj empty
  exact unopened_slot_unwritten pub bounded t n j hn hj empty

#print axioms slot_injective
#print axioms task_target
#print axioms unopened_slot_unwritten
#print axioms provider_frontier
end ManySpend.Rpl.B2c
