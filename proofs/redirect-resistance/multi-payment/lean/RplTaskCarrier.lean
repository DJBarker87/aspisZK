import RplSelectedCoherence

/-! Every target of the actual tree reader is a coordinate of the existing
finite PublicTR domain. No uniform law on Bytes or Slot is introduced. -/
noncomputable section
open Classical
namespace ManySpend.Rpl
open V1Close ManySpend.SimFresh
open PTOP PTOP.ProtocolRecords PTOP.LateRowsPivot PTOP.ComposeReadback50P
open PTOP.ComposeArithmetic22P PTOP.ComposeReplayX PTOP.ComposeFactor33P
open PVSim PVSim.Causal PVSim.Prelude AspisV8R19.SourceDuplexStep
set_option autoImplicit false
set_option maxHeartbeats 800000
attribute [local irreducible] PModel.offset

/-- A symbolic membership proof for one recurrence entry. -/
theorem parentSlots_mem_at (b : Block33) (base level pos n j : Nat) (hj : j < n) :
    (b, base + PModel.offset treeHeightX (level+j+1) + pos / 2^(j+1)) ∈
      parentSlots b base level pos n := by
  induction n generalizing level pos j with
  | zero => omega
  | succ n ih =>
    cases j with
    | zero =>
      simp only [Nat.add_zero, zero_add, pow_one, parentSlots, List.mem_cons]
      exact Or.inl trivial
    | succ j =>
      have hm := ih (level+1) (pos/2) j (by omega)
      have hd : pos/2/2^(j+1) = pos/2^(j+1+1) := by
        rw [Nat.div_div_eq_div_mul, pow_succ]
        congr 1
        exact Nat.mul_comm _ _
      rw [hd, show level+1+j+1 = level+(j+1)+1 by omega] at hm
      exact List.mem_cons_of_mem _ hm

/-- Parent slots in every query's replay are in the finite seed domain. -/
theorem query_parent_mem (qs : List Nat) (i : Fin 22) (t : Fin 3) (j : Nat)
    (hj : j < treeHeightX) :
    treeSlot t (j+1) ((if t = 2 then qs.getD i.val 0 / 4 else qs.getD i.val 0) / 2^(j+1)) ∈
      fullPublicationSlots qs := by
  apply List.mem_append_right
  apply List.mem_append_left
  apply List.mem_flatten.mpr
  refine ⟨_, List.mem_ofFn.mpr ⟨i,rfl⟩, ?_⟩
  fin_cases t
  · have h := parentSlots_mem_at .prefixTranscript 0 0 (qs.getD i.val 0) treeHeightX j hj
    apply List.mem_append_left
    apply List.mem_append_left
    simpa [treeSlot, rootValueSlots, treeHeightX] using h
  · have h := parentSlots_mem_at .prefixTranscript (2*2^18+6) 0 (qs.getD i.val 0) treeHeightX j hj
    apply List.mem_append_left
    apply List.mem_append_right
    simpa [treeSlot, rootValueSlots, treeHeightX, Nat.add_assoc] using h
  · have h := parentSlots_mem_at .opening (10+2*2^18) 0 (qs.getD i.val 0/4) treeHeightX j hj
    apply List.mem_append_right
    simpa [treeSlot, rootValueSlots, treeHeightX, Nat.add_assoc] using h

section Publication
variable {F E : Type} [Field F] [Field E]
    (g : PTOP.SpecAttempt.Public F E (SemanticChallenges22 F) 10 64 22)
    (rep : _root_.Equiv Q4 F) (ext : _root_.Equiv E5 E)
    (qs : List Nat) (tr : TreeReader) (D : Full F E 10 64 22)

/-- Leaf digests already belong to the publication value footprint. -/
theorem leafTasks_target_mem (a : Task)
    (ha : a ∈ leafTasks (pubOf50 g rep ext qs tr D)) :
    a.target ∈ fullPublicationSlots qs := by
  obtain ⟨q,hq,ha⟩ := List.mem_flatMap.mp ha
  obtain ⟨i,rfl⟩ := List.mem_ofFn.mp hq
  obtain ⟨t,ht,rfl⟩ := List.mem_map.mp ha
  fin_cases t
  · have h := query_slot qs i _ (mem_q1 _ _ (mem_path_head .prefixTranscript 0 (qs.getD i.val 0)))
    simpa [Task.target, opening, treeSlot, rootValueSlots, treeHeightX, PModel.offset] using h
  · have h := query_slot qs i _ (mem_q2 _ _ (mem_path_head .prefixTranscript (2*2^18+6) (qs.getD i.val 0)))
    simpa [Task.target, opening, treeSlot, rootValueSlots, treeHeightX, PModel.offset] using h
  · have h := query_slot qs i _ (mem_q3 _ _ (mem_path_head .opening (10+2*2^18) (qs.getD i.val 0/4)))
    simpa [Task.target, opening, treeSlot, rootValueSlots, treeHeightX, PModel.offset] using h

/-- Every swap target has a finite coordinate of the original tree seed. -/
theorem treeTasks_target_mem (a : Task)
    (ha : a ∈ treeTasks (pubOf50 g rep ext qs tr D)) :
    a.target ∈ publicTRPositions qs := by
  apply List.mem_toFinset.mpr
  rcases List.mem_append.mp ha with ha | ha
  · exact leafTasks_target_mem g rep ext qs tr D a ha
  · obtain ⟨j,hj,ha⟩ := List.mem_flatMap.mp ha
    obtain ⟨q,hq,ha⟩ := List.mem_flatMap.mp ha
    obtain ⟨i,rfl⟩ := List.mem_ofFn.mp hq
    obtain ⟨t,ht,rfl⟩ := List.mem_map.mp ha
    have h := query_parent_mem qs i t j (by have := List.mem_range.mp hj; omega)
    fin_cases t <;> simpa [Task.target, opening] using h

end Publication
end ManySpend.Rpl
end
#print axioms ManySpend.Rpl.parentSlots_mem_at
#print axioms ManySpend.Rpl.query_parent_mem
#print axioms ManySpend.Rpl.leafTasks_target_mem
#print axioms ManySpend.Rpl.treeTasks_target_mem
