import RplB2cSlots

/-! Read receipts retain their addresses after the remaining levels run.
The ordered-list proof is adapted from RplTreeOrder at 5b39030a272;
slot and coordinate cores from RplSlotStability at 421150c37a2.
No source outside this commit is imported. -/
noncomputable section
open Classical
set_option autoImplicit false
set_option maxHeartbeats 800000
namespace ManySpend.Rpl.B2c
open PVSim PVSim.Causal PVSim.Prelude V1Close PTOP.ComposeReplayX
open AspisV8R19.DuplexFrames AspisV8R19.SourceDuplexStep

def dependencies : Task → List Slot
  | .leaf _ _ _ _ => []
  | .node _ l r => [l,r]

def Ordered : List Task → Prop
  | [] => True
  | a :: rest => (∀ c ∈ dependencies a, ∀ b ∈ a :: rest, b.target ≠ c) ∧ Ordered rest

theorem address_congr (a : Task) (tr tr' : TreeReader)
    (eq : ∀ c ∈ dependencies a, tr c.1 c.2 = tr' c.1 c.2) :
    a.address tr = a.address tr' := by
  cases a with
  | leaf => rfl
  | node s l r =>
    exact congrArg₂ AspisRR.Fixed.nodeAddress (eq l (by simp [dependencies]))
      (eq r (by simp [dependencies]))

theorem child_width (height level pos : Nat) (hl : 0 < level) (hh : level ≤ height)
    (hp : pos < PModel.width height level) :
    2*pos < PModel.width height (level-1) ∧ 2*pos+1 < PModel.width height (level-1) := by
  have hw : PModel.width height (level-1) = 2 * PModel.width height level := by
    unfold PModel.width
    have hs : height - (level-1) = (height-level)+1 := by omega
    rw [hs, pow_succ, Nat.mul_comm]
  rw [hw]
  omega

theorem ordered_append (left right : List Task) (hl : Ordered left) (hr : Ordered right)
    (apart : ∀ a ∈ left, ∀ c ∈ dependencies a, ∀ b ∈ right, b.target ≠ c) :
    Ordered (left ++ right) := by
  induction left with
  | nil => exact hr
  | cons a rest ih =>
    refine ⟨?_, ih hl.2 (fun b hb => apart b (by simp [hb]))⟩
    intro c hc b hb
    change b ∈ (a :: rest) ++ right at hb
    rcases List.mem_append.mp hb with hb | hb
    · exact hl.1 c hc b hb
    · exact apart a (by simp) c hc b hb

theorem ordered_of_apart (tasks : List Task)
    (apart : ∀ a ∈ tasks, ∀ c ∈ dependencies a, ∀ b ∈ tasks, b.target ≠ c) : Ordered tasks := by
  induction tasks with
  | nil => trivial
  | cons a rest ih =>
    exact ⟨fun c hc b hb => apart a (by simp) c hc b hb,
      ih (fun b hb c hc d hd => apart b (by simp [hb]) c hc d (by simp [hd]))⟩

theorem leaf_dependencies (pub : PVSim.Causal.Publication) (a : Task) (ha : a ∈ leafTasks pub) :
    dependencies a = [] := by
  obtain ⟨q,hq,ha⟩ := List.mem_flatMap.mp ha
  obtain ⟨t,ht,rfl⟩ := List.mem_map.mp ha
  rfl

theorem level_apart (pub : PVSim.Causal.Publication)
    (bounded : ∀ t j, j ∈ positions pub t → j < 2^treeHeightX)
    (l k : Nat) (hl : 0 < l) (hlk : l ≤ k) (hk : k < treeHeightX)
    (a : Task) (ha : a ∈ levelTasks pub l) (c : Slot) (hc : c ∈ dependencies a)
    (b : Task) (hb : b ∈ levelTasks pub k) : b.target ≠ c := by
  obtain ⟨qa,hqa,ha⟩ := List.mem_flatMap.mp ha
  obtain ⟨ta,hta,rfl⟩ := List.mem_map.mp ha
  obtain ⟨qb,hqb,hb⟩ := List.mem_flatMap.mp hb
  obtain ⟨tb,htb,rfl⟩ := List.mem_map.mp hb
  have hpa := quotient_width (opening qa ta).position l (by omega)
    (bounded ta _ (List.mem_map.mpr ⟨qa,hqa,rfl⟩))
  have hpb := quotient_width (opening qb tb).position k (by omega)
    (bounded tb _ (List.mem_map.mpr ⟨qb,hqb,rfl⟩))
  have hchild := child_width treeHeightX l ((opening qa ta).position / 2^l) hl (by omega) hpa
  simp only [dependencies, List.mem_cons, List.mem_nil_iff, or_false] at hc
  rcases hc with rfl | rfl
  · intro heq
    have eq := (slot_injective tb ta k (l-1) _ _ (by omega) (by omega) hpb hchild.1 heq).2.1
    omega
  · intro heq
    have eq := (slot_injective tb ta k (l-1) _ _ (by omega) (by omega) hpb hchild.2 heq).2.1
    omega

theorem prefix_ordered (pub : PVSim.Causal.Publication)
    (bounded : ∀ t j, j ∈ positions pub t → j < 2^treeHeightX) (n : Nat) (hn : n < treeHeightX) :
    Ordered (leafTasks pub ++ (List.range n).flatMap (fun l => levelTasks pub (l+1))) := by
  induction n with
  | zero =>
    simp only [List.range_zero, List.flatMap_nil, List.append_nil]
    apply ordered_of_apart
    intro a ha c hc
    rw [leaf_dependencies pub a ha] at hc
    contradiction
  | succ n ih =>
    rw [List.range_succ, List.flatMap_append]
    simp only [List.flatMap_cons, List.flatMap_nil, List.append_nil]
    rw [← List.append_assoc]
    apply ordered_append _ _ (ih (by omega))
      (ordered_of_apart _ (level_apart pub bounded (n+1) (n+1) (by omega) le_rfl (by omega)))
    intro a ha c hc b hb
    rcases List.mem_append.mp ha with ha | ha
    · rw [leaf_dependencies pub a ha] at hc
      contradiction
    · obtain ⟨l,hl,ha⟩ := List.mem_flatMap.mp ha
      have hl' := List.mem_range.mp hl
      exact level_apart pub bounded (l+1) (n+1) (by omega) (by omega) (by omega) a ha c hc b hb

theorem treeTasks_ordered (pub : PVSim.Causal.Publication)
    (bounded : ∀ t j, j ∈ positions pub t → j < 2^treeHeightX) : Ordered (treeTasks pub) := by
  apply prefix_ordered pub bounded (treeHeightX-1)
  unfold treeHeightX
  omega

/-- No read address is recomputed for the log: this proves it equals its
expression in the final reader, using child-before-parent execution. -/
theorem receipt_final_address (K : Bytes → State) (tasks : List Task) (ordered : Ordered tasks)
    (before : TreeReader) : ∀ e ∈ (execute K tasks before).2,
    e.2.1 = e.1.address (execute K tasks before).1 := by
  induction tasks generalizing before with
  | nil => intro e he; cases he
  | cons a rest ih =>
    intro e he
    rcases List.mem_cons.mp he with rfl | he
    · apply Eq.symm
      apply address_congr
      intro c hc
      exact execute_untouched K (a::rest) before c (ordered.1 c hc)
    · exact ih ordered.2 _ e he

#print axioms address_congr
#print axioms child_width
#print axioms treeTasks_ordered
#print axioms receipt_final_address
end ManySpend.Rpl.B2c
