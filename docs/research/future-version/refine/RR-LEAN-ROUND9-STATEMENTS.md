# Round 9 full theorem statements

All results are model counting/free-tree results. No emitted source refinement or composed security closure is asserted. Full source binders and compiler-expanded statements follow.

## AspisRRGlobalCharge

```lean
import AspisRRCampaignAccounting

/-! Finite GLOBAL envelopes. Their inclusion/law for the adaptive simulator
is a source/probability join, not supplied by these counting results. -/
set_option autoImplicit false
noncomputable section
namespace AspisRR.GlobalCharge
open AspisRR.CampaignAccounting AspisV8R19.DuplexFrames

/-- At most one exceptional label value per query/target pair. The same
preimage event is charged globally, independently of candidate enumeration. -/
def hitEnvelope {Label : Type} [DecidableEq Label] (Q L : Nat)
    (hit : Fin L → Fin Q → Label) : Finset Label :=
  Finset.univ.biUnion fun i => Finset.univ.image (hit i)

theorem global_hit_card {Label : Type} [DecidableEq Label] (Q L : Nat)
    (hit : Fin L → Fin Q → Label) :
    (hitEnvelope Q L hit).card ≤ L * Q := by
  calc
    _ ≤ ∑ i : Fin L, (Finset.univ.image (hit i)).card := Finset.card_biUnion_le
    _ ≤ ∑ _i : Fin L, Q := Finset.sum_le_sum (fun i _ =>
      Finset.card_image_le.trans (by simp))
    _ = _ := by simp

theorem global_hit_fraction {Label : Type} [DecidableEq Label] [Fintype Label]
    (Q L : Nat) (hit : Fin L → Fin Q → Label) :
    ((hitEnvelope Q L hit).card : ℚ) / Fintype.card Label ≤
      (Q : ℚ) * L / Fintype.card Label := by
  apply div_le_div_of_nonneg_right _ (Nat.cast_nonneg _)
  have h := global_hit_card Q L hit
  exact_mod_cast (by simpa [Nat.mul_comm] using h)

/-- Three full 2^18-leaf forests for the published attempt. Internal rejected
attempts need the separate factor eight unless their contribution is erased. -/
def leafLabelsPerAttempt : Nat := 3 * 262144

theorem including_final_le_Q_H {Candidate : Type} [DecidableEq Candidate]
    (decode : Bytes → Option Candidate) (queries : List Bytes) (final : Candidate)
    (Q_H : Nat) (hq : queries.length ≤ Q_H) :
    (insert final (tested decode queries)).card ≤ Q_H + 1 :=
  (including_final_le decode queries final).trans (Nat.add_le_add_right hq 1)

/-- Coverage is summed over candidates; the global preimage and collision
charges appear once. This is arithmetic, not a game-event inclusion. -/
theorem coverage_plus_global (Q_H : Nat) (T : Nat) (coverage preimage collision : ℚ)
    (ht : T ≤ Q_H + 1) (hc : 0 ≤ coverage) :
    (T : ℚ) * coverage + preimage + collision ≤
      ((Q_H : ℚ) + 1) * coverage + preimage + collision := by
  have h : (T : ℚ) ≤ (Q_H : ℚ) + 1 := by exact_mod_cast ht
  have hm := mul_le_mul_of_nonneg_right h hc
  linarith only [hm]

#check @global_hit_card
#print axioms global_hit_card
#check @global_hit_fraction
#print axioms global_hit_fraction
#check @including_final_le_Q_H
#print axioms including_final_le_Q_H
#check @coverage_plus_global
#print axioms coverage_plus_global
end AspisRR.GlobalCharge
end
```

Compiler statement/axiom output:
```text
@global_hit_card : ∀ {Label : Type} [inst : DecidableEq Label] (Q L : ℕ) (hit : Fin L → Fin Q → Label),
  (hitEnvelope Q L hit).card ≤ L * Q
'AspisRR.GlobalCharge.global_hit_card' depends on axioms: [propext, Classical.choice, Quot.sound]
@global_hit_fraction : ∀ {Label : Type} [inst : DecidableEq Label] [inst_1 : Fintype Label] (Q L : ℕ)
  (hit : Fin L → Fin Q → Label), ↑(hitEnvelope Q L hit).card / ↑(Fintype.card Label) ≤ ↑Q * ↑L / ↑(Fintype.card Label)
'AspisRR.GlobalCharge.global_hit_fraction' depends on axioms: [propext, Classical.choice, Quot.sound]
@including_final_le_Q_H : ∀ {Candidate : Type} [inst : DecidableEq Candidate] (decode : Bytes → Option Candidate)
  (queries : List Bytes) (final : Candidate) (Q_H : ℕ),
  queries.length ≤ Q_H → (insert final (tested decode queries)).card ≤ Q_H + 1
'AspisRR.GlobalCharge.including_final_le_Q_H' depends on axioms: [propext, Classical.choice, Quot.sound]
coverage_plus_global : ∀ (Q_H T : ℕ) (coverage preimage collision : ℚ),
  T ≤ Q_H + 1 → 0 ≤ coverage → ↑T * coverage + preimage + collision ≤ (↑Q_H + 1) * coverage + preimage + collision
'AspisRR.GlobalCharge.coverage_plus_global' depends on axioms: [propext, Classical.choice, Quot.sound]
```
## AspisRRTreeUniqueness

```lean
import AspisRRGlobalCharge

/-! Perfect-tree root uniqueness, in a free input grammar. Applying this to
bytes requires the pinned leaf/parent framing and ghost-forest execution join.
No salt freshness or collision probability is postulated. -/
set_option autoImplicit false
namespace AspisRR.TreeUniqueness
inductive Input (Address Label : Type) where
  | leaf : Address → Input Address Label
  | parent : Label → Label → Input Address Label

inductive Tree (Address : Type) : Nat → Type where
  | leaf : Address → Tree Address 0
  | node {n : Nat} : Tree Address n → Tree Address n → Tree Address (n+1)

def root {Address Label : Type} (H : Input Address Label → Label) :
    {n : Nat} → Tree Address n → Label
  | _, .leaf a => H (.leaf a)
  | _, .node l r => H (.parent (root H l) (root H r))

def inputs {Address Label : Type} (H : Input Address Label → Label) :
    {n : Nat} → Tree Address n → List (Input Address Label)
  | _, .leaf a => [.leaf a]
  | _, .node l r => .parent (root H l) (root H r) :: (inputs H l ++ inputs H r)

def Collision {Address Label : Type} (H : Input Address Label → Label)
    (entries : List (Input Address Label)) : Prop :=
  ∃ a ∈ entries, ∃ b ∈ entries, a ≠ b ∧ H a = H b

/-- Only inputs in these TWO finite trees are charged. Equal roots identify
both trees or exhibit a distinct-input collision in that finite log. -/
theorem equal_root_or_collision {Address Label : Type}
    (H : Input Address Label → Label) {n : Nat} (a b : Tree Address n)
    (he : root H a = root H b) :
    a = b ∨ Collision H (inputs H a ++ inputs H b) := by
  classical
  induction a with
  | leaf x =>
    cases b with
    | leaf y =>
      by_cases h : x = y
      · exact Or.inl (by rw [h])
      · right
        exact ⟨.leaf x, by simp [inputs], .leaf y, by simp [inputs],
          (by intro e; cases e; exact h rfl), he⟩
  | node l r il ir =>
    cases b with
    | node l' r' =>
      by_cases hp : (Input.parent (root H l) (root H r) : Input Address Label) =
          Input.parent (root H l') (root H r')
      · have hl : root H l = root H l' := by injection hp
        have hr : root H r = root H r' := by injection hp
        rcases il l' hl with el | cl
        · rcases ir r' hr with er | cr
          · exact Or.inl (by rw [el, er])
          · right
            obtain ⟨x,hx,y,hy,hn,heq⟩ := cr
            exact ⟨x, by simp only [inputs, List.mem_append, List.mem_cons] at hx ⊢; tauto,
              y, by simp only [inputs, List.mem_append, List.mem_cons] at hy ⊢; tauto, hn, heq⟩
        · right
          obtain ⟨x,hx,y,hy,hn,heq⟩ := cl
          exact ⟨x, by simp only [inputs, List.mem_append, List.mem_cons] at hx ⊢; tauto,
            y, by simp only [inputs, List.mem_append, List.mem_cons] at hy ⊢; tauto, hn, heq⟩
      · right
        exact ⟨.parent (root H l) (root H r), by simp [inputs],
          .parent (root H l') (root H r'), by simp [inputs], hp, he⟩

/-- Salted grammar alone never guarantees fresh roots: reusing the complete
input tree reuses its root, for EVERY oracle, without needing a collision. -/
theorem repeated_tree_root {Address Label : Type}
    (H : Input Address Label → Label) {n : Nat} (a : Tree Address n) :
    root H a = root H a := Eq.refl _

/-- Accumulate all opened sets associated with a root over the whole history. -/
def accumulated {I Address Label Pos : Type} [DecidableEq Label] [DecidableEq Pos]
    (calls : Finset I) (H : Input Address Label → Label) {n : Nat}
    (trees : I → Tree Address n) (opened : I → Finset Pos) (r : Label) : Finset Pos :=
  (calls.filter (fun i => root H (trees i) = r)).biUnion opened

/-- Per-call bounds control the accumulated root unless there is a hash
collision OR two distinct calls used the identical complete input tree.
The latter case must be charged from the salt/label law, never deleted. -/
theorem accumulated_or_bad {I Address Label Pos : Type}
    [DecidableEq Label] [DecidableEq Pos]
    (calls : Finset I) (H : Input Address Label → Label) {n : Nat}
    (trees : I → Tree Address n) (opened : I → Finset Pos) (r : Label) (m : Nat)
    (perCall : ∀ i ∈ calls, (opened i).card ≤ m) :
    (accumulated calls H trees opened r).card ≤ m ∨
      (∃ i ∈ calls, ∃ j ∈ calls, Collision H (inputs H (trees i) ++ inputs H (trees j))) ∨
      ∃ i ∈ calls, ∃ j ∈ calls, i ≠ j ∧ trees i = trees j := by
  classical
  by_cases bad : (∃ i ∈ calls, ∃ j ∈ calls,
      Collision H (inputs H (trees i) ++ inputs H (trees j))) ∨
      ∃ i ∈ calls, ∃ j ∈ calls, i ≠ j ∧ trees i = trees j
  · exact Or.inr bad
  left
  let selected := calls.filter (fun i => root H (trees i) = r)
  by_cases empty : selected = ∅
  · change (selected.biUnion opened).card ≤ m
    simp [empty]
  obtain ⟨j,hj⟩ := Finset.nonempty_iff_ne_empty.mpr empty
  have hjc := (Finset.mem_filter.mp hj).1
  have sub : accumulated calls H trees opened r ⊆ opened j := by
    intro x hx
    obtain ⟨i,hi,hx⟩ := Finset.mem_biUnion.mp hx
    have hic := (Finset.mem_filter.mp hi).1
    have he : root H (trees i) = root H (trees j) :=
      (Finset.mem_filter.mp hi).2.trans (Finset.mem_filter.mp hj).2.symm
    have eqij : i = j := by
      by_contra hn
      rcases equal_root_or_collision H (trees i) (trees j) he with same | coll
      · exact bad (Or.inr ⟨i,hic,j,hjc,hn,same⟩)
      · exact bad (Or.inl ⟨i,hic,j,hjc,coll⟩)
    simpa [eqij] using hx
  exact (Finset.card_le_card sub).trans (perCall j hjc)

#check @accumulated_or_bad
#print axioms accumulated_or_bad
#check @equal_root_or_collision
#print axioms equal_root_or_collision
#check @repeated_tree_root
#print axioms repeated_tree_root
end AspisRR.TreeUniqueness
```

Compiler statement/axiom output:
```text
@accumulated_or_bad : ∀ {I Address Label Pos : Type} [inst : DecidableEq Label] [inst_1 : DecidableEq Pos]
  (calls : Finset I) (H : Input Address Label → Label) {n : ℕ} (trees : I → Tree Address n) (opened : I → Finset Pos)
  (r : Label) (m : ℕ),
  (∀ i ∈ calls, (opened i).card ≤ m) →
    (accumulated calls H trees opened r).card ≤ m ∨
      (∃ i ∈ calls, ∃ j ∈ calls, Collision H (inputs H (trees i) ++ inputs H (trees j))) ∨
        ∃ i ∈ calls, ∃ j ∈ calls, i ≠ j ∧ trees i = trees j
'AspisRR.TreeUniqueness.accumulated_or_bad' depends on axioms: [propext, Classical.choice, Quot.sound]
@equal_root_or_collision : ∀ {Address Label : Type} (H : Input Address Label → Label) {n : ℕ} (a b : Tree Address n),
  root H a = root H b → a = b ∨ Collision H (inputs H a ++ inputs H b)
'AspisRR.TreeUniqueness.equal_root_or_collision' depends on axioms: [propext, Classical.choice, Quot.sound]
@repeated_tree_root : ∀ {Address Label : Type} (H : Input Address Label → Label) {n : ℕ} (a : Tree Address n),
  root H a = root H a
'AspisRR.TreeUniqueness.repeated_tree_root' does not depend on any axioms
```
