import AspisPrivacyCertificate63_70cs

noncomputable section
namespace PTOP.AspisPrivacyCertificate62
open PTOP.ComposeFactor33P PTOP.ComposeWidths35P PTOP.ComposeSeparation36sP
open PTOP.AspisPrivacyCertificate56aP
open PVSim PVSim.Causal PVSim.Prelude
open AspisV8R19.DuplexFrames AspisV8R19.SourceDuplexStep
attribute [local instance] Classical.propDecidable Classical.decEq
set_option autoImplicit false
attribute [local irreducible] sourceHash35

/-- An ORIGINAL forest's bounded salt producer. Domain membership is
inherited from the original forest, with no additional source row. -/
structure SaltPoint70 {C D : Type} (H : Hash) (s : CallInputs21 C D) (store : Store) (domain : Set Bytes) where
  source : NativeForest36s H s store domain
  index : Nat
  indexBound : index < PModel.width 18 0

def saltPointAddress70 {C D : Type} {H : Hash} {s : CallInputs21 C D} {store : Store} {domain : Set Bytes}
    (p : SaltPoint70 H s store domain) : Bytes := forestSaltAddress35 p.source.forest p.index

theorem salt_point_shape70 {C D : Type} (H : Hash) (s : CallInputs21 C D) (store : Store)
    (domain : Set Bytes) (guard_added : sourcePublicCheck s.publicInput = true)
    (p : SaltPoint70 H s store domain) :
    Shape35 s.publicInput.pubBytes.length .salt (saltPointAddress70 p) := by
  exact extra_shape35 s.publicInput guard_added
    (.salt p.source.forest.binding p.source.forest.nonce p.source.forest.tag p.index p.source.forest.saltSeed) trivial

/-- Original source safety separates a salt answer from every other
byte kind. ADDED domain and shape attachments identify the other source read. -/
theorem salt_other_answer_ne70 {C D : Type} (s : CallInputs21 C D) (store : Store) (cut : CallResult21)
    (u : Fin 28427056 → State) (sigma : ↥(sourceShared35 s store) → State)
    (guard_added : sourcePublicCheck s.publicInput = true) (safe_added : ¬sourceBad35 s store cut u sigma)
    (p : SaltPoint70 (sourceHash35 s store cut u sigma) s store (sourceWhole35 s store cut u sigma))
    (b : Bytes) (domain_added : b ∈ sourceWhole35 s store cut u sigma)
    (kind : Kind35) (kind_added : kind ≠ .salt)
    (shape_added : Shape35 s.publicInput.pubBytes.length kind b) :
    sourceHash35 s store cut u sigma (saltPointAddress70 p) ≠ sourceHash35 s store cut u sigma b := by
  intro equal_added
  have addresses_added := source_injective35 s store cut u sigma guard_added safe_added domain_added
    (p.source.reads.1 p.index p.indexBound) equal_added.symm
  exact different_kinds35 _ (public_guard35 s.publicInput guard_added).1 _ _ _ _ shape_added
    (salt_point_shape70 _ s store _ guard_added p) kind_added addresses_added

/-- A salt answer can enter an original tree's designated window only at
its own leaf, in the same attempt and tree, with the same literal index. -/
theorem salt_forest_window_key70 {C D : Type} (s : CallInputs21 C D) (store : Store) (cut : CallResult21)
    (u : Fin 28427056 → State) (sigma : ↥(sourceShared35 s store) → State)
    (guard_added : sourcePublicCheck s.publicInput = true)
    (safe_added : ¬sourceBad35 s store cut u sigma)
    (p : SaltPoint70 (sourceHash35 s store cut u sigma) s store (sourceWhole35 s store cut u sigma))
    (q : ForestPoint36s (sourceHash35 s store cut u sigma) s store (sourceWhole35 s store cut u sigma))
    (window_added : sourceHash35 s store cut u sigma (saltPointAddress70 p) ∈
      windows56 s.publicInput.pubBytes.length (forestPointAddress36s q)) :
    p.source.source.attempt = q.source.source.attempt ∧ p.source.tree = q.source.tree ∧
      q.level = 0 ∧ p.index = q.index := by
  let H := sourceHash35 s store cut u sigma
  have operand_added := forest_operand70 s store cut u sigma guard_added q
  rw [operand_added.2,List.mem_singleton] at window_added
  cases level_added : q.level with
  | zero =>
    have inputs_added := source_injective35 s store cut u sigma guard_added safe_added
      (p.source.reads.1 p.index p.indexBound) operand_added.1 window_added
    have ib : p.index < 2^32 := by have := p.indexBound; simp only [PModel.width,Nat.sub_zero] at this; omega
    have jb : q.index < 2^32 := by
      have := q.indexBound; rw [level_added] at this; simp only [PModel.width,Nat.sub_zero] at this; omega
    have keys_added := salt_inputs35 _ _ _ _ _ _ _ _ p.index q.index ib jb
      (by simpa only [saltPointAddress70,forestSaltAddress35,forestOperandAddress70,level_added] using inputs_added)
    have attempt_added := source_entry_key36s H s store p.source.source q.source.source
      (p.source.nonce.symm.trans (keys_added.2.1.trans q.source.nonce))
    have tree_added := tree_tag_injective36s (p.source.tag.symm.trans (keys_added.2.2.1.trans q.source.tag))
    exact ⟨attempt_added,tree_added,rfl,keys_added.2.2.2.1⟩
  | succ l =>
    have lt : l < 18 := by have := q.levelBound; omega
    have ib : 2*q.index < PModel.width 18 l :=
      (child_bounds35 18 l q.index lt (by simpa only [level_added] using q.indexBound)).1
    let child : ForestPoint36s H s store (sourceWhole35 s store cut u sigma) := ⟨q.source,l,by omega,2*q.index,ib⟩
    have exclude_added := salt_other_answer_ne70 s store cut u sigma guard_added safe_added p
      (forestPointAddress36s child) (q.source.reads.2 l (by omega) (2*q.index) ib)
      (forestPointKind36s child) (forest_kind_ne_salt70 child) (forest_point_shape36s H s store _ child)
    exact False.elim (exclude_added (by
      simpa only [forestOperandAddress70,level_added,forestPointAddress36s,child] using window_added))

#print axioms salt_point_shape70
#print axioms salt_other_answer_ne70
#print axioms salt_forest_window_key70
end PTOP.AspisPrivacyCertificate62
