import AspisPrivacyCertificate63_70dj

noncomputable section
namespace PTOP.AspisPrivacyCertificate62
open PTOP.ComposeFactor33P PTOP.ComposeWidths35P PTOP.ComposeSeparation36sP
open PTOP.AspisPrivacyCertificate56aP
open PVSim PVSim.Causal PVSim.Prelude
open AspisV8R19.DuplexFrames AspisV8R19.SourceDuplexStep
attribute [local instance] Classical.propDecidable Classical.decEq
set_option autoImplicit false
attribute [local irreducible] sourceHash35

/-- A binding-shaped ORIGINAL source answer. All attachments are local
byte/domain facts, to be discharged from the actual head reads. -/
structure BindingPoint70 {C D : Type} (H : Hash) (s : CallInputs21 C D) (store : Store)
    (domain : Set Bytes) where
  address : Bytes
  kind : Kind35
  kind_added : kind = .precommit ∨ kind = .binding
  shape_added : Shape35 s.publicInput.pubBytes.length kind address
  domain_added : address ∈ domain

def bindingPointAddress70 {C D : Type} {H : Hash} {s : CallInputs21 C D} {store : Store} {domain : Set Bytes}
    (p : BindingPoint70 H s store domain) : Bytes := p.address

theorem binding_kind_ne70 {C D : Type} {H : Hash} {s : CallInputs21 C D} {store : Store} {domain : Set Bytes}
    (p : BindingPoint70 H s store domain) (kind : Kind35)
    (precommit_added : kind ≠ .precommit) (binding_added : kind ≠ .binding) : kind ≠ p.kind := by
  rcases p.kind_added with h | h
  · rwa [h]
  · rwa [h]

/-- Source safety separates a binding answer from all other byte kinds. -/
theorem binding_other_answer_ne70 {C D : Type} (s : CallInputs21 C D) (store : Store) (cut : CallResult21)
    (u : Fin 28423216 → State) (sigma : ↥(sourceShared35 s store) → State)
    (guard_added : sourcePublicCheck s.publicInput = true) (safe_added : ¬sourceBad35 s store cut u sigma)
    (p : BindingPoint70 (sourceHash35 s store cut u sigma) s store (sourceWhole35 s store cut u sigma))
    (b : Bytes) (domain_added : b ∈ sourceWhole35 s store cut u sigma)
    (kind : Kind35) (kind_added : kind ≠ p.kind)
    (shape_added : Shape35 s.publicInput.pubBytes.length kind b) :
    sourceHash35 s store cut u sigma (bindingPointAddress70 p) ≠ sourceHash35 s store cut u sigma b := by
  intro equal_added
  have addresses_added := source_injective35 s store cut u sigma guard_added safe_added domain_added
    p.domain_added equal_added.symm
  exact different_kinds35 _ (public_guard35 s.publicInput guard_added).1 _ _ _ _ shape_added
    p.shape_added kind_added addresses_added

/-- Symbolic zero-level operand address; no forest recurrence is reduced. -/
theorem forest_operand_zero_address70 {C D : Type} {H : Hash} {s : CallInputs21 C D}
    {store : Store} {domain : Set Bytes} (q : ForestPoint36s H s store domain)
    (level_added : q.level = 0) :
    forestOperandAddress70 q = forestSaltAddress35 q.source.forest q.index := by
  simp only [forestOperandAddress70,level_added]

/-- Symbolic successor-level operand address. -/
theorem forest_operand_succ_address70 {C D : Type} {H : Hash} {s : CallInputs21 C D}
    {store : Store} {domain : Set Bytes} (q : ForestPoint36s H s store domain)
    (l : Nat) (level_added : q.level = l+1) :
    forestOperandAddress70 q = forestAddress35 H q.source.forest l (2*q.index) := by
  simp only [forestOperandAddress70,level_added]

/-- An original forest's designated predecessor always has a nonbinding
kind: a salt or a tree digest. No binding answer can enter its window. -/
theorem binding_forest_not_window70 {C D : Type} (s : CallInputs21 C D) (store : Store) (cut : CallResult21)
    (u : Fin 28423216 → State) (sigma : ↥(sourceShared35 s store) → State)
    (guard_added : sourcePublicCheck s.publicInput = true) (safe_added : ¬sourceBad35 s store cut u sigma)
    (p : BindingPoint70 (sourceHash35 s store cut u sigma) s store (sourceWhole35 s store cut u sigma))
    (q : ForestPoint36s (sourceHash35 s store cut u sigma) s store (sourceWhole35 s store cut u sigma)) :
    sourceHash35 s store cut u sigma (bindingPointAddress70 p) ∉
      windows56 s.publicInput.pubBytes.length (forestPointAddress36s q) := by
  have operand_added := forest_operand70 s store cut u sigma guard_added q
  rw [operand_added.2,List.mem_singleton]
  cases level_added : q.level with
  | zero =>
    apply binding_other_answer_ne70 s store cut u sigma guard_added safe_added p _ operand_added.1 .salt
    · exact binding_kind_ne70 p .salt (by decide) (by decide)
    · rw [forest_operand_zero_address70 q level_added]
      exact extra_shape35 s.publicInput guard_added
        (.salt q.source.forest.binding q.source.forest.nonce q.source.forest.tag q.index q.source.forest.saltSeed) trivial
  | succ l =>
    have lt_added : l < 18 := by have := q.levelBound; omega
    have index_added := (child_bounds35 18 l q.index lt_added (by simpa only [level_added] using q.indexBound)).1
    let child : ForestPoint36s (sourceHash35 s store cut u sigma) s store (sourceWhole35 s store cut u sigma) :=
      ⟨q.source,l,by omega,2*q.index,index_added⟩
    apply binding_other_answer_ne70 s store cut u sigma guard_added safe_added p _ operand_added.1 (forestPointKind36s child)
    · apply binding_kind_ne70 p
      all_goals unfold forestPointKind36s; split_ifs <;> cases child.source.tree <;> decide
    · rw [forest_operand_succ_address70 q l level_added]
      exact forest_point_shape36s _ s store _ child

#print axioms forest_operand_zero_address70
#print axioms forest_operand_succ_address70
#print axioms binding_kind_ne70
#print axioms binding_other_answer_ne70
#print axioms binding_forest_not_window70
end PTOP.AspisPrivacyCertificate62
