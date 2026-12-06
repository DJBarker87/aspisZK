import AspisPrivacyCertificate63_70r

noncomputable section
namespace PTOP.AspisPrivacyCertificate62
open PTOP.ComposeTerminal31P PTOP.ComposeFactor33P PTOP.ComposeFactor38P
open PTOP.ComposeWidths35P PTOP.ComposeSeparation36sP PTOP.ComposeCollision30P
open PTOP.AspisPrivacyCertificate56aP
open PVSim PVSim.Causal PVSim.Prelude
open AspisV8R19.DuplexFrames AspisV8R19.SourceDuplexStep
attribute [local instance] Classical.propDecidable Classical.decEq
set_option autoImplicit false
attribute [local irreducible] sourceHash35

/-- A tree digest cannot be a salt answer off the original charged event.
The pure kind distinction is retained here without inspecting tree numerals. -/
theorem forest_kind_ne_salt70 {C D : Type} {H : Hash} {s : CallInputs21 C D}
    {store : Store} {domain : Set Bytes} (p : ForestPoint36s H s store domain) :
    forestPointKind36s p ≠ .salt := by
  unfold forestPointKind36s
  split_ifs <;> cases p.source.tree <;> decide

/-- Reverse tree use on the original source-safe run: if a tree digest is
any tree read's designated operand, that read is its UNIQUE parent, in the
same attempt/tree, and the digest is the left child. ADDED facts are original
public validity, source-event safety and the literal operand membership.
No output closure or stability hypothesis is introduced. -/
theorem forest_window_key70 {C D : Type} (s : CallInputs21 C D) (store : Store) (cut : CallResult21)
    (u : Fin 28423216 → State) (sigma : ↥(sourceShared35 s store) → State)
    (guard_added : sourcePublicCheck s.publicInput = true)
    (safe_added : ¬sourceBad35 s store cut u sigma)
    (p q : ForestPoint36s (sourceHash35 s store cut u sigma) s store (sourceWhole35 s store cut u sigma))
    (window_added : sourceHash35 s store cut u sigma (forestPointAddress36s p) ∈
      windows56 s.publicInput.pubBytes.length (forestPointAddress36s q)) :
    p.source.source.attempt = q.source.source.attempt ∧ p.source.tree = q.source.tree ∧
      q.level = p.level+1 ∧ p.index = 2*q.index := by
  let H := sourceHash35 s store cut u sigma
  have operand_added := forest_operand70 s store cut u sigma guard_added q
  rw [operand_added.2,List.mem_singleton] at window_added
  have injective_added := source_injective35 s store cut u sigma guard_added safe_added
  cases level_added : q.level with
  | zero =>
    have inputs_added := injective_added
      (p.source.reads.2 p.level p.levelBound p.index p.indexBound) operand_added.1 window_added
    have salt_shape_added := extra_shape35 s.publicInput guard_added
      (.salt q.source.forest.binding q.source.forest.nonce q.source.forest.tag q.index q.source.forest.saltSeed) trivial
    have different_added := different_kinds35 s.publicInput.pubBytes.length
      (public_guard35 s.publicInput guard_added).1 (forestPointKind36s p) .salt
      (forestPointAddress36s p) (forestSaltAddress35 q.source.forest q.index)
      (forest_point_shape36s H s store _ p) salt_shape_added (forest_kind_ne_salt70 p)
    exact False.elim (different_added (by simpa only [forestPointAddress36s,forestOperandAddress70,level_added] using inputs_added))
  | succ l =>
    have lt : l < 18 := by have := q.levelBound; omega
    have ib : 2*q.index < PModel.width 18 l :=
      (child_bounds35 18 l q.index lt (by simpa only [level_added] using q.indexBound)).1
    have values_added : H (forestAddress35 H p.source.forest p.level p.index) =
        H (forestAddress35 H q.source.forest l (2*q.index)) := by
      simpa only [forestPointAddress36s,forestOperandAddress70,level_added] using window_added
    have keys_added := forest_labels35 H (sourceWhole35 s store cut u sigma) 18
      p.source.forest q.source.forest p.source.reads q.source.reads injective_added
      (width_word_bound35 18 (by omega)) p.level l p.index (2*q.index) p.levelBound (by omega)
      p.indexBound ib values_added
    have attempt_added := source_entry_key36s H s store p.source.source q.source.source
      (p.source.nonce.symm.trans (keys_added.1.trans q.source.nonce))
    have tree_added := tree_tag_injective36s (p.source.tag.symm.trans (keys_added.2.1.trans q.source.tag))
    exact ⟨attempt_added,tree_added,by omega,keys_added.2.2.2⟩

#print axioms forest_kind_ne_salt70
#print axioms forest_window_key70
end PTOP.AspisPrivacyCertificate62
