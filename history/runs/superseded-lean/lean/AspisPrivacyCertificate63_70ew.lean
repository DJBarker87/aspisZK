import AspisPrivacyCertificate63_70ev

noncomputable section
namespace PTOP.AspisPrivacyCertificate62
open PTOP.ComposeFactor33P PTOP.ComposeWidths35P PTOP.ComposeSeparation36sP
open PTOP.AspisPrivacyCertificate56aP
open PVSim PVSim.Causal PVSim.Prelude
open AspisV8R19.DuplexFrames AspisV8R19.SourceDuplexStep
attribute [local instance] Classical.propDecidable Classical.decEq
set_option autoImplicit false
attribute [local irreducible] sourceHash35

/-- An original forest's designated predecessor always has a nonbinding
kind: a salt or a tree digest. No binding answer can enter its window. -/
theorem transcript_forest_not_window70 {C D : Type} (s : CallInputs21 C D) (store : Store) (cut : CallResult21)
    (u : Fin 28427056 → State) (sigma : ↥(sourceShared35 s store) → State)
    (guard_added : sourcePublicCheck s.publicInput = true) (safe_added : ¬sourceBad35 s store cut u sigma)
    (p : TranscriptPoint70 (sourceHash35 s store cut u sigma) s store (sourceWhole35 s store cut u sigma))
    (q : ForestPoint36s (sourceHash35 s store cut u sigma) s store (sourceWhole35 s store cut u sigma)) :
    sourceHash35 s store cut u sigma (transcriptPointAddress70 p) ∉
      windows56 s.publicInput.pubBytes.length (forestPointAddress36s q) := by
  have operand_added := forest_operand70 s store cut u sigma guard_added q
  rw [operand_added.2,List.mem_singleton]
  cases level_added : q.level with
  | zero =>
    apply transcript_other_answer_ne70 s store cut u sigma guard_added safe_added p _ operand_added.1 .salt
    · exact transcript_kind_ne70 p .salt (by simp only [TranscriptKind70,not_false_eq_true])
    · rw [forest_operand_zero_address70 q level_added]
      exact extra_shape35 s.publicInput guard_added
        (.salt q.source.forest.binding q.source.forest.nonce q.source.forest.tag q.index q.source.forest.saltSeed) trivial
  | succ l =>
    have lt_added : l < 18 := by have := q.levelBound; omega
    have index_added := (child_bounds35 18 l q.index lt_added (by simpa only [level_added] using q.indexBound)).1
    let child : ForestPoint36s (sourceHash35 s store cut u sigma) s store (sourceWhole35 s store cut u sigma) :=
      ⟨q.source,l,by omega,2*q.index,index_added⟩
    apply transcript_other_answer_ne70 s store cut u sigma guard_added safe_added p _ operand_added.1 (forestPointKind36s child)
    · apply transcript_kind_ne70 p
      all_goals unfold forestPointKind36s; split_ifs <;> cases child.source.tree <;> simp only [TranscriptKind70,treeKind36s,not_false_eq_true]
    · rw [forest_operand_succ_address70 q l level_added]
      exact forest_point_shape36s _ s store _ child

#print axioms transcript_forest_not_window70
end PTOP.AspisPrivacyCertificate62
