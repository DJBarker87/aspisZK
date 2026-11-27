import AspisCollisionLeaves

set_option autoImplicit false
noncomputable section
namespace AspisRefine.Collision
open FS FS2 FS2.Duplex AspisR1
open AspisV8R19.DuplexFrames AspisV8R19.SourceDuplexStep
open AspisV8R19.MemoizedProgramLaw AspisV8R19.OracleProgramOps
open OraclePortCompactDraft OraclePortSelectedDraft OraclePortFrozenOrder

private theorem ordered_functional (live : Live)
    (ordered : (live.map Prod.fst).Pairwise (· < ·))
    (a b : Nat × State) (ha : a ∈ live) (hb : b ∈ live) (same : a.1 = b.1) : a.2 = b.2 := by
  induction live with
  | nil => simp at ha
  | cons x xs ih =>
    obtain ⟨head,tail⟩ := List.pairwise_cons.mp ordered
    rcases List.mem_cons.mp ha with rfl | haTail
    · rcases List.mem_cons.mp hb with rfl | hb
      · rfl
      · have h := head b.1 (List.mem_map.mpr ⟨b,hb,rfl⟩)
        omega
    · rcases List.mem_cons.mp hb with rfl | hb
      · have h := head a.1 (List.mem_map.mpr ⟨a,haTail,rfl⟩)
        omega
      · exact ih tail haTail hb

/-- Successful duplicate coalescing forces equal digests, for arbitrary H. -/
theorem merged_duplicate_digest (H : Bytes → State) (p : Parsed)
    (q : Fin 22 → Fin 262144) (kind : Nat) (i j : Fin 22)
    (accepted : (eval H (AspisOneTx.verifyMerged p q kind)).2 = true)
    (same : index q kind i.val = index q kind j.val) :
    H (leaf p kind i.val) = H (leaf p kind j.val) := by
  change (eval H (AspisOneTx.slotB 22 _ _ _ p q kind)).2 = true at accepted
  simp only [AspisOneTx.slotB, eval_bind] at accepted
  cases out : (eval H (hashLeaves p q kind (AspisOneTx.sortedAll q kind) [])).2 with
  | none => simp [out,eval] at accepted
  | some live =>
    simp only [out] at accepted
    have retained := leaves_retained H p q kind (AspisOneTx.sortedAll q kind) [] live out
    have hi := (retained.2 i.val (AspisOneTx.sortedAll_mem q kind i.val i.isLt)).1
    have hj := (retained.2 j.val (AspisOneTx.sortedAll_mem q kind j.val j.isLt)).1
    unfold AspisOneTx.tailB at accepted
    dsimp only at accepted
    split at accepted
    · rename_i wf
      exact ordered_functional live wf.2.2.1 _ _ hi hj same
    · simp [eval] at accepted

/-- Off the single duplicate collision event, every equal-index occurrence
has the same complete leaf preimage. No payload-consistency premise. -/
theorem merged_duplicate_preimage (H : Bytes → State) (p : Parsed)
    (q : Fin 22 → Fin 262144) (kind : Fin 3) (i j : Fin 22)
    (accepted : (eval H (AspisOneTx.verifyMerged p q kind.val)).2 = true)
    (clean : ¬ LeafDupColl H p q)
    (same : index q kind.val i.val = index q kind.val j.val) :
    leaf p kind.val i.val = leaf p kind.val j.val := by
  by_contra different
  exact clean ⟨kind,i,j,same,different,merged_duplicate_digest H p q kind.val i j accepted same⟩

/-- Byte payload equality for every tree, with fixed widths discharged by
the unchanged summed parser. -/
theorem merged_duplicate_payload (H : Bytes → State) (stored : Bytes) (p : Parsed)
    (parsed : AspisOneTx.parseSummed stored = some p)
    (q : Fin 22 → Fin 262144) (kind : Fin 3) (i j : Fin 22)
    (accepted : (eval H (AspisOneTx.verifyMerged p q kind.val)).2 = true)
    (clean : ¬ LeafDupColl H p q)
    (same : index q kind.val i.val = index q kind.val j.val) :
    OraclePortPackedChoiceC4.payload p kind.val i.val =
      OraclePortPackedChoiceC4.payload p kind.val j.val := by
  have hi := AspisOneTx.leaf_fields_summed stored p parsed kind.val i.val kind.isLt i.isLt
  have hj := AspisOneTx.leaf_fields_summed stored p parsed kind.val j.val kind.isLt j.isLt
  have he := merged_duplicate_preimage H p q kind i j accepted clean same
  rw [hi.1, hj.1] at he
  exact (BinMerkle32Leaf.leafInput_fixedWidth_injective _ _ _ _ _
    (hi.2.1.trans hj.2.1.symm) he).1

/-- The first-occurrence reader returns each occurrence's own payload off
LeafDupColl. Covers C1, C2, and the tree-2 shared-parent case uniformly. -/
theorem packed_at_occurrence (H : Bytes → State) (stored : Bytes) (p : Parsed)
    (parsed : AspisOneTx.parseSummed stored = some p)
    (q : Fin 22 → Fin 262144) (kind : Fin 3) (i : Fin 22)
    (accepted : (eval H (AspisOneTx.verifyMerged p q kind.val)).2 = true)
    (clean : ¬ LeafDupColl H p q) :
    OraclePortStoredDecisionDraftC4.packed p q kind.val (index q kind.val i.val) =
      some (OraclePortPackedChoiceC4.payload p kind.val i.val) := by
  obtain ⟨first,chosen⟩ := OraclePortPackedChoiceC4.position_exists q kind.val i.val i.isLt
  obtain ⟨bound,same⟩ := OraclePortPackedChoiceC4.position_fields q kind.val _ first chosen
  have he := merged_duplicate_payload H stored p parsed q kind ⟨first,bound⟩ i accepted clean same
  unfold OraclePortStoredDecisionDraftC4.packed
  rw [chosen, Option.map_some]
  exact congrArg some he

#print axioms merged_duplicate_payload
#print axioms packed_at_occurrence

#print axioms merged_duplicate_digest
#print axioms merged_duplicate_preimage
end AspisRefine.Collision
end
