import AspisMerkleLeafScan

/-! The leaf loop up to its unchanged traversal continuation. -/
set_option autoImplicit false
noncomputable section
namespace AspisRefine.Merkle
open Aeneas Aeneas.Std AspisX1 Aeneas.Std.WP
open AspisR1.OraclePortCompactDraft AspisR1.OraclePortSelectedDraft
open AspisR1.OraclePortFrozenOrder
open AspisV8R19.DuplexFrames AspisV8R19.SourceDuplexStep
open AspisV8R19.MemoizedProgramLaw

/-- On complete reached openings, the emitted loop rejects exactly an unequal
leaf duplicate or reaches its unchanged traversal with the hashLeaves live list.
The terminal function is NOT assumed to satisfy a model refinement. -/
theorem leaf_loop_model (H : Oracle) (proof : Slice U8) (p : Parsed)
    (q : Fin 22 → Fin 262144) (wire : p.wire = proof.val.map byteOf)
    (root : DigestBytes) (tree : Usize) (positions : List Nat)
    (iter : LeafIter) (idx : LeafIndices) (vals : LeafValues) (d : Usize)
    (keys : iter.slice.val.drop iter.i = positions.map (sourceLeafKey q tree.val))
    (legal : ∀ pos ∈ positions, pos < 22)
    (readable : ∀ pos ∈ positions, 10055 + pos*832 + 832 ≤ proof.val.length)
    (capacity : d.val + positions.length ≤ 22) :
    match (eval H (hashLeavesForward p q tree.val positions (livePrefix idx vals d.val))).2 with
    | none => aspis_r1_cost_probe.verifier.candidate.one_tx.merged_tree_loop
        (dig H) iter proof root tree () idx vals d =
          .ok (.Err aspis_r1_cost_probe.verifier.Error.Merkle)
    | some live => ∃ idx' vals' d', d'.val ≤ 22 ∧ livePrefix idx' vals' d'.val = live ∧
        aspis_r1_cost_probe.verifier.candidate.one_tx.merged_tree_loop
          (dig H) iter proof root tree () idx vals d = leafFinish H proof root tree idx' vals' d' := by
  induction positions generalizing iter idx vals d with
  | nil =>
    simp only [hashLeavesForward, eval]
    refine ⟨idx, vals, d, by simpa using capacity, rfl, ?_⟩
    apply leaf_loop_finish
    apply List.drop_eq_nil_iff.mp
    simpa using keys
  | cons pos rest ih =>
    have hpos := legal pos (by simp)
    have hc := readable pos (by simp)
    have hlen := congrArg List.length keys
    simp only [List.length_drop, List.length_map, List.length_cons] at hlen
    have active : iter.i < iter.slice.val.length := by omega
    have keyread : iter.slice.val[iter.i] = sourceLeafKey q tree.val pos := by
      have hd := congrArg (fun xs : List U64 => xs[0]!) keys
      have hz : 0 < (iter.slice.val.drop iter.i).length := by simp; omega
      simpa [getElem!_pos, List.getElem_drop, active, hz] using hd
    let ps : Usize := Usize.ofNat pos (by scalar_tac)
    have psv : ps.val = pos := by simp [ps]
    have key : iter.slice.val[iter.i] = packKey (modelIndex q tree.val pos) ps := by
      rw [keyread]
      unfold sourceLeafKey
      apply congrArg (packKey (modelIndex q tree.val pos))
      apply UScalar.eq_of_val_eq
      change pos % 22 = ps.val
      rw [Nat.mod_eq_of_lt hpos, psv]
    have position : ps.val < 22 := by rw [psv]; exact hpos
    have complete : 10055 + ps.val*832 + 832 ≤ proof.val.length := by rw [psv]; exact hc
    have bound : d.val < 22 := by simp only [List.length_cons] at capacity; omega
    have stepmodel := merged_tree_body_model_step H proof p wire root tree iter idx vals d
      (modelIndex q tree.val pos) ps position active key complete bound
    have stepwidth :
        aspis_r1_cost_probe.verifier.candidate.one_tx.merged_tree_loop.body
          (dig H) proof root tree () iter idx vals d ⦃ flow =>
          match flow with
          | .done _ => True
          | .cont (_, _, _, width) => width.val ≤ d.val+1 ⦄ := by
      rw [merged_tree_body_key H proof root tree iter idx vals d
        (modelIndex q tree.val pos) ps position active key, if_pos complete]
      exact leaf_body_width _ idx vals d _ _ bound
    obtain ⟨flow, bodyeq, hmodel, hwidth⟩ :=
      result_of_total _ _ (spec_and stepmodel stepwidth)
    have nextkeys : iter.slice.val.drop (iter.i+1) = rest.map (sourceLeafKey q tree.val) := by
      have ht := congrArg (List.drop 1) keys
      simpa [List.drop_drop, Nat.add_comm] using ht
    rw [leaf_loop_unfold, bodyeq]
    simp only [Bind.bind, bind_ok]
    cases flow with
    | done r =>
      rcases hmodel with ⟨rfl, hstep⟩
      have hstep' : leafAccStep (index q tree.val pos) (H (leaf p tree.val pos))
          (livePrefix idx vals d.val) = none := by
        simpa only [modelIndex, U32.ofNatCore_val_eq, psv] using hstep
      simp only [hashLeavesForward, eval, hstep']
    | cont state =>
      rcases state with ⟨it, is, vs, width⟩
      rcases hmodel with ⟨rfl, hbound, hstep⟩
      have hstep' : leafAccStep (index q tree.val pos) (H (leaf p tree.val pos))
          (livePrefix idx vals d.val) = some (livePrefix is vs width.val) := by
        simpa only [modelIndex, U32.ofNatCore_val_eq, psv] using hstep
      have hrec := ih { iter with i := iter.i+1 } is vs width nextkeys
        (by intro x hx; exact legal x (by simp [hx]))
        (by intro x hx; exact readable x (by simp [hx]))
        (by simp only [List.length_cons] at capacity; dsimp only at hwidth; omega)
      simpa only [hashLeavesForward, eval, hstep'] using hrec

theorem leaf_loop_hashLeaves (H : Oracle) (proof : Slice U8) (p : Parsed)
    (q : Fin 22 → Fin 262144) (wire : p.wire = proof.val.map byteOf)
    (root : DigestBytes) (tree : Usize) (positions : List Nat)
    (iter : LeafIter) (idx : LeafIndices) (vals : LeafValues) (d : Usize)
    (keys : iter.slice.val.drop iter.i = positions.map (sourceLeafKey q tree.val))
    (legal : ∀ pos ∈ positions, pos < 22)
    (readable : ∀ pos ∈ positions, 10055 + pos*832 + 832 ≤ proof.val.length)
    (capacity : d.val + positions.length ≤ 22) :
    match (eval H (hashLeaves p q tree.val positions (livePrefix idx vals d.val).reverse)).2 with
    | none => aspis_r1_cost_probe.verifier.candidate.one_tx.merged_tree_loop
        (dig H) iter proof root tree () idx vals d =
          .ok (.Err aspis_r1_cost_probe.verifier.Error.Merkle)
    | some live => ∃ idx' vals' d', d'.val ≤ 22 ∧ livePrefix idx' vals' d'.val = live ∧
        aspis_r1_cost_probe.verifier.candidate.one_tx.merged_tree_loop
          (dig H) iter proof root tree () idx vals d = leafFinish H proof root tree idx' vals' d' := by
  rw [← hashLeaves_forward]
  exact leaf_loop_model H proof p q wire root tree positions iter idx vals d keys legal readable capacity

#print axioms leaf_loop_model
#print axioms leaf_loop_hashLeaves
end AspisRefine.Merkle
end
