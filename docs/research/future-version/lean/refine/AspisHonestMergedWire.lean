import AspisHonestPackedOpenings
import AspisHonestMergedSlot

/-! All three constructed slots and actual packed openings in one stored wire.
The prefix holes remain data for the later semantic/certificate serialization.
This proves authentication of this Parsed value, not successful parsing. -/
set_option autoImplicit false
noncomputable section
namespace AspisRefine.HonestMergedWire
open AspisV8R19.SourceDuplexStep AspisV8R19.DuplexFrames
open AspisV8R19.MemoizedProgramLaw AspisV8R19.OracleProgramOps
open AspisR1 AspisR1.OraclePortCompactDraft AspisR1.OraclePortBatchDraft
open HonestPackedOpenings
attribute [local instance] Classical.propDecidable

def front (r0 r2 : State) (header : Fin 16 → Fin 256)
    (gap : Fin 7703 → Fin 256) (polys : Fin 2272 → Fin 256) : Bytes :=
  List.ofFn header ++ bytes r0 ++ List.ofFn gap ++ bytes r2 ++ List.ofFn polys

theorem front_length (r0 r2 : State) (header : Fin 16 → Fin 256)
    (gap : Fin 7703 → Fin 256) (polys : Fin 2272 → Fin 256) :
    (front r0 r2 header gap polys).length = 10055 := by
  simp only [front, List.length_append, List.length_ofFn, bytes_length]

def semantic (r1 : State) (before : Fin 2 → Bytes) (frame : Fin 5 → Fin 256)
    (after : List Bytes) : List Bytes :=
  [before 0, before 1, List.ofFn frame ++ bytes r1] ++ after

theorem root_read (r0 r1 r2 : State) (header : Fin 16 → Fin 256)
    (gap : Fin 7703 → Fin 256) (polys : Fin 2272 → Fin 256)
    (before : Fin 2 → Bytes) (frame : Fin 5 → Fin 256) (after : List Bytes)
    (extra : Bytes) (kind : Fin 3) :
    committedRoot ⟨front r0 r2 header gap polys ++ extra,
      semantic r1 before frame after⟩ kind.val = ![r0,r1,r2] kind := by
  fin_cases kind <;>
    simp [committedRoot, root0, root2, front, semantic, slice, List.append_assoc,
      List.drop_append, List.take_append, bytes_length, SemanticRecordCodec.decodeState_bytes, -List.ofFn_succ]

def wire (f region n0 n1 n2 extra : Bytes) : Bytes :=
  f ++ region ++ (n0 ++ n1 ++ n2 ++ extra)

theorem slots_read (f region n0 n1 n2 extra : Bytes)
    (hf : f.length = 10055) (hr : region.length = 22*832)
    (h0 : n0.length = 32*296) (h1 : n1.length = 32*296) (h2 : n2.length = 32*254)
    (kind : Fin 3) :
    slice (wire f region n0 n1 n2 extra) (AspisOneTx.mergedStart kind.val)
      (32*AspisOneTx.mergedCapacity kind.val) = ![n0,n1,n2] kind := by
  have starts := AspisOneTx.mergedStart_values
  fin_cases kind <;>
    simp [wire, slice, starts, AspisOneTx.mergedCapacity, List.append_assoc,
      List.drop_append, List.take_append, hf, hr, h0, h1, h2]

/-- No acceptance, root equation, leaf equation, execution or collision premise.
The roots are computed from the full payload families before opening selection. -/
theorem authenticated (H : Bytes → State)
    (c1 : Nat → MixedLeafEncoding.C1) (c2 : Nat → MixedLeafEncoding.C2)
    (v : Nat → FoldedLeafCodec.Folded) (s : Nat → Nat → State)
    (header : Fin 16 → Fin 256) (gap : Fin 7703 → Fin 256) (polys : Fin 2272 → Fin 256)
    (before : Fin 2 → Bytes) (frame : Fin 5 → Fin 256) (after : List Bytes)
    (certificate : Bytes) :
    let roots := fun kind => HonestSparseTree.layer H
      (fun i => H (preimage c1 c2 v s kind i)) 18 0
    ∃ n0 n1 n2 : Bytes,
      n0.length = 32*296 ∧ n1.length = 32*296 ∧ n2.length = 32*254 ∧
      let p : Parsed := ⟨wire (front (roots 0) (roots 2) header gap polys)
        (region c1 c2 v s) n0 n1 n2 certificate,
        semantic (roots 1) before frame after⟩
      (∀ kind : Fin 3, (eval H (AspisOneTx.verifyMerged p HonestMergedOrder.queries kind.val)).2 = true) ∧
      (eval H (AspisOneTx.verifyMergedAll p HonestMergedOrder.queries)).2 = true := by
  dsimp only
  let roots := fun kind => HonestSparseTree.layer H
    (fun i => H (preimage c1 c2 v s kind i)) 18 0
  obtain ⟨n0,l0,a0⟩ := HonestMergedSlot.construct H (preimage c1 c2 v s 0) 0
  obtain ⟨n1,l1,a1⟩ := HonestMergedSlot.construct H (preimage c1 c2 v s 1) 1
  obtain ⟨n2,l2,a2⟩ := HonestMergedSlot.construct H (preimage c1 c2 v s 2) 2
  refine ⟨n0,n1,n2,l0,l1,l2,?_⟩
  let p : Parsed := ⟨wire (front (roots 0) (roots 2) header gap polys)
    (region c1 c2 v s) n0 n1 n2 certificate, semantic (roots 1) before frame after⟩
  have leaves (kind : Fin 3) (pos : Fin 22) :
      OraclePortSelectedDraft.leaf p kind.val pos.val =
        preimage c1 c2 v s kind.val (OraclePortSelectedDraft.index HonestMergedOrder.queries kind.val pos.val) :=
    leaf_read c1 c2 v s _ _ (front_length ..) _ pos kind
  have root (kind : Fin 3) : committedRoot p kind.val = roots kind.val := by
    have h := root_read (roots 0) (roots 1) (roots 2) header gap polys before frame after
      (region c1 c2 v s ++ (n0 ++ n1 ++ n2 ++ certificate)) kind
    fin_cases kind <;> simpa [p, wire, List.append_assoc] using h
  have slots (kind : Fin 3) : slice p.wire (AspisOneTx.mergedStart kind.val)
      (32*AspisOneTx.mergedCapacity kind.val) = ![n0,n1,n2] kind :=
    slots_read _ _ _ _ _ _ (front_length ..) (region_length ..) l0 l1 l2 kind
  have all (kind : Fin 3) : (eval H (AspisOneTx.verifyMerged p HonestMergedOrder.queries kind.val)).2 = true := by
    fin_cases kind
    · exact a0 p (leaves 0) (root 0) (slots 0)
    · exact a1 p (leaves 1) (root 1) (slots 1)
    · exact a2 p (leaves 2) (root 2) (slots 2)
  refine ⟨all,?_⟩
  change (eval H (AspisOneTx.verifyMergedAll p HonestMergedOrder.queries)).2 = true
  have h0 : (eval H (AspisOneTx.verifyMerged p HonestMergedOrder.queries 0)).2 = true := all 0
  have h1 : (eval H (AspisOneTx.verifyMerged p HonestMergedOrder.queries 1)).2 = true := all 1
  have h2 : (eval H (AspisOneTx.verifyMerged p HonestMergedOrder.queries 2)).2 = true := all 2
  simp only [AspisOneTx.verifyMergedAll, AspisOneTx.mergedPrograms, List.map_cons,
    List.map_nil, OraclePortShortCircuit.short, eval_bind, h0, h1, h2, eval, ite_true]

#print axioms front_length
#print axioms root_read
#print axioms slots_read
#print axioms authenticated
end AspisRefine.HonestMergedWire
