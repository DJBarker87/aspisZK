import AspisHonestStoredRoots
import AspisHonestAuthenticationAssembly

/-! All three authentication calls and successful full parsing on one typed
stored wire. Roots and slots are constructed from the same total oracle. -/
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
noncomputable section
namespace AspisRefine.HonestStoredAuthentication
open AspisV8R19.SourceDuplexStep AspisV8R19.DuplexFrames
open AspisV8R19.MemoizedProgramLaw AspisV8R19.OracleProgramOps
open AspisR1 AspisR1.OraclePortCompactDraft AspisR1.OraclePortSelectedDraft
open AspisR1.OraclePortStoredDecisionDraftC4 AspisR1.OraclePortBatchDraft
open MixedLeafEncoding FoldedLeafCodec HonestPackedOpenings HonestStoredOpening
open HonestAuthenticationAssembly
attribute [local instance] Classical.propDecidable

/-- A complete parsed/authenticated wire, with no root, leaf, slot, parser,
acceptance, collision or runtime hypothesis. Typed semantic/opening values
remain data, and their terminal equations remain a separate obligation. -/
theorem authenticated (H : Bytes → State) (p : SemanticPrefixCodec.Full)
    (o : SelectedOpeningData.Payloads) (c1 : Nat → C1) (c2 : Nat → C2)
    (v : Nat → Folded) (s : Nat → Nat → State) (pairs : Fin 6 → HonestCertificate.Pair) :
    let root := fun kind => HonestSparseTree.layer H
      (fun i => H (preimage c1 c2 v s kind i)) 18 0
    ∃ (n0 n1 : Fin (32*296) → Fin 256) (n2 : Fin (32*254) → Fin 256),
      let result := HonestStoredRoots.result (root 0) (root 1) (root 2) p o c1 c2 v s n0 n1 n2 pairs
      AspisOneTx.parseSummed result.wire = some result ∧
      (∀ kind : Fin 3, (eval H (AspisOneTx.verifyMerged result HonestMergedOrder.queries kind.val)).2 = true) ∧
      (eval H (AspisOneTx.verifyMergedAll result HonestMergedOrder.queries)).2 = true := by
  dsimp only
  let root := fun kind => HonestSparseTree.layer H
    (fun i => H (preimage c1 c2 v s kind i)) 18 0
  obtain ⟨b0,l0,a0⟩ := HonestMergedSlot.construct H (preimage c1 c2 v s 0) 0
  obtain ⟨b1,l1,a1⟩ := HonestMergedSlot.construct H (preimage c1 c2 v s 1) 1
  obtain ⟨b2,l2,a2⟩ := HonestMergedSlot.construct H (preimage c1 c2 v s 2) 2
  have l0' : b0.length = 32*296 := l0
  have l1' : b1.length = 32*296 := l1
  have l2' : b2.length = 32*254 := l2
  let n0 := fixed b0 l0'
  let n1 := fixed b1 l1'
  let n2 := fixed b2 l2'
  let result := HonestStoredRoots.result (root 0) (root 1) (root 2) p o c1 c2 v s n0 n1 n2 pairs
  let sem := HonestStoredRoots.setRoot p (root 1)
  let openingData := HonestStoredRoots.setFoldedRoot o (root 2)
  let front := HonestStoredProof.front (root 0) (root 2) sem openingData.row25 openingData.row26 openingData.row27
    (inactive openingData) (polynomials openingData)
  have frontLen : front.length = 10055 := HonestStoredProof.front_length ..
  have wire : result.wire = HonestMergedWire.wire front (region c1 c2 v s) b0 b1 b2
      (HonestCertificate.certificate pairs) := by
    simp only [result, HonestStoredRoots.result, HonestStoredOpening.result,
      HonestStoredRun.parsed, HonestStoredRun.stored, HonestStoredRun.preCertificate,
      front, openingData, sem, HonestStoredRoots.setFoldedRoot, n0,n1,n2, fixed_bytes,
      HonestMergedWire.wire, List.append_assoc]
  have leaves (kind : Fin 3) (pos : Fin 22) : leaf result kind.val pos.val =
      preimage c1 c2 v s kind.val (index HonestMergedOrder.queries kind.val pos.val) := by
    have h := leaf_read c1 c2 v s front (b0 ++ b1 ++ b2 ++ HonestCertificate.certificate pairs)
      frontLen [] pos kind
    apply (leaf_wire result ⟨front ++ region c1 c2 v s ++
      (b0 ++ b1 ++ b2 ++ HonestCertificate.certificate pairs),[]⟩ kind.val pos.val
      (by simpa only [HonestMergedWire.wire] using wire)).trans
    exact h
  have roots (kind : Fin 3) : committedRoot result kind.val = root kind.val := by
    have h := HonestStoredRoots.roots (root 0) (root 1) (root 2) p o c1 c2 v s n0 n1 n2 pairs kind
    exact h.trans (root_vector root kind)
  have slots (kind : Fin 3) : slice result.wire (AspisOneTx.mergedStart kind.val)
      (32*AspisOneTx.mergedCapacity kind.val) = ![b0,b1,b2] kind := by
    rw [wire]
    exact HonestMergedWire.slots_read _ _ _ _ _ _ frontLen (region_length ..) l0' l1' l2' kind
  have all (kind : Fin 3) : (eval H (AspisOneTx.verifyMerged result HonestMergedOrder.queries kind.val)).2 = true := by
    fin_cases kind
    · exact a0 result (leaves 0) (roots 0) (slots 0)
    · exact a1 result (leaves 1) (roots 1) (slots 1)
    · exact a2 result (leaves 2) (roots 2) (slots 2)
  refine ⟨n0,n1,n2,?_,all,?_⟩
  · exact HonestStoredRun.stored_parse ..
  · exact three H result HonestMergedOrder.queries
      (all ⟨0,by omega⟩) (all ⟨1,by omega⟩) (all ⟨2,by omega⟩)

#print axioms authenticated
end AspisRefine.HonestStoredAuthentication
