import AspisHonestMerkleSlotW5
import AspisHonestStoredAuthentication

/-! W5b, part 5 (1 December 2026): all three merged multiproofs of the stored wire accept at ANY
query vector and ANY oracle.

`HonestStoredAuthentication.authenticated` is the same statement for the fixed vector
`HonestMergedOrder.queries`; there the packed opening of position `pos` holds the C1/C2 leaves of
tree index `4*pos` and the folded leaf of index `pos`. At a sampled `q` the prover opens tree
index `q pos` (folded index `q pos / 4`). `c1Q q c1`, `c2Q q c2`, `vQ q v`, `sQ q s` are the
committed families re-indexed so that the existing packed region `HonestPackedOpenings.region`
holds exactly those leaves (`leafQ`: the leaf at position `pos` of tree `kind` is
`preimage c1 c2 v s kind (index q kind pos)`, the committed leaf at the sampled index).

    authenticated_any H q p o c1 c2 v s :
      let root := fun kind => layer H (fun i => H (preimage c1 c2 v s kind i)) 18 0
      ∃ n0 n1 n2, ∀ pairs,
        let result := HonestStoredRoots.result (root 0) (root 1) (root 2) p o (c1Q q c1) .. n0 n1 n2 pairs
        parseSummed result.wire = some result ∧ (∀ kind : Fin 3, verifyMerged result q kind accepts) ∧
        verifyMergedAll result q accepts

The node regions do not depend on the certificate (`∀ pairs` inside). No property of `q` is used.
Model statements; no Rust refinement asserted here. -/
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
noncomputable section
namespace AspisRefine.HonestMerkleWireW5
open AspisV8R19.SourceDuplexStep AspisV8R19.DuplexFrames
open AspisV8R19.MemoizedProgramLaw AspisV8R19.OracleProgramOps
open AspisR1 AspisR1.OraclePortCompactDraft AspisR1.OraclePortSelectedDraft
open AspisR1.OraclePortStoredDecisionDraftC4 AspisR1.OraclePortBatchDraft
open MixedLeafEncoding FoldedLeafCodec HonestPackedOpenings HonestStoredOpening
open HonestAuthenticationAssembly

/-- The query value at position `j` (taken mod 22, as `index` does). -/
def qv (q : Fin 22 → Fin 262144) (j : Nat) : Nat := (q ⟨j % 22, Nat.mod_lt _ (by decide)⟩).val

def c1Q (q : Fin 22 → Fin 262144) (c1 : Nat → C1) : Nat → C1 := fun i => c1 (qv q (i / 4))
def c2Q (q : Fin 22 → Fin 262144) (c2 : Nat → C2) : Nat → C2 := fun i => c2 (qv q (i / 4))
def vQ (q : Fin 22 → Fin 262144) (v : Nat → Folded) : Nat → Folded := fun j => v (qv q j / 4)
def sQ (q : Fin 22 → Fin 262144) (s : Nat → Nat → State) : Nat → Nat → State := fun k i =>
  if k = 2 then s 2 (qv q i / 4) else s k (qv q (i / 4))

/-- The packed opening of position `pos` holds the committed leaf at the sampled index. -/
theorem leafQ (q : Fin 22 → Fin 262144) (c1 : Nat → C1) (c2 : Nat → C2) (v : Nat → Folded)
    (s : Nat → Nat → State) (front extra : Bytes) (hf : front.length = 10055)
    (semantic : List Bytes) (pos : Fin 22) (kind : Fin 3) :
    leaf ⟨front ++ region (c1Q q c1) (c2Q q c2) (vQ q v) (sQ q s) ++ extra, semantic⟩ kind.val pos.val =
      preimage c1 c2 v s kind.val (index q kind.val pos.val) := by
  rw [leaf_read (c1Q q c1) (c2Q q c2) (vQ q v) (sQ q s) front extra hf semantic pos kind,
    HonestMergedOrder.index_read kind.val pos.val pos.isLt]
  have h4 : 4 * pos.val / 4 = pos.val := by omega
  have hm : pos.val % 22 = pos.val := Nat.mod_eq_of_lt pos.isLt
  fin_cases kind <;> simp [preimage, c1Q, c2Q, vQ, sQ, qv, index, h4, hm]

/-- ALL THREE MERKLE AUTHENTICATIONS AT ANY QUERY VECTOR AND ANY ORACLE. -/
theorem authenticated_any (H : Bytes → State) (q : Fin 22 → Fin 262144)
    (p : SemanticPrefixCodec.Full) (o : SelectedOpeningData.Payloads)
    (c1 : Nat → C1) (c2 : Nat → C2) (v : Nat → Folded) (s : Nat → Nat → State) :
    let root := fun kind => HonestSparseTree.layer H
      (fun i => H (preimage c1 c2 v s kind i)) 18 0
    ∃ (n0 n1 : Fin (32*296) → Fin 256) (n2 : Fin (32*254) → Fin 256),
      ∀ pairs : Fin 6 → HonestCertificate.Pair,
      let result := HonestStoredRoots.result (root 0) (root 1) (root 2) p o
        (c1Q q c1) (c2Q q c2) (vQ q v) (sQ q s) n0 n1 n2 pairs
      AspisOneTx.parseSummed result.wire = some result ∧
      (∀ kind : Fin 3, (eval H (AspisOneTx.verifyMerged result q kind.val)).2 = true) ∧
      (eval H (AspisOneTx.verifyMergedAll result q)).2 = true := by
  dsimp only
  let root := fun kind => HonestSparseTree.layer H
    (fun i => H (preimage c1 c2 v s kind i)) 18 0
  obtain ⟨b0,l0,a0⟩ := HonestMerkleSlotW5.construct_any H (preimage c1 c2 v s 0) q 0
  obtain ⟨b1,l1,a1⟩ := HonestMerkleSlotW5.construct_any H (preimage c1 c2 v s 1) q 1
  obtain ⟨b2,l2,a2⟩ := HonestMerkleSlotW5.construct_any H (preimage c1 c2 v s 2) q 2
  have l0' : b0.length = 32*296 := l0
  have l1' : b1.length = 32*296 := l1
  have l2' : b2.length = 32*254 := l2
  refine ⟨fixed b0 l0', fixed b1 l1', fixed b2 l2', ?_⟩
  intro pairs
  let n0 := fixed b0 l0'
  let n1 := fixed b1 l1'
  let n2 := fixed b2 l2'
  let c1' := c1Q q c1
  let c2' := c2Q q c2
  let v' := vQ q v
  let s' := sQ q s
  let result := HonestStoredRoots.result (root 0) (root 1) (root 2) p o c1' c2' v' s' n0 n1 n2 pairs
  let sem := HonestStoredRoots.setRoot p (root 1)
  let openingData := HonestStoredRoots.setFoldedRoot o (root 2)
  let front := HonestStoredProof.front (root 0) (root 2) sem openingData.row25 openingData.row26
    openingData.row27 (inactive openingData) (polynomials openingData)
  have frontLen : front.length = 10055 := HonestStoredProof.front_length ..
  have wire : result.wire = HonestMergedWire.wire front (region c1' c2' v' s') b0 b1 b2
      (HonestCertificate.certificate pairs) := by
    simp only [result, HonestStoredRoots.result, HonestStoredOpening.result,
      HonestStoredRun.parsed, HonestStoredRun.stored, HonestStoredRun.preCertificate,
      front, openingData, sem, HonestStoredRoots.setFoldedRoot, n0, n1, n2, fixed_bytes,
      HonestMergedWire.wire, List.append_assoc]
  have leaves (kind : Fin 3) (pos : Fin 22) : leaf result kind.val pos.val =
      preimage c1 c2 v s kind.val (index q kind.val pos.val) := by
    have h := leafQ q c1 c2 v s front (b0 ++ b1 ++ b2 ++ HonestCertificate.certificate pairs)
      frontLen [] pos kind
    apply (leaf_wire result ⟨front ++ region c1' c2' v' s' ++
      (b0 ++ b1 ++ b2 ++ HonestCertificate.certificate pairs), []⟩ kind.val pos.val
      (by simpa only [HonestMergedWire.wire] using wire)).trans
    exact h
  have roots (kind : Fin 3) : committedRoot result kind.val = root kind.val := by
    have h := HonestStoredRoots.roots (root 0) (root 1) (root 2) p o c1' c2' v' s' n0 n1 n2 pairs kind
    exact h.trans (root_vector root kind)
  have slots (kind : Fin 3) : slice result.wire (AspisOneTx.mergedStart kind.val)
      (32*AspisOneTx.mergedCapacity kind.val) = ![b0,b1,b2] kind := by
    rw [wire]
    exact HonestMergedWire.slots_read _ _ _ _ _ _ frontLen (region_length ..) l0' l1' l2' kind
  have all (kind : Fin 3) : (eval H (AspisOneTx.verifyMerged result q kind.val)).2 = true := by
    fin_cases kind
    · exact a0 result (leaves 0) (roots 0) (slots 0)
    · exact a1 result (leaves 1) (roots 1) (slots 1)
    · exact a2 result (leaves 2) (roots 2) (slots 2)
  refine ⟨?_, all, ?_⟩
  · exact HonestStoredRun.stored_parse ..
  · exact three H result q (all ⟨0,by omega⟩) (all ⟨1,by omega⟩) (all ⟨2,by omega⟩)

#print axioms leafQ
#print axioms authenticated_any
end AspisRefine.HonestMerkleWireW5
