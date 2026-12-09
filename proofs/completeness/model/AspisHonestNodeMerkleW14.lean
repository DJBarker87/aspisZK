import AspisHonestFrontCausalW13
import AspisRRKS14Decision
import AspisRRKS23Auth
import AspisRec40HitMass
import AspisHonestDecisionAssembly

/-! W14, part 1 (2 December 2026): Node-parameterized sparse Merkle authentication and
connection to `AspisRR.RoundKS14.decision` (both `oldNode` and `AspisRR.RoundKS23.node`)
and `AspisR33.HitMass.verifier`.

`HonestMerkleWireW5.authenticated_any` and `HonestFrontCausalW13.holds_authenticated_packed_causal`
hardcode `oldNode` (`BinMerkle32Path.nodeInput`, 64-byte unseparated node) via `AspisOneTx.verifyMergedAll`.
`CompleteV2.Completeness` uses `AspisRR.RoundKS14.decision AspisRR.RoundKS23.node` (item 29:
66-byte tag-separated node `nodeC 0xFF`).

This module:
1. Parameterizes the forward sparse Merkle tree and multiproof constructor by any
   `node : AspisRR.RoundKS14.Node`, proving `AspisRR.RoundKS14.mergedAll node p q = true`
   and `holds_authenticated_packed_causalN`.
2. Proves `decision_of_holds`: `Holds ∧ mergedAll node = true ∧ arithmeticSR33 = true`
   implies both `(eval H (RoundKS14.decision node p.wire tr m)).2 = true` and
   `(eval H (HitMass.verifier c.D (RoundKS14.decision node) ⟨c.pub, pfFull, p.wire⟩)).2 = true`.
3. Specializes to `oldNode` (`decision_oldNode_of_holds`, consuming `verifyMergedAll`) and
   to `AspisRR.RoundKS23.node` (the exact verifier of `CompleteV2.Accepts`). -/
set_option autoImplicit false
noncomputable section
namespace AspisRefine.NodeMerkleW14
open FS FS2 FS2.Duplex
open AspisV8R19.SourceDuplexStep AspisV8R19.DuplexFrames
open AspisV8R19.MemoizedProgramLaw AspisV8R19.OracleProgramOps
open AspisR1 AspisR1.OraclePortFrozenOrder AspisR1.OracleDecisionMultiTree
open AspisR1.OraclePortCompactDraft AspisR1.OraclePortSelectedDraft
open AspisR1.OraclePortBatchDraft AspisR1.OraclePortStoredDecisionDraftC4
open AspisR1.OraclePortStoredExperimentC4
open MixedLeafEncoding FoldedLeafCodec
open AspisAcceptance (EW natVec uvecg)
open HonestSparseTree HonestSparseRoot HonestMerkleSlotW5 HonestMerkleWireW5
open HonestPackedOpenings HonestStoredOpening HonestAuthenticationAssembly HonestMergedWire
open HonestTranscriptW5 HonestFieldsW5 HonestFinalRowsW5 HonestSemanticReadW5
open HonestOpeningReadW5 HonestStoredW5 HonestRunW5 HonestExistsW5 HonestFrontW5
open HonestFrontCausalW13
attribute [local instance] Classical.propDecidable

/-! ### 1. Node-parameterized sparse Merkle tree and multiproof -/

def layerN (node : AspisRR.RoundKS14.Node) (H : Bytes → State) (leaves : Nat → State) :
    Nat → Nat → State
  | 0, i => leaves i
  | n + 1, i => H (node (children (layerN node H leaves n (2 * i))
      (layerN node H leaves n (2 * i + 1))))

theorem parentN (node : AspisRR.RoundKS14.Node) (H : Bytes → State) (leaves : Nat → State)
    (n i : Nat) :
    H (node (if i % 2 = 0
        then children (layerN node H leaves n i) (layerN node H leaves n (siblingIndex i))
        else children (layerN node H leaves n (siblingIndex i)) (layerN node H leaves n i))) =
      layerN node H leaves (n + 1) (i / 2) := by
  by_cases he : i % 2 = 0
  · have hi : i = 2 * (i / 2) := by omega
    simp only [he, ite_true, siblingIndex, layerN]
    rw [← hi]
  · have hi : i = 2 * (i / 2) + 1 := by omega
    have hs : i - 1 = 2 * (i / 2) := by omega
    simp only [he, ite_false, siblingIndex, layerN]
    rw [hs, ← hi]

def constructLevelN (node : AspisRR.RoundKS14.Node) (H : Bytes → State) (sibling : Nat → State) :
    Nat → Live → Live × Bytes
  | 0, _ => ([], [])
  | _ + 1, [] => ([], [])
  | fuel + 1, (i, v) :: rest =>
    let both := match rest with | (j, _) :: _ => decide (paired i j) | [] => false
    let cs := if both then children v (rest.head!).2
      else if i % 2 = 0 then children v (sibling i) else children (sibling i) v
    let tail := constructLevelN node H sibling fuel (if both then rest.drop 1 else rest)
    ((i / 2, H (node cs)) :: tail.1,
      (if both then [] else bytes (sibling i)) ++ tail.2)

theorem run_constructLevelN (node : AspisRR.RoundKS14.Node) (H : Bytes → State)
    (sibling : Nat → State) (fuel : Nat) (live : Live) (extra : Bytes) :
    (eval H (AspisRR.RoundKS14.level node fuel live
      ((constructLevelN node H sibling fuel live).2 ++ extra))).2 =
      some ((constructLevelN node H sibling fuel live).1, extra) := by
  induction fuel generalizing live with
  | zero => rfl
  | succ fuel ih =>
    cases live with
    | nil => rfl
    | cons entry rest =>
      rcases entry with ⟨i, v⟩
      cases rest with
      | nil =>
        simp only [constructLevelN, AspisRR.RoundKS14.level, Bool.false_eq_true, ite_false,
          List.append_assoc]
        rw [(HonestSparseLevel.state_prefix (sibling i) _).1]
        simp only [eval, eval_bind, (HonestSparseLevel.state_prefix (sibling i) _).2]
        rw [ih]
        rfl
      | cons entry rest =>
        rcases entry with ⟨j, w⟩
        by_cases hp : paired i j
        · simp only [constructLevelN, AspisRR.RoundKS14.level, decide_eq_true hp, ite_true,
            List.drop_succ_cons, List.drop_zero, List.head!_cons, List.nil_append, eval, eval_bind]
          rw [ih]
          rfl
        · simp only [constructLevelN, AspisRR.RoundKS14.level, decide_eq_false hp,
            Bool.false_eq_true, ite_false, List.append_assoc]
          rw [(HonestSparseLevel.state_prefix (sibling i) _).1]
          simp only [eval, eval_bind, (HonestSparseLevel.state_prefix (sibling i) _).2]
          rw [ih]
          rfl

theorem indicesN (node : AspisRR.RoundKS14.Node) (H : Bytes → State) (sibling : Nat → State)
    (fuel : Nat) (live : Live) :
    (constructLevelN node H sibling fuel live).1.map Prod.fst =
      (countLevel fuel (live.map Prod.fst)).1 ∧
    (constructLevelN node H sibling fuel live).2.length =
      32 * (countLevel fuel (live.map Prod.fst)).2 := by
  induction fuel generalizing live with
  | zero => exact ⟨rfl, rfl⟩
  | succ fuel ih =>
    cases live with
    | nil => exact ⟨rfl, rfl⟩
    | cons entry rest =>
      rcases entry with ⟨i, v⟩
      cases rest with
      | nil =>
        have h := ih []
        simp only [List.map_nil] at h
        simp only [constructLevelN, countLevel, List.map_cons, List.map_nil,
          Bool.false_eq_true, ite_false, List.length_append, bytes, List.length_ofFn]
        constructor
        · exact congrArg (List.cons (i / 2)) h.1
        · omega
      | cons entry rest =>
        rcases entry with ⟨j, w⟩
        by_cases hp : paired i j
        · have h := ih rest
          simpa only [constructLevelN, countLevel, List.map_cons, decide_eq_true hp, ite_true,
            List.drop_succ_cons, List.drop_zero, List.nil_append, List.map_nil,
            List.length_nil, Nat.add_zero] using
            And.intro (congrArg (List.cons (i / 2)) h.1) h.2
        · have h := ih ((j, w) :: rest)
          simp only [List.map_cons] at h
          simp only [constructLevelN, countLevel, List.map_cons, decide_eq_false hp,
            Bool.false_eq_true, ite_false, List.length_append, bytes, List.length_ofFn]
          constructor
          · exact congrArg (List.cons (i / 2)) h.1
          · omega

theorem level_treeN (node : AspisRR.RoundKS14.Node) (H : Bytes → State) (leaves : Nat → State)
    (n fuel : Nat) (is : List Nat) :
    (constructLevelN node H (fun i => layerN node H leaves n (siblingIndex i))
      fuel (live (layerN node H leaves n) is)).1 =
    live (layerN node H leaves (n + 1)) (countLevel fuel is).1 := by
  induction fuel generalizing is with
  | zero => rfl
  | succ fuel ih =>
    cases is with
    | nil => rfl
    | cons i rest =>
      cases rest with
      | nil =>
        simp only [live, List.map_cons, List.map_nil, constructLevelN,
          countLevel, Bool.false_eq_true, ite_false]
        rw [parentN node H leaves n i]
        exact congrArg (List.cons (i / 2, layerN node H leaves (n + 1) (i / 2))) (ih [])
      | cons j rest =>
        by_cases hp : paired i j
        · have he := hp.1
          have hj : j = i + 1 := hp.2
          have hi : i = 2 * (i / 2) := by omega
          simp only [live, List.map_cons, constructLevelN, countLevel,
            decide_eq_true hp, ite_true, List.drop_succ_cons, List.drop_zero,
            List.head!_cons]
          have eq : H (node (children (layerN node H leaves n i) (layerN node H leaves n j))) =
              layerN node H leaves (n + 1) (i / 2) := by
            simp only [layerN]
            rw [← hi, hj]
          rw [eq]
          exact congrArg (List.cons (i / 2, layerN node H leaves (n + 1) (i / 2))) (ih rest)
        · simp only [live, List.map_cons, constructLevelN, countLevel,
            decide_eq_false hp, Bool.false_eq_true, ite_false]
          rw [parentN node H leaves n i]
          exact congrArg (List.cons (i / 2, layerN node H leaves (n + 1) (i / 2))) (ih (j :: rest))

def constructTreeN (node : AspisRR.RoundKS14.Node) (H : Bytes → State) (leaves : Nat → State)
    (n : Nat) : Nat → List Nat → Live × Bytes
  | 0, is => (live (layerN node H leaves n) is, [])
  | h + 1, is =>
    let step := constructLevelN node H (fun i => layerN node H leaves n (siblingIndex i))
      is.length (live (layerN node H leaves n) is)
    let tail := constructTreeN node H leaves (n + 1) h (countLevel is.length is).1
    (tail.1, step.2 ++ tail.2)

theorem constructTreeN_root (node : AspisRR.RoundKS14.Node) (H : Bytes → State)
    (leaves : Nat → State) (n h : Nat) (is : List Nat) :
    (constructTreeN node H leaves n h is).1 =
      live (layerN node H leaves (n + h)) (HonestSparseRoot.frontier h is) := by
  induction h generalizing n is with
  | zero => rfl
  | succ h ih =>
    simp only [constructTreeN, HonestSparseRoot.frontier]
    rw [ih (n + 1) (countLevel is.length is).1, show n + 1 + h = n + (h + 1) by omega]

theorem constructTreeN_length (node : AspisRR.RoundKS14.Node) (H : Bytes → State)
    (leaves : Nat → State) (n h : Nat) (is : List Nat) :
    (constructTreeN node H leaves n h is).2.length = 32 * nodeCount h is := by
  induction h generalizing n is with
  | zero => rfl
  | succ h ih =>
    have step := indicesN node H
      (fun i => layerN node H leaves n (siblingIndex i)) is.length (live (layerN node H leaves n) is)
    rw [live_indices] at step
    simp only [constructTreeN, List.length_append]
    rw [step.2, ih]
    simp only [nodeCount]
    omega

theorem run_constructTreeN (node : AspisRR.RoundKS14.Node) (H : Bytes → State)
    (leaves : Nat → State) (n h : Nat) (is : List Nat) (extra : Bytes) :
    (eval H (AspisRR.RoundKS14.levels node h (live (layerN node H leaves n) is)
      ((constructTreeN node H leaves n h is).2 ++ extra))).2 =
      some ((constructTreeN node H leaves n h is).1, extra) := by
  induction h generalizing n is with
  | zero => rfl
  | succ h ih =>
    simp only [constructTreeN, List.append_assoc, AspisRR.RoundKS14.levels, eval_bind]
    have len : (live (layerN node H leaves n) is).length = is.length := List.length_map ..
    rw [len, run_constructLevelN, level_treeN]
    exact ih _ _

theorem honest_rootN (node : AspisRR.RoundKS14.Node) (H : Bytes → State)
    (leaves : Nat → State) (h : Nat) (is : List Nat) (nonempty : is ≠ [])
    (sorted : is.Pairwise (· < ·)) (bound : ∀ i ∈ is, i < 2 ^ h) :
    ∃ nodes : Bytes, nodes.length = 32 * nodeCount h is ∧
      (eval H (AspisRR.RoundKS14.levels node h (live leaves is) nodes)).2 =
        some ([(0, layerN node H leaves h 0)], []) := by
  refine ⟨(constructTreeN node H leaves 0 h is).2, constructTreeN_length node H leaves 0 h is, ?_⟩
  have hr := run_constructTreeN node H leaves 0 h is []
  rw [List.append_nil, constructTreeN_root, frontier_root h is nonempty sorted bound] at hr
  simpa only [layerN, Nat.zero_add, live, List.map_cons, List.map_nil] using hr

theorem honest_inPlaceN (node : AspisRR.RoundKS14.Node) (H : Bytes → State)
    (leaves : Nat → State) (is : List Nat)
    (nonempty : is ≠ []) (sorted : is.Pairwise (· < ·))
    (bound : ∀ i ∈ is, i < 262144) (length : is.length ≤ 22) :
    ∃ nodes : Bytes, nodes.length = 32 * nodeCount 18 is ∧
      (eval H (AspisRR.RoundKS14.inPlace node 22 (layerN node H leaves 18 0)
        (live leaves is) nodes)).2 = true := by
  obtain ⟨nodes, len, run⟩ := honest_rootN node H leaves 18 is nonempty sorted bound
  refine ⟨nodes, len, ?_⟩
  have formed : AspisOneTx.wellFormedB 22 ((live leaves is).map Prod.fst) := by
    rw [live_indices]
    exact ⟨nonempty, length, sorted, bound⟩
  have mod : nodes.length % 32 = 0 := by rw [len]; omega
  simp only [AspisRR.RoundKS14.inPlace, if_pos (And.intro formed mod), eval_bind, run, eval]
  simp

theorem honest_paddedN (node : AspisRR.RoundKS14.Node) (H : Bytes → State)
    (leaves : Nat → State) (is : List Nat) (cap : Nat)
    (nonempty : is ≠ []) (sorted : is.Pairwise (· < ·))
    (bound : ∀ i ∈ is, i < 262144) (length : is.length ≤ 22)
    (capacity : nodeCount 18 is ≤ cap) :
    ∃ slot : Bytes, slot.length = 32 * cap ∧
      slot.drop (32 * nodeCount 18 is) = List.replicate (32 * (cap - nodeCount 18 is)) 0 ∧
      (eval H (AspisRR.RoundKS14.inPlace node 22 (layerN node H leaves 18 0)
        (live leaves is) (slot.take (32 * nodeCount 18 is)))).2 = true := by
  obtain ⟨nodes, len, run⟩ := honest_inPlaceN node H leaves is nonempty sorted bound length
  have parts := HonestSparseLevels.padded_parts cap (nodeCount 18 is) nodes len capacity
  refine ⟨HonestSparseLevels.padded cap nodes, ?_, parts.2, ?_⟩
  · apply HonestSparseLevels.padded_length
    rw [len]
    omega
  · rw [parts.1]
    exact run

theorem construct_anyN (node : AspisRR.RoundKS14.Node) (H : Bytes → State)
    (preimage : Nat → Bytes) (q : Fin 22 → Fin 262144) (kind : Fin 3) :
    ∃ slot : Bytes, slot.length = 32 * AspisOneTx.mergedCapacity kind.val ∧
      ∀ p : Parsed,
      (∀ pos : Fin 22, leaf p kind.val pos.val = preimage (index q kind.val pos.val)) →
      committedRoot p kind.val = layerN node H (fun i => H (preimage i)) 18 0 →
      slice p.wire (AspisOneTx.mergedStart kind.val)
        (32 * AspisOneTx.mergedCapacity kind.val) = slot →
      (eval H (AspisRR.RoundKS14.merged node p q kind.val)).2 = true := by
  have shape := kept_shape q kind.val
  have capacity := capacity_any q kind
  obtain ⟨slot, len, pad, run⟩ := honest_paddedN node H
    (fun i => H (preimage i)) (kept q kind.val) (AspisOneTx.mergedCapacity kind.val)
    shape.1 shape.2.2.1 shape.2.2.2.1 shape.2.1 capacity
  refine ⟨slot, len, ?_⟩
  intro p leaves root wire
  have hash0 := hashLeaves_dup H p q kind.val (fun i => H (preimage i))
    (AspisOneTx.sortedAll q kind.val) [] (by
      intro pos hp
      have bound : pos < 22 := List.mem_range.mp ((sortedAll_perm q kind.val).mem_iff.mp hp)
      exact congrArg H (leaves ⟨pos, bound⟩))
  have hash : (eval H (hashLeaves p q kind.val (AspisOneTx.sortedAll q kind.val) [])).2 =
      some (live (fun i => H (preimage i)) (kept q kind.val)) := by
    simpa only [List.map_nil, kept, live] using hash0
  have formed : AspisOneTx.wellFormedB 22 (kept q kind.val) :=
    ⟨shape.1, shape.2.1, shape.2.2.1, shape.2.2.2.1⟩
  simp only [AspisRR.RoundKS14.merged, eval_bind, hash]
  simp only [AspisRR.RoundKS14.tail, live_indices, if_pos formed, wire,
    if_pos (And.intro capacity (And.intro len pad)), root]
  exact run

private theorem threeN (node : AspisRR.RoundKS14.Node) (H : Bytes → State)
    (p : Parsed) (q : Fin 22 → Fin 262144)
    (h0 : (eval H (AspisRR.RoundKS14.merged node p q 0)).2 = true)
    (h1 : (eval H (AspisRR.RoundKS14.merged node p q 1)).2 = true)
    (h2 : (eval H (AspisRR.RoundKS14.merged node p q 2)).2 = true) :
    (eval H (AspisRR.RoundKS14.mergedAll node p q)).2 = true := by
  simp only [AspisRR.RoundKS14.mergedAll, List.map_cons, List.map_nil,
    OraclePortShortCircuit.short, eval_bind, h0, h1, h2, ite_true, eval]

/-- All three Merkle authentications at any node layout `node`, any query vector, and any oracle. -/
theorem authenticated_anyN (node : AspisRR.RoundKS14.Node) (H : Bytes → State)
    (q : Fin 22 → Fin 262144)
    (p : SemanticPrefixCodec.Full) (o : SelectedOpeningData.Payloads)
    (c1 : Nat → C1) (c2 : Nat → C2) (v : Nat → Folded) (s : Nat → Nat → State) :
    let root := fun kind => layerN node H
      (fun i => H (preimage c1 c2 v s kind i)) 18 0
    ∃ (n0 n1 : Fin (32 * 296) → Fin 256) (n2 : Fin (32 * 254) → Fin 256),
      ∀ pairs : Fin 6 → HonestCertificate.Pair,
      let result := HonestStoredRoots.result (root 0) (root 1) (root 2) p o
        (c1Q q c1) (c2Q q c2) (vQ q v) (sQ q s) n0 n1 n2 pairs
      AspisOneTx.parseSummed result.wire = some result ∧
      (∀ kind : Fin 3, (eval H (AspisRR.RoundKS14.merged node result q kind.val)).2 = true) ∧
      (eval H (AspisRR.RoundKS14.mergedAll node result q)).2 = true := by
  dsimp only
  let root := fun kind => layerN node H
    (fun i => H (preimage c1 c2 v s kind i)) 18 0
  obtain ⟨b0, l0, a0⟩ := construct_anyN node H (preimage c1 c2 v s 0) q 0
  obtain ⟨b1, l1, a1⟩ := construct_anyN node H (preimage c1 c2 v s 1) q 1
  obtain ⟨b2, l2, a2⟩ := construct_anyN node H (preimage c1 c2 v s 2) q 2
  have l0' : b0.length = 32 * 296 := l0
  have l1' : b1.length = 32 * 296 := l1
  have l2' : b2.length = 32 * 254 := l2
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
      (32 * AspisOneTx.mergedCapacity kind.val) = ![b0, b1, b2] kind := by
    rw [wire]
    exact HonestMergedWire.slots_read _ _ _ _ _ _ frontLen (region_length ..) l0' l1' l2' kind
  have all (kind : Fin 3) : (eval H (AspisRR.RoundKS14.merged node result q kind.val)).2 = true := by
    fin_cases kind
    · exact a0 result (leaves 0) (roots 0) (slots 0)
    · exact a1 result (leaves 1) (roots 1) (slots 1)
    · exact a2 result (leaves 2) (roots 2) (slots 2)
  refine ⟨?_, all, ?_⟩
  · exact HonestStoredRun.stored_parse ..
  · exact threeN node H result q (all ⟨0, by omega⟩) (all ⟨1, by omega⟩) (all ⟨2, by omega⟩)

/-! ### 2. Node-parameterized causal authenticated packed run -/

def root0OfN (node : AspisRR.RoundKS14.Node) (H : Bytes → State) (c1 : Nat → C1)
    (s : Nat → Nat → State) : State :=
  layerN node H (fun i => H (BinMerkle32Leaf.leafInput 0x71 (encodeC1 (c1 i)) (bytes (s 0 i)))) 18 0

def root1OfN (node : AspisRR.RoundKS14.Node) (H : Bytes → State) (c2 : Nat → C2)
    (s : Nat → Nat → State) : State :=
  layerN node H (fun i => H (BinMerkle32Leaf.leafInput 0xf1 (encodeC2 (c2 i)) (bytes (s 1 i)))) 18 0

def root2OfN (node : AspisRR.RoundKS14.Node) (H : Bytes → State) (v : Nat → Folded)
    (s : Nat → Nat → State) : State :=
  layerN node H (fun i => H (BinMerkle32Leaf.leafInput 0x72 (encodeFolded (v i)) (bytes (s 2 i)))) 18 0

/-- Prover-agreement lemma for zero-padded folded leaves
(`crates/aspis-r1-cost-probe/src/prover.rs:578-594`, `folded_leaves`):
for every padding leaf `65536 ≤ i`, the leaf hash input built by `root2OfN`
on `HonestFoldedPadded.foldedPadded w` equals `leafInput 0x72 (List.replicate 128 0) salt`. -/
theorem foldedPadded_leafInput_of_ge (w : LiteralTranscript.VWord) (i : Nat)
    (hi : 65536 ≤ i) (salt : List (Fin 256)) :
    BinMerkle32Leaf.leafInput 0x72 (encodeFolded (HonestFoldedPadded.foldedPadded w i)) salt =
      BinMerkle32Leaf.leafInput 0x72 (List.replicate 128 0) salt := by
  rw [HonestFoldedPadded.foldedPadded_of_ge w i hi, HonestFoldedPadded.encodeFolded_zero]

theorem layerN_oldNode (H : Bytes → State) (leaves : Nat → State) (n i : Nat) :
    layerN AspisRR.RoundKS14.oldNode H leaves n i = HonestSparseTree.layer H leaves n i := by
  induction n generalizing i with
  | zero => rfl
  | succ n ih =>
    simp only [layerN, HonestSparseTree.layer, AspisRR.RoundKS14.oldNode, ih]

theorem root0OfN_oldNode (H : Bytes → State) (c1 : Nat → C1) (s : Nat → Nat → State) :
    root0OfN AspisRR.RoundKS14.oldNode H c1 s = root0Of H c1 s :=
  layerN_oldNode H _ 18 0

theorem root1OfN_oldNode (H : Bytes → State) (c2 : Nat → C2) (s : Nat → Nat → State) :
    root1OfN AspisRR.RoundKS14.oldNode H c2 s = root1Of H c2 s :=
  layerN_oldNode H _ 18 0

theorem root2OfN_oldNode (H : Bytes → State) (v : Nat → Folded) (s : Nat → Nat → State) :
    root2OfN AspisRR.RoundKS14.oldNode H v s = root2Of H v s :=
  layerN_oldNode H _ 18 0

theorem root0OfN_eq (node : AspisRR.RoundKS14.Node) (H : Bytes → State)
    (c1 : Nat → C1) (c2 : Nat → C2) (v : Nat → Folded) (s : Nat → Nat → State) :
    root0OfN node H c1 s = layerN node H
      (fun i => H (HonestPackedOpenings.preimage c1 c2 v s 0 i)) 18 0 := rfl

theorem root1OfN_eq (node : AspisRR.RoundKS14.Node) (H : Bytes → State)
    (c1 : Nat → C1) (c2 : Nat → C2) (v : Nat → Folded) (s : Nat → Nat → State) :
    root1OfN node H c2 s = layerN node H
      (fun i => H (HonestPackedOpenings.preimage c1 c2 v s 1 i)) 18 0 := rfl

theorem root2OfN_eq (node : AspisRR.RoundKS14.Node) (H : Bytes → State)
    (c1 : Nat → C1) (c2 : Nat → C2) (v : Nat → Folded) (s : Nat → Nat → State) :
    root2OfN node H v s = layerN node H
      (fun i => H (HonestPackedOpenings.preimage c1 c2 v s 2 i)) 18 0 := rfl

theorem holds_authenticated_packed_causalN (node : AspisRR.RoundKS14.Node)
    (D : LiteralByteProtocol.Decoder) (E : LiteralByteProtocol.Extractor)
    (x : R0P.Public SemanticPublicWire.M31)
    (H : Bytes → State) (pub : LiteralTranscript.Public) (htag : pub.tag = 2)
    (hpub : SemanticPublicWire.parsePublic pub.pubBytes = some x)
    (semRule : LiteralTranscript.Prefix → SemanticPrefixCodec.Full)
    (c1w : LiteralTranscript.C1Word)
    (c2Rule : LiteralTranscript.Prefix → LiteralTranscript.C2Word)
    (openRule : LiteralTranscript.Prefix → SelectedOpeningData.Payloads)
    (vRule : LiteralTranscript.Prefix → LiteralTranscript.VWord)
    (s : Nat → Nat → State) :
    let r0 := root0OfN node H (HonestWordPacking.c1 c1w) s
    let semAuth := fun P => HonestStoredRoots.setRoot (semRule P)
      (root1OfN node H (HonestWordPacking.c2 (c2Rule P)) s)
    let openAuth := fun P => HonestStoredRoots.setFoldedRoot (openRule P)
      (root2OfN node H (HonestFoldedPadded.foldedPadded (vRule P)) s)
    let B := baseRuleCausal semAuth r0 c1w c2Rule openAuth vRule
    let Pf := prefixOf [] H pub B
    ¬ CompleteV2Row8.Row31Refused (chalAt [] H pub B 31).1 →
    ∃ (n0 n1 : Fin (32 * 296) → Fin 256) (n2 : Fin (32 * 254) → Fin 256)
      (pairs : Fin 6 → HonestCertificate.Pair)
      (q : Fin 22 → Fin 262144) (tr : RawCutTranscriptRun.ErasedPrefix)
      (data : MatchingSupport.Data EW) (c : Choices),
      let p := PackedW10.result q r0 (semOf Pf semAuth) (oOf Pf openAuth)
        c1w (c2Rule (Pf 2)) (vRule (Pf 30)) s n0 n1 n2 pairs
      Holds c x H p q tr data ∧
      c.D = D ∧ c.pub = pub ∧ c.base = B ∧ c.semRule = semAuth ∧ c.root = r0 ∧
      c.c1 = c1w ∧ c.c2 = c2Rule (Pf 2) ∧ c.o = oOf Pf openAuth ∧ c.vRule = vRule ∧
      AspisOneTx.parseSummed p.wire = some p ∧
      (eval H (AspisRR.RoundKS14.mergedAll node p q)).2 = true := by
  intro r0 semAuth openAuth B Pf hok
  let c1 := HonestWordPacking.c1 c1w
  let c2DataRule := fun P => HonestWordPacking.c2 (c2Rule P)
  let vDataRule := fun P => HonestFoldedPadded.foldedPadded (vRule P)
  obtain ⟨q, hq⟩ := queries_ok D E [] H pub B 40 (by omega) _
    (baseC_31 semAuth r0 c1w c2Rule openAuth vRule _) hok
  set c2D := c2DataRule (Pf 2)
  set vD := vDataRule (Pf 30)
  have hvQ_eq : vQ q vD = vQ q (HonestWordPacking.folded (vRule (Pf 30))) :=
    vQ_foldedPadded q (vRule (Pf 30))
  obtain ⟨n0, n1, n2, hauth⟩ := authenticated_anyN node H q
    (semOf Pf semRule) (oOf Pf openRule) c1 c2D vD s
  have hb := base_front_causal semAuth r0 c1w c2Rule openAuth vRule H pub
    (c1Q q c1) (c2Q q c2D) (vQ q vD) (sQ q s) n0 n1 n2 x htag hpub hok
  set pre := preC semAuth r0 c1w c2Rule openAuth vRule H pub
    (c1Q q c1) (c2Q q c2D) (vQ q vD) (sQ q s) n0 n1 n2
  set sem := semC semAuth r0 c1w c2Rule openAuth vRule H pub
  set o := oC semAuth r0 c1w c2Rule openAuth vRule H pub
  have hq' : OraclePortSelectedDraft.queries
      (AspisOneTx.take33 (erased D E (S0 pre) H pub B 40)) = some q := by
    rw [take33_base (S0 pre) [] H pub B B (fun _ _ _ => rfl) D E]
    exact hq
  set rhoV := chalVal (chalAt (S0 pre) H pub B 32)
  set data := dataOf (S0 pre) H pub B o semAuth ⟨S0 pre, sem⟩ q
  set F := natVec data.f
  set U := uvecg LiteralOpeningView.eK data q (SelectedChallengeMap.rhoOf rhoV)
  set pairs := pairsOf pre H pub F U B
  have hh := holds_mk D E pre sem pub B semAuth r0 c1w (c2Rule (Pf 2)) o vRule rhoMsg H x hb
    q rhoV data hq' rfl rfl
  obtain ⟨hparse, -, hall⟩ := hauth pairs
  have hp_roots : PackedW10.result q r0 (semOf Pf semAuth) (oOf Pf openAuth)
        c1w (c2Rule (Pf 2)) (vRule (Pf 30)) s n0 n1 n2 pairs =
      HonestStoredRoots.result
        (layerN node H (fun i => H (HonestPackedOpenings.preimage c1 c2D vD s 0 i)) 18 0)
        (layerN node H (fun i => H (HonestPackedOpenings.preimage c1 c2D vD s 1 i)) 18 0)
        (layerN node H (fun i => H (HonestPackedOpenings.preimage c1 c2D vD s 2 i)) 18 0)
        (semOf Pf semRule) (oOf Pf openRule)
        (c1Q q c1) (c2Q q c2D) (vQ q vD) (sQ q s) n0 n1 n2 pairs := by
    unfold PackedW10.result
    rw [← hvQ_eq]
    rw [semOf_setRoot_causal Pf semRule (fun P => root1OfN node H (c2DataRule P) s),
      oOf_setFolded_causal Pf openRule (fun P => root2OfN node H (vDataRule P) s),
      result_setRoots_eq]
    dsimp only [r0]
    rw [root0OfN_eq node H c1 c2D vD s, root1OfN_eq node H c1 c2D vD s, root2OfN_eq node H c1 c2D vD s]
  refine ⟨n0, n1, n2, pairs, q, _, data,
    mkChoices D E pre sem pub B semAuth r0 c1w (c2Rule (Pf 2)) o vRule rhoMsg rhoV,
    by unfold PackedW10.result; rw [← hvQ_eq]; exact hh,
    rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, ?_, ?_⟩
  · rw [hp_roots]
    exact hparse
  · rw [hp_roots]
    exact hall

/-! ### 3. Connection to `AspisRR.RoundKS14.decision` and `AspisR33.HitMass.verifier` -/

private theorem decision_of_parts (node : AspisRR.RoundKS14.Node) (H : Bytes → State)
    (stored : Bytes) (tr : RawCutTranscriptRun.ErasedPrefix) (m : RawCutTranscriptRun.ErasedMessage)
    (p : Parsed) (q : Fin 22 → Fin 262144)
    (hg : OraclePortAdmission.Guard (AspisOneTx.take33 tr)) (hl : tr.rounds.length = 40)
    (hp : AspisOneTx.parseReachedS stored tr = some p)
    (hq : queries (AspisOneTx.take33 tr) = some q)
    (hm : (eval H (AspisRR.RoundKS14.mergedAll node p q)).2 = true)
    (ha : AspisR33.arithmeticSR33 p q tr = true) :
    (eval H (AspisRR.RoundKS14.decision node stored tr m)).2 = true := by
  rw [AspisRR.RoundKS14.decision, ite_eq_left (And.intro hg hl), hp, hq, eval_bind]
  simp only [eval, hm, ha, Bool.true_and]

/-- From `Holds`, `c.pub.tag = 2`, `mergedAll node = true`, and `arithmeticSR33 = true`, the parameterized
decision `AspisRR.RoundKS14.decision node` accepts at `(p.wire, tr, m)` for every `m`. -/
theorem decision_of_holds (node : AspisRR.RoundKS14.Node)
    (c : Choices) (x : R0P.Public SemanticPublicWire.M31) (H : Bytes → State)
    (p : Parsed) (q : Fin 22 → Fin 262144) (tr : RawCutTranscriptRun.ErasedPrefix)
    (data : MatchingSupport.Data EW)
    (hh : Holds c x H p q tr data)
    (htag : c.pub.tag = 2)
    (hm : (eval H (AspisRR.RoundKS14.mergedAll node p q)).2 = true)
    (ha : AspisR33.arithmeticSR33 p q tr = true)
    (m : RawCutTranscriptRun.ErasedMessage) :
    (eval H (AspisRR.RoundKS14.decision node p.wire tr m)).2 = true := by
  have halign : Aligned p (AspisOneTx.take33 tr) := by
    rw [hh.transcript]
    exact aligned_rows H c.pub c.D c.E (c.S H data q) (c.st data q) p 40 (by omega) hh.wire
  have hguard : OraclePortAdmission.Guard (AspisOneTx.take33 tr) := by
    refine ⟨?_, HonestDecisionAssembly.aligned_schedule p (AspisOneTx.take33 tr) halign,
      fields_core c x H p q tr data hh⟩
    have hst : (AspisOneTx.take33 tr).statement = tr.statement := rfl
    rw [hst, hh.transcript, erased_statement]
    exact htag
  have hlen : tr.rounds.length = 40 := by
    rw [hh.transcript]
    simp only [erased, LiteralTranscript.erasePrefix, List.length_map, AspisR33.transcript_length]
  have hp : AspisOneTx.parseReachedS p.wire tr = some p := by
    have hw : WireRows H c.pub (c.S H data q) (c.st data q) ⟨c.S H data q, c.sem⟩ := by
      rw [← hh.parsed]
      exact hh.wire
    have hp0 : AspisOneTx.parseReachedS (c.S H data q) tr = some p := by
      rw [hh.parsed, hh.transcript]
      exact parseReached c.pre c.sem hh.pre_len hh.parse H c.pub _ _ c.base c.D c.E hw
    have hwire : p.wire = c.S H data q := congrArg Parsed.wire hh.parsed
    rw [hwire]
    exact hp0
  exact decision_of_parts node H p.wire tr m p q hguard hlen hp hh.queries_eq hm ha

/-- From `Holds`, `c.pub.tag = 2`, `mergedAll node = true`, and `arithmeticSR33 = true`, the 40-row campaign
verifier `AspisR33.HitMass.verifier c.D (AspisRR.RoundKS14.decision node)` accepts the
published input `⟨c.pub, proofOf ..., p.wire⟩`. At `node = AspisRR.RoundKS23.node` this
is `CompleteV2.Accepts c.D H input`. -/
theorem hitMass_verifier_of_holds (node : AspisRR.RoundKS14.Node)
    (c : Choices) (x : R0P.Public SemanticPublicWire.M31) (H : Bytes → State)
    (p : Parsed) (q : Fin 22 → Fin 262144) (tr : RawCutTranscriptRun.ErasedPrefix)
    (data : MatchingSupport.Data EW)
    (hh : Holds c x H p q tr data)
    (htag : c.pub.tag = 2)
    (hm : (eval H (AspisRR.RoundKS14.mergedAll node p q)).2 = true)
    (ha : AspisR33.arithmeticSR33 p q tr = true) :
    let pf := proofOf (c.S H data q) H c.pub (c.st data q)
    (eval H (AspisR33.HitMass.verifier c.D (AspisRR.RoundKS14.decision node)
      ⟨c.pub, pf, p.wire⟩)).2 = true := by
  intro pf
  have hwire : p.wire = c.S H data q := congrArg Parsed.wire hh.parsed
  have hfe := congrArg Prod.snd
    (AspisR33.Decision.verifier_eval c.D p.wire (AspisRR.RoundKS14.decision node p.wire) H c.pub pf)
  dsimp only at hfe
  have htr : LiteralTranscript.erasePrefix
      (AspisR33.transcriptR33 (AspisR33.pr c.D) p.wire H c.pub pf 40) = tr := by
    rw [hwire, hh.transcript]
    unfold erased
    rw [transcript_eq c.D _ (c.S H data q) H c.pub (c.st data q) 40,
      transcript_eq c.D c.E (c.S H data q) H c.pub (c.st data q) 40]
  have hfin : (eval H (AspisRR.RoundKS14.decision node p.wire
      (LiteralTranscript.erasePrefix
        (AspisR33.transcriptR33 (AspisR33.pr c.D) p.wire H c.pub pf 40))
      (LiteralTranscript.erase (pf 40)))).2 = true := by
    rw [htr]
    exact decision_of_holds node c x H p q tr data hh htag hm ha (LiteralTranscript.erase (pf 40))
  dsimp only [AspisR33.HitMass.verifier]
  exact hfe.trans hfin

/-- Exact W13/old-node relation: `Holds ∧ c.pub.tag = 2 ∧ verifyMergedAll = true ∧ arithmeticSR33 = true`
gives `AspisRR.RoundKS14.decision oldNode` (= `dV_aspisR33`) and `HitMass.verifier` at `oldNode`,
NOT at `AspisRR.RoundKS23.node`. -/
theorem decision_oldNode_of_w13
    (c : Choices) (x : R0P.Public SemanticPublicWire.M31) (H : Bytes → State)
    (p : Parsed) (q : Fin 22 → Fin 262144) (tr : RawCutTranscriptRun.ErasedPrefix)
    (data : MatchingSupport.Data EW)
    (hh : Holds c x H p q tr data)
    (htag : c.pub.tag = 2)
    (hm : (eval H (AspisOneTx.verifyMergedAll p q)).2 = true)
    (ha : AspisR33.arithmeticSR33 p q tr = true) :
    (∀ m, (eval H (AspisRR.RoundKS14.decision AspisRR.RoundKS14.oldNode p.wire tr m)).2 = true) ∧
    (eval H (AspisR33.HitMass.verifier c.D (AspisRR.RoundKS14.decision AspisRR.RoundKS14.oldNode)
      ⟨c.pub, proofOf (c.S H data q) H c.pub (c.st data q), p.wire⟩)).2 = true := by
  have hm' : (eval H (AspisRR.RoundKS14.mergedAll AspisRR.RoundKS14.oldNode p q)).2 = true := by
    rw [AspisRR.RoundKS14.mergedAll_old]
    exact hm
  exact ⟨decision_of_holds AspisRR.RoundKS14.oldNode c x H p q tr data hh htag hm' ha,
    hitMass_verifier_of_holds AspisRR.RoundKS14.oldNode c x H p q tr data hh htag hm' ha⟩

#print axioms authenticated_anyN
#print axioms holds_authenticated_packed_causalN
#print axioms decision_of_holds
#print axioms hitMass_verifier_of_holds
#print axioms decision_oldNode_of_w13
end AspisRefine.NodeMerkleW14
