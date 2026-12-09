import AspisHonestOpeningCausalW15
import AspisHonestProviderW15
import AspisHonestCausalProgsW17

/-! W17, part 2 (2 December 2026): Explicit-witness version of `complete_w15_wallet_rust_random_for_pub`
at `AspisRR.RoundKS23.node`, exposing the exact deterministic `semRule`, `openRule`, `baseRule`,
Merkle sibling slots (`constructTreeN`), stored wire `p`, and published proof `pf`, so that
`wAttempt` (which runs causally against `H`) produces the exact `Input` accepted by `Accepts D H`. -/
set_option autoImplicit false
noncomputable section
namespace AspisRefine.HonestExplicitAcceptW17
open Aeneas Aeneas.Std AspisX1 AspisV8R15.ExactTowerBase AspisWideTower
open AspisPool.AlgorithmicCircleDecoderV7 AspisWide.InitialEncoder
open aspis_statement.pool_v1.pair_forest_semantic_terminal
open AspisRefine.Semantic AspisR1
open FS FS2 FS2.Duplex
open AspisV8R19.SourceDuplexStep AspisV8R19.DuplexFrames
open AspisV8R19.MemoizedProgramLaw AspisV8R19.OracleProgramOps
open AspisR1.OraclePortFrozenOrder AspisR1.OracleDecisionMultiTree
open AspisR1.OraclePortCompactDraft AspisR1.OraclePortSelectedDraft
open AspisR1.OraclePortBatchDraft AspisR1.OraclePortStoredDecisionDraftC4
open AspisR1.OraclePortStoredExperimentC4
open AspisAcceptance (EW KQ natVec uvecg)
open HonestSparseTree HonestSparseRoot HonestMerkleSlotW5 HonestMerkleWireW5
open HonestPackedOpenings HonestStoredOpening HonestAuthenticationAssembly HonestMergedWire
open HonestTranscriptW5 HonestFieldsW5 HonestFinalRowsW5 HonestSemanticReadW5
open HonestOpeningReadW5 HonestStoredW5 HonestRunW5 HonestExistsW5 HonestFrontW5
open HonestFrontCausalW13
open AspisRefine.IdentifyW6 AspisRefine.ComposeW8 AspisRefine.NonVacuityW12
open AspisRefine.HonestOpeningClaims AspisRefine.HonestOpeningFolds
open AspisRefine.OpeningW10 AspisRefine.OpeningRustW12
open AspisRefine.HonestOpeningCausalW13
open AspisRefine.NodeMerkleW14
open AspisRefine.PublicWitnessW14
open AspisRefine.HonestOpeningCausalW14
open AspisRefine.HonestOpeningCausalW15
open AspisRefine.CompleteV2
open AspisRefine.HonestProviderW15
open AspisRefine.HonestCausalProgsW17
open MixedLeafEncoding FoldedLeafCodec
attribute [local instance] Classical.propDecidable

/-! ### 1. Deterministic Merkle sibling slots from `constructTreeN` -/

/-- Exact padded Merkle sibling bytes for tree `kind` computed deterministically from `constructTreeN`. -/
def slotBytesN (node : AspisRR.RoundKS14.Node) (H : Bytes → State)
    (preimage : Nat → Bytes) (q : Fin 22 → Fin 262144) (kind : Fin 3) : Bytes :=
  HonestSparseLevels.padded (AspisOneTx.mergedCapacity kind.val)
    (constructTreeN node H (fun i => H (preimage i)) 0 18 (kept q kind.val)).2

theorem slotBytesN_length (node : AspisRR.RoundKS14.Node) (H : Bytes → State)
    (preimage : Nat → Bytes) (q : Fin 22 → Fin 262144) (kind : Fin 3) :
    (slotBytesN node H preimage q kind).length = 32 * AspisOneTx.mergedCapacity kind.val := by
  have cap := capacity_any q kind
  have hlen := constructTreeN_length node H (fun i => H (preimage i)) 0 18 (kept q kind.val)
  apply HonestSparseLevels.padded_length
  rw [hlen]
  omega

/-- `(constructLevelN ...).2` depends only on the indices in `live` and `sibling` on those indices. -/
theorem constructLevelN_snd_congr (node : AspisRR.RoundKS14.Node) (H₁ H₂ : Bytes → State)
    (sib₁ sib₂ : Nat → State) :
    ∀ fuel live₁ live₂,
      live₁.map Prod.fst = live₂.map Prod.fst →
      (∀ i ∈ live₁.map Prod.fst, sib₁ i = sib₂ i) →
      (constructLevelN node H₁ sib₁ fuel live₁).2 =
        (constructLevelN node H₂ sib₂ fuel live₂).2
  | 0, _, _, _, _ => rfl
  | _ + 1, [], [], _, _ => rfl
  | _ + 1, [], _ :: _, h, _ => by cases h
  | _ + 1, _ :: _, [], h, _ => by cases h
  | fuel + 1, (i₁, v₁) :: r₁, (i₂, v₂) :: r₂, hmap, hsib => by
      simp only [List.map_cons, List.cons.injEq] at hmap
      rcases hmap with ⟨rfl, hrest⟩
      have hboth : (match r₁ with | (j, _) :: _ => decide (paired i₁ j) | [] => false) =
          (match r₂ with | (j, _) :: _ => decide (paired i₁ j) | [] => false) := by
        cases r₁ with
        | nil => cases r₂ <;> simp at hrest ⊢
        | cons p₁ t₁ =>
          cases r₂ with
          | nil => simp at hrest
          | cons p₂ t₂ =>
            rcases p₁ with ⟨j₁, w₁⟩
            rcases p₂ with ⟨j₂, w₂⟩
            simp only [List.map_cons, List.cons.injEq] at hrest
            simp [hrest.1]
      have hdrop : (if (match r₁ with | (j, _) :: _ => decide (paired i₁ j) | [] => false)
            then r₁.drop 1 else r₁).map Prod.fst =
          (if (match r₂ with | (j, _) :: _ => decide (paired i₁ j) | [] => false)
            then r₂.drop 1 else r₂).map Prod.fst := by
        rw [hboth]
        cases r₁ with
        | nil => cases r₂ <;> simp at hrest ⊢
        | cons p₁ t₁ =>
          cases r₂ with
          | nil => simp at hrest
          | cons p₂ t₂ =>
            rcases p₁ with ⟨j₁, w₁⟩
            rcases p₂ with ⟨j₂, w₂⟩
            simp only [List.map_cons, List.cons.injEq] at hrest
            by_cases hp : paired i₁ j₂ <;> simp [hp, hrest.1, hrest.2]
      have hsib' : ∀ k ∈ (if (match r₁ with | (j, _) :: _ => decide (paired i₁ j) | [] => false)
            then r₁.drop 1 else r₁).map Prod.fst, sib₁ k = sib₂ k := by
        intro k hk
        apply hsib k
        simp only [List.map_cons, List.mem_cons]
        right
        cases hb : (match r₁ with | (j, _) :: _ => decide (paired i₁ j) | [] => false)
        · simp only [hb, Bool.false_eq_true, ↓reduceIte] at hk; exact hk
        · simp only [hb, ↓reduceIte] at hk
          cases r₁ with
          | nil => cases hk
          | cons _ t => simp only [List.drop_succ_cons, List.drop_zero] at hk; exact List.mem_cons_of_mem _ hk
      have ih := constructLevelN_snd_congr node H₁ H₂ sib₁ sib₂ fuel _ _ hdrop hsib'
      have hi : sib₁ i₁ = sib₂ i₁ := hsib i₁ (by simp)
      dsimp only [constructLevelN]
      refine congrArg₂ (· ++ ·) ?_ ih
      cases r₁ with
      | nil =>
        cases r₂ with
        | nil => simp [hi]
        | cons _ _ => simp at hrest
      | cons p₁ t₁ =>
        cases r₂ with
        | nil => simp at hrest
        | cons p₂ t₂ =>
          rcases p₁ with ⟨j₁, w₁⟩
          rcases p₂ with ⟨j₂, w₂⟩
          simp only [List.map_cons, List.cons.injEq] at hrest
          simp [hrest.1, hi]

private theorem countLevel_mem : ∀ fuel is j, j ∈ (countLevel fuel is).1 → ∃ i ∈ is, j = i / 2
  | 0, _, _, hj => by cases hj
  | _ + 1, [], _, hj => by cases hj
  | fuel + 1, i :: rest, j, hj => by
      simp only [countLevel, List.mem_cons] at hj
      rcases hj with rfl | htail
      · exact ⟨i, List.mem_cons_self .., rfl⟩
      · have ih := countLevel_mem fuel _ j htail
        rcases ih with ⟨a, ha, rfl⟩
        refine ⟨a, List.mem_cons_of_mem _ ?_, rfl⟩
        cases rest with
        | nil => simp at ha
        | cons b t =>
          by_cases hp : paired i b
          · simp only [hp, decide_true, ↓reduceIte, List.drop_succ_cons, List.drop_zero] at ha
            exact List.mem_cons_of_mem _ ha
          · simp only [hp, decide_false, Bool.false_eq_true, ↓reduceIte] at ha
            exact ha

/-- `(constructTreeN ...).2` depends only on `layerN` values on indices `< 2^(18 - level)`. -/
theorem constructTreeN_snd_congr (node : AspisRR.RoundKS14.Node) (H₁ H₂ : Bytes → State)
    (leaves₁ leaves₂ : Nat → State) :
    ∀ n h is,
      (∀ i ∈ is, i < 2 ^ (n + h - n)) →
      (∀ m j, n ≤ m → m < n + h → j < 2 ^ (n + h - m) →
        layerN node H₁ leaves₁ m j = layerN node H₂ leaves₂ m j) →
      (constructTreeN node H₁ leaves₁ n h is).2 =
        (constructTreeN node H₂ leaves₂ n h is).2
  | _, 0, _, _, _ => rfl
  | n, h + 1, is, hbound, hag => by
      simp only [constructTreeN]
      have hstep : (constructLevelN node H₁ (fun i => layerN node H₁ leaves₁ n (siblingIndex i))
            is.length (live (layerN node H₁ leaves₁ n) is)).2 =
          (constructLevelN node H₂ (fun i => layerN node H₂ leaves₂ n (siblingIndex i))
            is.length (live (layerN node H₂ leaves₂ n) is)).2 := by
        apply constructLevelN_snd_congr
        · simp [live, List.map_map]
        · intro i hi
          simp only [live, List.map_map, Function.comp_def, List.mem_map] at hi
          rcases hi with ⟨idx, hidx, rfl⟩
          have hlt : idx < 2 ^ (n + (h + 1) - n) := hbound idx hidx
          have hsib : siblingIndex idx < 2 ^ (n + (h + 1) - n) := by
            unfold siblingIndex
            have hpow : 2 ^ (n + (h + 1) - n) = 2 * 2 ^ h := by
              have : n + (h + 1) - n = h + 1 := by omega
              rw [this]; ring
            rw [hpow] at hlt ⊢
            split <;> omega
          exact hag n (siblingIndex idx) (le_refl n) (by omega) hsib
      have htail : (constructTreeN node H₁ leaves₁ (n + 1) h (countLevel is.length is).1).2 =
          (constructTreeN node H₂ leaves₂ (n + 1) h (countLevel is.length is).1).2 := by
        apply constructTreeN_snd_congr node H₁ H₂ leaves₁ leaves₂ (n + 1) h (countLevel is.length is).1
        · intro j hj
          have hmem := countLevel_mem is.length is j hj
          rcases hmem with ⟨i, hi, rfl⟩
          have hlt := hbound i hi
          have h1 : n + (h + 1) - n = h + 1 := by omega
          have h2 : n + 1 + h - (n + 1) = h := by omega
          rw [h1] at hlt; rw [h2]
          have : 2 ^ (h + 1) = 2 * 2 ^ h := by ring
          omega
        · intro m j hm1 hm2 hj
          have h1 : n + (h + 1) - m = n + 1 + h - m := by omega
          exact hag m j (by omega) (by omega) (by rw [h1]; exact hj)
      rw [hstep, htail]

theorem slotBytesN_congr (node : AspisRR.RoundKS14.Node) (H₁ H₂ : Bytes → State)
    (preimage : Nat → Bytes) (q : Fin 22 → Fin 262144) (kind : Fin 3)
    (hag : ∀ m j, m < 18 → j < 2 ^ (18 - m) →
      layerN node H₁ (fun i => H₁ (preimage i)) m j =
      layerN node H₂ (fun i => H₂ (preimage i)) m j) :
    slotBytesN node H₁ preimage q kind = slotBytesN node H₂ preimage q kind := by
  unfold slotBytesN
  congr 1
  apply constructTreeN_snd_congr node H₁ H₂ _ _ 0 18 (kept q kind.val)
  · intro i hi
    have hb := (kept_shape q kind.val).2.2.2.1 i hi
    simpa using hb
  · intro m j _ hm hj
    exact hag m j hm hj

/-- Explicit fixed-width Merkle sibling vectors `(n0, n1, n2)` for trees 0, 1, 2. -/
def merkleN0 (node : AspisRR.RoundKS14.Node) (H : Bytes → State)
    (c1 : Nat → C1) (c2 : Nat → C2) (v : Nat → Folded) (s : Nat → Nat → State)
    (q : Fin 22 → Fin 262144) : Fin (32 * 296) → Fin 256 :=
  fixed (slotBytesN node H (preimage c1 c2 v s 0) q 0)
    (slotBytesN_length node H (preimage c1 c2 v s 0) q 0)

def merkleN1 (node : AspisRR.RoundKS14.Node) (H : Bytes → State)
    (c1 : Nat → C1) (c2 : Nat → C2) (v : Nat → Folded) (s : Nat → Nat → State)
    (q : Fin 22 → Fin 262144) : Fin (32 * 296) → Fin 256 :=
  fixed (slotBytesN node H (preimage c1 c2 v s 1) q 1)
    (slotBytesN_length node H (preimage c1 c2 v s 1) q 1)

def merkleN2 (node : AspisRR.RoundKS14.Node) (H : Bytes → State)
    (c1 : Nat → C1) (c2 : Nat → C2) (v : Nat → Folded) (s : Nat → Nat → State)
    (q : Fin 22 → Fin 262144) : Fin (32 * 254) → Fin 256 :=
  fixed (slotBytesN node H (preimage c1 c2 v s 2) q 2)
    (slotBytesN_length node H (preimage c1 c2 v s 2) q 2)

/-- Deterministic Merkle authentication using `merkleN0`, `merkleN1`, `merkleN2` (no `Classical.choose`). -/
theorem authenticated_explicitN (node : AspisRR.RoundKS14.Node) (H : Bytes → State)
    (q : Fin 22 → Fin 262144)
    (p : SemanticPrefixCodec.Full) (o : SelectedOpeningData.Payloads)
    (c1 : Nat → C1) (c2 : Nat → C2) (v : Nat → Folded) (s : Nat → Nat → State)
    (pairs : Fin 6 → HonestCertificate.Pair) :
    let root := fun kind => layerN node H (fun i => H (preimage c1 c2 v s kind i)) 18 0
    let result := HonestStoredRoots.result (root 0) (root 1) (root 2) p o
      (c1Q q c1) (c2Q q c2) (vQ q v) (sQ q s)
      (merkleN0 node H c1 c2 v s q) (merkleN1 node H c1 c2 v s q) (merkleN2 node H c1 c2 v s q)
      pairs
    AspisOneTx.parseSummed result.wire = some result ∧
    (eval H (AspisRR.RoundKS14.mergedAll node result q)).2 = true := by
  dsimp only
  let root := fun kind => layerN node H (fun i => H (preimage c1 c2 v s kind i)) 18 0
  let b0 := slotBytesN node H (preimage c1 c2 v s 0) q 0
  let b1 := slotBytesN node H (preimage c1 c2 v s 1) q 1
  let b2 := slotBytesN node H (preimage c1 c2 v s 2) q 2
  have l0' : b0.length = 32 * 296 := slotBytesN_length node H (preimage c1 c2 v s 0) q 0
  have l1' : b1.length = 32 * 296 := slotBytesN_length node H (preimage c1 c2 v s 1) q 1
  have l2' : b2.length = 32 * 254 := slotBytesN_length node H (preimage c1 c2 v s 2) q 2
  let n0 := merkleN0 node H c1 c2 v s q
  let n1 := merkleN1 node H c1 c2 v s q
  let n2 := merkleN2 node H c1 c2 v s q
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
    have h0 : List.ofFn n0 = b0 := fixed_bytes b0 l0'
    have h1 : List.ofFn n1 = b1 := fixed_bytes b1 l1'
    have h2 : List.ofFn n2 = b2 := fixed_bytes b2 l2'
    change (HonestStoredRun.preCertificate (root 0) (root 2) sem openingData.row25 openingData.row26
      openingData.row27 (inactive openingData) (polynomials openingData) c1' c2' v' s' n0 n1 n2 ++
      HonestCertificate.certificate pairs) = _
    unfold HonestStoredRun.preCertificate HonestMergedWire.wire
    rw [h0, h1, h2]
    simp only [front, List.append_assoc]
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
  have authKind : ∀ kind : Fin 3,
      (eval H (AspisRR.RoundKS14.merged node result q kind.val)).2 = true := by
    intro kind
    have shape := kept_shape q kind.val
    have cap := capacity_any q kind
    have hslot : slice result.wire (AspisOneTx.mergedStart kind.val)
        (32 * AspisOneTx.mergedCapacity kind.val) =
        slotBytesN node H (preimage c1 c2 v s kind.val) q kind := by
      have hs := slots kind
      fin_cases kind <;> exact hs
    have hash0 := hashLeaves_dup H result q kind.val
      (fun i => H (preimage c1 c2 v s kind.val i))
      (AspisOneTx.sortedAll q kind.val) [] (by
        intro pos hp
        have bound : pos < 22 := List.mem_range.mp ((sortedAll_perm q kind.val).mem_iff.mp hp)
        exact congrArg H (leaves kind ⟨pos, bound⟩))
    have hash : (eval H (hashLeaves result q kind.val (AspisOneTx.sortedAll q kind.val) [])).2 =
        some (live (fun i => H (preimage c1 c2 v s kind.val i)) (kept q kind.val)) := by
      simpa only [List.map_nil, kept, live] using hash0
    have formed : AspisOneTx.wellFormedB 22 (kept q kind.val) :=
      ⟨shape.1, shape.2.1, shape.2.2.1, shape.2.2.2.1⟩
    let nodes := (constructTreeN node H (fun i => H (preimage c1 c2 v s kind.val i)) 0 18 (kept q kind.val)).2
    have hlen : nodes.length = 32 * nodeCount 18 (kept q kind.val) :=
      constructTreeN_length node H (fun i => H (preimage c1 c2 v s kind.val i)) 0 18 (kept q kind.val)
    have hparts := HonestSparseLevels.padded_parts (AspisOneTx.mergedCapacity kind.val)
      (nodeCount 18 (kept q kind.val)) nodes hlen cap
    have hinPlace : (eval H (AspisRR.RoundKS14.inPlace node 22
        (layerN node H (fun i => H (preimage c1 c2 v s kind.val i)) 18 0)
        (live (fun i => H (preimage c1 c2 v s kind.val i)) (kept q kind.val)) nodes)).2 = true := by
      have hrun := run_constructTreeN node H (fun i => H (preimage c1 c2 v s kind.val i)) 0 18
        (kept q kind.val) []
      have htop := constructTreeN_root node H (fun i => H (preimage c1 c2 v s kind.val i)) 0 18
        (kept q kind.val)
      have hfront : HonestSparseRoot.frontier 18 (kept q kind.val) = [0] :=
        HonestSparseRoot.frontier_root 18 (kept q kind.val) shape.1 shape.2.2.1 shape.2.2.2.1
      have hmod : nodes.length % 32 = 0 := by rw [hlen]; omega
      have hformedLive : AspisOneTx.wellFormedB 22
          ((live (fun i => H (preimage c1 c2 v s kind.val i)) (kept q kind.val)).map Prod.fst) := by
        simpa [live, List.map_map, Function.comp_def] using formed
      simp only [AspisRR.RoundKS14.inPlace, ite_eq_left (And.intro hformedLive hmod), eval_bind]
      have hrun' : (eval H (AspisRR.RoundKS14.levels node 18
          (live (fun i => H (preimage c1 c2 v s kind.val i)) (kept q kind.val)) nodes)).2 =
          some ([(0, layerN node H (fun i => H (preimage c1 c2 v s kind.val i)) 18 0)], []) := by
        rw [List.append_nil, htop, hfront, Nat.zero_add] at hrun
        exact hrun
      rw [hrun']
      simp only [eval, beq_self_eq_true]
      decide
    have hdrop : (slotBytesN node H (preimage c1 c2 v s kind.val) q kind).drop
        (32 * nodeCount 18 (kept q kind.val)) =
        List.replicate (32 * (AspisOneTx.mergedCapacity kind.val - nodeCount 18 (kept q kind.val))) 0 :=
      hparts.2
    have htake : (slotBytesN node H (preimage c1 c2 v s kind.val) q kind).take
        (32 * nodeCount 18 (kept q kind.val)) = nodes := hparts.1
    have hslotLen : (slotBytesN node H (preimage c1 c2 v s kind.val) q kind).length =
        32 * AspisOneTx.mergedCapacity kind.val :=
      slotBytesN_length node H (preimage c1 c2 v s kind.val) q kind
    simp only [AspisRR.RoundKS14.merged, eval_bind, hash]
    simp only [AspisRR.RoundKS14.tail, live_indices, ite_eq_left formed, hslot,
      ite_eq_left (And.intro cap (And.intro hslotLen hdrop)), roots kind, root, htake]
    exact hinPlace
  refine ⟨HonestStoredRun.stored_parse .., ?_⟩
  change (eval H (AspisRR.RoundKS14.mergedAll node result q)).2 = true
  have h0 : (eval H (AspisRR.RoundKS14.merged node result q 0)).2 = true := authKind ⟨0, by omega⟩
  have h1 : (eval H (AspisRR.RoundKS14.merged node result q 1)).2 = true := authKind ⟨1, by omega⟩
  have h2 : (eval H (AspisRR.RoundKS14.merged node result q 2)).2 = true := authKind ⟨2, by omega⟩
  simp only [AspisRR.RoundKS14.mergedAll, List.map_cons, List.map_nil,
    OraclePortShortCircuit.short, eval_bind, h0, h1, h2, ite_true, eval]

/-! ### 2. Private W15 helper lemmas (reused without editing sealed W16 modules) -/

private theorem withQ_self (r : RustSem) : PayloadW10.withQ r r.chQ = r := rfl

private theorem maskSum_eq_of_fields (r1 r2 : RustSem)
    (hC : r1.C = r2.C) (hh1 : r1.h1 = r2.h1) (hg : r1.g = r2.g)
    (hd : r1.d = r2.d) (hm : r1.maskFn = r2.maskFn) :
    r1.maskSum = r2.maskSum := by
  unfold RustSem.maskSum RustSem.rowMask RustSem.cols
  rw [hC, hh1, hg, hd, hm]

private theorem setRoot_claimAt14 (p : SemanticPrefixCodec.Full) (rt : State) :
    SemanticPayloadView.claimAt14 (HonestStoredRoots.setRoot p rt) =
      SemanticPayloadView.claimAt14 p := by
  simp only [HonestStoredRoots.setRoot, SemanticPayloadView.claimAt14,
    SemanticPayloadView.claimPayloadAt14, dif_neg (show (14 : Nat) ≠ 2 by omega)]

private theorem setRoot_coeffAt (p : SemanticPrefixCodec.Full) (rt : State) (j : Fin 10) :
    SemanticPayloadView.coeffAt (HonestStoredRoots.setRoot p rt) j =
      SemanticPayloadView.coeffAt p j := by
  funext k
  simp only [HonestStoredRoots.setRoot, SemanticPayloadView.coeffAt,
    dif_neg (show 15 + j.val ≠ 2 by omega)]

private theorem payloads_row25 (m : Coeffs) (r : Rows)
    (g27 g28 g29 g30 : WideExact) (rt : State) :
    (HonestOpeningFolds.payloads m r g27 g28 g29 g30 rt).row25 =
      HonestOpeningClaims.row25 m r := rfl

private theorem claimsRust_eq_of_cols (r1 r2 : RustSem)
    (hC : r1.C = r2.C) (hh1 : r1.h1 = r2.h1) (hg : r1.g = r2.g) (hd : r1.d = r2.d) :
    PointClaimsW7.claimsRust r1 = PointClaimsW7.claimsRust r2 := by
  funext α j l
  unfold PointClaimsW7.claimsRust RustSem.cols
  rw [hC, hh1, hg, hd]

private theorem setFoldedRoot_payloads_row30 (m : Coeffs) (r : Rows)
    (g27 g28 g29 g30 : WideExact) (rtOld rtNew : State) :
    (HonestStoredRoots.setFoldedRoot
      (HonestOpeningFolds.payloads m r g27 g28 g29 g30 rtOld) rtNew).row30 =
    second m r g27 g28 g29 rtNew := rfl

private theorem payloads_eq_of_fields {p q : SelectedOpeningData.Payloads}
    (h25 : p.row25 = q.row25) (h26 : p.row26 = q.row26) (h27 : p.row27 = q.row27)
    (h28 : p.row28 = q.row28) (h29 : p.row29 = q.row29) (h30 : p.row30 = q.row30)
    (h31 : p.row31 = q.row31) : p = q := by
  cases p; cases q
  dsimp only at h25 h26 h27 h28 h29 h30 h31
  rw [h25, h26, h27, h28, h29, h30, h31]

private theorem oOf_setFolded_payloads_eq
    (Pf : Nat → LiteralTranscript.Prefix)
    (mRule : LiteralTranscript.Prefix → Coeffs)
    (rRule : LiteralTranscript.Prefix → Rows)
    (rtOldRule rtNewRule : LiteralTranscript.Prefix → State)
    (mH : Coeffs) (rr : Rows) (g27 g28 g29 g30 : WideExact) (rt2 : State)
    (hm : ∀ n, 25 ≤ n → n ≤ 31 → mRule (Pf n) = mH)
    (hr25 : HonestOpeningClaims.row25 mH (rRule (Pf 25)) = HonestOpeningClaims.row25 mH rr)
    (hr26 : HonestOpeningClaims.row26 mH (rRule (Pf 26)) = HonestOpeningClaims.row26 mH rr)
    (hr27 : HonestOpeningClaims.row27 mH (rRule (Pf 27)) = HonestOpeningClaims.row27 mH rr)
    (hr28 : HonestOpeningClaims.row28 mH (rRule (Pf 28)) g27 = HonestOpeningClaims.row28 mH rr g27)
    (hr29 : rRule (Pf 29) = rr) (hr30 : rRule (Pf 30) = rr)
    (hg27 : ∀ n, 28 ≤ n → n ≤ 31 → readChal (Pf n) 27 = g27)
    (hg28 : ∀ n, 29 ≤ n → n ≤ 30 → readChal (Pf n) 28 = g28)
    (hg29 : ∀ n, 30 ≤ n → n ≤ 31 → readChal (Pf n) 29 = g29)
    (hg30 : readChal (Pf 31) 30 = g30)
    (hrt : rtNewRule (Pf 30) = rt2) :
    oOf Pf (fun P => HonestStoredRoots.setFoldedRoot
      (HonestOpeningFolds.payloads (mRule P) (rRule P)
        (readChal P 27) (readChal P 28) (readChal P 29) (readChal P 30) (rtOldRule P))
      (rtNewRule P)) =
    HonestOpeningFolds.payloads mH rr g27 g28 g29 g30 rt2 := by
  refine payloads_eq_of_fields ?_ ?_ ?_ ?_ ?_ ?_ ?_
  · show HonestOpeningClaims.row25 (mRule (Pf 25)) (rRule (Pf 25)) = _
    rw [hm 25 (by omega) (by omega), hr25]; rfl
  · show HonestOpeningClaims.row26 (mRule (Pf 26)) (rRule (Pf 26)) = _
    rw [hm 26 (by omega) (by omega), hr26]; rfl
  · show HonestOpeningClaims.row27 (mRule (Pf 27)) (rRule (Pf 27)) = _
    rw [hm 27 (by omega) (by omega), hr27]; rfl
  · show HonestOpeningClaims.row28 (mRule (Pf 28)) (rRule (Pf 28)) (readChal (Pf 28) 27) = _
    rw [hm 28 (by omega) (by omega), hg27 28 (by omega) (by omega), hr28]; rfl
  · show first (mRule (Pf 29)) (rRule (Pf 29)) (readChal (Pf 29) 27) (readChal (Pf 29) 28) = _
    rw [hm 29 (by omega) (by omega), hr29, hg27 29 (by omega) (by omega), hg28 29 (by omega) (by omega)]; rfl
  · change (HonestStoredRoots.setFoldedRoot (HonestOpeningFolds.payloads (mRule (Pf 30)) (rRule (Pf 30))
      (readChal (Pf 30) 27) (readChal (Pf 30) 28) (readChal (Pf 30) 29) (readChal (Pf 30) 30)
      (rtOldRule (Pf 30))) (rtNewRule (Pf 30))).row30 = _
    rw [hm 30 (by omega) (by omega), hr30, hg27 30 (by omega) (by omega),
      hg28 30 (by omega) (by omega), hg29 30 (by omega) (by omega), hrt]
    exact setFoldedRoot_payloads_row30 mH rr g27 g28 g29 (readChal (Pf 30) 30) _ rt2
  · show final (mRule (Pf 31)) (readChal (Pf 31) 27) (readChal (Pf 31) 29) (readChal (Pf 31) 30) = _
    rw [hm 31 (by omega) (by omega), hg27 31 (by omega) (by omega), hg29 31 (by omega) (by omega), hg30]; rfl

/-! ### 3. Explicit-witness completeness at `AspisRR.RoundKS23.node` -/

/-- Deterministic choice of `(pubR, sp, ...)` from `sourcePublic_of_wallet20 x w hw` (no `H`). -/
structure SourcePubWitness (x : R0P.Public SemanticPublicWire.M31) (w : SpendRelation.Wspend) where
  pubR : r0.Public
  sp : SemanticPublic
  hsem : r0.Public.semantic pubR = .ok sp
  hpub : SpendDataMap.mapPublic Semantic.maskEmbed (Semantic.semanticPublic sp) =
    AspisRefine.WideW1X.pubE x
  pc : TerminalW7.PubCanon sp
  hprov : TransitionW11.SourceTransitionProvenance sp
  hfeeCanon : Semantic.CanonicalFee sp.fee_amount sp.fee_payout_token_account

def chooseSourcePub (x : R0P.Public SemanticPublicWire.M31) (w : SpendRelation.Wspend)
    (hw : WalletHonest20 x w) : SourcePubWitness x w :=
  let h := sourcePublic_of_wallet20 x w hw
  let pubR := Classical.choose h
  let h1 := Classical.choose_spec h
  let sp := Classical.choose h1
  let h2 := Classical.choose_spec h1
  ⟨pubR, sp, h2.1, h2.2.1, h2.2.2.1, h2.2.2.2.1, h2.2.2.2.2⟩

/-- Explicit-witness acceptance theorem at `AspisRR.RoundKS23.node`:
given the deterministic `SourcePubWitness`, Rust-shaped randomness `rand`, and oracle `H`,
whenever `OffPole` and `¬ Row31Refused` hold, the exact wire `p` (with `merkleN0/1/2`)
and exact published proof `pf` satisfy `Accepts D H ⟨pub, pf, p.wire⟩`. -/
theorem explicit_accept_ks23
    (x : R0P.Public SemanticPublicWire.M31) (w : SpendRelation.Wspend)
    (hw : WalletHonest20 x w)
    (pub : LiteralTranscript.Public) (htag : pub.tag = 2)
    (hpubW : SemanticPublicWire.parsePublic pub.pubBytes = some x)
    (H : Bytes → State) (D : LiteralByteProtocol.Decoder)
    (rand : AttemptRandomness) :
    let sw := chooseSourcePub x w hw
    let T := honestTrace x w hw.1
    let reg := honestReg x T
    let sched := reg.map HelperColumnW8.RLink.row
    let sorted := ActiveW10.schedRows sched
    let checks := PublicW12.publicChecks_of_wallet_w12
      sw.sp x w hw.1 sw.hpub sw.pc sw.hprov sw.hfeeCanon
    let C := rustMaskedTrace T rand.m
    let dCol := balancedD rand.dRaw
    let padQ := HonestHelperW2.samplePad rand.padDraws
    let c1w := rustC1Word (mBaseOf C) (m28Of dCol)
    let r0 := root0OfN AspisRR.RoundKS23.node H (HonestWordPacking.c1 c1w) rand.salts
    let c2Rule := c2RuleOfR rand.gCol reg sorted padQ
    let vRule := vRuleOfR C rand.gCol dCol reg sorted padQ
    let semRaw := semRuleRawOfR AspisRR.RoundKS23.node H rand.salts
      sw.pubR sw.sp sw.hsem sw.pc C rand.gCol dCol reg sorted padQ checks
    let semRule := fun P => HonestStoredRoots.setRoot (semRaw P)
      (root1OfN AspisRR.RoundKS23.node H (HonestWordPacking.c2 (c2Rule P)) rand.salts)
    let openRaw := openRuleOfR AspisRR.RoundKS23.node H rand.salts C rand.gCol dCol reg sorted padQ
    let openRule := fun P => HonestStoredRoots.setFoldedRoot (openRaw P)
      (root2OfN AspisRR.RoundKS23.node H (HonestFoldedPadded.foldedPadded (vRule P)) rand.salts)
    let B := baseRuleCausal semRule r0 c1w c2Rule openRule vRule
    let Pf := prefixOf [] H pub B
    let lam := PayloadW10.unlift (chalVal (chalAt [] H pub B 0))
    let chi := PayloadW10.unlift (chalVal (chalAt [] H pub B 1))
    HonestCopyHelper.OffPole lam chi (AspisRefine.WideW1X.mapTrace AspisRefine.WideW1X.embedQ T) →
    (hnotref : ¬ CompleteV2Row8.Row31Refused (chalAt [] H pub B 31).1) →
    let E : LiteralByteProtocol.Extractor := fun _ _ => none
    let q := Classical.choose (queries_ok D E [] H pub B 40 (by omega) _
      (baseC_31 semRule r0 c1w c2Rule openRule vRule _) hnotref)
    let c1D := HonestWordPacking.c1 c1w
    let c2D := HonestWordPacking.c2 (c2Rule (Pf 2))
    let vD := HonestFoldedPadded.foldedPadded (vRule (Pf 30))
    let n0 := merkleN0 AspisRR.RoundKS23.node H c1D c2D vD rand.salts q
    let n1 := merkleN1 AspisRR.RoundKS23.node H c1D c2D vD rand.salts q
    let n2 := merkleN2 AspisRR.RoundKS23.node H c1D c2D vD rand.salts q
    let pre := preC semRule r0 c1w c2Rule openRule vRule H pub
      (c1Q q c1D) (c2Q q c2D) (vQ q vD) (sQ q rand.salts) n0 n1 n2
    let sem := semC semRule r0 c1w c2Rule openRule vRule H pub
    let o := oC semRule r0 c1w c2Rule openRule vRule H pub
    let rhoV := chalVal (chalAt (S0 pre) H pub B 32)
    let data := dataOf (S0 pre) H pub B o semRule ⟨S0 pre, sem⟩ q
    let F := natVec data.f
    let U := uvecg LiteralOpeningView.eK data q (SelectedChallengeMap.rhoOf rhoV)
    let pairs := pairsOf pre H pub F U B
    let p := PackedW10.result q r0 (semOf Pf semRule) (oOf Pf openRule)
      c1w (c2Rule (Pf 2)) (vRule (Pf 30)) rand.salts n0 n1 n2 pairs
    let pf := proofOf (storedOf pre H pub F U B) H pub (finalStep F U B)
    Accepts D H ⟨pub, pf, p.wire⟩ := by
  intro sw T reg sched sorted checks C dCol padQ c1w r0 c2Rule vRule semRaw semRule
    openRaw openRule B Pf lam chi hpole0 hnotref E q c1D c2D vD n0 n1 n2 pre sem o
    rhoV data F U pairs p pf
  have hM : HonestMaskReads.Agree C T := agree_rustMaskedTrace T rand.m
  have hp : HonestHelperW2.ProverPad padQ := HonestHelperW2.samplePad_prover rand.padDraws
  have hq : OraclePortSelectedDraft.queries (AspisOneTx.take33 (erased D E [] H pub B 40)) = some q :=
    Classical.choose_spec (queries_ok D E [] H pub B 40 (by omega) _
      (baseC_31 semRule r0 c1w c2Rule openRule vRule _) hnotref)
  have hq' : OraclePortSelectedDraft.queries
      (AspisOneTx.take33 (erased D E (S0 pre) H pub B 40)) = some q := by
    rw [take33_base (S0 pre) [] H pub B B (fun _ _ _ => rfl) D E]
    exact hq
  have hb := base_front_causal semRule r0 c1w c2Rule openRule vRule H pub
    (c1Q q c1D) (c2Q q c2D) (vQ q vD) (sQ q rand.salts) n0 n1 n2 x htag hpubW hnotref
  let c := mkChoices D E pre sem pub B semRule r0 c1w (c2Rule (Pf 2)) o vRule rhoMsg rhoV
  have hvQ_eq : vQ q vD = vQ q (HonestWordPacking.folded (vRule (Pf 30))) :=
    vQ_foldedPadded q (vRule (Pf 30))
  have hh0 := holds_mk D E pre sem pub B semRule r0 c1w (c2Rule (Pf 2)) o vRule rhoMsg H x hb
    q rhoV data hq' rfl rfl
  have hp_vQ : ⟨storedOf pre H pub F U B, sem⟩ = p := by
    dsimp only [p]; unfold PackedW10.result; rw [← hvQ_eq]; rfl
  have hh := hp_vQ ▸ hh0
  obtain ⟨hparse, hall0⟩ := authenticated_explicitN AspisRR.RoundKS23.node H q
    (semOf Pf semRaw) (oOf Pf openRaw) c1D c2D vD rand.salts pairs
  have hp_roots : p = HonestStoredRoots.result
      (layerN AspisRR.RoundKS23.node H (fun i => H (preimage c1D c2D vD rand.salts 0 i)) 18 0)
      (layerN AspisRR.RoundKS23.node H (fun i => H (preimage c1D c2D vD rand.salts 1 i)) 18 0)
      (layerN AspisRR.RoundKS23.node H (fun i => H (preimage c1D c2D vD rand.salts 2 i)) 18 0)
      (semOf Pf semRaw) (oOf Pf openRaw)
      (c1Q q c1D) (c2Q q c2D) (vQ q vD) (sQ q rand.salts) n0 n1 n2 pairs := by
    dsimp only [p]; unfold PackedW10.result; rw [← hvQ_eq]
    rw [semOf_setRoot_causal Pf semRaw (fun P => root1OfN AspisRR.RoundKS23.node H (HonestWordPacking.c2 (c2Rule P)) rand.salts),
      oOf_setFolded_causal Pf openRaw (fun P => root2OfN AspisRR.RoundKS23.node H (HonestFoldedPadded.foldedPadded (vRule P)) rand.salts),
      result_setRoots_eq]
    dsimp only [r0]
    rw [root0OfN_eq AspisRR.RoundKS23.node H c1D c2D vD rand.salts,
      root1OfN_eq AspisRR.RoundKS23.node H c1D c2D vD rand.salts,
      root2OfN_eq AspisRR.RoundKS23.node H c1D c2D vD rand.salts]
  have hall : (eval H (AspisRR.RoundKS14.mergedAll AspisRR.RoundKS23.node p q)).2 = true := by
    rw [hp_roots]; exact hall0
  have hlow : ∀ i < 34, ∀ P, c.st data q i P = B i P := fun i hi P =>
    HonestExistsW5.finalStep_low _ _ B i hi P
  have hpf_eq : ∀ n ≤ 33, prefixOf (c.S H data q) H c.pub (c.st data q) n = Pf n := fun n hn =>
    HonestExistsW5.prefix_base (c.S H data q) [] H pub (c.st data q) B hlow n hn
  have hchal_eq : ∀ k < 33, chalAt (c.S H data q) H c.pub (c.st data q) k = chalAt [] H pub B k := fun k hk =>
    HonestExistsW5.chal_base (c.S H data q) [] H pub (c.st data q) B hlow k hk
  let runQ : Fin 25 → QM31Exact :=
    chQOf (c.S H data q) H c.pub (c.st data q) c.semRule c.root c.c1 c.c2 hh.sem_rows
  have hprefixQ_read : ∀ n ≤ 33, ∀ i : Fin 25, i.val < n →
      PayloadW10.prefixQ (Pf n) i = runQ i := by
    intro n hn i hi
    rw [← hpf_eq n hn]
    unfold PayloadW10.prefixQ
    rw [readChal_prefix (c.S H data q) H c.pub (c.st data q) n i.val hi,
      ch_clause (c.S H data q) H c.pub (c.st data q) c.semRule c.root c.c1 c.c2 hh.sem_rows i,
      PayloadW10.unlift_lift]
  have hreadChal_eq : ∀ n ≤ 33, ∀ k < n,
      readChal (Pf n) k = g (c.S H data q) H c.pub (c.st data q) k := by
    intro n hn k hk
    rw [← hpf_eq n hn]
    exact readChal_prefix (c.S H data q) H c.pub (c.st data q) n k hk
  have hrunQ0 : runQ 0 = lam := by
    have hc0 := ch_clause (c.S H data q) H c.pub (c.st data q) c.semRule c.root c.c1 c.c2 hh.sem_rows 0
    have h0 := congrArg chalVal (hchal_eq 0 (by omega))
    have hu := congrArg PayloadW10.unlift (hc0.symm.trans h0)
    rw [PayloadW10.unlift_lift] at hu
    exact hu
  have hrunQ1 : runQ 1 = chi := by
    have hc1 := ch_clause (c.S H data q) H c.pub (c.st data q) c.semRule c.root c.c1 c.c2 hh.sem_rows 1
    have h1 := congrArg chalVal (hchal_eq 1 (by omega))
    have hu := congrArg PayloadW10.unlift (hc1.symm.trans h1)
    rw [PayloadW10.unlift_lift] at hu
    exact hu
  have hpole_run : HonestCopyHelper.OffPole (runQ 0) (runQ 1)
      (AspisRefine.WideW1X.mapTrace AspisRefine.WideW1X.embedQ T) := by
    rw [hrunQ0, hrunQ1]; exact hpole0
  have hreg : HelperColumnW8.RegReads IdentifyW6.lift (AspisRefine.WideW1X.pubE x)
      (AspisRefine.WideW1X.mapTrace AspisRefine.WideW1X.embed T) reg := honestReg_reads x T
  have hact : ∀ b, (ActiveW10.activeRows sorted b = true) ↔ R0P.CopyActiveRow b :=
    ActiveW10.hact_rust IdentifyW6.lift (AspisRefine.WideW1X.pubE x)
      (AspisRefine.WideW1X.mapTrace AspisRefine.WideW1X.embed T) reg hreg sched rfl sorted (fun _ => Iff.rfl)
  have hpoleW : HonestCopyHelper.OffPole (IdentifyW6.lift (runQ 0)) (IdentifyW6.lift (runQ 1))
      (AspisRefine.WideW1X.mapTrace AspisRefine.WideW1X.embed T) :=
    AspisRefine.WideW1X.offPole_wide (runQ 0) (runQ 1) T hpole_run
  have hME : HonestMaskReads.Agree
      (AspisRefine.WideW1X.mapTrace AspisRefine.WideW1X.embed C)
      (AspisRefine.WideW1X.mapTrace AspisRefine.WideW1X.embed T) :=
    fun c' b' hnm => congrArg AspisRefine.WideW1X.embed (hM c' b' hnm)
  obtain ⟨h1H, hh1H, -⟩ := HelperColumnW8.col26_generic IdentifyW6.lift (AspisRefine.WideW1X.pubE x)
    (AspisRefine.WideW1X.mapTrace AspisRefine.WideW1X.embed T)
    (AspisRefine.WideW1X.mapTrace AspisRefine.WideW1X.embed C)
    (runQ 0) (runQ 1) reg (fun b => ActiveW10.activeRows sorted b = true) padQ hreg hpoleW hp hact
    hME
  have hh1_prefix : ∀ n, 2 ≤ n → n ≤ 33 → h1OfPrefix reg sorted padQ (Pf n) = h1H := by
    intro n hlo hhi
    unfold h1OfPrefix
    rw [hprefixQ_read n hhi 0 (by omega), hprefixQ_read n hhi 1 (by omega), hh1H]
    rfl
  let preRun : Fin 14 → QM31Exact := fun i => runQ ⟨i.val, by omega⟩
  let base0 : RustSem :=
    { C := C, h1 := h1H, g := rand.gCol, d := dCol,
      pad := fun b => IdentifyW6.lift (padQ b), chQ := fun _ => 0,
      maskFn := honestMaskFn, claimsFn := fun _ _ _ => 0, termFn := fun _ _ => 0 }
  let r : RustSem :=
    { C := C, h1 := h1H, g := rand.gCol, d := dCol,
      pad := fun b => IdentifyW6.lift (padQ b), chQ := runQ,
      maskFn := honestMaskFn,
      claimsFn := PointClaimsW7.claimsRust base0,
      termFn := honestTermFn sw.pubR sw.sp sw.hsem sw.pc checks preRun }
  let mH : Coeffs := OpeningRustW12.mixedCoeffs (mBaseOf C) (mC2Of h1H rand.gCol) (m28Of dCol)
  have hmH_eq : mH = coeffsOfRust r := rfl
  have hcoeffs_prefix : ∀ n, 2 ≤ n → n ≤ 33 → coeffsRuleOfR C rand.gCol dCol reg sorted padQ (Pf n) = mH := by
    intro n hlo hhi
    unfold coeffsRuleOfR
    rw [hh1_prefix n hlo hhi]
  let rr : Rows := OpeningW10.runRows (c.S H data q) H c.pub (c.st data q) c.semRule c.root c.c1 c.c2 hh.sem_rows
  let g27 := g (c.S H data q) H c.pub (c.st data q) 27
  let g28 := g (c.S H data q) H c.pub (c.st data q) 28
  let g29 := g (c.S H data q) H c.pub (c.st data q) 29
  let g30 := g (c.S H data q) H c.pub (c.st data q) 30
  have hvC_eq : vRule (Pf 30) = HonestOpeningFolds.V mH g27 g29 := by
    unfold vRule vRuleOfR
    rw [hcoeffs_prefix 30 (by omega) (by omega),
      hreadChal_eq 30 (by omega) 27 (by omega),
      hreadChal_eq 30 (by omega) 29 (by omega)]
  have hc2C_eq : c2Rule (Pf 2) = rustC2Word (mC2Of h1H rand.gCol) := by
    unfold c2Rule c2RuleOfR
    rw [hh1_prefix 2 (by omega) (by omega)]
  let rt2 : State := root2OfN AspisRR.RoundKS23.node H (HonestFoldedPadded.foldedPadded (HonestOpeningFolds.V mH g27 g29)) rand.salts
  have hcs_eq : ∀ n, 25 ≤ n → n ≤ 33 →
      List.ofFn (fun i : Fin 25 => ComposeW8.lowOf (PayloadW10.prefixQ (Pf n) i)) =
        OpeningW10.lowChallenges (c.S H data q) H c.pub (c.st data q) c.semRule c.root c.c1 c.c2 hh.sem_rows := by
    intro n hlo hhi
    unfold OpeningW10.lowChallenges
    exact congrArg List.ofFn (funext fun i =>
      congrArg ComposeW8.lowOf (hprefixQ_read n hhi i (by have := i.isLt; omega)))
  have ho_eq : oOf Pf openRule = HonestOpeningFolds.payloads mH rr g27 g28 g29 g30 rt2 := by
    refine oOf_setFolded_payloads_eq Pf (coeffsRuleOfR C rand.gCol dCol reg sorted padQ) rowsRuleOf
      (fun P => root2OfN AspisRR.RoundKS23.node H (HonestFoldedPadded.foldedPadded (vRuleOfR C rand.gCol dCol reg sorted padQ P)) rand.salts)
      (fun P => root2OfN AspisRR.RoundKS23.node H (HonestFoldedPadded.foldedPadded (vRule P)) rand.salts)
      mH rr g27 g28 g29 g30 rt2
      (fun n hlo hhi => hcoeffs_prefix n (by omega) (by omega))
      ?_ ?_ ?_ ?_ ?_ ?_
      (fun n hlo hhi => hreadChal_eq n (by omega) 27 (by omega))
      (fun n hlo hhi => hreadChal_eq n (by omega) 28 (by omega))
      (fun n hlo hhi => hreadChal_eq n (by omega) 29 (by omega))
      (hreadChal_eq 31 (by omega) 30 (by omega))
      (congrArg (fun v => root2OfN AspisRR.RoundKS23.node H (HonestFoldedPadded.foldedPadded v) rand.salts) hvC_eq)
    · have hcs25 := hcs_eq 25 (by omega) (by omega)
      exact row25_congr_rows mH (rowsRuleOf (Pf 25)) rr
        (rows_eq_1 _ _ _ _ _ _ hcs25) (rows_eq_2 _ _ _ _ _ _ hcs25)
        (rows_eq_3 _ _ _ _ _ _ hcs25) (rows_eq_4 _ _ _ _ _ _ hcs25)
    · exact row26_congr_rows mH (rowsRuleOf (Pf 26)) rr
        (rows_eq_5 _ _ _ _ _ _ (hreadChal_eq 26 (by omega) 25 (by omega)))
    · exact row27_congr_rows mH (rowsRuleOf (Pf 27)) rr
        (rows_eq_6 _ _ _ _ _ _ (hreadChal_eq 27 (by omega) 26 (by omega)))
    · exact row28_congr_rows mH (rowsRuleOf (Pf 28)) rr g27 (rows_eq_0 _ _ _ _ _ _)
    · unfold rowsRuleOf rr OpeningW10.runRows
      rw [hcs_eq 29 (by omega) (by omega),
        hreadChal_eq 29 (by omega) 25 (by omega),
        hreadChal_eq 29 (by omega) 26 (by omega)]
    · unfold rowsRuleOf rr OpeningW10.runRows
      rw [hcs_eq 30 (by omega) (by omega),
        hreadChal_eq 30 (by omega) 25 (by omega),
        hreadChal_eq 30 (by omega) 26 (by omega)]
  have hmatch : MatchW9.MatchW9 data q (batch mH g27) := by
    have hm := OpeningW10.match_of_rows (c.S H data q) H c.pub (c.st data q)
      c.semRule c.root c.c1 c.c2 hh.sem_rows
      mH (oOf Pf openRule) rt2 q (semOf Pf semRule)
      c1w (rustC2Word (mC2Of h1H rand.gCol)) rand.salts n0 n1 n2 pairs
      ho_eq (OpeningRustW12.rustWords_eq_hw (mBaseOf C) (mC2Of h1H rand.gCol) (m28Of dCol))
    have hp_match : PackedW10.result q c.root (semOf Pf semRule) (oOf Pf openRule)
        c1w (rustC2Word (mC2Of h1H rand.gCol)) (HonestOpeningFolds.V mH g27 g29) rand.salts n0 n1 n2 pairs = p := by
      simp only [p, c, mkChoices, hc2C_eq, hvC_eq]
    rw [hp_match] at hm
    have hdata_eq : data = dataOf (c.S H data q) H c.pub (c.st data q) (oOf Pf openRule) c.semRule p q := hh.data_eq
    rw [hdata_eq]
    exact hm
  have h14 : SemanticPayloadView.claimAt14 (semAt (c.S H data q) H c.pub (c.st data q) c.semRule) =
      IdentifyW6.lift r.maskSum := by
    rw [PayloadW10.claim_semAt, hpf_eq 14 (by omega)]
    change SemanticPayloadView.claimAt14 (HonestStoredRoots.setRoot (semRaw (Pf 14)) _) = _
    rw [setRoot_claimAt14]
    dsimp only [semRaw, semRuleRawOfR]
    rw [PayloadW10.payload_claim]
    refine congrArg IdentifyW6.lift (maskSum_eq_of_fields
      (rustSemOfPrefixR sw.pubR sw.sp sw.hsem sw.pc C rand.gCol dCol reg sorted padQ checks (Pf 14))
      r rfl (hh1_prefix 14 (by omega) (by omega)) rfl rfl rfl)
  have hcoef : ∀ j k, (SemanticPayloadView.coeffAt
        (semAt (c.S H data q) H c.pub (c.st data q) c.semRule) j k).val =
      IdentifyW6.lift ((r.round j).coeff k.val) := by
    intro j k
    rw [PayloadW10.coeff_semAt, hpf_eq (15 + j.val) (by have := j.isLt; omega)]
    change (SemanticPayloadView.coeffAt (HonestStoredRoots.setRoot (semRaw (Pf (15 + j.val))) _) j k).val = _
    rw [setRoot_coeffAt]
    dsimp only [semRaw, semRuleRawOfR]
    rw [PayloadW10.payload_coeff]
    dsimp only [ComposeW8.lowOf]
    refine congrArg (fun p : Polynomial QM31Exact => IdentifyW6.lift (p.coeff k.val)) ?_
    have hh1j : h1OfPrefix reg sorted padQ (Pf (15 + j.val)) = h1H :=
      hh1_prefix (15 + j.val) (by omega) (by have := j.isLt; omega)
    have hprej : (fun i : Fin 14 => PayloadW10.prefixQ (Pf (15 + j.val)) ⟨i.val, by omega⟩) = preRun :=
      funext fun i => hprefixQ_read (15 + j.val) (by have := j.isLt; omega) ⟨i.val, by omega⟩
        (by change i.val < 15 + j.val; have := i.isLt; omega)
    have hsem_eq : rustSemOfPrefixR sw.pubR sw.sp sw.hsem sw.pc C rand.gCol dCol reg sorted padQ
        checks (Pf (15 + j.val)) = PayloadW10.withQ r (PayloadW10.prefixQ (Pf (15 + j.val))) := by
      unfold rustSemOfPrefixR PayloadW10.withQ
      dsimp only
      rw [hh1j, hprej]
    rw [hsem_eq]
    exact (PayloadW10.round_causal r (PayloadW10.prefixQ (Pf (15 + j.val))) r.chQ j
      (hprefixQ_read (15 + j.val) (by have := j.isLt; omega) 14 (by omega))
      (fun i hi => hprefixQ_read (15 + j.val) (by have := j.isLt; omega) ⟨15 + i.val, by omega⟩
        (by change 15 + i.val < 15 + j.val; omega))).trans
      (congrArg (fun s => s.round j) (withQ_self r))
  have hclaims_eq : r.claimsFn = PointClaimsW7.claimsRust r :=
    claimsRust_eq_of_cols base0 r rfl rfl rfl rfl
  have h25 : c.o.row25 = beforeZ0 (r.claimsFn r.alpha)
      (fun l => LibraW6.extraRust (LibraW6.dcOf (r.cols l)) (r.alpha 8) (r.alpha 9)) := by
    change oOf Pf openRule = _ at ho_eq
    change (oOf Pf openRule).row25 = _
    rw [ho_eq, hclaims_eq, payloads_row25, hmH_eq]
    refine row25_eq_beforeZ0 r
      (OpeningW10.lowChallenges (c.S H data q) H c.pub (c.st data q) c.semRule c.root c.c1 c.c2 hh.sem_rows)
      (g (c.S H data q) H c.pub (c.st data q) 25) (g (c.S H data q) H c.pub (c.st data q) 26) ?_
    intro k
    unfold SelectedOpeningFunctionals.alpha OpeningW10.lowChallenges
    simp only [List.map_ofFn, List.getD_eq_getElem?_getD, List.getElem?_ofFn,
      dif_pos (show 15 + k.val < 25 by omega), Option.getD_some]
    rfl
  have ht : TerminalW7.TermRun r x :=
    honestTermRun x w hw.1 sw.pubR sw.sp sw.hsem sw.hpub sw.pc sw.hprov sw.hfeeCanon r rfl
  have htrace : TraceOK r x w := by
    refine ⟨hw.1.1.1, HelperColumnW8.proverPad_map IdentifyW6.lift padQ hp, ?_⟩
    by_cases hv : x.variant = .withdrawal
    · left
      have hT : T = HonestCopyHelper.traceOf x w hw.1.1.1.1 hv := by
        show honestTrace x w hw.1 = _
        unfold honestTrace
        split
        · rfl
        · rename_i h; rw [hv] at h; cases h
      refine ⟨hv, ?_, ?_⟩
      · intro c' b' hnm; exact (hM c' b' hnm).trans (congrFun (congrFun hT c') b')
      · rw [← hT]; exact hpole_run
    · right
      have hv' : x.variant = .privateTransfer := by
        cases hxv : x.variant
        · rfl
        · exact absurd hxv hv
      have hT : T = HonestCopyHelper.traceOfT x w hw.1.1.1 hv' := by
        show honestTrace x w hw.1 = _
        unfold honestTrace
        split
        · rename_i h; rw [hv'] at h; cases h
        · rfl
      refine ⟨hv', ?_, ?_⟩
      · intro c' b' hnm; exact (hM c' b' hnm).trans (congrFun (congrFun hT c') b')
      · rw [← hT]; exact hpole_run
  have harith : AspisR33.arithmeticSR33 p q (erased D E (c.S H data q) H c.pub (c.st data q) 40) = true :=
    ComposeW11.complete_w11_wallet x w hw.1 H p q _ data (batch mH g27) c hh r
      rfl h14 hcoef h25 T reg sched rfl sorted (fun _ => Iff.rfl)
      padQ hh1H rfl hp hreg hM hpole_run (honestMaskFn_def r rfl) hclaims_eq ht htrace hmatch
  have hhit := hitMass_verifier_of_holds AspisRR.RoundKS23.node c x H p q _ data hh htag hall harith
  simpa [Accepts, AcceptsAt, c, mkChoices, pf] using hhit

end AspisRefine.HonestExplicitAcceptW17
end
