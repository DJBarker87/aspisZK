import PlatformWord
import AspisHonestExplicitAcceptW17
import CpTracePack
import CpAlignEmittedBase

/-!
# CpAlign Part 2(b) Stage 1: Exact Merkle Tree, Root, and Merged-Multiproof Alignment (`CpAlignMerkleTrees`)

Proves the exact model-to-model equality between PVSim's three Merkle trees (`C1` tag `0x71`,
`C2` tag `0xf1`, `folded` tag `0x72`) and G32's `AspisRefine.NodeMerkleW14.layerN
AspisRR.RoundKS23.node`, plus byte-for-byte equality of ALL THREE padded merged multiproof slots
(`27,072` bytes = offsets `28,359..55,431` of `inp.stored`):

1. **Oracle frame address identity**:
   - `saltedLeafAddress tag payload salt = BinMerkle32Leaf.leafInput tag payload (bytes salt)`
   - `nodeAddress l r = AspisRR.RoundKS23.node (children l r)`
   - `c2Address` rewrites `0x71 → 0xf1` on leaves and fixes binary parent nodes `0x12`.
   - `foldedAddress6` rewrites `0x71 → 0x72` on leaves and fixes binary parent nodes `0x12`.
2. **All-depth Merkle tree & root equality**:
   - `foldRow_c1_eq_layerN` & `root0_pvsim_eq_g32` (`C1` tree and root `r0`)
   - `foldRow_c2_eq_layerN` & `root1_pvsim_eq_g32` (`C2` tree and root `r1`)
   - `foldRow_folded_eq_layerN` & `root2_pvsim_eq_g32` (`folded` tree and root `r2`)
3. **Exact merged multiproof slot byte equality (`paddedTreeSlot_eq_slotBytesN`)**:
   - For every tree `kind : Fin 3`, when `M = kept q kind.val` and `nodeVal` agrees with
     `layerN AspisRR.RoundKS23.node` on all `d < 18, pos < 2^(18 - d)`,
     `(paddedTreeSlot kind.val M (nodeVal kind.val)).map codecByte =
       slotBytesN AspisRR.RoundKS23.node H (preimage c1 c2 v s kind.val) q kind`.
   - Discharges `CoreAndStageDAlign.merged_slots_eq` (`27,072` bytes) purely from leaf + query
     equality.
-/

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

noncomputable section
namespace CpAlign

open Aeneas Aeneas.Std ProverAspis
open AspisV8R19.DuplexFrames AspisV8R19.SourceDuplexStep
open AspisRR.Repaired
open AspisR1 AspisR1.OraclePortFrozenOrder AspisR1.OracleDecisionMultiTree
open AspisR1.OraclePortCompactDraft AspisR1.OraclePortSelectedDraft
open AspisR1.OraclePortBatchDraft AspisR1.OraclePortStoredDecisionDraftC4
open AspisRefine
open MixedLeafEncoding FoldedLeafCodec
open HonestSparseTree HonestSparseRoot HonestMerkleSlotW5 HonestMerkleWireW5
open HonestPackedOpenings HonestAuthenticationAssembly
open AspisRefine.NodeMerkleW14 AspisRefine.HonestExplicitAcceptW17
open PVSim PVSim.PModel PVSim.Semantic PVSim.Causal
open CpLink CpTrace

attribute [local instance] Classical.propDecidable

/-! ## 1. Exact Oracle Frame Address Identities -/

theorem saltedLeafAddress_eq_leafInput (tag : Fin 256) (p : Bytes) (s : State) :
    AspisRR.Fixed.saltedLeafAddress tag p s =
      AspisR1.BinMerkle32Leaf.leafInput tag p (bytes s) := rfl

theorem nodeAddress_eq_ks23 (l r : State) :
    AspisRR.Fixed.nodeAddress l r =
      AspisRR.RoundKS23.node (children l r) := by
  simp [AspisRR.Fixed.nodeAddress, AspisRR.RoundKS23.node, AspisRR.RoundKS9.nodeC, children]

theorem c2Address_saltedLeaf (p : Bytes) (s : State) :
    Semantic.c2Address (AspisRR.Fixed.saltedLeafAddress 0x71 p s) =
      AspisR1.BinMerkle32Leaf.leafInput 0xf1 p (bytes s) := by
  simp [Semantic.c2Address, AspisRR.Fixed.saltedLeafAddress, AspisR1.BinMerkle32Leaf.leafInput]

theorem c2Address_node (l r : State) :
    Semantic.c2Address (AspisRR.Fixed.nodeAddress l r) =
      AspisRR.RoundKS23.node (children l r) := by
  have h0 : Semantic.c2Address (AspisRR.Fixed.nodeAddress l r) = AspisRR.Fixed.nodeAddress l r := by
    simp [Semantic.c2Address, AspisRR.Fixed.nodeAddress]
  rw [h0, nodeAddress_eq_ks23]

theorem foldedAddress6_saltedLeaf (p : Bytes) (s : State) :
    foldedAddress6 (AspisRR.Fixed.saltedLeafAddress 0x71 p s) =
      AspisR1.BinMerkle32Leaf.leafInput 0x72 p (bytes s) := by
  simp [foldedAddress6, AspisRR.Fixed.saltedLeafAddress, AspisR1.BinMerkle32Leaf.leafInput]

theorem foldedAddress6_node (l r : State) :
    foldedAddress6 (AspisRR.Fixed.nodeAddress l r) =
      AspisRR.RoundKS23.node (children l r) := by
  have h0 : foldedAddress6 (AspisRR.Fixed.nodeAddress l r) = AspisRR.Fixed.nodeAddress l r := by
    simp [foldedAddress6, AspisRR.Fixed.nodeAddress]
  rw [h0, nodeAddress_eq_ks23]

/-! ## 2. Exact All-Depth Merkle Layer & Root Equality (`C1`, `C2`, `folded`) -/

/-- Generic binary fold congruence: if `H_pv` agrees with `H_g32` on leaf addresses (`i < 2^h`)
and on all binary parent node addresses, then `PModel.foldRow` equals `layerN AspisRR.RoundKS23.node`
at every depth `d ≤ h` and every position `pos < 2^(h - d)`. -/
theorem foldRow_eq_layerN_gen (x : AspisRR.Public) (H_pv H_g32 : Bytes → State)
    (d : PModel.Input) (leaves : Nat → State) (h : Nat)
    (hleaf : ∀ i, i < 2 ^ h → PModel.leafWord x H_pv d i = leaves i)
    (hnode : ∀ l r : State,
      H_pv (frameAddress x (.node l r)) = H_g32 (AspisRR.RoundKS23.node (children l r))) :
    ∀ depth, depth ≤ h → ∀ pos, pos < 2 ^ (h - depth) →
      PModel.foldRow x H_pv d depth pos = layerN AspisRR.RoundKS23.node H_g32 leaves depth pos := by
  intro depth
  induction depth with
  | zero =>
    intro _ pos hpos
    simpa [PModel.foldRow, layerN] using hleaf pos hpos
  | succ depth ih =>
    intro hle pos hpos
    have hpow : 2 ^ (h - depth) = 2 * 2 ^ (h - (depth + 1)) := by
      have : h - depth = (h - (depth + 1)) + 1 := by omega
      rw [this, Nat.pow_succ, Nat.mul_comm]
    have h0 : 2 * pos < 2 ^ (h - depth) := by omega
    have h1 : 2 * pos + 1 < 2 ^ (h - depth) := by omega
    simp only [PModel.foldRow, PModel.parentRow, layerN]
    rw [ih (by omega) (2 * pos) h0, ih (by omega) (2 * pos + 1) h1]
    exact hnode _ _

/-- **C1 tree & root equality**: at all depths `0..18` and root `r0`. -/
theorem foldRow_c1_eq_layerN (x : AspisRR.Public) (H : Bytes → State)
    (d1 : PModel.Input) (c1 : Nat → C1) (s : Nat → Nat → State)
    (hpay : ∀ i, i < 2 ^ 18 → d1.payload i = encodeC1 (c1 i))
    (hsalt : ∀ i, i < 2 ^ 18 → d1.salt i = s 0 i) :
    ∀ depth, depth ≤ 18 → ∀ pos, pos < 2 ^ (18 - depth) →
      PModel.foldRow x H d1 depth pos =
        layerN AspisRR.RoundKS23.node H
          (fun i => H (BinMerkle32Leaf.leafInput 0x71 (encodeC1 (c1 i)) (bytes (s 0 i)))) depth pos := by
  apply foldRow_eq_layerN_gen x H H d1 _ 18
  · intro i hi
    simp only [PModel.leafWord, frameAddress, saltedLeafAddress_eq_leafInput, hpay i hi, hsalt i hi]
  · intro l r
    simp only [frameAddress, nodeAddress_eq_ks23]

theorem root0_pvsim_eq_g32 (x : AspisRR.Public) (H : Bytes → State)
    (d1 : PModel.Input) (c1 : Nat → C1) (s : Nat → Nat → State)
    (hpay : ∀ i, i < 2 ^ 18 → d1.payload i = encodeC1 (c1 i))
    (hsalt : ∀ i, i < 2 ^ 18 → d1.salt i = s 0 i) :
    PModel.foldRow x H d1 18 0 = root0OfN AspisRR.RoundKS23.node H c1 s :=
  foldRow_c1_eq_layerN x H d1 c1 s hpay hsalt 18 (le_refl 18) 0 (by decide)

/-- **C2 tree & root equality**: at all depths `0..18` and root `r1`. -/
theorem foldRow_c2_eq_layerN (x : AspisRR.Public) (H : Bytes → State)
    (d2 : PModel.Input) (c2 : Nat → C2) (s : Nat → Nat → State)
    (hpay : ∀ i, i < 2 ^ 18 → d2.payload i = encodeC2 (c2 i))
    (hsalt : ∀ i, i < 2 ^ 18 → d2.salt i = s 1 i) :
    ∀ depth, depth ≤ 18 → ∀ pos, pos < 2 ^ (18 - depth) →
      PModel.foldRow x (Semantic.c2Hash H) d2 depth pos =
        layerN AspisRR.RoundKS23.node H
          (fun i => H (BinMerkle32Leaf.leafInput 0xf1 (encodeC2 (c2 i)) (bytes (s 1 i)))) depth pos := by
  apply foldRow_eq_layerN_gen x (Semantic.c2Hash H) H d2 _ 18
  · intro i hi
    simp only [PModel.leafWord, Semantic.c2Hash, frameAddress, c2Address_saltedLeaf, hpay i hi, hsalt i hi]
  · intro l r
    simp only [Semantic.c2Hash, frameAddress, c2Address_node]

theorem root1_pvsim_eq_g32 (x : AspisRR.Public) (H : Bytes → State)
    (d2 : PModel.Input) (c2 : Nat → C2) (s : Nat → Nat → State)
    (hpay : ∀ i, i < 2 ^ 18 → d2.payload i = encodeC2 (c2 i))
    (hsalt : ∀ i, i < 2 ^ 18 → d2.salt i = s 1 i) :
    Semantic.root x H d2 18 = root1OfN AspisRR.RoundKS23.node H c2 s :=
  foldRow_c2_eq_layerN x H d2 c2 s hpay hsalt 18 (le_refl 18) 0 (by decide)

/-- **Folded tree & root equality**: at all depths `0..18` and root `r2`. -/
theorem foldRow_folded_eq_layerN (x : AspisRR.Public) (H : Bytes → State)
    (d3 : PModel.Input) (v : Nat → Folded) (s : Nat → Nat → State)
    (hpay : ∀ i, i < 2 ^ 18 → d3.payload i = encodeFolded (v i))
    (hsalt : ∀ i, i < 2 ^ 18 → d3.salt i = s 2 i) :
    ∀ depth, depth ≤ 18 → ∀ pos, pos < 2 ^ (18 - depth) →
      PModel.foldRow x (foldedHash6 H) d3 depth pos =
        layerN AspisRR.RoundKS23.node H
          (fun i => H (BinMerkle32Leaf.leafInput 0x72 (encodeFolded (v i)) (bytes (s 2 i)))) depth pos := by
  apply foldRow_eq_layerN_gen x (foldedHash6 H) H d3 _ 18
  · intro i hi
    simp only [PModel.leafWord, foldedHash6, frameAddress, foldedAddress6_saltedLeaf, hpay i hi, hsalt i hi]
  · intro l r
    simp only [foldedHash6, frameAddress, foldedAddress6_node]

theorem root2_pvsim_eq_g32 (x : AspisRR.Public) (H : Bytes → State)
    (d3 : PModel.Input) (v : Nat → Folded) (s : Nat → Nat → State)
    (hpay : ∀ i, i < 2 ^ 18 → d3.payload i = encodeFolded (v i))
    (hsalt : ∀ i, i < 2 ^ 18 → d3.salt i = s 2 i) :
    foldedRoot6 x H d3 18 = root2OfN AspisRR.RoundKS23.node H v s :=
  foldRow_folded_eq_layerN x H d3 v s hpay hsalt 18 (le_refl 18) 0 (by decide)

/-! ## 3. Exact Merged Multiproof Slot Equality (`paddedTreeSlot = slotBytesN`) -/

private theorem merkleSib_eq_siblingIndex (x : Nat) :
    merkleSib x = siblingIndex x := by
  unfold merkleSib siblingIndex
  apply Nat.eq_of_testBit_eq
  intro i
  rw [Nat.testBit_xor]
  by_cases h : x % 2 = 0
  · rw [if_pos h]
    cases i with
    | zero =>
      simp only [Nat.testBit_zero, Nat.mod_two_of_bodd]
      have hx1 : (x + 1) % 2 = 1 := by omega
      simp [hx1]
    | succ i' =>
      have hdiv : (x + 1) / 2 = x / 2 := by omega
      simp [Nat.testBit_succ, hdiv]
  · rw [if_neg h]
    cases i with
    | zero =>
      simp only [Nat.testBit_zero]
      have hx0 : x % 2 = 1 := by omega
      have hx1 : (x - 1) % 2 = 0 := by omega
      simp [hx0, hx1]
    | succ i' =>
      have hdiv : (x - 1) / 2 = x / 2 := by omega
      simp [Nat.testBit_succ, hdiv]

private theorem paired_iff_merkleSib {x y : Nat} (hlt : x < y) :
    paired x y ↔ y = merkleSib x := by
  rw [merkleSib_eq_siblingIndex]
  unfold paired siblingIndex
  by_cases he : x % 2 = 0
  · simp [he]
  · simp only [he, false_and, ↓reduceIte, false_iff]
    omega

private theorem siblingStep_eq_constructLevelN
    (node : AspisRR.RoundKS14.Node) (H : Bytes → State)
    (f g : Nat → State) :
    ∀ (fuel : Nat) (L : List Nat), L.length ≤ fuel → L.Pairwise (· < ·) →
      (siblingStep L).1.flatMap (fun s => bytes (f s)) =
        (constructLevelN node H (fun i => f (siblingIndex i)) fuel (live g L)).2 ∧
      (siblingStep L).2 = (countLevel fuel L).1
  | 0, [], _, _ => ⟨rfl, rfl⟩
  | 0, _ :: _, hlen, _ => by simp at hlen
  | _ + 1, [], _, _ => ⟨rfl, rfl⟩
  | fuel + 1, [x], _, _ => by
      have h0 : (constructLevelN node H (fun i => f (siblingIndex i)) fuel []).2 = [] := by
        cases fuel <;> rfl
      have h1 : (countLevel fuel []).1 = [] := by
        cases fuel <;> rfl
      simp [siblingStep, live, constructLevelN, countLevel, merkleSib_eq_siblingIndex, h0, h1]
  | fuel + 1, x :: y :: rest, hlen, hpw => by
      have hxy : x < y := List.rel_of_pairwise_cons hpw List.mem_cons_self
      have hpw_yr : (y :: rest).Pairwise (· < ·) := (List.pairwise_cons.mp hpw).2
      have hpw_r : rest.Pairwise (· < ·) := (List.pairwise_cons.mp hpw_yr).2
      have hiff := paired_iff_merkleSib hxy
      simp only [List.length_cons] at hlen
      by_cases hp : paired x y
      · have hm : y = merkleSib x := hiff.mp hp
        have ih := siblingStep_eq_constructLevelN node H f g fuel rest (by omega) hpw_r
        simp only [siblingStep, if_pos hm, live, List.map_cons, constructLevelN, countLevel,
          decide_eq_true hp, ↓reduceIte, List.drop_succ_cons, List.drop_zero, List.nil_append]
        exact ⟨ih.1, congrArg (x / 2 :: ·) ih.2⟩
      · have hm : y ≠ merkleSib x := fun h => hp (hiff.mpr h)
        have hlen_yr : (y :: rest).length ≤ fuel := by simp only [List.length_cons] at hlen ⊢; omega
        have ih := siblingStep_eq_constructLevelN node H f g fuel (y :: rest) hlen_yr hpw_yr
        simp only [siblingStep, ite_eq_right hm, live, List.map_cons, constructLevelN, countLevel,
          decide_eq_false hp, Bool.false_eq_true, ↓reduceIte, List.flatMap_cons]
        rw [merkleSib_eq_siblingIndex]
        have ih1 : (siblingStep (y :: rest)).1.flatMap (fun s => bytes (f s)) =
            (constructLevelN node H (fun i => f (siblingIndex i)) fuel ((y, g y) :: List.map (fun i => (i, g i)) rest)).2 :=
          ih.1
        exact ⟨congrArg (bytes (f (siblingIndex x)) ++ ·) ih1, congrArg (x / 2 :: ·) ih.2⟩

private theorem siblingStep_fst_lt :
    ∀ (L : List Nat) (h : Nat), (∀ i ∈ L, i < 2 ^ (h + 1)) →
      ∀ s ∈ (siblingStep L).1, s < 2 ^ (h + 1)
  | [], _, _, s, hs => by simp [siblingStep] at hs
  | [x], h, hb, s, hs => by
      simp only [siblingStep, List.mem_singleton] at hs
      subst hs
      have hx := hb x List.mem_cons_self
      rw [merkleSib_eq_siblingIndex]; unfold siblingIndex
      have hpow : 2 ^ (h + 1) = 2 * 2 ^ h := by ring
      rw [hpow] at hx ⊢
      split <;> omega
  | x :: y :: rest, h, hb, s, hs => by
      by_cases heq : y = merkleSib x
      · simp only [siblingStep, if_pos heq] at hs
        exact siblingStep_fst_lt rest h
          (fun i hi => hb i (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hi))) s hs
      · simp only [siblingStep, if_neg heq, List.mem_cons] at hs
        rcases hs with rfl | htail
        · have hx := hb x List.mem_cons_self
          rw [merkleSib_eq_siblingIndex]; unfold siblingIndex
          have hpow : 2 ^ (h + 1) = 2 * 2 ^ h := by ring
          rw [hpow] at hx ⊢
          split <;> omega
        · exact siblingStep_fst_lt (y :: rest) h
            (fun i hi => hb i (List.mem_cons_of_mem _ hi)) s htail

private theorem suppliedPositionsFrom_bytes_eq_constructTreeN
    (node : AspisRR.RoundKS14.Node) (H : Bytes → State) (leaves : Nat → State)
    (nv : Nat × Nat → Array U8 32#usize) :
    ∀ (rem depth : Nat) (L : List Nat),
      L.Pairwise (· < ·) →
      (∀ i ∈ L, i < 2 ^ rem) →
      (∀ d, depth ≤ d → d < depth + rem → ∀ pos, pos < 2 ^ (depth + rem - d) →
        (nv (d, pos)).val.map codecByte = bytes (layerN node H leaves d pos)) →
      (((suppliedPositionsFrom depth rem L).map (fun p => (nv p).val)).flatten).map codecByte =
        (constructTreeN node H leaves depth rem L).2
  | 0, _, _, _, _, _ => by simp [suppliedPositionsFrom, constructTreeN]
  | rem + 1, depth, L, hpw, hb, hnv => by
      unfold suppliedPositionsFrom constructTreeN
      rw [List.map_append, List.flatten_append, List.map_append]
      have hstep := siblingStep_eq_constructLevelN node H
        (layerN node H leaves depth) (layerN node H leaves depth) L.length L (le_refl _) hpw
      have hhead :
          ((((siblingStep L).1.map (fun s => (depth, s))).map (fun p => (nv p).val)).flatten).map codecByte =
          (siblingStep L).1.flatMap (fun s => bytes (layerN node H leaves depth s)) := by
        rw [List.map_map, List.map_flatten, List.map_map, List.flatMap_def]
        congr 1
        apply List.map_congr_left
        intro s hs
        have hslt : s < 2 ^ (rem + 1) := siblingStep_fst_lt L rem hb s hs
        have hsub : depth + (rem + 1) - depth = rem + 1 := by omega
        exact hnv depth (le_refl _) (by omega) s (by rw [hsub]; exact hslt)
      have hpw2 : (siblingStep L).2.Pairwise (· < ·) := siblingStep_next_pairwise L hpw
      have hb2 : ∀ i ∈ (siblingStep L).2, i < 2 ^ rem := by
        intro i hi
        obtain ⟨x, hx, rfl⟩ := (siblingStep_next_mem L i).mp hi
        have hxlt := hb x hx
        have hpow : 2 ^ (rem + 1) = 2 * 2 ^ rem := by ring
        rw [hpow] at hxlt
        omega
      have htail := suppliedPositionsFrom_bytes_eq_constructTreeN node H leaves nv rem (depth + 1)
        (siblingStep L).2 hpw2 hb2 (fun d hd1 hd2 pos hpos => by
          have hsub : depth + (rem + 1) - d = (depth + 1) + rem - d := by omega
          exact hnv d (by omega) (by omega) pos (by rw [hsub]; exact hpos))
      rw [hhead, hstep.1, htail, hstep.2]

private theorem oneTxSlotNodes_eq_mergedCapacity (kind : Fin 3) :
    oneTxSlotNodes kind.val = AspisOneTx.mergedCapacity kind.val := by
  fin_cases kind <;> rfl

/-- **Single-tree merged multiproof slot equality**:
`(paddedTreeSlot kind.val M nv).map codecByte = slotBytesN ... q kind`
whenever `M = kept q kind.val` and `nv` matches `layerN AspisRR.RoundKS23.node` on all
depths `0..17` and indices `< 2^(18 - d)`. -/
theorem paddedTreeSlot_eq_slotBytesN
    (H : Bytes → State)
    (c1 : Nat → C1) (c2 : Nat → C2) (v : Nat → Folded) (s : Nat → Nat → State)
    (q : Fin 22 → Fin 262144) (kind : Fin 3)
    (M : List Nat) (hM : M = kept q kind.val)
    (nv : Nat × Nat → Array U8 32#usize)
    (hnv : ∀ d, d < 18 → ∀ pos, pos < 2 ^ (18 - d) →
      (nv (d, pos)).val.map codecByte =
        bytes (layerN AspisRR.RoundKS23.node H
          (fun i => H (preimage c1 c2 v s kind.val i)) d pos)) :
    (paddedTreeSlot kind.val M nv).map codecByte =
      slotBytesN AspisRR.RoundKS23.node H (preimage c1 c2 v s kind.val) q kind := by
  subst hM
  have hshape := kept_shape q kind.val
  have hraw : (((suppliedPositions 18 (kept q kind.val)).map (fun p => (nv p).val)).flatten).map codecByte =
      (constructTreeN AspisRR.RoundKS23.node H
        (fun i => H (preimage c1 c2 v s kind.val i)) 0 18 (kept q kind.val)).2 :=
    suppliedPositionsFrom_bytes_eq_constructTreeN AspisRR.RoundKS23.node H
      (fun i => H (preimage c1 c2 v s kind.val i)) nv 18 0 (kept q kind.val)
      hshape.2.2.1 (fun i hi => by simpa using hshape.2.2.2.1 i hi)
      (fun d _ hd pos hpos => hnv d (by omega) pos (by simpa using hpos))
  have hlen_raw : (((suppliedPositions 18 (kept q kind.val)).map (fun p => (nv p).val)).flatten).length =
      (constructTreeN AspisRR.RoundKS23.node H
        (fun i => H (preimage c1 c2 v s kind.val i)) 0 18 (kept q kind.val)).2.length := by
    rw [← List.length_map (f := codecByte), hraw]
  unfold paddedTreeSlot slotBytesN HonestSparseLevels.padded
  rw [List.map_append, hraw, hlen_raw, oneTxSlotNodes_eq_mergedCapacity kind, List.map_replicate]
  rfl

/-- Uniqueness of strictly increasing deduplicated query index lists (`M = kept q kind.val`). -/
theorem kept_eq_of_mem_iff (q : Fin 22 → Fin 262144) (kind : Fin 3) (M : List Nat)
    (hpw : M.Pairwise (· < ·))
    (hmem : ∀ x, x ∈ M ↔ ∃ i : Fin 22, x = if kind.val = 2 then (q i).val / 4 else (q i).val) :
    M = kept q kind.val := by
  have hshape := kept_shape q kind.val
  apply pairwise_lt_eq_of_mem_iff M (kept q kind.val) hpw hshape.2.2.1
  intro x
  rw [hmem x]
  have hkept_mem : ∀ y, y ∈ kept q kind.val ↔ ∃ i : Fin 22, y = index q kind.val i.val := by
    intro y
    rw [kept, List.mem_reverse, HonestMerkleSlotW5.accum_mem]
    simp only [List.not_mem_nil, false_or, List.mem_map]
    constructor
    · rintro ⟨pos, hpos, rfl⟩
      have hlt : pos < 22 := List.mem_range.mp ((HonestMerkleSlotW5.sortedAll_perm q kind.val).mem_iff.mp hpos)
      exact ⟨⟨pos, hlt⟩, rfl⟩
    · rintro ⟨i, rfl⟩
      refine ⟨i.val, (HonestMerkleSlotW5.sortedAll_perm q kind.val).mem_iff.mpr (List.mem_range.mpr i.isLt), rfl⟩
  rw [hkept_mem x]
  constructor <;> rintro ⟨i, rfl⟩ <;> refine ⟨i, ?_⟩
  · fin_cases kind <;> simp [index, Nat.mod_eq_of_lt i.isLt]
  · fin_cases kind <;> simp [index, Nat.mod_eq_of_lt i.isLt]

/-- **Complete 27,072-byte `merged_slots_eq` theorem**:
Discharges the entire `CoreAndStageDAlign.merged_slots_eq` byte region (`28,359..55,431`)
purely from all-depth tree node agreement and query list equality. -/
theorem merged_slots_eq_of_nodeVal_eq
    (H : Bytes → State)
    (c1 : Nat → C1) (c2 : Nat → C2) (v : Nat → Folded) (s : Nat → Nat → State)
    (q : Fin 22 → Fin 262144)
    (M0 M1 M2 : List Nat)
    (hM0 : M0 = kept q 0) (hM1 : M1 = kept q 1) (hM2 : M2 = kept q 2)
    (nodeVal : Nat → Nat × Nat → Array U8 32#usize)
    (h0 : ∀ d, d < 18 → ∀ pos, pos < 2 ^ (18 - d) →
      (nodeVal 0 (d, pos)).val.map codecByte =
        bytes (layerN AspisRR.RoundKS23.node H (fun i => H (preimage c1 c2 v s 0 i)) d pos))
    (h1 : ∀ d, d < 18 → ∀ pos, pos < 2 ^ (18 - d) →
      (nodeVal 1 (d, pos)).val.map codecByte =
        bytes (layerN AspisRR.RoundKS23.node H (fun i => H (preimage c1 c2 v s 1 i)) d pos))
    (h2 : ∀ d, d < 18 → ∀ pos, pos < 2 ^ (18 - d) →
      (nodeVal 2 (d, pos)).val.map codecByte =
        bytes (layerN AspisRR.RoundKS23.node H (fun i => H (preimage c1 c2 v s 2 i)) d pos)) :
    (paddedTreeSlot 0 M0 (nodeVal 0) ++ paddedTreeSlot 1 M1 (nodeVal 1) ++
      paddedTreeSlot 2 M2 (nodeVal 2)).map codecByte =
      slotBytesN AspisRR.RoundKS23.node H (preimage c1 c2 v s 0) q 0 ++
      slotBytesN AspisRR.RoundKS23.node H (preimage c1 c2 v s 1) q 1 ++
      slotBytesN AspisRR.RoundKS23.node H (preimage c1 c2 v s 2) q 2 := by
  rw [List.map_append, List.map_append]
  have hs0 : (paddedTreeSlot 0 M0 (nodeVal 0)).map codecByte =
      slotBytesN AspisRR.RoundKS23.node H (preimage c1 c2 v s 0) q 0 :=
    paddedTreeSlot_eq_slotBytesN H c1 c2 v s q 0 M0 hM0 (nodeVal 0) h0
  have hs1 : (paddedTreeSlot 1 M1 (nodeVal 1)).map codecByte =
      slotBytesN AspisRR.RoundKS23.node H (preimage c1 c2 v s 1) q 1 :=
    paddedTreeSlot_eq_slotBytesN H c1 c2 v s q 1 M1 hM1 (nodeVal 1) h1
  have hs2 : (paddedTreeSlot 2 M2 (nodeVal 2)).map codecByte =
      slotBytesN AspisRR.RoundKS23.node H (preimage c1 c2 v s 2) q 2 :=
    paddedTreeSlot_eq_slotBytesN H c1 c2 v s q 2 M2 hM2 (nodeVal 2) h2
  rw [hs0, hs1, hs2]

/-- Extract `slotBytesN 0 ++ slotBytesN 1 ++ slotBytesN 2` directly from a `PackedW10.result` wire. -/
theorem stored_drop_28359_take_27072_eq_slots
    (H : Bytes → State)
    (r0 r1 r2 : State)
    (p : SemanticPrefixCodec.Full) (o : SelectedOpeningData.Payloads)
    (c1 : Nat → C1) (c2 : Nat → C2) (v : Nat → Folded) (s : Nat → Nat → State)
    (q : Fin 22 → Fin 262144) (pairs : Fin 6 → HonestCertificate.Pair) :
    let w := (HonestStoredRoots.result r0 r1 r2 p o
      (c1Q q c1) (c2Q q c2) (vQ q v) (sQ q s)
      (merkleN0 AspisRR.RoundKS23.node H c1 c2 v s q)
      (merkleN1 AspisRR.RoundKS23.node H c1 c2 v s q)
      (merkleN2 AspisRR.RoundKS23.node H c1 c2 v s q) pairs).wire
    (w.drop 28359).take 27072 =
      slotBytesN AspisRR.RoundKS23.node H (preimage c1 c2 v s 0) q 0 ++
      slotBytesN AspisRR.RoundKS23.node H (preimage c1 c2 v s 1) q 1 ++
      slotBytesN AspisRR.RoundKS23.node H (preimage c1 c2 v s 2) q 2 := by
  dsimp only
  let sem := HonestStoredRoots.setRoot p r1
  let openingData := HonestStoredRoots.setFoldedRoot o r2
  let front := HonestStoredProof.front r0 r2 sem openingData.row25 openingData.row26
    openingData.row27 (HonestStoredOpening.inactive openingData)
    (HonestStoredOpening.polynomials openingData)
  have hfront : front.length = 10055 := HonestStoredProof.front_length ..
  have hreg : (HonestPackedOpenings.region (c1Q q c1) (c2Q q c2) (vQ q v) (sQ q s)).length = 18304 :=
    HonestPackedOpenings.region_length ..
  let b0 := slotBytesN AspisRR.RoundKS23.node H (preimage c1 c2 v s 0) q 0
  let b1 := slotBytesN AspisRR.RoundKS23.node H (preimage c1 c2 v s 1) q 1
  let b2 := slotBytesN AspisRR.RoundKS23.node H (preimage c1 c2 v s 2) q 2
  have hb0 : b0.length = 32 * 296 := slotBytesN_length AspisRR.RoundKS23.node H (preimage c1 c2 v s 0) q 0
  have hb1 : b1.length = 32 * 296 := slotBytesN_length AspisRR.RoundKS23.node H (preimage c1 c2 v s 1) q 1
  have hb2 : b2.length = 32 * 254 := slotBytesN_length AspisRR.RoundKS23.node H (preimage c1 c2 v s 2) q 2
  have hwire : (HonestStoredRoots.result r0 r1 r2 p o
      (c1Q q c1) (c2Q q c2) (vQ q v) (sQ q s)
      (merkleN0 AspisRR.RoundKS23.node H c1 c2 v s q)
      (merkleN1 AspisRR.RoundKS23.node H c1 c2 v s q)
      (merkleN2 AspisRR.RoundKS23.node H c1 c2 v s q) pairs).wire =
      (front ++ HonestPackedOpenings.region (c1Q q c1) (c2Q q c2) (vQ q v) (sQ q s)) ++
      ((b0 ++ b1 ++ b2) ++ HonestCertificate.certificate pairs) := by
    simp only [HonestStoredRoots.result, HonestStoredOpening.result, HonestStoredRun.parsed,
      HonestStoredRun.stored, HonestStoredRun.preCertificate, front, openingData, sem,
      HonestStoredRoots.setFoldedRoot, merkleN0, merkleN1, merkleN2,
      fixed_bytes, HonestMergedWire.wire, b0, b1, b2, List.append_assoc]
  rw [hwire]
  have hpre_len : (front ++ HonestPackedOpenings.region (c1Q q c1) (c2Q q c2) (vQ q v) (sQ q s)).length = 28359 := by
    rw [List.length_append, hfront, hreg]
  have hslots_len : (b0 ++ b1 ++ b2).length = 27072 := by
    rw [List.length_append, List.length_append, hb0, hb1, hb2]
  rw [List.drop_left' hpre_len, List.take_left' hslots_len]

end CpAlign
end
