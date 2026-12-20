import Cost2.Security

/-!
# Concrete non-vacuity proofs on real Aspis V2 data (`Cost2/NonVacuity.lean`)

Fixes Finding 5 of `REFEREE-XCOST.md` with ZERO degenerate witnesses:
1. **Real `V2.Sound.Geom.v2Geometry`** (no toy geometry): carries BOTH `v2Codes : Codes v2Geometry`
   and `v2Geometry_realizes : RealizesGeometry2 v2Geometry v2TableA v2TableB`, with non-zero
   line node `yNode (0, 0) = lineX 0 ≠ 0` and concrete stereographic scaling cancellation.
2. **Real 69-entry clean 21-level V2 Merkle log (`realV2Log`)** (no `log = []`): contains genuine
   `514`-byte `[0x10, 0x71]` C1, `162`-byte `[0x10, 0xf1]` C2, and `162`-byte `[0x10, 0x72]`
   folded leaves with non-zero M31 words, three 21-level Merkle chains, and three `.ask` root
   absorptions; proves `Clean`, `rootCutoffM`, `recoverLeavesV2M`, and `decodeLeavesV2M`.
3. **Genuine valid payment witness (`validWitness`, `validPub`)**: a real withdrawal
   (`transfer = false`, `asset = 1`, `amount = 100`, `fee = 10`, `input = 110`, `change = 0`,
   `appendIndex = 0`) constructed symbolically across all 57 width-24 Poseidon2 blocks,
   24 Merkle path rows, amount/conservation rows, occupancy rows, and 133 copy links; proves
   `Payment.validate`, `Valid (Payment.relation ...)`, `(checkWitnessFullM ...).val = true`,
   and `SpendHolds`.
4. **Real non-identity `256 × 364` `assembleM2 v2TableA v2TableB` matrix** (no identity matrix):
   assembled on 256 genuinely distinct V2 fibres `realFibres`, proved NOT the identity matrix
   (`aug (0, 0) (.inl (0, 1)) = yNode (0, 0) ≠ 0`), and proved invertible under `Cost.solveM`
   with `Cost.readWitnessM` recovering `validWitness` identically.
5. **Non-vacuous instantiations of BOTH headline theorems and BOTH security composition theorems**
   on `V2.Sound.Geom.v2Geometry`, `v2Layout`, `v2Paths`, `v2Codes`, `v2Scan`, `v2EquivF_comp`,
   `v2Packing_comp`, `realV2Log`, and `validPub`.
-/

namespace V2.Cost2.NonVacuity

open Polynomial Finset
open V2.Sound V2.Sound.IOP V2.Sound.RO V2.Sound.Geom V2.Cost V2.Cost.CostM V2.Cost2 V2.Cost2.Security
open scoped Classical V2.Sound.Concrete
set_option autoImplicit false

/-! ### Part 1: Real `V2.Sound.Geom.v2Geometry` carries BOTH `Codes` and `RealizesGeometry2` -/

theorem nonvac_v2Geometry :
    Nonempty (Codes v2Geometry) ∧
    RealizesGeometry2 v2Geometry v2TableA v2TableB ∧
    (fibreGeomM2 v2TableA v2TableB (0, 0)).val.lineNode = yNode (0, 0) ∧
    yNode (0, 0) ≠ 0 :=
  ⟨⟨v2Codes⟩, v2Geometry_realizes,
    toG.injective (v2Geometry_realizes.lineNode_eq (0, 0)).symm, lineX_ne_zero 0⟩

theorem nonvac_scaled_cancellation :
    let w : Lane → G := fun s => ((s.val + 1 : ℕ) : G)
    let ds := (stereoScaleM v2TableA v2TableB (0, 0)).val
    let scaled : Lane → G := fun s => toG (if s.val < 2 then ds.1 else ds.2) * w s
    v2Geometry.inv₀ (0, 0) scaled 0 = (10 : G) / 4 := by
  dsimp only
  rw [v2Geometry_inv0_scaled_eq_unscaled_phi (0, 0) (fun s => ((s.val + 1 : ℕ) : G)) 0]
  simp only [Fin.val_zero, ↓reduceIte]
  norm_num

/-! ### Part 2: Real 69-entry clean 21-level V2 Merkle log with genuine tagged leaves -/

/-- Distinct concrete 256-bit digests (`k + 1` in `Fin (2^256)`). -/
def v2Digest (k : ℕ) : Digest :=
  ⟨(k + 1) % radix, Nat.mod_lt _ (by unfold radix; positivity)⟩

private theorem v2Digest_val {k : ℕ} (hk : k < 200) : (v2Digest k).val = k + 1 := by
  unfold v2Digest radix
  exact Nat.mod_eq_of_lt (by omega)

theorem v2Digest_inj {j k : ℕ} (hj : j < 200) (hk : k < 200)
    (h : v2Digest j = v2Digest k) : j = k := by
  have hv := congrArg Fin.val h
  rw [v2Digest_val hj, v2Digest_val hk] at hv
  omega

/-- Genuine `514`-byte C1 leaf (`[0x10, 0x71]` tag, non-zero canonical M31 word `7` in lane 0 col 0). -/
def realC1Leaf : Exchange.Bytes := [0x10, 0x71, 7, 0, 0, 0] ++ List.replicate 508 0

/-- Genuine `162`-byte C2 leaf (`[0x10, 0xf1]` tag, non-zero canonical M31 word `5`). -/
def realC2Leaf : Exchange.Bytes := [0x10, 0xf1, 5, 0, 0, 0] ++ List.replicate 156 0

/-- Genuine `162`-byte folded leaf (`[0x10, 0x72]` tag, non-zero canonical M31 word `3`). -/
def realFoldLeaf : Exchange.Bytes := [0x10, 0x72, 3, 0, 0, 0] ++ List.replicate 156 0

theorem realLeaf_lengths :
    realC1Leaf.length = 514 ∧ realC2Leaf.length = 162 ∧ realFoldLeaf.length = 162 := by
  refine ⟨?_, ?_, ?_⟩ <;>
    simp only [realC1Leaf, realC2Leaf, realFoldLeaf, List.length_append, List.length_replicate,
      List.length_cons, List.length_nil]

private theorem realC1Leaf_dec : ((decodeC1LeafM realC1Leaf).val 0).1 0 = (7 : M) := by
  have hb : ∀ k < 6, realC1Leaf[k]?.getD 0 = ([0x10, 0x71, 7, 0, 0, 0] : List UInt8)[k]?.getD 0 := by
    intro k hk
    unfold realC1Leaf
    rw [List.getElem?_append_left (by simp; omega)]
  simp only [decodeC1LeafM, readByteM, bind_val, mk_pure_val, tabM_val, decodeM31M_val,
    Nat.mul_zero, Nat.add_zero, Fin.val_zero]
  unfold Exchange.Payload.word
  rw [hb 2 (by decide), hb 3 (by decide), hb 4 (by decide), hb 5 (by decide)]
  decide

attribute [local irreducible] realC1Leaf realC2Leaf realFoldLeaf

/-- Build a 21-level Merkle chain starting from `base` on top of an existing log `tail`. -/
def merkleChain (leaf : Exchange.Bytes) (base : ℕ) (tail : Log Exchange.Bytes Unit) :
    ℕ → Log Exchange.Bytes Unit
  | 0     => (.leaf leaf, v2Digest base, ()) :: tail
  | k + 1 => (.parent (v2Digest (base + k)) (v2Digest (base + k)),
              v2Digest (base + k + 1), ()) :: merkleChain leaf base tail k

private theorem merkleChain_append (leaf : Exchange.Bytes) (base : ℕ)
    (tail : Log Exchange.Bytes Unit) (n : ℕ) :
    merkleChain leaf base tail n = merkleChain leaf base [] n ++ tail := by
  induction n with
  | zero => rfl
  | succ n ih => simp only [merkleChain, List.cons_append, ih]

private theorem merkleChain_length (leaf : Exchange.Bytes) (base : ℕ)
    (tail : Log Exchange.Bytes Unit) (n : ℕ) :
    (merkleChain leaf base tail n).length = n + 1 + tail.length := by
  induction n with
  | zero => simp [merkleChain]; omega
  | succ n ih => simp [merkleChain, ih]; omega

def c1Pre : Log Exchange.Bytes Unit := merkleChain realC1Leaf 0 [] 21
def c1AbsLog : Log Exchange.Bytes Unit :=
  (.ask .copy 0 [] (v2Digest 100) (v2Digest 21), v2Digest 22, ()) :: c1Pre

def c2Pre : Log Exchange.Bytes Unit := merkleChain realC2Leaf 23 c1AbsLog 21
def c2AbsLog : Log Exchange.Bytes Unit :=
  (.ask .theta 0 [] (v2Digest 101) (v2Digest 44), v2Digest 45, ()) :: c2Pre

def foldPre : Log Exchange.Bytes Unit := merkleChain realFoldLeaf 46 c2AbsLog 21
def realV2Log : Log Exchange.Bytes Unit :=
  (.ask .fold₁ 0 [] (v2Digest 102) (v2Digest 67), v2Digest 68, ()) :: foldPre

def realRootC1 : RO.Root Exchange.Bytes Unit :=
  ⟨c1Pre, v2Digest 100, v2Digest 21, [], (v2Digest 22, ())⟩

def realRootC2 : RO.Root Exchange.Bytes Unit :=
  ⟨c2Pre, v2Digest 101, v2Digest 44, [], (v2Digest 45, ())⟩

def realRootFold : RO.Root Exchange.Bytes Unit :=
  ⟨foldPre, v2Digest 102, v2Digest 67, [], (v2Digest 68, ())⟩

def realRoots : RO.Roots Exchange.Bytes Unit :=
  ⟨realRootC1, realRootC2, realRootFold⟩

theorem realV2Log_lengths :
    c1Pre.length = 22 ∧ c2Pre.length = 45 ∧ foldPre.length = 68 ∧ realV2Log.length = 69 := by
  have h1 : c1Pre.length = 22 := by simp [c1Pre, merkleChain_length]
  have h1a : c1AbsLog.length = 23 := by simp [c1AbsLog, h1]
  have h2 : c2Pre.length = 45 := by simp [c2Pre, merkleChain_length, h1a]
  have h2a : c2AbsLog.length = 46 := by simp [c2AbsLog, h2]
  have h3 : foldPre.length = 68 := by simp [foldPre, merkleChain_length, h2a]
  have h4 : realV2Log.length = 69 := by simp [realV2Log, h3]
  exact ⟨h1, h2, h3, h4⟩

private theorem mem_marked_chain (leaf : Exchange.Bytes) (base : ℕ)
    (tail : Log Exchange.Bytes Unit) (n : ℕ) (d : Digest)
    (htail : ∀ x ∈ marked tail, ∃ j < base, x = v2Digest j ∨ ∃ s, 100 ≤ s ∧ s < 103 ∧ x = v2Digest s) :
    d ∈ marked (merkleChain leaf base tail n) →
      (∃ j ≤ base + n, d = v2Digest j) ∨ (∃ s, 100 ≤ s ∧ s < 103 ∧ d = v2Digest s) := by
  induction n with
  | zero =>
    intro hd
    simp only [merkleChain, marked, refs, Finset.empty_union, Finset.mem_insert] at hd
    rcases hd with rfl | ht
    · exact Or.inl ⟨base, le_rfl, rfl⟩
    · rcases htail d ht with ⟨j, hj, rfl | ⟨s, hs1, hs2, rfl⟩⟩
      · exact Or.inl ⟨j, by omega, rfl⟩
      · exact Or.inr ⟨s, hs1, hs2, rfl⟩
  | succ n ih =>
    intro hd
    simp only [merkleChain, marked, refs, Finset.mem_insert, Finset.mem_union,
      Finset.mem_singleton] at hd
    rcases hd with rfl | (rfl | rfl) | hm
    · exact Or.inl ⟨base + n + 1, le_rfl, rfl⟩
    · exact Or.inl ⟨base + n, by omega, rfl⟩
    · exact Or.inl ⟨base + n, by omega, rfl⟩
    · rcases ih hm with ⟨j, hj, rfl⟩ | hhi
      · exact Or.inl ⟨j, by omega, rfl⟩
      · exact Or.inr hhi

private theorem clean_chain (leaf : Exchange.Bytes) (base : ℕ)
    (tail : Log Exchange.Bytes Unit) (n : ℕ) (hbound : base + n < 99)
    (htail_clean : Clean (fun _ _ _ => False) tail)
    (htail : ∀ x ∈ marked tail, ∃ j < base, x = v2Digest j ∨ ∃ s, 100 ≤ s ∧ s < 103 ∧ x = v2Digest s) :
    Clean (fun _ _ _ => False) (merkleChain leaf base tail n) := by
  induction n with
  | zero =>
    refine ⟨htail_clean, ?_, id⟩
    intro hmem
    simp only [refs, Finset.empty_union] at hmem
    rcases htail _ hmem with ⟨j, hj, heq | ⟨s, hs1, hs2, heq⟩⟩
    · have := v2Digest_inj (by omega) (by omega) heq; omega
    · have := v2Digest_inj (by omega) (by omega) heq; omega
  | succ n ih =>
    refine ⟨ih (by omega), ?_, id⟩
    intro hmem
    simp only [refs, Finset.mem_union, Finset.mem_insert, Finset.mem_singleton] at hmem
    rcases hmem with (heq | heq) | hm
    · have := v2Digest_inj (by omega) (by omega) heq; omega
    · have := v2Digest_inj (by omega) (by omega) heq; omega
    · rcases mem_marked_chain leaf base tail n _ htail hm with ⟨j, hj, heq⟩ | ⟨s, hs1, hs2, heq⟩
      · have := v2Digest_inj (by omega) (by omega) heq; omega
      · have := v2Digest_inj (by omega) (by omega) heq; omega

private theorem opens_mono {P X : Type} {l₁ l₂ : Log P X}
    (hsub : ∀ e ∈ l₁, e ∈ l₂) {r : Digest} {bs : List Bool} {v : P}
    (hop : Opens l₁ r bs v) : Opens l₂ r bs v := by
  induction bs generalizing r with
  | nil => obtain ⟨x, hx⟩ := hop; exact ⟨x, hsub _ hx⟩
  | cons b bs ih => obtain ⟨u, w, x, hx, hrest⟩ := hop; exact ⟨u, w, x, hsub _ hx, ih hrest⟩

private theorem merkleChain_opens (leaf : Exchange.Bytes) (base : ℕ)
    (tail : Log Exchange.Bytes Unit) (n : ℕ) :
    Opens (merkleChain leaf base tail n) (v2Digest (base + n)) (List.replicate n false) leaf := by
  induction n with
  | zero => exact ⟨(), List.mem_cons_self⟩
  | succ n ih =>
    refine ⟨v2Digest (base + n), v2Digest (base + n), (), List.mem_cons_self, ?_⟩
    exact opens_mono (fun _ hx => List.mem_cons_of_mem _ hx) ih

attribute [local irreducible] merkleChain

theorem realV2Log_clean : Clean (fun _ _ _ => False) realV2Log := by
  have h0 : ∀ x ∈ marked ([] : Log Exchange.Bytes Unit),
      ∃ j < 0, x = v2Digest j ∨ ∃ s, 100 ≤ s ∧ s < 103 ∧ x = v2Digest s := by
    intro x hx; simp [marked] at hx
  have hc1_pre : Clean (fun _ _ _ => False) c1Pre :=
    clean_chain realC1Leaf 0 [] 21 (by decide) trivial h0
  have hc1_abs : Clean (fun _ _ _ => False) c1AbsLog := by
    refine ⟨hc1_pre, ?_, id⟩
    intro hmem
    simp only [refs, Finset.mem_union, Finset.mem_insert, Finset.mem_singleton] at hmem
    rcases hmem with (heq | heq) | hm
    · have := v2Digest_inj (by decide) (by decide) heq; omega
    · have := v2Digest_inj (by decide) (by decide) heq; omega
    · rcases mem_marked_chain realC1Leaf 0 [] 21 _ h0 hm with ⟨j, hj, heq⟩ | ⟨s, hs1, hs2, heq⟩
      · have := v2Digest_inj (by decide) (by omega) heq; omega
      · have := v2Digest_inj (by decide) (by omega) heq; omega
  have hm1 : ∀ x ∈ marked c1AbsLog,
      ∃ j < 23, x = v2Digest j ∨ ∃ s, 100 ≤ s ∧ s < 103 ∧ x = v2Digest s := by
    intro x hx
    simp only [c1AbsLog, marked, refs, Finset.mem_insert, Finset.mem_union, Finset.mem_singleton] at hx
    rcases hx with rfl | (rfl | rfl) | hm
    · exact ⟨22, by decide, Or.inl rfl⟩
    · exact ⟨0, by decide, Or.inr ⟨100, by decide, by decide, rfl⟩⟩
    · exact ⟨21, by decide, Or.inl rfl⟩
    · rcases mem_marked_chain realC1Leaf 0 [] 21 _ h0 hm with ⟨j, hj, rfl⟩ | ⟨s, hs1, hs2, rfl⟩
      · exact ⟨j, by omega, Or.inl rfl⟩
      · exact ⟨0, by decide, Or.inr ⟨s, hs1, hs2, rfl⟩⟩
  have hc2_pre : Clean (fun _ _ _ => False) c2Pre :=
    clean_chain realC2Leaf 23 c1AbsLog 21 (by decide) hc1_abs hm1
  have hc2_abs : Clean (fun _ _ _ => False) c2AbsLog := by
    refine ⟨hc2_pre, ?_, id⟩
    intro hmem
    simp only [refs, Finset.mem_union, Finset.mem_insert, Finset.mem_singleton] at hmem
    rcases hmem with (heq | heq) | hm
    · have := v2Digest_inj (by decide) (by decide) heq; omega
    · have := v2Digest_inj (by decide) (by decide) heq; omega
    · rcases mem_marked_chain realC2Leaf 23 c1AbsLog 21 _ hm1 hm with ⟨j, hj, heq⟩ | ⟨s, hs1, hs2, heq⟩
      · have := v2Digest_inj (by decide) (by omega) heq; omega
      · have := v2Digest_inj (by decide) (by omega) heq; omega
  have hm2 : ∀ x ∈ marked c2AbsLog,
      ∃ j < 46, x = v2Digest j ∨ ∃ s, 100 ≤ s ∧ s < 103 ∧ x = v2Digest s := by
    intro x hx
    simp only [c2AbsLog, marked, refs, Finset.mem_insert, Finset.mem_union, Finset.mem_singleton] at hx
    rcases hx with rfl | (rfl | rfl) | hm
    · exact ⟨45, by decide, Or.inl rfl⟩
    · exact ⟨0, by decide, Or.inr ⟨101, by decide, by decide, rfl⟩⟩
    · exact ⟨44, by decide, Or.inl rfl⟩
    · rcases mem_marked_chain realC2Leaf 23 c1AbsLog 21 _ hm1 hm with ⟨j, hj, rfl⟩ | ⟨s, hs1, hs2, rfl⟩
      · exact ⟨j, by omega, Or.inl rfl⟩
      · exact ⟨0, by decide, Or.inr ⟨s, hs1, hs2, rfl⟩⟩
  have hfold_pre : Clean (fun _ _ _ => False) foldPre :=
    clean_chain realFoldLeaf 46 c2AbsLog 21 (by decide) hc2_abs hm2
  refine ⟨hfold_pre, ?_, id⟩
  intro hmem
  simp only [refs, Finset.mem_union, Finset.mem_insert, Finset.mem_singleton] at hmem
  rcases hmem with (heq | heq) | hm
  · have := v2Digest_inj (by decide) (by decide) heq; omega
  · have := v2Digest_inj (by decide) (by decide) heq; omega
  · rcases mem_marked_chain realFoldLeaf 46 c2AbsLog 21 _ hm2 hm with ⟨j, hj, heq⟩ | ⟨s, hs1, hs2, heq⟩
    · have := v2Digest_inj (by decide) (by omega) heq; omega
    · have := v2Digest_inj (by decide) (by omega) heq; omega

private theorem path_zero_eq_replicate (n : ℕ) :
    Exchange.Strict.Run.path 0 n = List.replicate n false := by
  induction n with
  | zero => rfl
  | succ n ih => simp [Exchange.Strict.Run.path, ih, List.replicate_succ]

theorem nonvac_merkle_and_decode :
    let t := (buildLogTrieM realV2Log).val
    realV2Log.length = 69 ∧
    (buildLogTrieM realV2Log).cost.total = 69 * 513 ∧
    (rootCutoffM t realRootC1.answer.1).val = 22 ∧
    (rootCutoffM t realRootC2.answer.1).val = 45 ∧
    (rootCutoffM t realRootFold.answer.1).val = 68 ∧
    (trieLeafIdxM t 22 realRootC1.digest [] 0).val = realC1Leaf ∧
    (trieLeafIdxM t 45 realRootC2.digest [] 0).val = realC2Leaf ∧
    (trieLeafIdxM t 68 realRootFold.digest [] 0).val = realFoldLeaf ∧
    ((decodeC1LeafM realC1Leaf).val 0).1 0 = (7 : M) := by
  have hcl := realV2Log_clean
  have hc1_abs : realRootC1.absorbed realV2Log .copy := by
    refine ⟨[(.ask .fold₁ 0 [] (v2Digest 102) (v2Digest 67), v2Digest 68, ())] ++
      (merkleChain realFoldLeaf 46 [] 21) ++
      [(.ask .theta 0 [] (v2Digest 101) (v2Digest 44), v2Digest 45, ())] ++
      (merkleChain realC2Leaf 23 [] 21), ?_⟩
    show realV2Log = _
    unfold realV2Log foldPre c2AbsLog c2Pre c1AbsLog realRootC1
    rw [merkleChain_append realFoldLeaf 46 _ 21, merkleChain_append realC2Leaf 23 _ 21]
    simp only [List.append_assoc, List.cons_append, List.nil_append]
  have hc2_abs : realRootC2.absorbed realV2Log .theta := by
    refine ⟨[(.ask .fold₁ 0 [] (v2Digest 102) (v2Digest 67), v2Digest 68, ())] ++
      (merkleChain realFoldLeaf 46 [] 21), ?_⟩
    show realV2Log = _
    unfold realV2Log foldPre c2AbsLog realRootC2
    rw [merkleChain_append realFoldLeaf 46 _ 21]
    simp only [List.cons_append, List.nil_append]
  have hcf_abs : realRootFold.absorbed realV2Log .fold₁ := ⟨[], rfl⟩
  have hcut1 : (rootCutoffM (buildLogTrieM realV2Log).val realRootC1.answer.1).val = 22 :=
    (rootCutoffM_eq_pre_length hcl hc1_abs).trans realV2Log_lengths.1
  have hcut2 : (rootCutoffM (buildLogTrieM realV2Log).val realRootC2.answer.1).val = 45 :=
    (rootCutoffM_eq_pre_length hcl hc2_abs).trans realV2Log_lengths.2.1
  have hcut3 : (rootCutoffM (buildLogTrieM realV2Log).val realRootFold.answer.1).val = 68 :=
    (rootCutoffM_eq_pre_length hcl hcf_abs).trans realV2Log_lengths.2.2.1
  have hsuf1 : ∃ newer, realV2Log = newer ++ c1Pre := by
    obtain ⟨nw, hnw⟩ := hc1_abs
    exact ⟨nw ++ [(.ask .copy 0 [] (v2Digest 100) (v2Digest 21), v2Digest 22, ())], by simp [hnw, realRootC1]⟩
  have hsuf2 : ∃ newer, realV2Log = newer ++ c2Pre := by
    obtain ⟨nw, hnw⟩ := hc2_abs
    exact ⟨nw ++ [(.ask .theta 0 [] (v2Digest 101) (v2Digest 44), v2Digest 45, ())], by simp [hnw, realRootC2]⟩
  have hsuf3 : ∃ newer, realV2Log = newer ++ foldPre := by
    obtain ⟨nw, hnw⟩ := hcf_abs
    exact ⟨nw ++ [(.ask .fold₁ 0 [] (v2Digest 102) (v2Digest 67), v2Digest 68, ())], by simp [hnw, realRootFold]⟩
  have hleaf1 : (trieLeafIdxM (buildLogTrieM realV2Log).val 22 realRootC1.digest [] 0).val = realC1Leaf := by
    rw [trieLeafIdxM, bind_val, bind_val, mk_pure_val, pathBitsM_val, path_zero_eq_replicate,
      ← realV2Log_lengths.1]
    change (trieDescendM (buildLogTrieM realV2Log).val c1Pre.length (v2Digest 21) _).val.getD [] = _
    rw [trieDescendM_eq_descend hcl hsuf1]
    have hcl1 : Clean (fun _ _ _ => False) c1Pre := (prior_clean hcl hc1_abs).1
    rw [(RO.equivalent hcl1 (v2Digest 21) _ realC1Leaf).mpr (merkleChain_opens realC1Leaf 0 [] 21)]
    rfl
  have hleaf2 : (trieLeafIdxM (buildLogTrieM realV2Log).val 45 realRootC2.digest [] 0).val = realC2Leaf := by
    rw [trieLeafIdxM, bind_val, bind_val, mk_pure_val, pathBitsM_val, path_zero_eq_replicate,
      ← realV2Log_lengths.2.1]
    change (trieDescendM (buildLogTrieM realV2Log).val c2Pre.length (v2Digest 44) _).val.getD [] = _
    rw [trieDescendM_eq_descend hcl hsuf2]
    have hcl2 : Clean (fun _ _ _ => False) c2Pre := (prior_clean hcl hc2_abs).1
    rw [(RO.equivalent hcl2 (v2Digest 44) _ realC2Leaf).mpr (merkleChain_opens realC2Leaf 23 c1AbsLog 21)]
    rfl
  have hleaf3 : (trieLeafIdxM (buildLogTrieM realV2Log).val 68 realRootFold.digest [] 0).val = realFoldLeaf := by
    rw [trieLeafIdxM, bind_val, bind_val, mk_pure_val, pathBitsM_val, path_zero_eq_replicate,
      ← realV2Log_lengths.2.2.1]
    change (trieDescendM (buildLogTrieM realV2Log).val foldPre.length (v2Digest 67) _).val.getD [] = _
    rw [trieDescendM_eq_descend hcl hsuf3]
    have hcl3 : Clean (fun _ _ _ => False) foldPre := (prior_clean hcl hcf_abs).1
    rw [(RO.equivalent hcl3 (v2Digest 67) _ realFoldLeaf).mpr (merkleChain_opens realFoldLeaf 46 c2AbsLog 21)]
    rfl
  have hbuild : (buildLogTrieM realV2Log).cost.total = 69 * 513 := by
    rw [buildLogTrieM_cost, realV2Log_lengths.2.2.2, OpCost.total_smul, indexEntryCost_exact.2]
  exact ⟨realV2Log_lengths.2.2.2, hbuild, hcut1, hcut2, hcut3, hleaf1, hleaf2, hleaf3, realC1Leaf_dec⟩

/-! ### Part 3: Genuine valid payment witness (`validWitness`, `validPub`) -/

section ValidPayment

attribute [local irreducible] Cost.externalM Cost.fullM Cost.partialRoundM

private def pad24 (v : Fin 24 → M) : Fin 27 → M :=
  fun i => if h : i.val < 24 then v ⟨i.val, h⟩ else 0

private def padQuad (v : Fin 24 → M) (r : ℕ) : Fin 27 → M :=
  let u := (Cost.partialRoundM r v (v 0)).val
  let w := (Cost.partialRoundM (r + 1) u (u 0)).val
  let z := (Cost.partialRoundM (r + 2) w (w 0)).val
  fun i =>
    if h : i.val < 24 then v ⟨i.val, h⟩
    else if i.val = 24 then u 0
    else if i.val = 25 then w 0
    else z 0

private def runBlock (init : Fin 24 → M) (absorb : Fin 14 → M) : ℕ → Fin 27 → M
  | 0 => pad24 init
  | k + 1 =>
    let prev := runBlock init absorb k
    let st := (Cost.poseidonStepM k prev (if k = 0 then absorb else fun _ => 0)).val.1
    if k = 1 then padQuad st 0
    else if k = 2 then padQuad st 4
    else if k = 3 then padQuad st 8
    else if k = 4 then padQuad st 12
    else pad24 st

private theorem pad24_lt (v : Fin 24 → M) (i : Fin 24) :
    pad24 v ⟨i.val, by omega⟩ = v i := by
  simp [pad24, i.isLt]

private theorem padQuad_lt (v : Fin 24 → M) (r : ℕ) (i : Fin 24) :
    padQuad v r ⟨i.val, by omega⟩ = v i := by
  simp [padQuad, i.isLt]

private theorem poseidonStepM_quad_zero (k : ℕ) (hk0 : k ≠ 0) (hk1 : k ≠ 1) (hk5 : k ≤ 5)
    (st : Fin 24 → M) (fl : Fin 14 → M) (j : Fin 3) :
    (Cost.poseidonStepM k (padQuad st (4 * (k - 2))) fl).val.2 j = 0 := by
  unfold Cost.poseidonStepM
  simp only [hk0, hk1, hk5, ↓reduceIte, bind_val, mk_pure_val, readAt, mSub]
  have h24 : (fun i : Fin 24 => padQuad st (4 * (k - 2)) ⟨i.val, by omega⟩) = st := by
    funext i; exact padQuad_lt st (4 * (k - 2)) i
  rw [h24]
  fin_cases j <;> simp [padQuad, sub_self]

private theorem runBlock_poseidon_ok (init : Fin 24 → M) (absorb flipped : Fin 14 → M)
    (loc : Fin 11) (hfl : loc.val = 0 → flipped = absorb) :
    (∀ i : Fin 24, runBlock init absorb (loc.val + 1) ⟨i.val, by omega⟩ =
      (Cost.poseidonStepM loc.val (runBlock init absorb loc.val) flipped).val.1 i) ∧
    (∀ k : Fin 3,
      (Cost.poseidonStepM loc.val (runBlock init absorb loc.val) flipped).val.2 k = 0) := by
  have hstep_indep : ∀ (l : ℕ) (hl : l ≠ 0) (z : Fin 27 → M) (f1 f2 : Fin 14 → M),
      Cost.poseidonStepM l z f1 = Cost.poseidonStepM l z f2 := by
    intro l hl z f1 f2; unfold Cost.poseidonStepM; simp only [hl, ↓reduceIte]
  have hfirst : ∀ i : Fin 24, runBlock init absorb (loc.val + 1) ⟨i.val, by omega⟩ =
      (Cost.poseidonStepM loc.val (runBlock init absorb loc.val) flipped).val.1 i := by
    intro i
    change (let st := (Cost.poseidonStepM loc.val (runBlock init absorb loc.val)
        (if loc.val = 0 then absorb else fun _ => 0)).val.1
      (if loc.val = 1 then padQuad st 0
       else if loc.val = 2 then padQuad st 4
       else if loc.val = 3 then padQuad st 8
       else if loc.val = 4 then padQuad st 12
       else pad24 st) ⟨i.val, by omega⟩) = _
    have hfl_eq : (Cost.poseidonStepM loc.val (runBlock init absorb loc.val)
        (if loc.val = 0 then absorb else fun _ => 0)) =
        Cost.poseidonStepM loc.val (runBlock init absorb loc.val) flipped := by
      by_cases h0 : loc.val = 0
      · simp only [h0, ↓reduceIte, hfl h0]
      · simp only [h0, ↓reduceIte]; exact hstep_indep loc.val h0 _ _ _
    dsimp only
    rw [hfl_eq]
    split_ifs <;> first | exact padQuad_lt _ _ i | exact pad24_lt _ i
  refine ⟨hfirst, fun j => ?_⟩
  rcases loc with ⟨lv, hlv⟩
  have hcases : lv = 0 ∨ lv = 1 ∨ lv = 2 ∨ lv = 3 ∨ lv = 4 ∨ lv = 5 ∨
      lv = 6 ∨ lv = 7 ∨ lv = 8 ∨ lv = 9 ∨ lv = 10 := by omega
  rcases hcases with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · simp [Cost.poseidonStepM]
  · simp [Cost.poseidonStepM]
  · exact poseidonStepM_quad_zero 2 (by decide) (by decide) (by decide) _ flipped j
  · exact poseidonStepM_quad_zero 3 (by decide) (by decide) (by decide) _ flipped j
  · exact poseidonStepM_quad_zero 4 (by decide) (by decide) (by decide) _ flipped j
  · exact poseidonStepM_quad_zero 5 (by decide) (by decide) (by decide) _ flipped j
  · simp [Cost.poseidonStepM]
  · simp [Cost.poseidonStepM]
  · simp [Cost.poseidonStepM]
  · simp [Cost.poseidonStepM]
  · simp [Cost.poseidonStepM]

private def initDom (dom len : M) : Fin 24 → M :=
  fun i => if i.val = 14 then dom else if i.val = 15 then len else 0

private def initNode (sib : Payment.Digest) : Fin 24 → M :=
  fun i => if h : 10 ≤ i.val ∧ i.val < 20 then sib ⟨i.val - 10, by omega⟩
           else if i.val = 23 then (0x41531005 : M) else 0

private def absorb10 (d : Payment.Digest) : Fin 14 → M :=
  fun i => if h : i.val < 10 then d ⟨i.val, h⟩ else 0

private def digestOf24 (v : Fin 24 → M) : Payment.Digest :=
  fun k => v ⟨k.val, by omega⟩

private theorem runBlock_0 (init : Fin 24 → M) (absorb : Fin 14 → M) (c : Fin 24) :
    runBlock init absorb 0 ⟨c.val, by omega⟩ = init c :=
  pad24_lt init c

attribute [local irreducible] runBlock Cost.poseidonStepM

/- Well-founded DAG evaluation of all 57 width-24 Poseidon2 blocks for our concrete withdrawal
(`transfer = false`, `asset = 1`, `amount = 100`, `fee = 10`, `input = 110`, `change = 0`, `appendIndex = 0`). -/
mutual
def blkIn (b : ℕ) : (Fin 24 → M) × (Fin 14 → M) :=
  if b = 0 then (initDom (0x41530001 : M) 10, fun _ => 0)
  else if b = 1 then (initDom (0x41530003 : M) 22, absorb10 (digestOf24 (blkOut 0)))
  else if b = 2 then (blkOut 1, fun i => if i.val = 6 then 110 else if i.val = 7 then 1 else 0)
  else if b = 4 then (initNode (fun _ => 0), absorb10 (digestOf24 (blkOut 2)))
  else if 5 ≤ b ∧ b < 25 then (initNode (fun _ => 0), absorb10 (digestOf24 (blkOut (b - 1))))
  else if b = 25 then (initDom (0x41530002 : M) 20, fun _ => 0)
  else if b = 26 then (blkOut 25, fun _ => 0)
  else if b = 30 then (initDom (0x41530003 : M) 22, fun _ => 0)
  else if b = 31 then (blkOut 30, fun i => if i.val = 7 then 1 else 0)
  else if b = 33 then (initNode (fun _ => 0), absorb10 (digestOf24 (blkOut 31)))
  else if 34 ≤ b ∧ b < 54 then
    (initNode (Payment.emptyAt (b - 34)), absorb10 (digestOf24 (blkOut (b - 1))))
  else if b = 54 then (initNode (fun _ => 0), absorb10 (digestOf24 (blkOut 24)))
  else if b = 55 then (initNode (fun _ => 0), absorb10 (digestOf24 (blkOut 54)))
  else if b = 56 then (initNode (fun _ => 0), absorb10 (digestOf24 (blkOut 55)))
  else (fun _ => 0, fun _ => 0)
termination_by (b, 0)
decreasing_by all_goals omega

def blkOut (b : ℕ) : Fin 24 → M :=
  fun i => runBlock (blkIn b).1 (blkIn b).2 11 ⟨i.val, by omega⟩
termination_by (b, 1)
decreasing_by omega
end

/-- Concrete valid public withdrawal statement (`transfer = false`, `asset = 1`, `amount = 100`,
`fee = 10`, `appendIndex = 0`, non-zero pool/domain/payout/destination). -/
def validPub : Payment.Public where
  transfer    := false
  asset       := 1
  fee         := 10
  amount      := 100
  anchor      := digestOf24 (blkOut 56)
  nullifier   := digestOf24 (blkOut 26)
  recipient   := fun _ => 0
  change      := digestOf24 (blkOut 31)
  nextRoot    := digestOf24 (blkOut 53)
  appendIndex := 0
  frontier    := Payment.emptyAt
  after       := fun j => if j = 0 then digestOf24 (blkOut 33) else Payment.emptyAt j
  pool        := fun _ => 1
  domain      := fun _ => 2
  payout      := fun _ => 3
  destination := fun _ => 4
  livePool    := fun _ => 1
  liveDomain  := fun _ => 2
  sequenceNumber := 0
  next        := 1
  current     := Payment.emptyAt 20

theorem validPub_validate : Payment.validate validPub = some validPub.toStatement := by
  rw [Payment.validated]
  refine ⟨⟨?_, ?_, ?_, ?_⟩, rfl⟩
  · refine ⟨?_, ?_, ?_, ?_, ?_⟩
    · intro h; have := congrFun h 0; exact absurd this (by decide)
    · intro h; have := congrFun h 0; exact absurd this (by decide)
    · change (10 : M).val < 2 ^ 30; decide
    · constructor
      · intro h; exact absurd h (by decide)
      · intro h; have := congrFun h 0; exact absurd this (by decide)
    · intro _
      refine ⟨by change 0 < (100 : M).val; decide, by change (100 : M).val < 2 ^ 30; decide, ?_⟩
      intro h; have := congrFun h 0; exact absurd this (by decide)
  · refine ⟨rfl, rfl, rfl, by decide, rfl, fun j hj hne => ?_⟩
    have hc : Payment.carry validPub.toStatement = 0 := by
      unfold Payment.carry validPub; decide
    rw [hc] at hne ⊢
    simp [validPub, hne]
  · refine ⟨by decide, fun _ => rfl, fun j _ _ => rfl⟩
  · refine ⟨by decide, fun h => by simp [validPub] at h, fun j hj hbit => ?_⟩
    have hj0 : j ≠ 0 := by intro h0; subst h0; simp [validPub] at hbit
    simp [validPub, hj0]

/-- Current hash carried into input Merkle path level `k ∈ [0, 24)`. -/
private def pathHash (k : ℕ) : Payment.Digest :=
  if k = 0 then digestOf24 (blkOut 2)
  else if k ≤ 21 then digestOf24 (blkOut (k + 3))
  else if k = 22 then digestOf24 (blkOut 54)
  else digestOf24 (blkOut 55)

/-- Ordered `1024 × 27` witness table over `M` for `validPub`. -/
def validTable (r : ℕ) (c : Fin 27) : M :=
  let b := r / 16
  let loc := r % 16
  if b < 57 then
    if loc < 12 then runBlock (blkIn b).1 (blkIn b).2 loc c
    else if loc = 12 then if hc : c.val < 14 then (blkIn b).2 ⟨c.val, hc⟩ else 0
    else 0
  else if 912 ≤ r ∧ r < 1008 then
    let k := (r - 912) / 4
    let m := r % 4
    if m = 1 then
      if h : 1 ≤ c.val ∧ c.val ≤ 10 then pathHash k ⟨c.val - 1, by omega⟩ else 0
    else if m = 2 then
      if h : c.val < 10 then pathHash k ⟨c.val, h⟩ else 0
    else 0
  else if r = 1008 then
    if c.val < 10 then (if (110 : ℕ).testBit c.val then 1 else 0)
    else if c.val = 10 then 110 else 0
  else if r = 1010 then
    if c.val < 10 then (if (100 : ℕ).testBit c.val then 1 else 0)
    else if c.val = 10 then 100 else 0
  else if r = 1014 then
    if c.val = 0 then 110
    else if c.val = 1 then 100
    else if c.val = 2 then 10
    else if 3 ≤ c.val ∧ c.val < 19 then (if (10 : ℕ).testBit (c.val - 3) then 1 else 0)
    else 0
  else if r = 1015 then
    if c.val = 0 then 10 else 0
  else 0

/-- Unpermuted `Witness M` matching `validTable` via `Payment.ordered`. -/
def validWitness : Witness M :=
  fun col row => validTable (Payment.number row).val col

private theorem cellM_validWitness (r c : ℕ) (hr : r < 1024) (hc : c < 27) :
    Cost.cellM validWitness r c = validTable r ⟨c, hc⟩ := by
  unfold Cost.cellM validWitness
  simp only [Nat.mod_eq_of_lt hc, Nat.mod_eq_of_lt hr, Equiv.apply_symm_apply]

private theorem xor12_mul16 : ∀ b < 57, (16 * b) ^^^ 12 = 16 * b + 12 := by decide

private theorem validWitness_poseidon (r : Fin 1024) :
    (Cost.checkPoseidonRowM validWitness r.val).val = true := by
  unfold Cost.checkPoseidonRowM
  by_cases hact : r.val / 16 < 57 ∧ r.val % 16 < 11
  · simp only [hact, and_self, ↓reduceIte, bind_val, mk_pure_val, tabM_val, Cost.readCellM_val,
      readAt, mEq, Bool.and_eq_true]
    have hlist : ∀ {n : ℕ} (f : Fin n → Bool), (List.ofFn f).all id = true ↔ ∀ i, f i = true := by
      intro n f; induction n with
      | zero => simp
      | succ n ih => rw [List.ofFn_succ, List.all_cons, Bool.and_eq_true, id_eq, ih, Fin.forall_fin_succ]
    rw [hlist, hlist]
    simp only [decide_eq_true_eq]
    have hb : r.val / 16 < 57 := hact.1
    have hloc : r.val % 16 < 11 := hact.2
    have h1 : (fun i : Fin 27 => Cost.cellM validWitness r.val i.val) =
        runBlock (blkIn (r.val / 16)).1 (blkIn (r.val / 16)).2 (r.val % 16) := by
      funext i
      rw [cellM_validWitness r.val i.val r.isLt i.isLt]
      simp [validTable, hb, show r.val % 16 < 12 by omega]
    have hnext : ∀ i : Fin 24, Cost.cellM validWitness (r.val + 1) i.val =
        runBlock (blkIn (r.val / 16)).1 (blkIn (r.val / 16)).2 (r.val % 16 + 1) ⟨i.val, by omega⟩ := by
      intro i
      have hr1 : r.val + 1 < 1024 := by omega
      rw [cellM_validWitness (r.val + 1) i.val hr1 (by omega)]
      have hd : (r.val + 1) / 16 = r.val / 16 := by omega
      have hm : (r.val + 1) % 16 = r.val % 16 + 1 := by omega
      simp [validTable, hd, hm, hb, show r.val % 16 + 1 < 12 by omega]
    have hfl : r.val % 16 = 0 →
        (fun i : Fin 14 => Cost.cellM validWitness (r.val ^^^ 12) i.val) = (blkIn (r.val / 16)).2 := by
      intro h0
      have hxor : r.val ^^^ 12 = 16 * (r.val / 16) + 12 := by
        have hr0 : r.val = 16 * (r.val / 16) := by omega
        exact (congrArg (· ^^^ 12) hr0).trans (xor12_mul16 (r.val / 16) hb)
      funext i
      rw [hxor, cellM_validWitness (16 * (r.val / 16) + 12) i.val (by omega) (by omega)]
      have hd : (16 * (r.val / 16) + 12) / 16 = r.val / 16 := by omega
      have hm : (16 * (r.val / 16) + 12) % 16 = 12 := by omega
      simp [validTable, hd, hm, hb, i.isLt]
    have hok := runBlock_poseidon_ok (blkIn (r.val / 16)).1 (blkIn (r.val / 16)).2
      (fun i : Fin 14 => Cost.cellM validWitness (r.val ^^^ 12) i.val)
      ⟨r.val % 16, hloc⟩ hfl
    rw [h1]
    exact ⟨fun i => (hnext i).trans (hok.1 i), fun k => hok.2 k⟩
  · simp only [hact, ↓reduceIte, mk_pure_val]

private theorem validWitness_payment (r : Fin 1024) (i : ℕ) (hi : i < 96) :
    Payment.payment validPub.toStatement r.val
      (Payment.cell (Payment.ordered v2Geometry validWitness) r.val)
      (Payment.cell (Payment.ordered v2Geometry validWitness) (r.val + 1))
      (Payment.cell (Payment.ordered v2Geometry validWitness) (r.val ^^^ 12)) i = 0 := by
  have hcell (row col : ℕ) (hrow : row < 1024) (hcol : col < 27) :
      Payment.cell (Payment.ordered v2Geometry validWitness) row col =
        algebraMap M F (validTable row ⟨col, hcol⟩) := by
    rw [Cost.cell_ordered_eq v2Geometry rfl, cellM_validWitness row col hrow hcol]
  unfold Payment.payment
  by_cases hi24 : i < 24
  · simp only [hi24, ↓reduceIte]
    by_cases hocc : r.val = 1017 ∨ r.val = 1018
    · simp only [hocc, ↓reduceIte]
      unfold Payment.occupancy
      rcases hocc with h1017 | h1018
      · have h0 : ∀ c < 27, Payment.cell (Payment.ordered v2Geometry validWitness) 1017 c = 0 := by
          intro c hc; rw [hcell 1017 c (by decide) hc]; simp [validTable]
        rw [h1017, h0 0 (by decide), h0 11 (by decide), h0 1 (by decide), h0 12 (by decide)]
        simp only [↓reduceIte]
        split_ifs <;> simp [h0 (i - 1) (by omega)]
      · have h0 : ∀ c < 27, Payment.cell (Payment.ordered v2Geometry validWitness) 1018 c = 0 := by
          intro c hc; rw [hcell 1018 c (by decide) hc]; simp [validTable]
        rw [h1018, h0 0 (by decide), h0 11 (by decide), h0 1 (by decide), h0 12 (by decide)]
        simp only [validPub, Bool.false_eq_true, ↓reduceIte]
        split_ifs <;> simp [h0 (i - 1) (by omega)]
    · simp only [hocc, ↓reduceIte]
      by_cases hmod : r.val % 16 = 0
      · simp only [hmod, ↓reduceIte]
        unfold Payment.initial Payment.node Payment.fixed Payment.note
        by_cases hb57 : r.val / 16 < 57
        · have hz : Payment.cell (Payment.ordered v2Geometry validWitness) r.val i =
              algebraMap M F ((blkIn (r.val / 16)).1 ⟨i, hi24⟩) := by
            rw [hcell r.val i r.isLt (by omega)]
            simp only [validTable, hb57, hmod, show (0 : ℕ) < 12 by decide, ↓reduceIte]
            exact congrArg (algebraMap M F) (runBlock_0 _ _ ⟨i, hi24⟩)
          rw [hz]
          generalize hb_eq : r.val / 16 = b at hb57 ⊢
          by_cases hnode : (4 ≤ b ∧ b < 25) ∨ (33 ≤ b ∧ b < 57)
          · simp only [hnode, ↓reduceIte]
            by_cases hmid : 10 ≤ i ∧ i < 20
            · simp only [hmid]
              rfl
            · simp only [hmid, ↓reduceIte]
              have hbi : (blkIn b).1 ⟨i, hi24⟩ = if i = 23 then (0x41531005 : M) else 0 := by
                rw [blkIn]
                rcases hnode with ⟨h4, h25⟩ | ⟨h33, h57⟩
                · by_cases hb4 : b = 4
                  · subst hb4; simp [initNode, hmid]
                  · simp [show b ≠ 0 by omega, show b ≠ 1 by omega, show b ≠ 2 by omega,
                      hb4, show 5 ≤ b ∧ b < 25 by omega, initNode, hmid]
                · by_cases hb33 : b = 33
                  · subst hb33; simp [initNode, hmid]
                  · by_cases hb54 : b < 54
                    · simp [show b ≠ 0 by omega, show b ≠ 1 by omega, show b ≠ 2 by omega,
                        show b ≠ 4 by omega, show ¬(5 ≤ b ∧ b < 25) by omega, show b ≠ 25 by omega,
                        show b ≠ 26 by omega, show b ≠ 30 by omega, show b ≠ 31 by omega, hb33,
                        show 34 ≤ b ∧ b < 54 by omega, initNode, hmid]
                    · have h5456 : b = 54 ∨ b = 55 ∨ b = 56 := by omega
                      rcases h5456 with rfl | rfl | rfl <;> simp [initNode, hmid]
              rw [hbi]; split_ifs <;> simp [map_ofNat]
          · simp only [hnode, ↓reduceIte]
            have hcases : b = 0 ∨ b = 1 ∨ b = 2 ∨ b = 3 ∨ b = 25 ∨ b = 26 ∨
                b = 27 ∨ b = 28 ∨ b = 29 ∨ b = 30 ∨ b = 31 ∨ b = 32 := by omega
            rcases hcases with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
              (try rw [blkIn]; simp [validPub, initDom]; try (split_ifs <;> simp [map_ofNat]))
        · have h1 : ¬((4 ≤ r.val / 16 ∧ r.val / 16 < 25) ∨ (33 ≤ r.val / 16 ∧ r.val / 16 < 57)) := by omega
          have h2 : ¬((r.val / 16 = 3 ∨ r.val / 16 = 29 ∨ r.val / 16 = 32 ∨
              (validPub.toStatement.transfer = false ∧ (r.val / 16 = 27 ∨ r.val / 16 = 28))) ∨
              (r.val / 16 = 1 ∨ r.val / 16 = 30 ∨ (validPub.toStatement.transfer = true ∧ r.val / 16 = 27)) ∨
              r.val / 16 = 0 ∨ r.val / 16 = 25) := by
            simp [validPub]; omega
          simp only [h1, h2, ↓reduceIte]
      · simp [hmod]
  · simp only [hi24, ↓reduceIte]
    by_cases hi48 : i < 48
    · simp only [hi48, ↓reduceIte]
      by_cases habs : r.val / 16 < 57 ∧ r.val % 16 = 12 ∧ Payment.chunk validPub.toStatement (r.val / 16) ≤ i - 24
      · simp only [habs]
        rw [hcell r.val (i - 24) r.isLt (by omega)]
        simp only [validTable, habs.1, habs.2.1, show ¬((12 : ℕ) < 12) by decide, ↓reduceIte]
        by_cases h14 : i - 24 < 14
        · simp only [h14, ↓reduceDIte]
          have hch := habs.2.2
          unfold Payment.chunk Payment.fixed Payment.node at hch
          generalize r.val / 16 = b at hch ⊢
          have h0 : (blkIn b).2 ⟨i - 24, h14⟩ = 0 := by
            rw [blkIn]
            by_cases hb0 : b = 0
            · subst hb0; simp
            · by_cases hb1 : b = 1
              · subst hb1; simp [validPub] at hch; omega
              · by_cases hb2 : b = 2
                · subst hb2; simp [validPub] at hch; simp [show i - 24 ≠ 6 by omega, show i - 24 ≠ 7 by omega]
                · by_cases hb4 : b = 4
                  · subst hb4; simp [validPub] at hch; simp [absorb10, show ¬(i - 24 < 10) by omega]
                  · by_cases hb525 : 5 ≤ b ∧ b < 25
                    · simp [validPub, show b ≠ 3 by omega, show b ≠ 29 by omega, show b ≠ 32 by omega,
                        show b ≠ 27 by omega, show b ≠ 28 by omega, show b ≠ 26 by omega,
                        show b ≠ 31 by omega, hb2, hb0, show 4 ≤ b ∧ b < 25 by omega] at hch
                      simp [hb0, hb1, hb2, hb4, hb525, absorb10, show ¬(i - 24 < 10) by omega]
                    · by_cases hb31 : b = 31
                      · subst hb31; simp [validPub] at hch; simp [show i - 24 ≠ 7 by omega]
                      · by_cases hb33 : b = 33
                        · subst hb33; simp [validPub] at hch; simp [absorb10, show ¬(i - 24 < 10) by omega]
                        · by_cases hb3454 : 34 ≤ b ∧ b < 54
                          · simp [validPub, show b ≠ 3 by omega, show b ≠ 29 by omega, show b ≠ 32 by omega,
                              show b ≠ 27 by omega, show b ≠ 28 by omega, show b ≠ 26 by omega,
                              hb31, hb2, hb0, show 33 ≤ b ∧ b < 57 by omega] at hch
                            simp [hb0, hb1, hb2, hb4, hb525, show b ≠ 25 by omega, show b ≠ 26 by omega,
                              show b ≠ 30 by omega, hb31, hb33, hb3454, absorb10, show ¬(i - 24 < 10) by omega]
                          · by_cases hb5456 : b = 54 ∨ b = 55 ∨ b = 56
                            · rcases hb5456 with rfl | rfl | rfl <;>
                                (simp [validPub] at hch; simp [absorb10, show ¬(i - 24 < 10) by omega])
                            · simp [hb0, hb1, hb2, hb4, hb525, hb31, hb33, hb3454,
                                show b ≠ 54 by omega, show b ≠ 55 by omega, show b ≠ 56 by omega]
                              split_ifs <;> rfl
          simp [h0]
        · simp [h14]
      · simp only [habs, ↓reduceIte]
        by_cases hpath : 57 ≤ r.val / 16 ∧ r.val / 16 < 63 ∧ r.val % 4 = 1
        · simp only [hpath]
          unfold Payment.path
          have hr_lo : 912 ≤ r.val := by omega
          have hr_hi : r.val < 1008 := by omega
          have hr1_hi : r.val + 1 < 1008 := by omega
          have hz0 : Payment.cell (Payment.ordered v2Geometry validWitness) r.val 0 = 0 := by
            rw [hcell r.val 0 r.isLt (by decide)]
            simp [validTable, show ¬(r.val / 16 < 57) by omega, hr_lo, hr_hi, hpath.2.2]
          rw [hz0]
          by_cases hj0 : i - 24 = 0
          · simp [hj0]
          · simp only [hj0, ↓reduceIte]
            by_cases hj10 : i - 24 ≤ 10
            · simp only [hj10, ↓reduceIte]
              have hy : Payment.cell (Payment.ordered v2Geometry validWitness) (r.val + 1) (i - 24 - 1) =
                  algebraMap M F (pathHash ((r.val - 912) / 4) ⟨i - 24 - 1, by omega⟩) := by
                rw [hcell (r.val + 1) (i - 24 - 1) (by omega) (by omega)]
                have hd : (r.val + 1 - 912) / 4 = (r.val - 912) / 4 := by omega
                have hm : (r.val + 1) % 4 = 2 := by omega
                simp only [validTable, show ¬((r.val + 1) / 16 < 57) by omega,
                  show 912 ≤ r.val + 1 by omega, hr1_hi, and_self, hd, hm,
                  show (2 : ℕ) ≠ 1 by decide, show i - 24 - 1 < 10 by omega, ↓reduceDIte, ↓reduceIte]
              have hz : Payment.cell (Payment.ordered v2Geometry validWitness) r.val (i - 24) =
                  algebraMap M F (pathHash ((r.val - 912) / 4) ⟨i - 24 - 1, by omega⟩) := by
                rw [hcell r.val (i - 24) r.isLt (by omega)]
                simp only [validTable, show ¬(r.val / 16 < 57) by omega, hr_lo, hr_hi, and_self,
                  hpath.2.2, show 1 ≤ i - 24 ∧ i - 24 ≤ 10 by omega, ↓reduceDIte, ↓reduceIte]
              rw [hy, hz]; simp
            · simp only [hj10, ↓reduceIte]
              split_ifs <;> simp
        · simp [hpath]
    · simp only [hi48, ↓reduceIte]
      by_cases hi84 : i < 84
      · simp only [hi84, ↓reduceIte]
        by_cases hamt : r.val = 1008 ∨ r.val = 1010 ∨ r.val = 1012
        · simp only [hamt, ↓reduceIte]
          unfold Payment.amount Payment.binaryValue Payment.bits
          rcases hamt with h1008 | h1010 | h1012
          · rw [h1008]
            have hz : ∀ (j : ℕ) (hj : j < 11),
                Payment.cell (Payment.ordered v2Geometry validWitness) 1008 j =
                  algebraMap M F (validTable 1008 ⟨j, by omega⟩) :=
              fun j hj => hcell 1008 j (by decide) (by omega)
            have hy : ∀ j : ℕ, j < 11 →
                Payment.cell (Payment.ordered v2Geometry validWitness) 1009 j = 0 := by
              intro j hj; rw [hcell 1009 j (by decide) (by omega)]; simp [validTable]
            have hx : ∀ j : ℕ, j < 11 →
                Payment.cell (Payment.ordered v2Geometry validWitness) 1020 j = 0 := by
              intro j hj; rw [hcell 1020 j (by decide) (by omega)]; simp [validTable]
            have hxor : (1008 : ℕ) ^^^ 12 = 1020 := by decide
            rw [hxor]
            split_ifs with h30 h31 h32 hlt30
            · rw [hz 10 (by decide)]
              simp only [Fin.sum_univ_def, List.finRange]
              have hsum : (∑ j : Fin 30, (2 : F) ^ j.val *
                  (if j.val < 10 then Payment.cell (Payment.ordered v2Geometry validWitness) 1008 j.val
                   else if j.val < 20 then Payment.cell (Payment.ordered v2Geometry validWitness) 1009 (j.val - 10)
                   else Payment.cell (Payment.ordered v2Geometry validWitness) 1020 (j.val - 20))) =
                  algebraMap M F (110 : M) := by
                have hterm : ∀ j : Fin 30,
                    (2 : F) ^ j.val *
                    (if j.val < 10 then Payment.cell (Payment.ordered v2Geometry validWitness) 1008 j.val
                     else if j.val < 20 then Payment.cell (Payment.ordered v2Geometry validWitness) 1009 (j.val - 10)
                     else Payment.cell (Payment.ordered v2Geometry validWitness) 1020 (j.val - 20)) =
                    algebraMap M F (if j.val < 10 then (2 : M) ^ j.val * (if (110 : ℕ).testBit j.val then 1 else 0) else 0) := by
                  intro j
                  by_cases hj10 : j.val < 10
                  · simp only [hj10, ↓reduceIte]; rw [hz j.val (by omega)]
                    simp only [validTable, show ¬((1008 : ℕ) / 16 < 57) by decide,
                      show ¬(912 ≤ 1008 ∧ 1008 < 1008) by decide, hj10, ↓reduceIte,
                      map_mul, map_pow, map_ofNat]
                  · simp only [hj10, ↓reduceIte]; rw [map_zero]
                    by_cases hj20 : j.val < 20
                    · simp only [hj20, ↓reduceIte]; rw [hy (j.val - 10) (by omega), mul_zero]
                    · simp only [hj20, ↓reduceIte]; rw [hx (j.val - 20) (by omega), mul_zero]
                have := Finset.sum_congr rfl fun j (_ : j ∈ Finset.univ) => hterm j
                rw [this, ← map_sum]
                exact congrArg (algebraMap M F) (by decide)
              simp only [Fin.sum_univ_def, List.finRange] at hsum
              rw [hsum]
              have hv : validTable 1008 ⟨10, by decide⟩ = (110 : M) := by
                simp [validTable]
              rw [hv, sub_self]
            · exact hy 10 (by decide)
            · exact hx 10 (by decide)
            · by_cases hj10 : i - 48 < 10
              · simp only [hj10, ↓reduceIte]; rw [hz (i - 48) (by omega)]
                simp only [validTable, show ¬((1008 : ℕ) / 16 < 57) by decide,
                  show ¬(912 ≤ 1008 ∧ 1008 < 1008) by decide, hj10, ↓reduceIte]
                cases (110 : ℕ).testBit (i - 48) <;> simp
              · simp only [hj10, ↓reduceIte]
                by_cases hj20 : i - 48 < 20
                · simp only [hj20, ↓reduceIte]; rw [hy (i - 48 - 10) (by omega)]; ring
                · simp only [hj20, ↓reduceIte]; rw [hx (i - 48 - 20) (by omega)]; ring
            · rfl
          · rw [h1010]
            have hz : ∀ (j : ℕ) (hj : j < 11),
                Payment.cell (Payment.ordered v2Geometry validWitness) 1010 j =
                  algebraMap M F (validTable 1010 ⟨j, by omega⟩) :=
              fun j hj => hcell 1010 j (by decide) (by omega)
            have hy : ∀ j : ℕ, j < 11 →
                Payment.cell (Payment.ordered v2Geometry validWitness) 1011 j = 0 := by
              intro j hj; rw [hcell 1011 j (by decide) (by omega)]; simp [validTable]
            have hx : ∀ j : ℕ, j < 11 →
                Payment.cell (Payment.ordered v2Geometry validWitness) 1022 j = 0 := by
              intro j hj; rw [hcell 1022 j (by decide) (by omega)]; simp [validTable]
            have hxor : (1010 : ℕ) ^^^ 12 = 1022 := by decide
            rw [hxor]
            split_ifs with h30 h31 h32 hlt30
            · rw [hz 10 (by decide)]
              have hterm : ∀ j : Fin 30,
                  (2 : F) ^ j.val *
                  (if j.val < 10 then Payment.cell (Payment.ordered v2Geometry validWitness) 1010 j.val
                   else if j.val < 20 then Payment.cell (Payment.ordered v2Geometry validWitness) 1011 (j.val - 10)
                   else Payment.cell (Payment.ordered v2Geometry validWitness) 1022 (j.val - 20)) =
                  algebraMap M F (if j.val < 10 then (2 : M) ^ j.val * (if (100 : ℕ).testBit j.val then 1 else 0) else 0) := by
                intro j
                by_cases hj10 : j.val < 10
                · simp only [hj10, ↓reduceIte]; rw [hz j.val (by omega)]
                  simp only [validTable, show ¬((1010 : ℕ) / 16 < 57) by decide,
                    show ¬(912 ≤ 1010 ∧ 1010 < 1008) by decide, show (1010 : ℕ) ≠ 1008 by decide,
                    hj10, ↓reduceIte, map_mul, map_pow, map_ofNat]
                · simp only [hj10, ↓reduceIte]; rw [map_zero]
                  by_cases hj20 : j.val < 20
                  · simp only [hj20, ↓reduceIte]; rw [hy (j.val - 10) (by omega), mul_zero]
                  · simp only [hj20, ↓reduceIte]; rw [hx (j.val - 20) (by omega), mul_zero]
              have hsum : (∑ j : Fin 30, (2 : F) ^ j.val *
                  (if j.val < 10 then Payment.cell (Payment.ordered v2Geometry validWitness) 1010 j.val
                   else if j.val < 20 then Payment.cell (Payment.ordered v2Geometry validWitness) 1011 (j.val - 10)
                   else Payment.cell (Payment.ordered v2Geometry validWitness) 1022 (j.val - 20))) =
                  algebraMap M F (100 : M) := by
                rw [Finset.sum_congr rfl fun j _ => hterm j, ← map_sum]
                exact congrArg (algebraMap M F) (by decide)
              dsimp only
              rw [show (1010 : ℕ) + 1 = 1011 by decide, hsum]
              have hv : validTable 1010 ⟨10, by decide⟩ = (100 : M) := by simp [validTable]
              rw [hv, sub_self]
            · exact hy 10 (by decide)
            · exact hx 10 (by decide)
            · by_cases hj10 : i - 48 < 10
              · simp only [hj10, ↓reduceIte]; rw [hz (i - 48) (by omega)]
                simp only [validTable, show ¬((1010 : ℕ) / 16 < 57) by decide,
                  show ¬(912 ≤ 1010 ∧ 1010 < 1008) by decide, show (1010 : ℕ) ≠ 1008 by decide,
                  hj10, ↓reduceIte]
                cases (100 : ℕ).testBit (i - 48) <;> simp
              · simp only [hj10, ↓reduceIte]
                by_cases hj20 : i - 48 < 20
                · simp only [hj20, ↓reduceIte]; rw [hy (i - 48 - 10) (by omega)]; ring
                · simp only [hj20, ↓reduceIte]; rw [hx (i - 48 - 20) (by omega)]; ring
            · rfl
          · rw [h1012]
            have hxor : (1012 : ℕ) ^^^ 12 = 1016 := by decide
            rw [hxor]
            have hz : ∀ j < 11, Payment.cell (Payment.ordered v2Geometry validWitness) 1012 j = 0 := by
              intro j hj; rw [hcell 1012 j (by decide) (by omega)]; simp [validTable]
            have hy : ∀ j < 11, Payment.cell (Payment.ordered v2Geometry validWitness) 1013 j = 0 := by
              intro j hj; rw [hcell 1013 j (by decide) (by omega)]; simp [validTable]
            have hx : ∀ j < 11, Payment.cell (Payment.ordered v2Geometry validWitness) 1016 j = 0 := by
              intro j hj; rw [hcell 1016 j (by decide) (by omega)]; simp [validTable]
            split_ifs
            · dsimp only
              rw [hz 10 (by decide), Finset.sum_eq_zero]
              · ring
              · intro j _
                by_cases h1 : j.val < 10
                · simp only [h1, ↓reduceIte]; rw [hz j.val (by omega), mul_zero]
                · by_cases h2 : j.val < 20
                  · simp only [h1, h2, ↓reduceIte]; rw [hy (j.val - 10) (by omega), mul_zero]
                  · simp only [h1, h2, ↓reduceIte]; rw [hx (j.val - 20) (by omega), mul_zero]
            · exact hy 10 (by decide)
            · exact hx 10 (by decide)
            · dsimp only
              by_cases h1 : i - 48 < 10
              · simp only [h1, ↓reduceIte]; rw [hz (i - 48) (by omega)]; ring
              · by_cases h2 : i - 48 < 20
                · simp only [h1, h2, ↓reduceIte]; rw [hy (i - 48 - 10) (by omega)]; ring
                · simp only [h1, h2, ↓reduceIte]; rw [hx (i - 48 - 20) (by omega)]; ring
            · rfl
        · simp only [hamt, ↓reduceIte]
          by_cases hcons : r.val = 1014
          · simp only [hcons, ↓reduceIte]
            unfold Payment.conservation Payment.binaryValue Payment.bits
            have hz : ∀ (j : ℕ) (hj : j < 19),
                Payment.cell (Payment.ordered v2Geometry validWitness) 1014 j =
                  algebraMap M F (validTable 1014 ⟨j, by omega⟩) :=
              fun j hj => hcell 1014 j (by decide) (by omega)
            have hy : ∀ (j : ℕ) (hj : j < 16),
                Payment.cell (Payment.ordered v2Geometry validWitness) 1015 j =
                  algebraMap M F (validTable 1015 ⟨j, by omega⟩) :=
              fun j hj => hcell 1015 j (by decide) (by omega)
            split_ifs with h30 h33 h34 hlt30
            · rw [hz 2 (by decide)]
              have hterm : ∀ j : Fin 30,
                  (2 : F) ^ j.val *
                  (if j.val < 16 then Payment.cell (Payment.ordered v2Geometry validWitness) 1014 (3 + j.val)
                   else Payment.cell (Payment.ordered v2Geometry validWitness) 1015 (j.val - 14)) =
                  algebraMap M F (if j.val < 16 then (2 : M) ^ j.val * (if (10 : ℕ).testBit j.val then 1 else 0) else 0) := by
                intro j
                by_cases hj16 : j.val < 16
                · simp only [hj16, ↓reduceIte]; rw [hz (3 + j.val) (by omega)]
                  simp only [validTable, show ¬((1014 : ℕ) / 16 < 57) by decide,
                    show ¬(912 ≤ 1014 ∧ 1014 < 1008) by decide, show (1014 : ℕ) ≠ 1008 by decide,
                    show (1014 : ℕ) ≠ 1010 by decide, show 3 + j.val ≠ 0 by omega,
                    show 3 + j.val ≠ 1 by omega, show 3 + j.val ≠ 2 by omega,
                    show 3 ≤ 3 + j.val ∧ 3 + j.val < 19 by omega, Nat.add_sub_cancel_left,
                    and_self, ↓reduceIte, map_mul, map_pow, map_ofNat]
                · simp only [hj16, ↓reduceIte]; rw [hy (j.val - 14) (by omega)]
                  simp only [validTable, show ¬((1015 : ℕ) / 16 < 57) by decide,
                    show ¬(912 ≤ 1015 ∧ 1015 < 1008) by decide, show (1015 : ℕ) ≠ 1008 by decide,
                    show (1015 : ℕ) ≠ 1010 by decide, show (1015 : ℕ) ≠ 1014 by decide,
                    show j.val - 14 ≠ 0 by omega, ↓reduceIte, map_zero, mul_zero]
              have hsum : (∑ j : Fin 30, (2 : F) ^ j.val *
                  (if j.val < 16 then Payment.cell (Payment.ordered v2Geometry validWitness) 1014 (3 + j.val)
                   else Payment.cell (Payment.ordered v2Geometry validWitness) 1015 (j.val - 14))) =
                  algebraMap M F (10 : M) := by
                rw [Finset.sum_congr rfl fun j _ => hterm j, ← map_sum]
                exact congrArg (algebraMap M F) (by decide)
              dsimp only
              rw [show (1014 : ℕ) + 1 = 1015 by decide, hsum]
              have hv : validTable 1014 ⟨2, by decide⟩ = (10 : M) := by simp [validTable]
              rw [hv, sub_self]
            · rw [hz 0 (by decide), hz 1 (by decide), hz 2 (by decide)]
              have h0 : validTable 1014 ⟨0, by decide⟩ = 110 := by simp [validTable]
              have h1 : validTable 1014 ⟨1, by decide⟩ = 100 := by simp [validTable]
              have h2 : validTable 1014 ⟨2, by decide⟩ = 10 := by simp [validTable]
              rw [h0, h1, h2, ← map_sub, ← map_sub]
              have : (110 : M) - 100 - 10 = 0 := by ring
              rw [this, map_zero]
            · rw [hy 0 (by decide), hy 1 (by decide)]
              have h0 : validTable 1015 ⟨0, by decide⟩ = 10 := by simp [validTable]
              have h1 : validTable 1015 ⟨1, by decide⟩ = 0 := by simp [validTable]
              rw [h0, h1]; simp [validPub]
            · by_cases hj16 : i - 48 < 16
              · simp only [hj16, ↓reduceIte]; rw [hz (3 + (i - 48)) (by omega)]
                simp only [validTable, show ¬((1014 : ℕ) / 16 < 57) by decide,
                  show ¬(912 ≤ 1014 ∧ 1014 < 1008) by decide, show (1014 : ℕ) ≠ 1008 by decide,
                  show (1014 : ℕ) ≠ 1010 by decide, show 3 + (i - 48) ≠ 0 by omega,
                  show 3 + (i - 48) ≠ 1 by omega, show 3 + (i - 48) ≠ 2 by omega,
                  show 3 ≤ 3 + (i - 48) ∧ 3 + (i - 48) < 19 by omega, Nat.add_sub_cancel_left, ↓reduceIte]
                cases (10 : ℕ).testBit (i - 48) <;> simp
              · simp only [hj16, ↓reduceIte]; rw [hy (i - 48 - 14) (by omega)]
                simp only [validTable, show ¬((1015 : ℕ) / 16 < 57) by decide,
                  show ¬(912 ≤ 1015 ∧ 1015 < 1008) by decide, show (1015 : ℕ) ≠ 1008 by decide,
                  show (1015 : ℕ) ≠ 1010 by decide, show (1015 : ℕ) ≠ 1014 by decide,
                  show i - 48 - 14 ≠ 0 by omega, ↓reduceIte, map_zero]
                ring
            · rfl
          · simp [hcons]
      · simp only [hi84, ↓reduceIte]
        by_cases hi94 : i < 94
        · simp only [hi94, ↓reduceDIte]
          unfold Payment.digests
          have hcarry : Payment.carry validPub.toStatement = 0 := by
            unfold Payment.carry validPub; decide
          by_cases hl11 : r.val % 16 = 11
          · simp only [hl11, ↓reduceIte]
            have hblkOut (b : ℕ) (hb : b < 57) (k : Fin 10) :
                Payment.cell (Payment.ordered v2Geometry validWitness) (16 * b + 11) k.val =
                  algebraMap M F (digestOf24 (blkOut b) k) := by
              rw [hcell (16 * b + 11) k.val (by omega) (by omega)]
              have hd : (16 * b + 11) / 16 = b := by omega
              have hm : (16 * b + 11) % 16 = 11 := by omega
              simp only [validTable, hd, hm, hb, show (11 : ℕ) < 12 by decide, ↓reduceIte]
              congr 1; unfold digestOf24; rw [blkOut]
            have hr_eq : r.val = 16 * (r.val / 16) + 11 := by omega
            have hb_cases : r.val / 16 = 56 ∨ r.val / 16 = 26 ∨ r.val / 16 = 31 ∨
                r.val / 16 = 53 ∨ r.val / 16 = 33 ∨
                (r.val / 16 ≠ 56 ∧ r.val / 16 ≠ 26 ∧ r.val / 16 ≠ 31 ∧
                  r.val / 16 ≠ 53 ∧ r.val / 16 ≠ 33) := by omega
            rw [hcarry]
            rcases hb_cases with hb | hb | hb | hb | hb | ⟨h1, h2, h3, h4, h5⟩
            · have hr' : r.val = 16 * 56 + 11 := by omega
              simp only [hb, validPub, ↓reduceIte, Nat.reduceEqDiff, Bool.false_eq_true, and_false,
                show (0 : ℕ) < 20 by decide, show (56 : ℕ) ≠ 33 + 0 by decide, add_zero]
              rw [hr', hblkOut 56 (by decide) ⟨i - 84, by omega⟩, sub_self]
            · have hr' : r.val = 16 * 26 + 11 := by omega
              simp only [hb, validPub, ↓reduceIte, Nat.reduceEqDiff, Bool.false_eq_true, and_false,
                show (0 : ℕ) < 20 by decide, show (26 : ℕ) ≠ 33 + 0 by decide, zero_add, add_zero]
              rw [hr', hblkOut 26 (by decide) ⟨i - 84, by omega⟩, sub_self]
            · have hr' : r.val = 16 * 31 + 11 := by omega
              simp only [hb, validPub, ↓reduceIte, Nat.reduceEqDiff, Bool.false_eq_true, and_false,
                show (0 : ℕ) < 20 by decide, show (31 : ℕ) ≠ 33 + 0 by decide, zero_add, add_zero]
              rw [hr', hblkOut 31 (by decide) ⟨i - 84, by omega⟩, sub_self]
            · have hr' : r.val = 16 * 53 + 11 := by omega
              simp only [hb, validPub, ↓reduceIte, Nat.reduceEqDiff, Bool.false_eq_true, and_false,
                show (0 : ℕ) < 20 by decide, show (53 : ℕ) ≠ 33 + 0 by decide, zero_add, add_zero]
              rw [hr', hblkOut 53 (by decide) ⟨i - 84, by omega⟩, sub_self]
            · have hr' : r.val = 16 * 33 + 11 := by omega
              simp only [hb, validPub, ↓reduceIte, Nat.reduceEqDiff, Bool.false_eq_true, and_false,
                show (0 : ℕ) < 20 by decide, true_and, zero_add, add_zero]
              rw [hr', hblkOut 33 (by decide) ⟨i - 84, by omega⟩, sub_self]
            · simp [h1, h2, h3, h4, h5, validPub]
          · simp only [hl11, ↓reduceIte]
            by_cases h3454 : 34 ≤ r.val / 16 ∧ r.val / 16 < 54
            · simp only [h3454]
              simp only [validPub, Nat.zero_testBit, Bool.false_eq_true, ↓reduceIte]
              by_cases hl0 : r.val % 16 = 0
              · simp only [hl0, ↓reduceIte]
                rw [hcell r.val (10 + (i - 84)) r.isLt (by omega)]
                set b := r.val / 16
                simp only [validTable, b, show b < 57 by omega, hl0,
                  show (0 : ℕ) < 12 by decide, ↓reduceIte]
                have hrb := runBlock_0 (blkIn b).1 (blkIn b).2 ⟨10 + (i - 84), by omega⟩
                rw [hrb, blkIn]
                simp only [show b ≠ 0 by omega, show b ≠ 1 by omega, show b ≠ 2 by omega,
                  show b ≠ 4 by omega, show ¬(5 ≤ b ∧ b < 25) by omega, show b ≠ 25 by omega,
                  show b ≠ 26 by omega, show b ≠ 30 by omega, show b ≠ 31 by omega,
                  show b ≠ 33 by omega, h3454, and_self, ↓reduceIte, initNode,
                  show 10 ≤ 10 + (i - 84) ∧ 10 + (i - 84) < 20 by omega, ↓reduceDIte,
                  Nat.add_sub_cancel_left, Payment.emptyAt, map_natCast]
                simp [b]
              · simp [hl0]
            · simp [h3454]
        · simp only [hi94, ↓reduceDIte]
          unfold Payment.scalar
          by_cases h94 : i = 94
          · simp only [h94, ↓reduceIte]
            by_cases hr44 : r.val = 44
            · simp only [hr44, ↓reduceIte]; rw [hcell 44 7 (by decide) (by decide)]
              simp [validTable, blkIn, validPub]
            · simp [hr44]
          · simp only [h94, ↓reduceIte]
            by_cases hr508 : r.val = 508 ∨ (validPub.toStatement.transfer = true ∧ r.val = 460)
            · simp only [hr508, ↓reduceIte]
              have h508 : r.val = 508 := by rcases hr508 with h | ⟨ht, _⟩; exact h; simp [validPub] at ht
              rw [h508, hcell 508 7 (by decide) (by decide)]
              simp [validTable, blkIn, validPub]
            · simp only [hr508, ↓reduceIte]
              by_cases hr1010 : validPub.toStatement.transfer = false ∧ r.val = 1010
              · simp only [hr1010]; rw [hcell 1010 10 (by decide) (by decide)]
                simp [validTable, validPub]
              · simp [hr1010]

private theorem edge_bounds (i : Link) :
    (Payment.edge i).src.r < 1024 ∧
    (Payment.edge i).src.start + (Payment.edge i).src.width ≤ 27 ∧
    (Payment.edge i).dst.r < 1024 ∧
    (Payment.edge i).dst.start + (Payment.edge i).dst.width ≤ 27 ∧
    (Payment.edge i).src.width = (Payment.edge i).dst.width := by
  revert i; decide

private inductive CellTag where
  | zero
  | val (n : ℕ)
  | out (b : ℕ) (col : ℕ)
deriving DecidableEq

private def pathBlk (k : ℕ) : ℕ :=
  if k = 0 then 2 else if k ≤ 21 then k + 3 else if k = 22 then 54 else 55

private def cellTag (r c : ℕ) : Option CellTag :=
  let b := r / 16
  let loc := r % 16
  if b < 57 then
    if loc = 0 then
      if c < 24 then
        if b = 2 then some (.out 1 c)
        else if b = 26 then some (.out 25 c)
        else if b = 31 then some (.out 30 c)
        else if (4 ≤ b ∧ b < 25) ∨ b = 33 ∨ (54 ≤ b ∧ b < 57) then
          if 10 ≤ c ∧ c < 20 then some .zero else none
        else none
      else none
    else if loc = 11 then
      if c < 24 then some (.out b c) else none
    else if loc = 12 then
      if c < 14 then
        if b = 0 ∨ b = 25 ∨ b = 26 then some .zero
        else if b = 1 then if c < 10 then some (.out 0 c) else some .zero
        else if b = 2 then if c = 6 then some (.val 110) else if c = 7 then some (.val 1) else some .zero
        else if b = 4 then if c < 10 then some (.out 2 c) else some .zero
        else if 5 ≤ b ∧ b < 25 then if c < 10 then some (.out (b - 1) c) else some .zero
        else if b = 31 then if c = 7 then some (.val 1) else some .zero
        else if b = 33 then if c < 10 then some (.out 31 c) else some .zero
        else if 34 ≤ b ∧ b < 54 then if c < 10 then some (.out (b - 1) c) else some .zero
        else if b = 54 then if c < 10 then some (.out 24 c) else some .zero
        else if b = 55 then if c < 10 then some (.out 54 c) else some .zero
        else if b = 56 then if c < 10 then some (.out 55 c) else some .zero
        else some .zero
      else none
    else none
  else if 912 ≤ r ∧ r < 1008 then
    let k := (r - 912) / 4
    let m := r % 4
    if m = 1 then
      if 1 ≤ c ∧ c ≤ 10 then some (.out (pathBlk k) (c - 1)) else some .zero
    else if m = 2 then
      if c < 10 then some (.out (pathBlk k) c) else some .zero
    else some .zero
  else if r = 1008 then if c = 10 then some (.val 110) else none
  else if r = 1010 then if c = 10 then some (.val 100) else none
  else if r = 1012 then if c = 10 then some .zero else none
  else if r = 1014 then
    if c = 0 then some (.val 110) else if c = 1 then some (.val 100)
    else if c = 2 then some (.val 10) else none
  else if r = 1015 then
    if c = 0 then some (.val 10) else some .zero
  else some .zero

private def evalTag : CellTag → M
  | .zero => 0
  | .val n => (n : M)
  | .out b c => if h : c < 24 then blkOut b ⟨c, h⟩ else 0

private theorem pathHash_eq_blkOut (k : ℕ) (c : Fin 10) :
    pathHash k c = blkOut (pathBlk k) ⟨c.val, by omega⟩ := by
  unfold pathHash pathBlk digestOf24
  split_ifs <;> rfl

private theorem validTable_eq_evalTag (r c : ℕ) (hc : c < 27) (t : CellTag)
    (ht : cellTag r c = some t) :
    validTable r ⟨c, hc⟩ = evalTag t := by
  unfold cellTag at ht
  unfold validTable
  dsimp only at ht ⊢
  by_cases hb57 : r / 16 < 57
  · simp only [hb57, ↓reduceIte] at ht ⊢
    by_cases hl0 : r % 16 = 0
    · simp only [hl0, show (0 : ℕ) < 12 by decide, ↓reduceIte] at ht ⊢
      by_cases hc24 : c < 24
      · simp only [hc24, ↓reduceIte] at ht
        have hrb := runBlock_0 (blkIn (r / 16)).1 (blkIn (r / 16)).2 ⟨c, hc24⟩
        rw [hrb]
        generalize r / 16 = b at hb57 ht ⊢
        by_cases hb2 : b = 2
        · subst hb2; simp only [↓reduceIte, Option.some.injEq] at ht; subst ht
          rw [blkIn]; simp [evalTag, hc24]
        · by_cases hb26 : b = 26
          · subst hb26; simp only [show (26 : ℕ) ≠ 2 by decide, ↓reduceIte, Option.some.injEq] at ht; subst ht
            rw [blkIn]; simp [evalTag, hc24]
          · by_cases hb31 : b = 31
            · subst hb31; simp only [show (31 : ℕ) ≠ 2 by decide, show (31 : ℕ) ≠ 26 by decide,
                ↓reduceIte, Option.some.injEq] at ht; subst ht
              rw [blkIn]; simp [evalTag, hc24]
            · simp only [hb2, hb26, hb31, ↓reduceIte] at ht
              by_cases hzn : (4 ≤ b ∧ b < 25) ∨ b = 33 ∨ 54 ≤ b
              · simp [hzn, hb57] at ht
                rcases ht with ⟨hcm, rfl⟩
                rw [blkIn]
                rcases hzn with ⟨h4, h25⟩ | rfl | h54
                · by_cases hb4 : b = 4
                  · subst hb4; simp [initNode, hcm, evalTag]
                  · simp [show b ≠ 0 by omega, show b ≠ 1 by omega, hb2, hb4,
                      show 5 ≤ b ∧ b < 25 by omega, initNode, hcm, evalTag]
                · simp [initNode, hcm, evalTag]
                · have h5456 : b = 54 ∨ b = 55 ∨ b = 56 := by omega
                  rcases h5456 with rfl | rfl | rfl <;> simp [initNode, hcm, evalTag]
              · simp [hzn, hb57] at ht
      · simp [hc24] at ht
    · simp only [hl0, ↓reduceIte] at ht
      by_cases hl11 : r % 16 = 11
      · simp only [hl11, show (11 : ℕ) < 12 by decide, ↓reduceIte] at ht ⊢
        by_cases hc24 : c < 24
        · simp only [hc24, ↓reduceIte, Option.some.injEq] at ht; subst ht
          simp only [evalTag, hc24, ↓reduceDIte]; rw [blkOut]
        · simp [hc24] at ht
      · simp only [hl11, ↓reduceIte] at ht
        by_cases hl12 : r % 16 = 12
        · simp only [hl12, show ¬((12 : ℕ) < 12) by decide, ↓reduceIte] at ht ⊢
          by_cases hc14 : c < 14
          · simp only [hc14, ↓reduceIte, ↓reduceDIte] at ht ⊢
            generalize r / 16 = b at hb57 ht ⊢
            by_cases hbz : b = 0 ∨ b = 25 ∨ b = 26
            · simp only [hbz, ↓reduceIte, Option.some.injEq] at ht; subst ht
              rcases hbz with rfl | rfl | rfl <;> (rw [blkIn]; simp [evalTag])
            · simp only [hbz, ↓reduceIte] at ht
              have hb0 : b ≠ 0 := fun h => hbz (Or.inl h)
              have hb25 : b ≠ 25 := fun h => hbz (Or.inr (Or.inl h))
              have hb26 : b ≠ 26 := fun h => hbz (Or.inr (Or.inr h))
              by_cases hb1 : b = 1
              · subst hb1; simp only [↓reduceIte] at ht; rw [blkIn]
                by_cases hc10 : c < 10
                · simp only [hc10, ↓reduceIte, Option.some.injEq] at ht; subst ht
                  simp [absorb10, digestOf24, evalTag, hc10, show c < 24 by omega]
                · simp only [hc10, ↓reduceIte, Option.some.injEq] at ht; subst ht
                  simp [absorb10, evalTag, hc10]
              · by_cases hb2 : b = 2
                · subst hb2; simp only [show (2 : ℕ) ≠ 1 by decide, ↓reduceIte] at ht; rw [blkIn]
                  by_cases hc6 : c = 6
                  · subst hc6; simp only [↓reduceIte, Option.some.injEq] at ht; subst ht; simp [evalTag]
                  · by_cases hc7 : c = 7
                    · subst hc7; simp only [show (7 : ℕ) ≠ 6 by decide, ↓reduceIte, Option.some.injEq] at ht; subst ht; simp [evalTag]
                    · simp only [hc6, hc7, ↓reduceIte, Option.some.injEq] at ht; subst ht; simp [evalTag, hc6, hc7]
                · by_cases hb4 : b = 4
                  · subst hb4; simp only [show (4 : ℕ) ≠ 1 by decide, show (4 : ℕ) ≠ 2 by decide, ↓reduceIte] at ht; rw [blkIn]
                    by_cases hc10 : c < 10
                    · simp only [hc10, ↓reduceIte, Option.some.injEq] at ht; subst ht
                      simp [absorb10, digestOf24, evalTag, hc10, show c < 24 by omega]
                    · simp only [hc10, ↓reduceIte, Option.some.injEq] at ht; subst ht
                      simp [absorb10, evalTag, hc10]
                  · by_cases hb525 : 5 ≤ b ∧ b < 25
                    · simp only [hb1, hb2, hb4, hb525, and_self, ↓reduceIte] at ht; rw [blkIn]
                      by_cases hc10 : c < 10
                      · simp only [hc10, ↓reduceIte, Option.some.injEq] at ht; subst ht
                        simp [hb0, hb1, hb2, hb4, hb525, absorb10, digestOf24, evalTag, hc10, show c < 24 by omega]
                      · simp only [hc10, ↓reduceIte, Option.some.injEq] at ht; subst ht
                        simp [hb0, hb1, hb2, hb4, hb525, absorb10, evalTag, hc10]
                    · by_cases hb31 : b = 31
                      · subst hb31; simp only [show (31 : ℕ) ≠ 1 by decide, show (31 : ℕ) ≠ 2 by decide,
                          show (31 : ℕ) ≠ 4 by decide, show ¬(5 ≤ 31 ∧ 31 < 25) by decide, ↓reduceIte] at ht; rw [blkIn]
                        by_cases hc7 : c = 7
                        · subst hc7; simp only [↓reduceIte, Option.some.injEq] at ht; subst ht; simp [evalTag]
                        · simp only [hc7, ↓reduceIte, Option.some.injEq] at ht; subst ht; simp [evalTag, hc7]
                      · by_cases hb33 : b = 33
                        · subst hb33; simp only [show (33 : ℕ) ≠ 1 by decide, show (33 : ℕ) ≠ 2 by decide,
                            show (33 : ℕ) ≠ 4 by decide, show ¬(5 ≤ 33 ∧ 33 < 25) by decide,
                            show (33 : ℕ) ≠ 31 by decide, ↓reduceIte] at ht; rw [blkIn]
                          by_cases hc10 : c < 10
                          · simp only [hc10, ↓reduceIte, Option.some.injEq] at ht; subst ht
                            simp [absorb10, digestOf24, evalTag, hc10, show c < 24 by omega]
                          · simp only [hc10, ↓reduceIte, Option.some.injEq] at ht; subst ht
                            simp [absorb10, evalTag, hc10]
                        · by_cases hb3454 : 34 ≤ b ∧ b < 54
                          · simp only [hb1, hb2, hb4, hb525, hb31, hb33, hb3454, and_self, ↓reduceIte] at ht; rw [blkIn]
                            by_cases hc10 : c < 10
                            · simp only [hc10, ↓reduceIte, Option.some.injEq] at ht; subst ht
                              simp [hb0, hb1, hb2, hb4, hb525, hb25, hb26, show b ≠ 30 by omega, hb31, hb33, hb3454,
                                absorb10, digestOf24, evalTag, hc10, show c < 24 by omega]
                            · simp only [hc10, ↓reduceIte, Option.some.injEq] at ht; subst ht
                              simp [hb0, hb1, hb2, hb4, hb525, hb25, hb26, show b ≠ 30 by omega, hb31, hb33, hb3454,
                                absorb10, evalTag, hc10]
                          · by_cases hb54 : b = 54
                            · subst hb54; simp only [show (54 : ℕ) ≠ 1 by decide, show (54 : ℕ) ≠ 2 by decide,
                                show (54 : ℕ) ≠ 4 by decide, show ¬(5 ≤ 54 ∧ 54 < 25) by decide,
                                show (54 : ℕ) ≠ 31 by decide, show (54 : ℕ) ≠ 33 by decide,
                                show ¬(34 ≤ 54 ∧ 54 < 54) by decide, ↓reduceIte] at ht; rw [blkIn]
                              by_cases hc10 : c < 10
                              · simp only [hc10, ↓reduceIte, Option.some.injEq] at ht; subst ht
                                simp [absorb10, digestOf24, evalTag, hc10, show c < 24 by omega]
                              · simp only [hc10, ↓reduceIte, Option.some.injEq] at ht; subst ht
                                simp [absorb10, evalTag, hc10]
                            · by_cases hb55 : b = 55
                              · subst hb55; simp only [show (55 : ℕ) ≠ 1 by decide, show (55 : ℕ) ≠ 2 by decide,
                                  show (55 : ℕ) ≠ 4 by decide, show ¬(5 ≤ 55 ∧ 55 < 25) by decide,
                                  show (55 : ℕ) ≠ 31 by decide, show (55 : ℕ) ≠ 33 by decide,
                                  show ¬(34 ≤ 55 ∧ 55 < 54) by decide, show (55 : ℕ) ≠ 54 by decide, ↓reduceIte] at ht; rw [blkIn]
                                by_cases hc10 : c < 10
                                · simp only [hc10, ↓reduceIte, Option.some.injEq] at ht; subst ht
                                  simp [absorb10, digestOf24, evalTag, hc10, show c < 24 by omega]
                                · simp only [hc10, ↓reduceIte, Option.some.injEq] at ht; subst ht
                                  simp [absorb10, evalTag, hc10]
                              · by_cases hb56 : b = 56
                                · subst hb56; simp only [show (56 : ℕ) ≠ 1 by decide, show (56 : ℕ) ≠ 2 by decide,
                                    show (56 : ℕ) ≠ 4 by decide, show ¬(5 ≤ 56 ∧ 56 < 25) by decide,
                                    show (56 : ℕ) ≠ 31 by decide, show (56 : ℕ) ≠ 33 by decide,
                                    show ¬(34 ≤ 56 ∧ 56 < 54) by decide, show (56 : ℕ) ≠ 54 by decide,
                                    show (56 : ℕ) ≠ 55 by decide, ↓reduceIte] at ht; rw [blkIn]
                                  by_cases hc10 : c < 10
                                  · simp only [hc10, ↓reduceIte, Option.some.injEq] at ht; subst ht
                                    simp [absorb10, digestOf24, evalTag, hc10, show c < 24 by omega]
                                  · simp only [hc10, ↓reduceIte, Option.some.injEq] at ht; subst ht
                                    simp [absorb10, evalTag, hc10]
                                · simp only [hb1, hb2, hb4, hb525, hb31, hb33, hb3454, hb54, hb55, hb56,
                                    ↓reduceIte, Option.some.injEq] at ht; subst ht
                                  rw [blkIn]
                                  simp [hb0, hb1, hb2, hb4, hb525, hb25, hb26, hb31, hb33, hb3454, hb54, hb55, hb56, evalTag]
                                  split_ifs <;> rfl
          · simp [hc14] at ht
        · simp [hl12] at ht
  · simp only [hb57, ↓reduceIte] at ht ⊢
    by_cases h912 : 912 ≤ r ∧ r < 1008
    · simp only [h912, and_self, ↓reduceIte] at ht ⊢
      by_cases hm1 : r % 4 = 1
      · simp only [hm1, ↓reduceIte] at ht ⊢
        by_cases hc10 : 1 ≤ c ∧ c ≤ 10
        · simp only [hc10, and_self, ↓reduceIte, ↓reduceDIte, Option.some.injEq] at ht ⊢
          subst ht
          rw [pathHash_eq_blkOut]
          simp [evalTag, show c - 1 < 24 by omega]
        · simp only [hc10, ↓reduceIte, ↓reduceDIte, Option.some.injEq] at ht ⊢
          subst ht; rfl
      · simp only [hm1, ↓reduceIte] at ht ⊢
        by_cases hm2 : r % 4 = 2
        · simp only [hm2, ↓reduceIte] at ht ⊢
          by_cases hc10 : c < 10
          · simp only [hc10, ↓reduceIte, ↓reduceDIte, Option.some.injEq] at ht ⊢
            subst ht
            rw [pathHash_eq_blkOut]
            simp [evalTag, show c < 24 by omega]
          · simp only [hc10, ↓reduceIte, ↓reduceDIte, Option.some.injEq] at ht ⊢
            subst ht; rfl
        · simp only [hm2, ↓reduceIte, Option.some.injEq] at ht ⊢; subst ht; rfl
    · simp only [h912, ↓reduceIte] at ht ⊢
      by_cases h1008 : r = 1008
      · simp only [h1008, ↓reduceIte] at ht ⊢
        by_cases hc10 : c = 10
        · subst hc10; simp only [↓reduceIte, Option.some.injEq] at ht; subst ht; simp [evalTag]
        · simp [hc10] at ht
      · simp only [h1008, ↓reduceIte] at ht ⊢
        by_cases h1010 : r = 1010
        · simp only [h1010, ↓reduceIte] at ht ⊢
          by_cases hc10 : c = 10
          · subst hc10; simp only [↓reduceIte, Option.some.injEq] at ht; subst ht; simp [evalTag]
          · simp [hc10] at ht
        · simp only [h1010, ↓reduceIte] at ht ⊢
          by_cases h1012 : r = 1012
          · simp only [h1012, ↓reduceIte] at ht ⊢
            by_cases hc10 : c = 10
            · subst hc10; simp only [↓reduceIte, Option.some.injEq] at ht; subst ht
              simp [evalTag]
            · simp [hc10] at ht
          · simp only [h1012, ↓reduceIte] at ht ⊢
            by_cases h1014 : r = 1014
            · simp only [h1014, ↓reduceIte] at ht ⊢
              by_cases hc0 : c = 0
              · subst hc0; simp only [↓reduceIte, Option.some.injEq] at ht; subst ht; simp [evalTag]
              · by_cases hc1 : c = 1
                · subst hc1; simp only [show (1 : ℕ) ≠ 0 by decide, ↓reduceIte, Option.some.injEq] at ht; subst ht; simp [evalTag]
                · by_cases hc2 : c = 2
                  · subst hc2; simp only [show (2 : ℕ) ≠ 0 by decide, show (2 : ℕ) ≠ 1 by decide,
                      ↓reduceIte, Option.some.injEq] at ht; subst ht; simp [evalTag]
                  · simp [hc0, hc1, hc2] at ht
            · simp only [h1014, ↓reduceIte] at ht ⊢
              by_cases h1015 : r = 1015
              · simp only [h1015, ↓reduceIte] at ht ⊢
                by_cases hc0 : c = 0
                · subst hc0; simp only [↓reduceIte, Option.some.injEq] at ht; subst ht; simp [evalTag]
                · simp only [hc0, ↓reduceIte, Option.some.injEq] at ht; subst ht; simp [evalTag, hc0]
              · simp only [h1015, ↓reduceIte, Option.some.injEq] at ht ⊢; subst ht; rfl

private def checkEdge (e : Payment.Edge) : Bool :=
  let en := match e.kind with | 0 | 2 | 3 => true | _ => false
  !en || (e.src.width == e.dst.width &&
    (List.range e.src.width).all fun k =>
      match cellTag e.src.r (e.src.start + k), cellTag e.dst.r (e.dst.start + k) with
      | some t1, some t2 => t1 == t2
      | _, _ => false)

private theorem checkAllEdges : Payment.edges.all checkEdge = true := by decide

private theorem validTable_copy_eq (i : Link) :
    Payment.enabled validPub.toStatement i = true →
    (Payment.edge i).src.width = (Payment.edge i).dst.width ∧
    ∀ (k : ℕ) (hk : k < (Payment.edge i).src.width),
      validTable (Payment.edge i).src.r ⟨(Payment.edge i).src.start + k, by
        have := edge_bounds i; omega⟩ =
      validTable (Payment.edge i).dst.r ⟨(Payment.edge i).dst.start + k, by
        have := edge_bounds i; omega⟩ := by
  intro hen
  have hmem : Payment.edge i ∈ Payment.edges := List.getElem_mem _
  have hce : checkEdge (Payment.edge i) = true := List.all_eq_true.mp checkAllEdges _ hmem
  have hen_kind : (match (Payment.edge i).kind with | 0 | 2 | 3 => true | _ => false) = true := by
    unfold Payment.enabled at hen
    simp only [validPub, Nat.zero_testBit, Bool.not_false] at hen
    cases hk : (Payment.edge i).kind with
    | zero => rfl
    | succ k1 =>
      cases k1 with
      | zero => rw [hk] at hen; exact absurd hen (by decide)
      | succ k2 =>
        cases k2 with
        | zero => rfl
        | succ k3 =>
          cases k3 with
          | zero => rfl
          | succ k4 => rw [hk] at hen; simp at hen
  unfold checkEdge at hce
  simp only [hen_kind, Bool.not_true, Bool.false_or, Bool.and_eq_true, beq_iff_eq] at hce
  refine ⟨hce.1, fun k hk => ?_⟩
  have hk_all := List.all_eq_true.mp hce.2 k (List.mem_range.mpr hk)
  cases hs : cellTag (Payment.edge i).src.r ((Payment.edge i).src.start + k) with
  | none => simp [hs] at hk_all
  | some t1 =>
    cases hd : cellTag (Payment.edge i).dst.r ((Payment.edge i).dst.start + k) with
    | none => simp [hs, hd] at hk_all
    | some t2 =>
      simp only [hs, hd, beq_iff_eq] at hk_all
      subst hk_all
      rw [validTable_eq_evalTag _ _ _ t1 hs, validTable_eq_evalTag _ _ _ t1 hd]

theorem validWitness_valid :
    Valid (Payment.relation validPub.toStatement v2Geometry) validWitness := by
  refine ⟨fun row j => ?_, fun i => ?_⟩
  · unfold Payment.relation Payment.lanes
    by_cases hj : j.val < 7
    · simp only [hj, ↓reduceIte]
      exact (Cost.checkPoseidonRowM_iff v2Geometry rfl validWitness (Payment.number row).val).mp
        (validWitness_poseidon (Payment.number row)) ⟨j.val, hj⟩
    · simp only [hj, ↓reduceIte]
      unfold Payment.pack
      refine Finset.sum_eq_zero fun t _ => ?_
      rw [validWitness_payment (Payment.number row) (4 * (j.val - 7) + t.val) (by omega), mul_zero]
  · unfold Payment.relation Payment.difference Payment.links
    dsimp only
    by_cases hen : Payment.enabled validPub.toStatement i = true
    · simp only [Finset.mem_filter, Finset.mem_univ, true_and, hen, ↓reduceIte]
      obtain ⟨hw, hcells⟩ := validTable_copy_eq i hen
      have heq : Payment.pattern (Payment.ordered v2Geometry validWitness) i (Payment.edge i).src =
          Payment.pattern (Payment.ordered v2Geometry validWitness) i (Payment.edge i).dst := by
        unfold Payment.pattern
        have hsum : (∑ k ∈ Finset.range (Payment.edge i).src.width,
            C (Payment.cell (Payment.ordered v2Geometry validWitness) (Payment.edge i).src.r
              ((Payment.edge i).src.start + k)) * X ^ k) =
          (∑ k ∈ Finset.range (Payment.edge i).dst.width,
            C (Payment.cell (Payment.ordered v2Geometry validWitness) (Payment.edge i).dst.r
              ((Payment.edge i).dst.start + k)) * X ^ k) := by
          rw [hw]
          refine Finset.sum_congr rfl fun k hk => ?_
          have hlt : k < (Payment.edge i).src.width := hw ▸ Finset.mem_range.mp hk
          have hb := edge_bounds i
          rw [Cost.cell_ordered_eq v2Geometry rfl, Cost.cell_ordered_eq v2Geometry rfl,
            cellM_validWitness _ _ (by omega) (by omega),
            cellM_validWitness _ _ (by omega) (by omega), hcells k hlt]
        rw [hsum]
      rw [heq, sub_self]
    · simp [hen]

theorem nonvac_valid_payment_witness :
    Payment.validate validPub = some validPub.toStatement ∧
    Valid (Payment.relation validPub.toStatement v2Geometry) validWitness ∧
    (checkWitnessFullM validPub.toStatement validWitness).val = true ∧
    SpendHolds validPub validWitness := by
  have hv := validPub_validate
  have hrel := validWitness_valid
  have hchk : (checkWitnessFullM validPub.toStatement validWitness).val = true :=
    (checkWitnessFullM_iff_valid v2Geometry rfl validPub.toStatement validWitness).mpr hrel
  have hsp : SpendHolds validPub validWitness := Payment.spend v2Geometry validWitness validPub hv hrel
  exact ⟨hv, hrel, hchk, hsp⟩

end ValidPayment

/-! ### Part 4: Real non-identity `256 × 364` `assembleM2` matrix proved invertible under `solveM` -/

/-- 256 genuinely distinct V2 fibres `(0,0)..(63,3)` in `Line₁`. -/
def realFibres : Mid → Line₁ := fun r => (⟨r.1.val, by omega⟩, r.2)

theorem realFibres_inj : Function.Injective realFibres := by
  intro a b h
  have h1 := congrArg (fun x : Line₁ => x.1.val) h
  have h2 := congrArg (fun x : Line₁ => x.2) h
  exact Prod.ext (Fin.ext h1) h2

/-- Honest base-field circle codeword evaluations of a witness `w : Witness M` at every
V2 circle point `c = (u, s)`. -/
noncomputable def honestBaseWord (w : Witness M) : Circle → Fin 27 → M :=
  fun c j => ((circleBasis M).poly (fun i => w j (Payment.perm.symm i))).eval (tNode c)

private theorem exists_image_of_card {α β : Type} [Fintype α] (f : α → β)
    (hf : Function.Injective f) :
    ∃ S : Finset β, (∀ i ∈ S, ∃ k, f k = i) ∧ S.card = Fintype.card α := by
  refine ⟨Finset.univ.map ⟨f, hf⟩, ?_, ?_⟩
  · intro i hi
    rw [Finset.mem_map] at hi
    obtain ⟨k, _, hk⟩ := hi
    exact ⟨k, hk⟩
  · rw [Finset.card_map, Finset.card_univ]

private theorem real_v2_matrix_nonid (tableA : Fin 2048 → PointM) (tableB : Fin 1024 → PointM)
    (hR : RealizesGeometry2 v2Geometry tableA tableB) (baseW : Circle → Fin 27 → M) :
    (assembleM2 tableA tableB baseW realFibres).val (0, 0) (.inl (0, 1)) ≠ 0 := by
  have hval : toG ((assembleM2 tableA tableB baseW realFibres).val (0, 0) (.inl (0, 1))) =
      toG (yNode (0, 0)) := by
    have hlin := hR.linePoly_eq (0, 0) (0, 1)
    have haug_l : toG ((assembleM2 tableA tableB baseW realFibres).val (0, 0) (.inl (0, 1))) =
        ((v2Geometry.line).poly (Pi.single (0, 1) (1 : G))).eval (v2Geometry.nodes.y (0, 0)) := by
      simp only [assembleM2, gridM_val, bind_val, readAt, assembleRowM2, mk_pure_val,
        Sum.elim_inl, realFibres]
      exact hlin.symm
    rw [haug_l]
    change ((lineBasis G).poly (Pi.single (0, 1) (1 : G))).eval (toG (yNode (0, 0))) = _
    rw [lineBasis_apply, eval_finsetSum, Finset.sum_eq_single_of_mem (0, 1) (Finset.mem_univ _)]
    · simp only [eval_mul, eval_C, Pi.single_eq_same, one_mul, Fin.val_zero, Fin.val_one]
      change (NpolyK G 8 1).eval (toG (yNode (0, 0))) = toG (yNode (0, 0))
      have hN : NpolyK G 8 1 = Polynomial.X := by
        unfold NpolyK
        rw [Finset.prod_eq_single 0]
        · simp [Dpoly]
        · intro b hb hne
          have hlt : b < 8 := Finset.mem_range.mp hb
          have hbit : (1 : ℕ).testBit b = false := by
            rcases b with _ | b'
            · exact absurd rfl hne
            · have hlt1 : 1 < 2 ^ (b' + 1) := by
                have hle : 2 ^ 1 ≤ 2 ^ (b' + 1) := Nat.pow_le_pow_right (by decide) (by omega)
                omega
              simp [Nat.testBit, Nat.shiftRight_eq_div_pow, Nat.div_eq_of_lt hlt1]
          simp [hbit]
        · intro h; exact absurd (Finset.mem_range.mpr (by decide : 0 < 8)) h
      rw [hN, eval_X]
    · intro m _ hm; simp [Pi.single_eq_of_ne hm]
  intro h0
  rw [h0, map_zero] at hval
  exact lineX_ne_zero 0 (toG.injective (hval.symm.trans (map_zero _).symm))

private theorem real_v2_matrix_solve_core (tableA : Fin 2048 → PointM) (tableB : Fin 1024 → PointM)
    (hR : RealizesGeometry2 v2Geometry tableA tableB) (w : Witness M) (rel : Relation M F)
    (aug : Dense.Aug M) (haug : aug = (assembleM2 tableA tableB (honestBaseWord w) realFibres).val) :
    ∃ sol,
      (Cost.solveM aug Dense.order).val = some sol ∧
      (Cost.readWitnessM Payment.perm sol).val = w := by
  let baseW := honestBaseWord w
  let T : Messages M F G := {
    base := baseW
    mask := fun _ => (0 : F)
    helpers := fun _ _ => (0 : F)
    total := (0 : F)
    semantic := fun _ => ⟨0, by simp⟩
    answers := fun _ _ => (0 : F)
    inactive := (0 : G)
    first := ⟨0, by simp⟩
    V := fun _ => (0 : G)
    second := ⟨0, by simp⟩
    final := fun _ => (0 : G)
    certificate := fun _ => ⟨0, by simp⟩
  }
  let w0 : Coins v2Geometry Record.excluded := fun i =>
    match i with
    | .copy => (((0 : F), (0 : F)), ((0 : F), (0 : F)))
    | .theta => (0 : F)
    | .equality => fun _ => (0 : F)
    | .mu => (0 : F)
    | .eta => (0 : F)
    | .masked => fun _ => (0 : F)
    | .ood => (Classical.arbitrary _, Classical.arbitrary _, Classical.arbitrary _)
    | .affineBatch => fun _ => (0 : G)
    | .kappa => (0 : F)
    | .fold₀ => (0 : G)
    | .fold₁ => (0 : G)
    | .queries => Classical.arbitrary _
    | .residual => (0 : F)
    | .finalBatch => (0 : F)
    | .finalRounds => fun _ => (0 : F)
  let inp : ConcreteInput := {
    baseWord := baseW
    maskWord := fun _ => F5.zero
    helperWord := fun _ _ => F5.zero
    Vword := fun _ => G10.zero
    finalCoeff := fun _ => G10.zero
    gCoeff := fun _ => G10.zero
    alpha0 := G10.zero
    alpha1 := G10.zero
  }
  have hI : MatchesInput v2Geometry T w0 inp := by
    refine ⟨fun _ _ => rfl, fun _ => ?_, fun _ _ => ?_, fun _ => ?_,
      fun _ => ?_, fun _ => ?_, ?_, ?_⟩
    all_goals first | exact F5.toF_zero | exact G10.toG_zero
  let d := Dense.Metered.data v2Geometry T w0 Payment.perm rel
  have hA := Dense.Metered.agreement v2Geometry T w0 Payment.perm rel
  have hsys : liftAug (v2Geometry.e.comp v2Geometry.b) aug = Dense.system d realFibres := by
    rw [haug]
    exact assembleM2_lift_eq_system hR hI hA realFibres
  obtain ⟨S, hSmem, hScard⟩ := exists_image_of_card realFibres realFibres_inj
  have hScard256 : S.card = 256 := by
    rw [hScard, Fintype.card_prod, Fintype.card_fin, Fintype.card_fin]
  have hreg : Eliminate.Regular (Dense.system d realFibres) :=
    Dense.regular hA v2Codes realFibres hSmem hScard256
  let x : Dense.Channel → Mid → G := fun ch m => toG (w ch.1 (Payment.perm.symm (m, ch.2)))
  have heq : ∀ ch r, Eliminate.action (x ch) (Dense.system d realFibres r) =
      Dense.system d realFibres r (.inr ch) := by
    intro ch r
    rw [Dense.dot hA]
    simp only [Dense.system, Sum.elim_inr]
    rw [hA.right]
    simp only [observation]
    have hlocal := v2Codes.first.localEval
      (fun i : IOP.Row => toG (w ch.1 (Payment.perm.symm i))) (realFibres r) ch.2
    rw [← hlocal]
    refine congrArg (fun f => v2Geometry.inv₀ (realFibres r) f ch.2) (funext fun s => ?_)
    change ((circleBasis G).poly (fun i => toG (w ch.1 (Payment.perm.symm i)))).eval
        (toG (tNode (realFibres r, s))) =
      toG (((circleBasis M).poly (fun i => w ch.1 (Payment.perm.symm i))).eval
        (tNode (realFibres r, s)))
    rw [← circleBasis_map toG, Polynomial.eval_map_apply]
  obtain ⟨N, hcalc, hN⟩ := Dense.result (Dense.system d realFibres) hreg x heq
  have hsol_map := Cost.solveM_eq_calculate (v2Geometry.e.comp v2Geometry.b) aug
  rw [hsys, hcalc] at hsol_map
  obtain ⟨sol, hsol_eq, hsol_lift⟩ : ∃ sol,
      (Cost.solveM aug Dense.order).val = some sol ∧
      liftAug (v2Geometry.e.comp v2Geometry.b) sol = N := by
    cases h : (Cost.solveM aug Dense.order).val with
    | none => simp [h] at hsol_map
    | some s =>
      simp only [h, Option.map_some, Option.some.injEq] at hsol_map
      exact ⟨s, rfl, hsol_map⟩
  have hread : (Cost.readWitnessM Payment.perm sol).val = w := by
    rw [Cost.readWitnessM_eq_denseRead (v2Geometry.e.comp v2Geometry.b) d hA.down Payment.perm hA.move sol,
      hsol_lift]
    funext j i
    simp only [Dense.read]
    rw [hA.move, hN (j, (Payment.perm i).2) (Payment.perm i).1]
    change d.down (toG (w j (Payment.perm.symm ((Payment.perm i).1, (Payment.perm i).2)))) = w j i
    have hpair : ((Payment.perm i).1, (Payment.perm i).2) = Payment.perm i := rfl
    rw [hpair, Equiv.symm_apply_apply]
    exact hA.down _
  exact ⟨sol, hsol_eq, hread⟩

/-- **Non-identity real V2 matrix invertibility & exact witness recovery**:
assembles the REAL `256 × 364` doubling-basis matrix `assembleM2 v2TableA v2TableB` on the
256 distinct V2 fibres `realFibres` for `validWitness`:
1. Proves the matrix is NOT the identity matrix (`aug (0, 0) (.inl (0, 1)) = yNode (0, 0) ≠ 0`);
2. Proves `Cost.solveM aug Dense.order` succeeds (`= some sol`) within `Cost.solveCost`;
3. Proves `Cost.readWitnessM Payment.perm sol` recovers `validWitness` identically! -/
theorem nonvac_real_v2_matrix_solve :
    let aug := (assembleM2 v2TableA v2TableB (honestBaseWord validWitness) realFibres).val
    aug (0, 0) (.inl (0, 1)) ≠ 0 ∧
    (∃ sol,
      (Cost.solveM aug Dense.order).val = some sol ∧
      (Cost.readWitnessM Payment.perm sol).val = validWitness) ∧
    (assembleM2 v2TableA v2TableB (honestBaseWord validWitness) realFibres).cost ≤ assembleCost2 ∧
    (Cost.solveM aug Dense.order).cost ≤ Cost.solveCost :=
  ⟨real_v2_matrix_nonid v2TableA v2TableB v2Geometry_realizes (honestBaseWord validWitness),
   real_v2_matrix_solve_core v2TableA v2TableB v2Geometry_realizes validWitness
     (Payment.relation validPub.toStatement v2Geometry) _ rfl,
   assembleM2_cost v2TableA v2TableB (honestBaseWord validWitness) realFibres,
   Cost.solveM_order_cost_le _⟩

/-! ### Part 5: Non-vacuous instantiations of BOTH headline theorems & security composition -/

/-- Non-vacuous instantiation of Headline Theorem 1 (`v2_costed_campaign_transform`) on
`V2.Sound.Geom.v2Geometry`, `v2Layout`, `v2Codes`, `v2Scan`, `k = 2` shared-trie submissions,
and `Q = 69` oracle calls. -/
theorem nonvac_headline_grouped_ro
    (submit : Log Exchange.Bytes Unit → Submission v2Geometry Exchange.Bytes Unit → Prop)
    (sample : Sampler (Game v2Geometry Record.excluded) Unit)
    (book : Book (Game v2Geometry Record.excluded) Exchange.Bytes Unit)
    (restore : Restoration v2Geometry v2Layout submit sample book v2Codes)
    (bch : BCH25_Theorem_4_6 G)
    (b : Test → ℚ) (nonneg : ∀ i, 0 ≤ b i) (density : ∀ i, Density (sample i) (b i))
    {ε : ℚ} (cap : ∀ i, b i * Sound.cost i ≤ ε) (policy : Policy Exchange.Bytes Unit) :
    prob (event fun w => v2CampaignWin 2 v2Scan submit (RO.run policy 69 [] w)) ≤
      69 * ε + J 69 :=
  v2_costed_campaign_transform 2 v2Scan submit sample book restore bch b nonneg density cap policy 69

/-- Non-vacuous instantiation of Headline Theorem 2 (`v2_costed_campaign_byteOracle`) on
`V2.Sound.Geom.v2Geometry`, `v2EquivF_comp`, `v2Packing_comp`, `v2Layout`, `v2Paths`,
`v2Codes`, `v2Scan`, `validPub` (proved valid!), `k = 2` shared-trie submissions, `Q = 69`. -/
theorem nonvac_headline_byte_oracle (u : Exchange.User)
    (env : Fin 2 → Exchange.Strict.Run.Envelope) (bch : BCH25_Theorem_4_6 G) :
    Payment.validate validPub = some validPub.toStatement ∧
    prob (event fun y => v2CostedCampaignWireFailure u (fun _ : Fin 2 => validPub) env v2Scan 69
      (Exchange.byteRun u 69 [] y)) ≤ 69 * (factor * readLimit) + J 69 ∧
    factor - 1 < 1 / (2 : ℚ) ^ 95 ∧ factor * readLimit < R :=
  ⟨validPub_validate, v2_costed_campaign_byteOracle u 2 validPub env v2Scan bch 69⟩

/-- Non-vacuous instantiation of `byteOracle_security_with_extractor` tying `v2_costed_campaign_byteOracle`
directly to the actual cost of `extractCampaignV2M` on a 2-submission campaign. -/
theorem nonvac_byteOracle_security_composition (u : Exchange.User)
    (env : Fin 2 → Exchange.Strict.Run.Envelope) (bch : BCH25_Theorem_4_6 G)
    (semFail : Finset (Exchange.Words 69))
    (glog : Log Exchange.Bytes (Raw (RO.v2 v2EquivF_comp))) (hglog : glog.length ≤ 69)
    (wsubs : Fin 2 → WireSubmission)
    (hsem : prob semFail ≤
      poseidonBound (baselineAdversaryWork 69 0 2 +
        (extractCampaignV2M v2TableA v2TableB glog wsubs v2Scan).cost.total) 1) :
    prob ((event fun y => v2CostedCampaignWireFailure u (fun _ : Fin 2 => validPub) env v2Scan 69
        (Exchange.byteRun u 69 [] y)) ∪ semFail) ≤
      69 * (factor * readLimit) + J 69 +
        poseidonBound (baselineAdversaryWork 69 0 2 + C_log * 69 + C_acc * 2) 1 :=
  byteOracle_security_with_extractor u 2 1 (baselineAdversaryWork 69 0 2) 69
    validPub env v2Scan bch semFail glog hglog wsubs hsem

/-- Summary of concrete proved security rows linked to `extractCampaignV2M`. -/
theorem nonvac_security_rows :
    combinedBoundShared 0 0 1 1 (baselineAdversaryWork 0 0 1) < 1 / (2 : ℚ) ^ 133 ∧
    combinedBoundShared (2 ^ 96) 0 (2 ^ 20) 1 (baselineAdversaryWork (2 ^ 96) 0 (2 ^ 20)) <
      (66 / 100 : ℚ) * (1 / (2 : ℚ) ^ 37) ∧
    combinedBoundShared (2 ^ 96) 0 (2 ^ 40) 1 (baselineAdversaryWork (2 ^ 96) 0 (2 ^ 40)) <
      (66 / 100 : ℚ) * (1 / (2 : ℚ) ^ 37) ∧
    1 / (2 : ℚ) ^ 18 <
      poseidonBound (reductionWorkUnshared (2 ^ 96) 0 (2 ^ 40)
        (baselineAdversaryWork (2 ^ 96) 0 (2 ^ 40))) 1 ∧
    poseidonBound (extractorWorkShared 0 0 (2 ^ 116)) 1 < 1 / 2 :=
  ⟨fresh_submission_133_bits.2.2.2,
   adaptive_Q96_k20_shared_bound.2,
   adaptive_Q96_k40_shared_bound.2,
   unshared_Q96_k40_collapse.1,
   multi_extraction_safe_below_crossing⟩

#print axioms nonvac_v2Geometry
#print axioms nonvac_scaled_cancellation
#print axioms nonvac_merkle_and_decode
#print axioms validPub_validate
#print axioms nonvac_valid_payment_witness
#print axioms nonvac_real_v2_matrix_solve
#print axioms nonvac_headline_grouped_ro
#print axioms nonvac_headline_byte_oracle
#print axioms nonvac_byteOracle_security_composition
#print axioms nonvac_security_rows
end V2.Cost2.NonVacuity
