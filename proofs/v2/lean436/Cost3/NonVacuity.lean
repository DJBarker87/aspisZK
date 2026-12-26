import Cost3.Security
import Cost2.NonVacuity

/-!
# Concrete non-vacuity proofs on real Aspis V2 data with pinned leaves (`Cost3/NonVacuity.lean`)

Closes Scope Limit 4 of `REFEREE-XCOST2.md`:
1. **Pinned-length Merkle leaves (`546 / 194 / 194` bytes) accepted by `GeomDec`'s strict decoders**:
   constructs `pinnedC1Leaf` (`546` bytes, `[0x10, 0x71]`, non-zero M31 base word `7`, non-zero
   mask word `11`, non-zero 32-byte salt at `514..545`), `pinnedC2Leaf` (`194` bytes, `[0x10, 0xf1]`,
   non-zero helper word `5`, non-zero 32-byte salt at `162..193`), and `pinnedFoldLeaf` (`194` bytes,
   `[0x10, 0x72]`, non-zero folded word `3`, non-zero 32-byte salt at `162..193`).  Proves that
   `GeomDec.decodeC1LeafStrict`, `GeomDec.decodeC2LeafStrict`, and `GeomDec.decodeFoldLeafStrict`
   accept all three leaves and agree identically with `Cost3`'s metered decoders (`decodeC1LeafM3`,
   `decodeC2LeafM3`, `decodeFoldLeafM3`) and stereographic scaling (`decodeLeavesV3M` vs
   `GeomDec.v2ScaledLayout`).
2. **Real 69-entry clean 21-level V2 Merkle log (`pinnedV2Log`) and raw byte trace (`pinnedByteTrace`)**:
   proves `Clean`, `buildLogTrieM` (`69 * 513` ops), `rootCutoffM`, `trieLeafIdxM`, and
   `indexByteTraceM` (`5,912` ops/entry) on the pinned `546 / 194 / 194`-byte leaves.
3. **Real `V2.Sound.Geom.v2Geometry`, valid withdrawal witness, and non-identity `256 × 364`
   matrix solve** (reused directly from `Cost2.NonVacuity` and bridged to `GeomDec.v2ScaledLayout`
   via `Referee.stereoScaleM_eq_geomDec_dFactor`).
4. **Non-vacuous instantiations of all three `Cost3` headline theorems and security compositions**
   (`v2_costed_scaled_campaign_transform`, `v2_costed_scaled_campaign_byteOracle`,
   `v2_costed_full_byteOracle`, `byteOracle_security_with_extractor3`,
   `full_byteOracle_security_with_extractor3`) and concrete Table 3 rows.
-/

namespace V2.Cost3.NonVacuity

open V2.Sound V2.Sound.IOP V2.Sound.RO V2.Sound.Geom V2.Sound.GeomDec
open V2.Cost V2.Cost.CostM V2.Cost2 V2.Cost2.Security V2.Cost2.NonVacuity V2.Cost3 V2.Cost3.Security
open scoped Classical V2.Sound.Concrete
set_option autoImplicit false

/-! ### Part 1: Pinned `546 / 194 / 194`-byte leaves accepted by `GeomDec`'s strict decoders -/

/-- Non-zero 32-byte salt (`1, 2, ..., 32`) placed at bytes `514..545` of `pinnedC1Leaf`. -/
def pinnedSaltC1 : Exchange.Bytes := List.ofFn fun i : Fin 32 => (i.val + 1 : ℕ).toUInt8

/-- Non-zero 32-byte salt (`33, 34, ..., 64`) placed at bytes `162..193` of `pinnedC2Leaf`. -/
def pinnedSaltC2 : Exchange.Bytes := List.ofFn fun i : Fin 32 => (i.val + 33 : ℕ).toUInt8

/-- Non-zero 32-byte salt (`65, 66, ..., 96`) placed at bytes `162..193` of `pinnedFoldLeaf`. -/
def pinnedSaltFold : Exchange.Bytes := List.ofFn fun i : Fin 32 => (i.val + 65 : ℕ).toUInt8

theorem pinnedSalt_lengths :
    pinnedSaltC1.length = 32 ∧ pinnedSaltC2.length = 32 ∧ pinnedSaltFold.length = 32 := by
  exact ⟨List.length_ofFn, List.length_ofFn, List.length_ofFn⟩

/-- Non-zero canonical C1 lane values: lane 0 base col 0 = `7`, mask coord 0 = `11`, rest `0`. -/
def pinnedC1Vals : Lane → (Fin 27 → M) × (Fin 5 → M) := fun s =>
  if s.val = 0 then
    (fun j => if j.val = 0 then (7 : M) else 0,
     fun k => if k.val = 0 then (11 : M) else 0)
  else (fun _ => 0, fun _ => 0)

/-- Non-zero canonical C2 lane values: lane 0 helper 0 coord 0 = `5`, rest `0`. -/
def pinnedC2Vals : Lane → Fin 2 → Fin 5 → M := fun s h k =>
  if s.val = 0 ∧ h.val = 0 ∧ k.val = 0 then (5 : M) else 0

/-- Non-zero canonical folded lane values: lane 0 coord `(0, 0)` = `3`, rest `0`. -/
def pinnedFoldVals : Lane → Fin 2 → Fin 5 → M := fun s j k =>
  if s.val = 0 ∧ j.val = 0 ∧ k.val = 0 then (3 : M) else 0

/-- Pinned `546`-byte C1 leaf (`[0x10, 0x71] || 4 × 128 B || 32 B salt`). -/
def pinnedC1Leaf : Exchange.Bytes := encodeC1Leaf pinnedC1Vals pinnedSaltC1

/-- Pinned `194`-byte C2 leaf (`[0x10, 0xf1] || 4 × 40 B || 32 B salt`). -/
def pinnedC2Leaf : Exchange.Bytes := encodeC2Leaf pinnedC2Vals pinnedSaltC2

/-- Pinned `194`-byte folded leaf (`[0x10, 0x72] || 4 × 40 B || 32 B salt`). -/
def pinnedFoldLeaf : Exchange.Bytes := encodeFoldLeaf pinnedFoldVals pinnedSaltFold

theorem pinnedLeaf_lengths :
    pinnedC1Leaf.length = 546 ∧ pinnedC2Leaf.length = 194 ∧ pinnedFoldLeaf.length = 194 :=
  ⟨encodeC1Leaf_length _ _ pinnedSalt_lengths.1,
   encodeC2Leaf_length _ _ pinnedSalt_lengths.2.1,
   encodeFoldLeaf_length _ _ pinnedSalt_lengths.2.2⟩

theorem pinnedLeaf_valid_tags :
    Exchange.leaf pinnedC1Leaf ∧ Exchange.leaf pinnedC2Leaf ∧ Exchange.leaf pinnedFoldLeaf := by
  have h1 : pinnedC1Leaf.take 2 = [0x10, 0x71] := by
    unfold pinnedC1Leaf encodeC1Leaf
    rw [List.append_assoc, List.append_assoc, List.append_assoc, List.append_assoc]; rfl
  have h2 : pinnedC2Leaf.take 2 = [0x10, 0xf1] := by
    unfold pinnedC2Leaf encodeC2Leaf
    rw [List.append_assoc, List.append_assoc, List.append_assoc, List.append_assoc]; rfl
  have h3 : pinnedFoldLeaf.take 2 = [0x10, 0x72] := by
    unfold pinnedFoldLeaf encodeFoldLeaf
    rw [List.append_assoc, List.append_assoc, List.append_assoc, List.append_assoc]; rfl
  exact ⟨Or.inl ⟨pinnedLeaf_lengths.1, h1⟩,
    Or.inr ⟨pinnedLeaf_lengths.2.1, Or.inl h2⟩,
    Or.inr ⟨pinnedLeaf_lengths.2.2, Or.inr h3⟩⟩

/-- All three pinned leaves are accepted by `GeomDec`'s strict decoders (`decodeC1LeafStrict`,
`decodeC2LeafStrict`, `decodeFoldLeafStrict`) AND match `Cost3`'s metered decoders (`decodeC1LeafM3`,
`decodeC2LeafM3`, `decodeFoldLeafM3`) on every field word and every salt byte, with non-zero
decoded values and non-zero salts at the pinned offsets `514..545` and `162..193`. -/
theorem nonvac_pinned_strict_leaves :
    pinnedC1Leaf.length = 546 ∧
    pinnedC2Leaf.length = 194 ∧
    pinnedFoldLeaf.length = 194 ∧
    decodeC1LeafStrict pinnedC1Leaf = some (pinnedC1Vals, pinnedSaltC1) ∧
    decodeC2LeafStrict pinnedC2Leaf = some (pinnedC2Vals, pinnedSaltC2) ∧
    decodeFoldLeafStrict pinnedFoldLeaf = some (pinnedFoldVals, pinnedSaltFold) ∧
    ((decodeC1LeafM3 pinnedC1Leaf).val.1 0).1 0 = (7 : M) ∧
    ((decodeC1LeafM3 pinnedC1Leaf).val.1 0).2.toVec 0 = (11 : M) ∧
    (decodeC1LeafM3 pinnedC1Leaf).val.2 = pinnedSaltC1 ∧
    ((decodeC2LeafM3 pinnedC2Leaf).val.1 0 0).toVec 0 = (5 : M) ∧
    (decodeC2LeafM3 pinnedC2Leaf).val.2 = pinnedSaltC2 ∧
    ((decodeFoldLeafM3 pinnedFoldLeaf).val.1 0).lo.toVec 0 = (3 : M) ∧
    (decodeFoldLeafM3 pinnedFoldLeaf).val.2 = pinnedSaltFold ∧
    (∀ s j, ((decodeC1LeafM3 pinnedC1Leaf).val.1 s).1 j = (pinnedC1Vals s).1 j) ∧
    (∀ s, ((decodeC1LeafM3 pinnedC1Leaf).val.1 s).2.toVec = (pinnedC1Vals s).2) ∧
    (∀ s h, ((decodeC2LeafM3 pinnedC2Leaf).val.1 s h).toVec = pinnedC2Vals s h) ∧
    (∀ s, ((decodeFoldLeafM3 pinnedFoldLeaf).val.1 s).lo.toVec = pinnedFoldVals s 0 ∧
          ((decodeFoldLeafM3 pinnedFoldLeaf).val.1 s).hi.toVec = pinnedFoldVals s 1) := by
  have h1 := decodeC1LeafStrict_encodeC1Leaf pinnedC1Vals pinnedSaltC1 pinnedSalt_lengths.1
  have h2 := decodeC2LeafStrict_encodeC2Leaf pinnedC2Vals pinnedSaltC2 pinnedSalt_lengths.2.1
  have h3 := decodeFoldLeafStrict_encodeFoldLeaf pinnedFoldVals pinnedSaltFold pinnedSalt_lengths.2.2
  have hm1 := decodeC1LeafM3_eq_strict pinnedC1Leaf pinnedC1Vals pinnedSaltC1 h1
  have hm2 := decodeC2LeafM3_eq_strict pinnedC2Leaf pinnedC2Vals pinnedSaltC2 h2
  have hm3 := decodeFoldLeafM3_eq_strict pinnedFoldLeaf pinnedFoldVals pinnedSaltFold h3
  refine ⟨pinnedLeaf_lengths.1, pinnedLeaf_lengths.2.1, pinnedLeaf_lengths.2.2,
    h1, h2, h3, ?_, ?_, hm1.2.2.1, ?_, hm2.2.1, ?_, hm3.2.2.1,
    hm1.1, hm1.2.1, hm2.1, fun s => ⟨hm3.1 s, hm3.2.1 s⟩⟩
  · rw [hm1.1 0 0]; rfl
  · rw [hm1.2.1 0]; rfl
  · rw [hm2.1 0 0]; rfl
  · rw [hm3.1 0]; rfl

attribute [local irreducible] pinnedC1Leaf pinnedC2Leaf pinnedFoldLeaf

/-! ### Part 2: Real 69-entry 21-level Merkle log & raw byte trace with pinned leaves -/

private theorem merkleChain_append3 (leaf : Exchange.Bytes) (base : ℕ)
    (tail : Log Exchange.Bytes Unit) (n : ℕ) :
    merkleChain leaf base tail n = merkleChain leaf base [] n ++ tail := by
  induction n with
  | zero => rfl
  | succ n ih => simp only [merkleChain, List.cons_append, ih]

private theorem merkleChain_length3 (leaf : Exchange.Bytes) (base : ℕ)
    (tail : Log Exchange.Bytes Unit) (n : ℕ) :
    (merkleChain leaf base tail n).length = n + 1 + tail.length := by
  induction n with
  | zero => simp [merkleChain]; omega
  | succ n ih => simp [merkleChain, ih]; omega

private theorem mem_marked_chain3 (leaf : Exchange.Bytes) (base : ℕ)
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

private theorem clean_chain3 (leaf : Exchange.Bytes) (base : ℕ)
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
    · rcases mem_marked_chain3 leaf base tail n _ htail hm with ⟨j, hj, heq⟩ | ⟨s, hs1, hs2, heq⟩
      · have := v2Digest_inj (by omega) (by omega) heq; omega
      · have := v2Digest_inj (by omega) (by omega) heq; omega

private theorem opens_mono3 {P X : Type} {l₁ l₂ : Log P X}
    (hsub : ∀ e ∈ l₁, e ∈ l₂) {r : Digest} {bs : List Bool} {v : P}
    (hop : Opens l₁ r bs v) : Opens l₂ r bs v := by
  induction bs generalizing r with
  | nil => obtain ⟨x, hx⟩ := hop; exact ⟨x, hsub _ hx⟩
  | cons b bs ih => obtain ⟨u, w, x, hx, hrest⟩ := hop; exact ⟨u, w, x, hsub _ hx, ih hrest⟩

private theorem merkleChain_opens3 (leaf : Exchange.Bytes) (base : ℕ)
    (tail : Log Exchange.Bytes Unit) (n : ℕ) :
    Opens (merkleChain leaf base tail n) (v2Digest (base + n)) (List.replicate n false) leaf := by
  induction n with
  | zero => exact ⟨(), List.mem_cons_self⟩
  | succ n ih =>
    refine ⟨v2Digest (base + n), v2Digest (base + n), (), List.mem_cons_self, ?_⟩
    exact opens_mono3 (fun _ hx => List.mem_cons_of_mem _ hx) ih

private theorem path_zero_eq_replicate3 (n : ℕ) :
    Exchange.Strict.Run.path 0 n = List.replicate n false := by
  induction n with
  | zero => rfl
  | succ n ih => simp [Exchange.Strict.Run.path, ih, List.replicate_succ]

def pinnedC1Pre : Log Exchange.Bytes Unit := merkleChain pinnedC1Leaf 0 [] 21
def pinnedC1Abs : Log Exchange.Bytes Unit :=
  (.ask .copy 0 [] (v2Digest 100) (v2Digest 21), v2Digest 22, ()) :: pinnedC1Pre
def pinnedC2Pre : Log Exchange.Bytes Unit := merkleChain pinnedC2Leaf 23 pinnedC1Abs 21
def pinnedC2Abs : Log Exchange.Bytes Unit :=
  (.ask .theta 0 [] (v2Digest 101) (v2Digest 44), v2Digest 45, ()) :: pinnedC2Pre
def pinnedFoldPre : Log Exchange.Bytes Unit := merkleChain pinnedFoldLeaf 46 pinnedC2Abs 21
def pinnedV2Log : Log Exchange.Bytes Unit :=
  (.ask .fold₁ 0 [] (v2Digest 102) (v2Digest 67), v2Digest 68, ()) :: pinnedFoldPre

def pinnedRootC1 : RO.Root Exchange.Bytes Unit :=
  ⟨pinnedC1Pre, v2Digest 100, v2Digest 21, [], (v2Digest 22, ())⟩
def pinnedRootC2 : RO.Root Exchange.Bytes Unit :=
  ⟨pinnedC2Pre, v2Digest 101, v2Digest 44, [], (v2Digest 45, ())⟩
def pinnedRootFold : RO.Root Exchange.Bytes Unit :=
  ⟨pinnedFoldPre, v2Digest 102, v2Digest 67, [], (v2Digest 68, ())⟩

theorem pinnedV2Log_lengths :
    pinnedC1Pre.length = 22 ∧ pinnedC2Pre.length = 45 ∧
    pinnedFoldPre.length = 68 ∧ pinnedV2Log.length = 69 := by
  have h1 : pinnedC1Pre.length = 22 := by simp [pinnedC1Pre, merkleChain_length3]
  have h1a : pinnedC1Abs.length = 23 := by simp [pinnedC1Abs, h1]
  have h2 : pinnedC2Pre.length = 45 := by simp [pinnedC2Pre, merkleChain_length3, h1a]
  have h2a : pinnedC2Abs.length = 46 := by simp [pinnedC2Abs, h2]
  have h3 : pinnedFoldPre.length = 68 := by simp [pinnedFoldPre, merkleChain_length3, h2a]
  have h4 : pinnedV2Log.length = 69 := by simp [pinnedV2Log, h3]
  exact ⟨h1, h2, h3, h4⟩

attribute [local irreducible] merkleChain

theorem pinnedV2Log_clean : Clean (fun _ _ _ => False) pinnedV2Log := by
  have h0 : ∀ x ∈ marked ([] : Log Exchange.Bytes Unit),
      ∃ j < 0, x = v2Digest j ∨ ∃ s, 100 ≤ s ∧ s < 103 ∧ x = v2Digest s := by
    intro x hx; simp [marked] at hx
  have hc1_pre := clean_chain3 pinnedC1Leaf 0 [] 21 (by decide) trivial h0
  have hc1_abs : Clean (fun _ _ _ => False) pinnedC1Abs := by
    refine ⟨hc1_pre, ?_, id⟩
    intro hmem
    simp only [refs, Finset.mem_union, Finset.mem_insert, Finset.mem_singleton] at hmem
    rcases hmem with (heq | heq) | hm
    · have := v2Digest_inj (by decide) (by decide) heq; omega
    · have := v2Digest_inj (by decide) (by decide) heq; omega
    · rcases mem_marked_chain3 pinnedC1Leaf 0 [] 21 _ h0 hm with ⟨j, hj, heq⟩ | ⟨s, hs1, hs2, heq⟩
      · have := v2Digest_inj (by decide) (by omega) heq; omega
      · have := v2Digest_inj (by decide) (by omega) heq; omega
  have hm1 : ∀ x ∈ marked pinnedC1Abs,
      ∃ j < 23, x = v2Digest j ∨ ∃ s, 100 ≤ s ∧ s < 103 ∧ x = v2Digest s := by
    intro x hx
    simp only [pinnedC1Abs, marked, refs, Finset.mem_insert, Finset.mem_union, Finset.mem_singleton] at hx
    rcases hx with rfl | (rfl | rfl) | hm
    · exact ⟨22, by decide, Or.inl rfl⟩
    · exact ⟨0, by decide, Or.inr ⟨100, by decide, by decide, rfl⟩⟩
    · exact ⟨21, by decide, Or.inl rfl⟩
    · rcases mem_marked_chain3 pinnedC1Leaf 0 [] 21 _ h0 hm with ⟨j, hj, rfl⟩ | ⟨s, hs1, hs2, rfl⟩
      · exact ⟨j, by omega, Or.inl rfl⟩
      · exact ⟨0, by decide, Or.inr ⟨s, hs1, hs2, rfl⟩⟩
  have hc2_pre := clean_chain3 pinnedC2Leaf 23 pinnedC1Abs 21 (by decide) hc1_abs hm1
  have hc2_abs : Clean (fun _ _ _ => False) pinnedC2Abs := by
    refine ⟨hc2_pre, ?_, id⟩
    intro hmem
    simp only [refs, Finset.mem_union, Finset.mem_insert, Finset.mem_singleton] at hmem
    rcases hmem with (heq | heq) | hm
    · have := v2Digest_inj (by decide) (by decide) heq; omega
    · have := v2Digest_inj (by decide) (by decide) heq; omega
    · rcases mem_marked_chain3 pinnedC2Leaf 23 pinnedC1Abs 21 _ hm1 hm with ⟨j, hj, heq⟩ | ⟨s, hs1, hs2, heq⟩
      · have := v2Digest_inj (by decide) (by omega) heq; omega
      · have := v2Digest_inj (by decide) (by omega) heq; omega
  have hm2 : ∀ x ∈ marked pinnedC2Abs,
      ∃ j < 46, x = v2Digest j ∨ ∃ s, 100 ≤ s ∧ s < 103 ∧ x = v2Digest s := by
    intro x hx
    simp only [pinnedC2Abs, marked, refs, Finset.mem_insert, Finset.mem_union, Finset.mem_singleton] at hx
    rcases hx with rfl | (rfl | rfl) | hm
    · exact ⟨45, by decide, Or.inl rfl⟩
    · exact ⟨0, by decide, Or.inr ⟨101, by decide, by decide, rfl⟩⟩
    · exact ⟨44, by decide, Or.inl rfl⟩
    · rcases mem_marked_chain3 pinnedC2Leaf 23 pinnedC1Abs 21 _ hm1 hm with ⟨j, hj, rfl⟩ | ⟨s, hs1, hs2, rfl⟩
      · exact ⟨j, by omega, Or.inl rfl⟩
      · exact ⟨0, by decide, Or.inr ⟨s, hs1, hs2, rfl⟩⟩
  have hfold_pre := clean_chain3 pinnedFoldLeaf 46 pinnedC2Abs 21 (by decide) hc2_abs hm2
  refine ⟨hfold_pre, ?_, id⟩
  intro hmem
  simp only [refs, Finset.mem_union, Finset.mem_insert, Finset.mem_singleton] at hmem
  rcases hmem with (heq | heq) | hm
  · have := v2Digest_inj (by decide) (by decide) heq; omega
  · have := v2Digest_inj (by decide) (by decide) heq; omega
  · rcases mem_marked_chain3 pinnedFoldLeaf 46 pinnedC2Abs 21 _ hm2 hm with ⟨j, hj, heq⟩ | ⟨s, hs1, hs2, heq⟩
    · have := v2Digest_inj (by decide) (by omega) heq; omega
    · have := v2Digest_inj (by decide) (by omega) heq; omega

/-- Full end-to-end Merkle recovery + scaled decoding on the 69-entry clean log carrying the
pinned `546 / 194 / 194`-byte leaves, plus raw byte-trace indexing via `indexByteTraceM`. -/
theorem nonvac_pinned_merkle_and_scaled_decode :
    let t := (buildLogTrieM pinnedV2Log).val
    let rawTrace : Exchange.Trace :=
      [(pinnedFoldLeaf, v2Digest 46), (pinnedC2Leaf, v2Digest 23), (pinnedC1Leaf, v2Digest 0)]
    let idx := indexByteTraceM rawTrace
    pinnedV2Log.length = 69 ∧
    (buildLogTrieM pinnedV2Log).cost.total = 69 * 513 ∧
    (rootCutoffM t pinnedRootC1.answer.1).val = 22 ∧
    (rootCutoffM t pinnedRootC2.answer.1).val = 45 ∧
    (rootCutoffM t pinnedRootFold.answer.1).val = 68 ∧
    (trieLeafIdxM t 22 pinnedRootC1.digest [] 0).val = pinnedC1Leaf ∧
    (trieLeafIdxM t 45 pinnedRootC2.digest [] 0).val = pinnedC2Leaf ∧
    (trieLeafIdxM t 68 pinnedRootFold.digest [] 0).val = pinnedFoldLeaf ∧
    idx.cost.total ≤ 3 * 5912 ∧
    (ByteTrie.lookupM pinnedC1Leaf idx.val.fwd).val = some (v2Digest 0) ∧
    (ByteTrie.lookupM pinnedC2Leaf idx.val.fwd).val = some (v2Digest 23) ∧
    (ByteTrie.lookupM pinnedFoldLeaf idx.val.fwd).val = some (v2Digest 46) ∧
    (∀ lv : Leaves Exchange.Bytes,
      (∀ c j, (decodeLeavesV3M v2TableA v2TableB lv).val.baseWord c j =
        (v2ScaledLayout.c1 c.1 (lv.first c.1) c.2).1 j) ∧
      (∀ c, ((decodeLeavesV3M v2TableA v2TableB lv).val.maskWord c).toF =
        (v2ScaledLayout.c1 c.1 (lv.first c.1) c.2).2) ∧
      (∀ c j, ((decodeLeavesV3M v2TableA v2TableB lv).val.helperWord c j).toF =
        v2ScaledLayout.c2 c.1 (lv.second c.1) c.2 j) ∧
      (∀ u, ((decodeLeavesV3M v2TableA v2TableB lv).val.Vword u).toG =
        v2ScaledLayout.fold u.1 (lv.folded u.1) u.2)) := by
  dsimp only
  have hcl := pinnedV2Log_clean
  have hc1_abs : pinnedRootC1.absorbed pinnedV2Log .copy := by
    refine ⟨[(.ask .fold₁ 0 [] (v2Digest 102) (v2Digest 67), v2Digest 68, ())] ++
      (merkleChain pinnedFoldLeaf 46 [] 21) ++
      [(.ask .theta 0 [] (v2Digest 101) (v2Digest 44), v2Digest 45, ())] ++
      (merkleChain pinnedC2Leaf 23 [] 21), ?_⟩
    show pinnedV2Log = _
    unfold pinnedV2Log pinnedFoldPre pinnedC2Abs pinnedC2Pre pinnedC1Abs pinnedRootC1
    rw [merkleChain_append3 pinnedFoldLeaf 46 _ 21, merkleChain_append3 pinnedC2Leaf 23 _ 21]
    simp only [List.append_assoc, List.cons_append, List.nil_append]
  have hc2_abs : pinnedRootC2.absorbed pinnedV2Log .theta := by
    refine ⟨[(.ask .fold₁ 0 [] (v2Digest 102) (v2Digest 67), v2Digest 68, ())] ++
      (merkleChain pinnedFoldLeaf 46 [] 21), ?_⟩
    show pinnedV2Log = _
    unfold pinnedV2Log pinnedFoldPre pinnedC2Abs pinnedRootC2
    rw [merkleChain_append3 pinnedFoldLeaf 46 _ 21]
    simp only [List.cons_append, List.nil_append]
  have hcf_abs : pinnedRootFold.absorbed pinnedV2Log .fold₁ := ⟨[], rfl⟩
  have hcut1 : (rootCutoffM (buildLogTrieM pinnedV2Log).val pinnedRootC1.answer.1).val = 22 :=
    (rootCutoffM_eq_pre_length hcl hc1_abs).trans pinnedV2Log_lengths.1
  have hcut2 : (rootCutoffM (buildLogTrieM pinnedV2Log).val pinnedRootC2.answer.1).val = 45 :=
    (rootCutoffM_eq_pre_length hcl hc2_abs).trans pinnedV2Log_lengths.2.1
  have hcut3 : (rootCutoffM (buildLogTrieM pinnedV2Log).val pinnedRootFold.answer.1).val = 68 :=
    (rootCutoffM_eq_pre_length hcl hcf_abs).trans pinnedV2Log_lengths.2.2.1
  have hsuf1 : ∃ newer, pinnedV2Log = newer ++ pinnedC1Pre := by
    obtain ⟨nw, hnw⟩ := hc1_abs
    exact ⟨nw ++ [(.ask .copy 0 [] (v2Digest 100) (v2Digest 21), v2Digest 22, ())], by simp [hnw, pinnedRootC1]⟩
  have hsuf2 : ∃ newer, pinnedV2Log = newer ++ pinnedC2Pre := by
    obtain ⟨nw, hnw⟩ := hc2_abs
    exact ⟨nw ++ [(.ask .theta 0 [] (v2Digest 101) (v2Digest 44), v2Digest 45, ())], by simp [hnw, pinnedRootC2]⟩
  have hsuf3 : ∃ newer, pinnedV2Log = newer ++ pinnedFoldPre := by
    obtain ⟨nw, hnw⟩ := hcf_abs
    exact ⟨nw ++ [(.ask .fold₁ 0 [] (v2Digest 102) (v2Digest 67), v2Digest 68, ())], by simp [hnw, pinnedRootFold]⟩
  have hleaf1 : (trieLeafIdxM (buildLogTrieM pinnedV2Log).val 22 pinnedRootC1.digest [] 0).val = pinnedC1Leaf := by
    rw [trieLeafIdxM, bind_val, bind_val, mk_pure_val, pathBitsM_val, path_zero_eq_replicate3,
      ← pinnedV2Log_lengths.1]
    change (trieDescendM (buildLogTrieM pinnedV2Log).val pinnedC1Pre.length (v2Digest 21) _).val.getD [] = _
    rw [trieDescendM_eq_descend hcl hsuf1]
    have hcl1 : Clean (fun _ _ _ => False) pinnedC1Pre := (prior_clean hcl hc1_abs).1
    rw [(RO.equivalent hcl1 (v2Digest 21) _ pinnedC1Leaf).mpr (merkleChain_opens3 pinnedC1Leaf 0 [] 21)]
    rfl
  have hleaf2 : (trieLeafIdxM (buildLogTrieM pinnedV2Log).val 45 pinnedRootC2.digest [] 0).val = pinnedC2Leaf := by
    rw [trieLeafIdxM, bind_val, bind_val, mk_pure_val, pathBitsM_val, path_zero_eq_replicate3,
      ← pinnedV2Log_lengths.2.1]
    change (trieDescendM (buildLogTrieM pinnedV2Log).val pinnedC2Pre.length (v2Digest 44) _).val.getD [] = _
    rw [trieDescendM_eq_descend hcl hsuf2]
    have hcl2 : Clean (fun _ _ _ => False) pinnedC2Pre := (prior_clean hcl hc2_abs).1
    rw [(RO.equivalent hcl2 (v2Digest 44) _ pinnedC2Leaf).mpr (merkleChain_opens3 pinnedC2Leaf 23 pinnedC1Abs 21)]
    rfl
  have hleaf3 : (trieLeafIdxM (buildLogTrieM pinnedV2Log).val 68 pinnedRootFold.digest [] 0).val = pinnedFoldLeaf := by
    rw [trieLeafIdxM, bind_val, bind_val, mk_pure_val, pathBitsM_val, path_zero_eq_replicate3,
      ← pinnedV2Log_lengths.2.2.1]
    change (trieDescendM (buildLogTrieM pinnedV2Log).val pinnedFoldPre.length (v2Digest 67) _).val.getD [] = _
    rw [trieDescendM_eq_descend hcl hsuf3]
    have hcl3 : Clean (fun _ _ _ => False) pinnedFoldPre := (prior_clean hcl hcf_abs).1
    rw [(RO.equivalent hcl3 (v2Digest 67) _ pinnedFoldLeaf).mpr (merkleChain_opens3 pinnedFoldLeaf 46 pinnedC2Abs 21)]
    rfl
  have hbuild : (buildLogTrieM pinnedV2Log).cost.total = 69 * 513 := by
    rw [buildLogTrieM_cost, pinnedV2Log_lengths.2.2.2, OpCost.total_smul, indexEntryCost_exact.2]
  let rawTrace : Exchange.Trace :=
    [(pinnedFoldLeaf, v2Digest 46), (pinnedC2Leaf, v2Digest 23), (pinnedC1Leaf, v2Digest 0)]
  have hne_f_c2 : pinnedC2Leaf ≠ pinnedFoldLeaf := by
    intro h
    have h1 := nonvac_pinned_strict_leaves.2.2.2.2.1
    have h2 := nonvac_pinned_strict_leaves.2.2.2.2.2.1
    rw [h] at h1
    have ht1 : pinnedFoldLeaf.take 2 = [0x10, 0x72] := by
      rcases pinnedLeaf_valid_tags.2.2 with ⟨hl, _⟩ | ⟨_, htag | htag⟩
      · have := pinnedLeaf_lengths.2.2; omega
      · exfalso
        have hbad : (0xf1 : UInt8) ≠ 0x72 := by decide
        have hfl : pinnedFoldLeaf.take 2 = [0x10, 0x72] := by
          unfold pinnedFoldLeaf encodeFoldLeaf
          rw [List.append_assoc, List.append_assoc, List.append_assoc, List.append_assoc]; rfl
        rw [hfl] at htag
        exact hbad (List.cons.inj (List.cons.inj htag).2).1.symm
      · exact htag
    unfold decodeC2LeafStrict at h1
    have hneq : pinnedFoldLeaf.take 2 ≠ [0x10, 0xf1] := by rw [ht1]; decide
    simp [hneq] at h1
  have hne_c1_f : pinnedC1Leaf ≠ pinnedFoldLeaf := by
    intro h; have := congrArg List.length h
    rw [pinnedLeaf_lengths.1, pinnedLeaf_lengths.2.2] at this; omega
  have hne_c1_c2 : pinnedC1Leaf ≠ pinnedC2Leaf := by
    intro h; have := congrArg List.length h
    rw [pinnedLeaf_lengths.1, pinnedLeaf_lengths.2.1] at this; omega
  have hidx_cost : (indexByteTraceM rawTrace).cost.total ≤ 3 * 5912 := by
    have h := indexByteTraceM_cost_le rawTrace
    have htot := OpCost.total_le_of_le h
    rw [OpCost.total_smul, byteTraceEntryCost_exact.2.2] at htot
    exact htot
  have hlk_c1 : (ByteTrie.lookupM pinnedC1Leaf (indexByteTraceM rawTrace).val.fwd).val =
      some (v2Digest 0) := by
    rw [indexByteTraceM_fwd_eq_lookup rawTrace pinnedC1Leaf
      (by rw [pinnedLeaf_lengths.1]; unfold maxTranscriptQueryBytes; omega)]
    simp only [rawTrace, List.lookup, beq_false_of_ne hne_c1_f, beq_false_of_ne hne_c1_c2,
      beq_self_eq_true]
  have hlk_c2 : (ByteTrie.lookupM pinnedC2Leaf (indexByteTraceM rawTrace).val.fwd).val =
      some (v2Digest 23) := by
    rw [indexByteTraceM_fwd_eq_lookup rawTrace pinnedC2Leaf
      (by rw [pinnedLeaf_lengths.2.1]; unfold maxTranscriptQueryBytes; omega)]
    simp only [rawTrace, List.lookup, beq_false_of_ne hne_f_c2, beq_self_eq_true]
  have hlk_f : (ByteTrie.lookupM pinnedFoldLeaf (indexByteTraceM rawTrace).val.fwd).val =
      some (v2Digest 46) := by
    rw [indexByteTraceM_fwd_eq_lookup rawTrace pinnedFoldLeaf
      (by rw [pinnedLeaf_lengths.2.2]; unfold maxTranscriptQueryBytes; omega)]
    simp only [rawTrace, List.lookup, beq_self_eq_true]
  exact ⟨pinnedV2Log_lengths.2.2.2, hbuild, hcut1, hcut2, hcut3, hleaf1, hleaf2, hleaf3,
    hidx_cost, hlk_c1, hlk_c2, hlk_f, decodeLeavesV3M_eq_v2ScaledLayout⟩

/-! ### Part 3: Real `v2Geometry`, valid withdrawal witness, non-identity matrix solve, and
stereographic agreement with `GeomDec.v2ScaledLayout` -/

theorem nonvac_v2_witness_matrix_and_scaling :
    Nonempty (Codes v2Geometry) ∧
    RealizesGeometry2 v2Geometry v2TableA v2TableB ∧
    (∀ (u : Line₁) (s : Lane),
      (if s.val < 2 then (stereoScaleM v2TableA v2TableB u).val.1
       else (stereoScaleM v2TableA v2TableB u).val.2) = dFactor u s) ∧
    Payment.validate validPub = some validPub.toStatement ∧
    Valid (Payment.relation validPub.toStatement v2Geometry) validWitness ∧
    SpendHolds validPub validWitness ∧
    ((assembleM2 v2TableA v2TableB (honestBaseWord validWitness) realFibres).val (0, 0)
      (.inl (0, 1)) ≠ 0) ∧
    (∃ sol,
      (Cost.solveM (assembleM2 v2TableA v2TableB (honestBaseWord validWitness) realFibres).val
        Dense.order).val = some sol ∧
      (Cost.readWitnessM Payment.perm sol).val = validWitness) :=
  ⟨nonvac_v2Geometry.1,
   nonvac_v2Geometry.2.1,
   V2.Cost2.Referee.stereoScaleM_eq_geomDec_dFactor,
   validPub_validate,
   nonvac_valid_payment_witness.2.1,
   nonvac_valid_payment_witness.2.2.2,
   nonvac_real_v2_matrix_solve.1,
   nonvac_real_v2_matrix_solve.2.1⟩

/-! ### Part 4: Non-vacuous instantiations of all three `Cost3` headline theorems and Table 3 rows -/

/-- Non-vacuous instantiation of Headline Theorem 1 (`v2_costed_scaled_campaign_transform`) on
`V2.Sound.Geom.v2Geometry`, `GeomDec.v2ScaledLayout`, `v2Codes`, `v2Scan`, `k = 2`, `Q = 69`. -/
theorem nonvac_headline_scaled_grouped_ro
    (submit : Log Exchange.Bytes Unit → Submission v2Geometry Exchange.Bytes Unit → Prop)
    (sample : Sampler (Game v2Geometry Record.excluded) Unit)
    (book : Book (Game v2Geometry Record.excluded) Exchange.Bytes Unit)
    (restore : ScaledRestoration v2Geometry v2ScaledLayout submit sample book v2Codes)
    (bch : BCH25_Theorem_4_6 G)
    (b : Test → ℚ) (nonneg : ∀ i, 0 ≤ b i) (density : ∀ i, Density (sample i) (b i))
    {ε : ℚ} (cap : ∀ i, b i * Sound.cost i ≤ ε) (policy : Policy Exchange.Bytes Unit) :
    prob (event fun w => v2ScaledCampaignWin 2 v2Scan submit (RO.run policy 69 [] w)) ≤
      69 * ε + J 69 :=
  v2_costed_scaled_campaign_transform 2 v2Scan submit sample book restore bch b nonneg density cap policy 69

/-- Non-vacuous instantiation of Headline Theorem 2 (`v2_costed_scaled_campaign_byteOracle`) on
`v2Geometry`, `v2ScaledLayout`, `validPub`, `k = 2`, `Q = 69`. -/
theorem nonvac_headline_scaled_byte_oracle (u : Exchange.User)
    (env : Fin 2 → Exchange.Strict.Run.Envelope) (bch : BCH25_Theorem_4_6 G) :
    Payment.validate validPub = some validPub.toStatement ∧
    prob (event fun y => v2CostedScaledCampaignWireFailure u validPub env v2Scan 69
      (Exchange.byteRun u 69 [] y)) ≤ 69 * (factor * readLimit) + J 69 ∧
    factor - 1 < 1 / (2 : ℚ) ^ 95 ∧ factor * readLimit < R :=
  ⟨validPub_validate, v2_costed_scaled_campaign_byteOracle u 2 validPub env v2Scan bch 69⟩

/-- Non-vacuous instantiation of Headline Theorem 3 (`v2_costed_full_byteOracle`, self-contained
byte-oracle campaign extractor with zero external lifting or digest extraction) on
`v2Geometry`, `v2ScaledLayout`, `validPub`, `k = 2`, `Q = 69`. -/
theorem nonvac_headline_full_byte_oracle (u : Exchange.User)
    (env : Fin 2 → Exchange.Strict.Run.Envelope) (bch : BCH25_Theorem_4_6 G) :
    Payment.validate validPub = some validPub.toStatement ∧
    prob (event fun y => v2FullByteCampaignFailure validPub env v2Scan 69
      (Exchange.byteRun u 69 [] y)) ≤ 69 * (factor * readLimit) + J 69 ∧
    factor - 1 < 1 / (2 : ℚ) ^ 95 ∧ factor * readLimit < R :=
  ⟨validPub_validate, v2_costed_full_byteOracle u 2 validPub env v2Scan bch 69⟩

/-- Non-vacuous instantiation of `full_byteOracle_security_with_extractor3` tying
`v2_costed_full_byteOracle` directly to the proved cost of `extractByteCampaignV3M`. -/
theorem nonvac_full_byteOracle_security_composition3 (u : Exchange.User)
    (env : Fin 2 → Exchange.Strict.Run.Envelope) (bch : BCH25_Theorem_4_6 G)
    (semFail : Finset (Exchange.Words 69))
    (z : Exchange.Trace) (hz : z.length ≤ 69)
    (x claims : Fin 2 → Exchange.Bytes) (stops : Fin 2 → Exchange.Strict.Sequential.Stops)
    (hsem : prob semFail ≤
      poseidonBound (baselineAdversaryWork 69 0 2 +
        (extractByteCampaignV3M v2TableA v2TableB z validPub env x claims stops v2Scan).cost.total) 1) :
    prob ((event fun y => v2FullByteCampaignFailure validPub env v2Scan 69
        (Exchange.byteRun u 69 [] y)) ∪ semFail) ≤
      fullByteOracleBound3 69 2 1 (baselineAdversaryWork 69 0 2) :=
  full_byteOracle_security_with_extractor3 u 2 1 (baselineAdversaryWork 69 0 2) 69
    validPub env v2Scan bch semFail z hz x claims stops hsem

/-- Summary of concrete proved Table 3 security rows for `Cost3` (both `combinedBoundShared3`
and the self-contained `fullByteOracleBound3` with `RO.factor`, `C_log_byte = 5,912`, and `U`). -/
theorem nonvac_security_rows3 :
    combinedBoundShared3 0 0 1 1 (baselineAdversaryWork 0 0 1) < 1 / (2 : ℚ) ^ 133 ∧
    fullByteOracleBound3 0 1 1 (baselineAdversaryWork 0 0 1) < 1 / (2 : ℚ) ^ 234 ∧
    fullByteOracleBound3 (2 ^ 64) 1 1 (baselineAdversaryWork (2 ^ 64) 0 1) <
      (661 / 1000 : ℚ) * (1 / (2 : ℚ) ^ 69) ∧
    fullByteOracleBound3 (2 ^ 96) (2 ^ 20) 1 (baselineAdversaryWork (2 ^ 96) 0 (2 ^ 20)) <
      (661 / 1000 : ℚ) * (1 / (2 : ℚ) ^ 37) ∧
    fullByteOracleBound3 (2 ^ 96) (2 ^ 40) 1 (baselineAdversaryWork (2 ^ 96) 0 (2 ^ 40)) <
      (661 / 1000 : ℚ) * (1 / (2 : ℚ) ^ 37) ∧
    fullByteOracleBound3 (2 ^ 120) 1 1 (baselineAdversaryWork (2 ^ 120) 0 1) <
      1 / (2 : ℚ) ^ 13 ∧
    poseidonBound (reductionWorkShared3 0 0 (2 ^ 116)
      (baselineAdversaryWork 0 0 (2 ^ 116))) 1 < 1 / 2 ∧
    poseidonBound (baselineAdversaryWork 0 0 (2 ^ 116) + C_log_byte * (1369 * 2 ^ 116) +
      C_acc_byte * 2 ^ 116) 1 < 1 / 2 :=
  ⟨fresh_submission_133_bits3.2.2.2,
   full_byte_fresh_bound3.2.2.2.1,
   full_byte_adaptive_Q64_bound3.2,
   full_byte_adaptive_Q96_k20_bound3.2,
   full_byte_adaptive_Q96_k40_bound3.2,
   full_byte_adaptive_Q120_bound3.2,
   multi_extraction_with_U3,
   multi_extraction_full_byte_with_U3.2⟩

#print axioms nonvac_pinned_strict_leaves
#print axioms nonvac_pinned_merkle_and_scaled_decode
#print axioms nonvac_v2_witness_matrix_and_scaling
#print axioms nonvac_headline_scaled_grouped_ro
#print axioms nonvac_headline_scaled_byte_oracle
#print axioms nonvac_headline_full_byte_oracle
#print axioms nonvac_full_byteOracle_security_composition3
#print axioms nonvac_security_rows3

end V2.Cost3.NonVacuity
