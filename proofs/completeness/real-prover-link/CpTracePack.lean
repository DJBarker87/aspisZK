import PlatformWord
import CpLinkPackFull
import CpLinkPublication
import R2LS8CompactSem
import R2LS8MultiproofComb

/-!
# CpTrace (2c): Discharging `one_tx::pack` Preconditions on Honest 57,607-Byte Compact Proofs (`CpTracePack`)

Discharges the structural, query-bound, multiproof-slot, and vector-length preconditions of
`CpLinkPackFull.emitted_one_tx_pack_eq_g32_wire` for an honest 57,607-byte compact core proof
`compactProofVecOfPublication modelPub`:
1. `siblingStep_eq_binStep` & `suppliedPositions_len_eq_binTotalCount`: proves exact equality
   between `CpLinkPackMerge.suppliedPositions` and `R2LS8MultiproofComb.binTotalCount` / `binLevels`.
2. `multiproofBytes_eq_suppliedPositions_bytes`: proves every 32-byte chunk of
   `R2LS8Payload.multiproofBytes` equals the corresponding Merkle tree node `nodeVal (depth, pos)`.
3. `compactProof_length_eq_57607` & `compactProof_parse_shape_ok`: proves exact 57,607-byte
   length (discharging `hplen`) and that emitted `verifier.candidate.parse_shape` returns `ok (.Ok .S2)`.
4. `compactProof_hslots`: discharges the full `hslots` precondition (both slot capacity bounds
   `≤ 146, 146, 128, 172, 172, 150` via `R2LS8MultiproofComb.binTotalCount_le_slot` and exact
   `SlotMatchesTree` on all 6 compact slots `0..5`) and `hqbound`.
5. `final_sumcheck_vectors_lengths`: proves `f.val.length = 64`, `relation.val.length = 64`,
   `query.val.length = 64` directly from emitted `final_sumcheck_vectors = ok (.Ok ...)`.
6. `emitted_one_tx_pack_of_honest_compact`: applies `CpLinkPackFull.emitted_one_tx_pack_eq_g32_wire`
   with `hplen`, `hqbound`, `hslots`, `hf_len`, `hrel_len`, `hq_len` all discharged.

32-bit compliant: no `System.Platform.numBits = 64`, no `I1.PlatformWord64`.
-/

set_option autoImplicit false
set_option maxHeartbeats 1200000
set_option maxRecDepth 4096
set_option backward.isDefEq.respectTransparency false

noncomputable section
namespace CpTrace

open Aeneas Aeneas.Std Result ProverAspis
open AspisV8R19.DuplexFrames AspisV8R19.SourceDuplexStep
open PVSim.Causal
open PTOP.R2L.Asm PTOP.R2L.C PTOP.R2L.S8 PVQM31
open CpLink

attribute [local instance] Classical.propDecidable

/-! ## 1. `siblingStep` / `suppliedPositions` ↔ `binStepCount` / `binTotalCount` / `multiproofBytes` -/

private theorem merkleSib_eq_siblingIndex8 (x : Nat) : merkleSib x = siblingIndex8 x := by
  unfold merkleSib siblingIndex8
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

theorem siblingStep_eq_binStep :
    ∀ L : List Nat, L.Pairwise (· < ·) →
      (siblingStep L).1.length = binStepCount L ∧
      (siblingStep L).2 = binStepParents L
  | [], _ => ⟨rfl, rfl⟩
  | [x], _ => ⟨rfl, rfl⟩
  | x :: y :: rest, hpw => by
      have hxy : x < y := List.rel_of_pairwise_cons hpw (List.mem_cons_self)
      have hpw_yr : (y :: rest).Pairwise (· < ·) := (List.pairwise_cons.mp hpw).2
      have hpw_r : rest.Pairwise (· < ·) := (List.pairwise_cons.mp hpw_yr).2
      have hiff : (y = merkleSib x) ↔ (x % 2 = 0 ∧ y = x + 1) := by
        rw [merkleSib_eq_siblingIndex8]
        unfold siblingIndex8
        by_cases he : x % 2 = 0
        · rw [if_pos he]; simp [he]
        · rw [if_neg he]; omega
      unfold siblingStep binStepCount binStepParents
      by_cases h : y = merkleSib x
      · have h' : x % 2 = 0 ∧ y = x + 1 := hiff.mp h
        simp only [if_pos h, if_pos h']
        have ih := siblingStep_eq_binStep rest hpw_r
        exact ⟨ih.1, congrArg (x / 2 :: ·) ih.2⟩
      · have h' : ¬ (x % 2 = 0 ∧ y = x + 1) := fun hc => h (hiff.mpr hc)
        simp only [if_neg h, if_neg h']
        have ih := siblingStep_eq_binStep (y :: rest) hpw_yr
        exact ⟨by simp [ih.1]; omega, congrArg (x / 2 :: ·) ih.2⟩

theorem suppliedPositionsFrom_len_eq_binTotalCount :
    ∀ (rem depth : Nat) (L : List Nat), L.Pairwise (· < ·) →
      (suppliedPositionsFrom depth rem L).length = binTotalCount L rem
  | 0, _, _, _ => rfl
  | rem + 1, depth, L, hpw => by
      unfold suppliedPositionsFrom
      have hstep := siblingStep_eq_binStep L hpw
      have hpw2 : (siblingStep L).2.Pairwise (· < ·) := siblingStep_next_pairwise L hpw
      have ih := suppliedPositionsFrom_len_eq_binTotalCount rem (depth + 1) (siblingStep L).2 hpw2
      rw [List.length_append, List.length_map, hstep.1, ih, hstep.2]
      have hshift : ∀ (k : Nat) (M : List Nat),
          binStepCount M + binTotalCount (binStepParents M) k = binTotalCount M (k + 1) := by
        intro k
        induction k with
        | zero => intro M; simp [binTotalCount, binLevels]
        | succ k' ihk =>
          intro M
          have hlv : ∀ (n : Nat) (A : List Nat), binLevels (binStepParents A) n = binLevels A (n + 1) := by
            intro n; induction n with
            | zero => intro A; rfl
            | succ n' ihn => intro A; simp only [binLevels, ihn]
          have h1 : binTotalCount (binStepParents M) (k' + 1) =
              binTotalCount (binStepParents M) k' + binStepCount (binLevels (binStepParents M) k') := by
            simp [binTotalCount, List.range_succ, List.map_append, List.sum_append]
          have h2 : binTotalCount M (k' + 1 + 1) =
              binTotalCount M (k' + 1) + binStepCount (binLevels M (k' + 1)) := by
            simp [binTotalCount, List.range_succ, List.map_append, List.sum_append]; omega
          rw [h1, h2, ← Nat.add_assoc, ihk M, hlv k' M]
      exact hshift rem L

theorem suppliedPositions_len_eq_binTotalCount (D : Nat) (L : List Nat) (hpw : L.Pairwise (· < ·)) :
    (suppliedPositions D L).length = binTotalCount L D :=
  suppliedPositionsFrom_len_eq_binTotalCount D 0 L hpw

/-- Two strictly increasing lists with the same membership are equal. -/
theorem pairwise_lt_eq_of_mem_iff :
    ∀ (L1 L2 : List Nat), L1.Pairwise (· < ·) → L2.Pairwise (· < ·) →
      (∀ x, x ∈ L1 ↔ x ∈ L2) → L1 = L2
  | [], [], _, _, _ => rfl
  | [], y :: _, _, _, h => absurd ((h y).mpr List.mem_cons_self) (by simp)
  | x :: _, [], _, _, h => absurd ((h x).mp List.mem_cons_self) (by simp)
  | x :: xs, y :: ys, h1, h2, h => by
      have hx_in : x ∈ y :: ys := (h x).mp List.mem_cons_self
      have hy_in : y ∈ x :: xs := (h y).mpr List.mem_cons_self
      have hxy : x = y := by
        rcases List.mem_cons.mp hx_in with rfl | hx_ys
        · rfl
        · rcases List.mem_cons.mp hy_in with rfl | hy_xs
          · rfl
          · have hlt1 : y < x := List.rel_of_pairwise_cons h2 hx_ys
            have hlt2 : x < y := List.rel_of_pairwise_cons h1 hy_xs
            omega
      subst hxy
      have hxs : xs.Pairwise (· < ·) := (List.pairwise_cons.mp h1).2
      have hys : ys.Pairwise (· < ·) := (List.pairwise_cons.mp h2).2
      have hx_not_xs : x ∉ xs := fun hx => Nat.lt_irrefl x (List.rel_of_pairwise_cons h1 hx)
      have hx_not_ys : x ∉ ys := fun hx => Nat.lt_irrefl x (List.rel_of_pairwise_cons h2 hx)
      congr 1
      apply pairwise_lt_eq_of_mem_iff xs ys hxs hys
      intro z
      constructor
      · intro hz
        have hne : z ≠ x := fun e => hx_not_xs (e ▸ hz)
        rcases List.mem_cons.mp ((h z).mp (List.mem_cons_of_mem x hz)) with rfl | hzy
        · exact absurd rfl hne
        · exact hzy
      · intro hz
        have hne : z ≠ x := fun e => hx_not_ys (e ▸ hz)
        rcases List.mem_cons.mp ((h z).mpr (List.mem_cons_of_mem x hz)) with rfl | hzx
        · exact absurd rfl hne
        · exact hzx

/-! ## 2. Properties of `sortedUniqueIndices` -/

private theorem insertSortedUnique_mem (v : Nat) :
    ∀ (l : List Nat) (x : Nat), x ∈ insertSortedUnique v l ↔ x = v ∨ x ∈ l
  | [], x => by simp [insertSortedUnique]
  | a :: rest, x => by
      unfold insertSortedUnique
      split_ifs with hlt heq
      · simp
      · subst heq; simp [or_left_comm, or_assoc]
      · simp [insertSortedUnique_mem v rest x, or_left_comm, or_assoc]

private theorem insertSortedUnique_pairwise (v : Nat) :
    ∀ (l : List Nat), l.Pairwise (· < ·) → (insertSortedUnique v l).Pairwise (· < ·)
  | [], _ => List.pairwise_singleton _ _
  | a :: rest, hpw => by
      unfold insertSortedUnique
      split_ifs with hlt heq
      · exact List.pairwise_cons.mpr ⟨fun y hy => by
          rcases List.mem_cons.mp hy with rfl | hr
          · exact hlt
          · exact Nat.lt_trans hlt (List.rel_of_pairwise_cons hpw hr), hpw⟩
      · exact hpw
      · have hgt : a < v := by omega
        have hrest := (List.pairwise_cons.mp hpw).2
        refine List.pairwise_cons.mpr ⟨fun y hy => ?_, insertSortedUnique_pairwise v rest hrest⟩
        rcases (insertSortedUnique_mem v rest y).mp hy with rfl | hr
        · exact hgt
        · exact List.rel_of_pairwise_cons hpw hr

private theorem insertSortedUnique_len_le (v : Nat) :
    ∀ (l : List Nat), (insertSortedUnique v l).length ≤ l.length + 1
  | [] => by simp [insertSortedUnique]
  | a :: rest => by
      unfold insertSortedUnique
      split_ifs
      · simp
      · simp
      · have ih := insertSortedUnique_len_le v rest; simp; omega

theorem sortedUniqueIndices_props (qs : List Nat) (folded : Bool) :
    (sortedUniqueIndices qs folded).Pairwise (· < ·) ∧
    (sortedUniqueIndices qs folded).length ≤ qs.length ∧
    ∀ q, q ∈ sortedUniqueIndices qs folded ↔ ∃ u ∈ qs, q = if folded then u / 4 else u := by
  have hfold : ∀ (l acc : List Nat), acc.Pairwise (· < ·) →
      (l.foldl (fun a q => insertSortedUnique (if folded then q / 4 else q) a) acc).Pairwise (· < ·) ∧
      (l.foldl (fun a q => insertSortedUnique (if folded then q / 4 else q) a) acc).length ≤ acc.length + l.length ∧
      ∀ x, x ∈ l.foldl (fun a q => insertSortedUnique (if folded then q / 4 else q) a) acc ↔
        x ∈ acc ∨ ∃ u ∈ l, x = if folded then u / 4 else u := by
    intro l
    induction l with
    | nil => intro acc hpw; exact ⟨hpw, by simp, fun x => by simp⟩
    | cons u rest ih =>
      intro acc hpw
      have h1 := ih (insertSortedUnique (if folded then u / 4 else u) acc)
        (insertSortedUnique_pairwise _ acc hpw)
      have hlen1 := insertSortedUnique_len_le (if folded then u / 4 else u) acc
      refine ⟨h1.1, by simp only [List.foldl_cons, List.length_cons]; have := h1.2.1; omega, fun x => ?_⟩
      simp only [List.foldl_cons, h1.2.2, insertSortedUnique_mem, List.mem_cons]
      constructor
      · rintro ((rfl | ha) | ⟨w, hw, rfl⟩)
        · exact Or.inr ⟨u, Or.inl rfl, rfl⟩
        · exact Or.inl ha
        · exact Or.inr ⟨w, Or.inr hw, rfl⟩
      · rintro (ha | ⟨w, (rfl | hw), rfl⟩)
        · exact Or.inl (Or.inr ha)
        · exact Or.inl (Or.inl rfl)
        · exact Or.inr ⟨w, hw, rfl⟩
  have h0 := hfold qs [] List.Pairwise.nil
  unfold sortedUniqueIndices
  exact ⟨h0.1, by simpa using h0.2.1, fun q => by simpa using h0.2.2 q⟩

/-! ## 3. Exact Byte Match Between `multiproofBytes` and `suppliedPositions` -/

/-- Tree-consistency predicate for a list of `TreeOpening8`s against a Merkle node oracle `nodeVal`. -/
def OpeningsMatchTree (openings : List TreeOpening8)
    (nodeVal : Nat × Nat → Array U8 32#usize) : Prop :=
  ∀ op ∈ openings, ∀ d < 18,
    bytes ((op.siblings[d]?).getD zero) = (nodeVal (d, siblingIndex8 (op.position / 2 ^ d))).val.map sourceByte

private theorem lookupSiblingNode_eq_nodeVal
    (openings : List TreeOpening8) (nodeVal : Nat × Nat → Array U8 32#usize)
    (hcons : OpeningsMatchTree openings nodeVal)
    (depth x : Nat) (hd : depth < 18)
    (hcov : ∃ op ∈ openings, op.position / 2 ^ depth = x) :
    bytes (lookupSiblingNode openings depth (siblingIndex8 x)) =
      (nodeVal (depth, siblingIndex8 x)).val.map sourceByte := by
  unfold lookupSiblingNode
  cases hfind : openings.find? (fun op => siblingIndex8 (op.position / 2 ^ depth) == siblingIndex8 x) with
  | none =>
    obtain ⟨op, hop, hpos⟩ := hcov
    have hnone := List.find?_eq_none.mp hfind op hop
    simp [hpos] at hnone
  | some op =>
    have hop_mem : op ∈ openings := List.mem_of_find?_eq_some hfind
    have hop_pred := List.find?_some (p := fun (op : TreeOpening8) => siblingIndex8 (op.position / 2 ^ depth) == siblingIndex8 x) hfind
    have hEq : siblingIndex8 (op.position / 2 ^ depth) = siblingIndex8 x := by
      simpa using hop_pred
    rw [hcons op hop_mem depth hd, hEq]

private theorem multiproofLevelStep_eq_siblingStep
    (openings : List TreeOpening8) (nodeVal : Nat × Nat → Array U8 32#usize)
    (hcons : OpeningsMatchTree openings nodeVal)
    (depth : Nat) (hd : depth < 18) :
    ∀ L : List Nat, L.Pairwise (· < ·) →
      (∀ x ∈ L, ∃ op ∈ openings, op.position / 2 ^ depth = x) →
      (multiproofLevelStep openings depth L).1 =
        ((siblingStep L).1.flatMap fun s => (nodeVal (depth, s)).val.map sourceByte) ∧
      (multiproofLevelStep openings depth L).2 = (siblingStep L).2
  | [], _, _ => ⟨rfl, rfl⟩
  | [x], _, hcov => by
      refine ⟨?_, rfl⟩
      unfold multiproofLevelStep siblingStep
      simp only [List.flatMap_cons, List.flatMap_nil, List.append_nil, merkleSib_eq_siblingIndex8]
      exact lookupSiblingNode_eq_nodeVal openings nodeVal hcons depth x hd (hcov x List.mem_cons_self)
  | x :: y :: rest, hpw, hcov => by
      have hxy : x < y := List.rel_of_pairwise_cons hpw List.mem_cons_self
      have hpw_yr : (y :: rest).Pairwise (· < ·) := (List.pairwise_cons.mp hpw).2
      have hpw_r : rest.Pairwise (· < ·) := (List.pairwise_cons.mp hpw_yr).2
      have hiff : (y = merkleSib x) ↔ (x % 2 = 0 ∧ y = x + 1) := by
        rw [merkleSib_eq_siblingIndex8]; unfold siblingIndex8
        by_cases he : x % 2 = 0 <;> simp [he] <;> omega
      unfold multiproofLevelStep siblingStep
      by_cases h : y = merkleSib x
      · have h' : x % 2 = 0 ∧ y = x + 1 := hiff.mp h
        simp only [if_pos h, if_pos h']
        have ih := multiproofLevelStep_eq_siblingStep openings nodeVal hcons depth hd rest hpw_r
          (fun z hz => hcov z (List.mem_cons_of_mem x (List.mem_cons_of_mem y hz)))
        exact ⟨ih.1, congrArg (x / 2 :: ·) ih.2⟩
      · have h' : ¬ (x % 2 = 0 ∧ y = x + 1) := fun hc => h (hiff.mpr hc)
        simp only [if_neg h, if_neg h']
        have ih := multiproofLevelStep_eq_siblingStep openings nodeVal hcons depth hd (y :: rest) hpw_yr
          (fun z hz => hcov z (List.mem_cons_of_mem x hz))
        simp only [List.flatMap_cons, merkleSib_eq_siblingIndex8]
        refine ⟨?_, congrArg (x / 2 :: ·) ih.2⟩
        rw [lookupSiblingNode_eq_nodeVal openings nodeVal hcons depth x hd (hcov x List.mem_cons_self), ih.1]

private theorem foldl_multiproof_eq_supplied
    (openings : List TreeOpening8) (nodeVal : Nat × Nat → Array U8 32#usize)
    (hcons : OpeningsMatchTree openings nodeVal) :
    ∀ (rem depth : Nat) (acc : Bytes) (L : List Nat),
      depth + rem ≤ 18 → L.Pairwise (· < ·) →
      (∀ x ∈ L, ∃ op ∈ openings, op.position / 2 ^ depth = x) →
      (((List.range rem).map (· + depth)).foldl
        (fun (a : Bytes × List Nat) d =>
          let (em, nxt) := multiproofLevelStep openings d a.2
          (a.1 ++ em, nxt))
        (acc, L)).1 =
      acc ++ (suppliedPositionsFrom depth rem L).flatMap (fun dp => (nodeVal dp).val.map sourceByte)
  | 0, _, acc, _, _, _, _ => by simp [suppliedPositionsFrom]
  | rem + 1, depth, acc, L, hle, hpw, hcov => by
      have hrange : (List.range (rem + 1)).map (· + depth) =
          depth :: (List.range rem).map (· + (depth + 1)) := by
        rw [List.range_succ_eq_map, List.map_cons, List.map_map]
        simp only [Nat.zero_add, List.cons.injEq, true_and]
        apply List.map_congr_left
        intro i _; simp only [Function.comp_apply]; omega
      rw [hrange, List.foldl_cons]
      have hstep := multiproofLevelStep_eq_siblingStep openings nodeVal hcons depth (by omega) L hpw hcov
      dsimp only
      rw [hstep.1, hstep.2]
      have hcov2 : ∀ p ∈ (siblingStep L).2, ∃ op ∈ openings, op.position / 2 ^ (depth + 1) = p := by
        intro p hp
        obtain ⟨x, hx, rfl⟩ := (siblingStep_next_mem L p).mp hp
        obtain ⟨op, hop, hpos⟩ := hcov x hx
        exact ⟨op, hop, by rw [Nat.pow_succ, ← Nat.div_div_eq_div_mul, hpos]⟩
      rw [foldl_multiproof_eq_supplied openings nodeVal hcons rem (depth + 1)
        (acc ++ ((siblingStep L).1.flatMap fun s => (nodeVal (depth, s)).val.map sourceByte))
        (siblingStep L).2 (by omega) (siblingStep_next_pairwise L hpw) hcov2]
      conv_rhs => unfold suppliedPositionsFrom
      simp [List.flatMap_append, List.flatMap_map, List.append_assoc]

theorem multiproofBytes_eq_suppliedPositions_bytes
    (openings : List TreeOpening8) (nodeVal : Nat × Nat → Array U8 32#usize)
    (hcons : OpeningsMatchTree openings nodeVal)
    (B : List Nat) (hpw : B.Pairwise (· < ·))
    (hcov : ∀ x ∈ B, ∃ op ∈ openings, op.position = x) :
    multiproofBytes openings B =
      (suppliedPositions 18 B).flatMap (fun dp => (nodeVal dp).val.map sourceByte) := by
  have hmap : (List.range 18).map (· + 0) = List.range 18 := by
    simp
  have h := foldl_multiproof_eq_supplied openings nodeVal hcons 18 0 [] B (by omega) hpw
    (by intro x hx; obtain ⟨op, hop, hpos⟩ := hcov x hx; exact ⟨op, hop, by simpa using hpos⟩)
  rw [hmap] at h
  simpa [multiproofBytes, suppliedPositions] using h

theorem multiproofBytes_length_eq
    (openings : List TreeOpening8) (nodeVal : Nat × Nat → Array U8 32#usize)
    (hcons : OpeningsMatchTree openings nodeVal)
    (B : List Nat) (hpw : B.Pairwise (· < ·))
    (hcov : ∀ x ∈ B, ∃ op ∈ openings, op.position = x) :
    (multiproofBytes openings B).length = 32 * (suppliedPositions 18 B).length := by
  rw [multiproofBytes_eq_suppliedPositions_bytes openings nodeVal hcons B hpw hcov, List.length_flatMap]
  have h32 : ∀ dp : Nat × Nat, ((nodeVal dp).val.map sourceByte).length = 32 := fun dp => by
    rw [List.length_map]; simpa using (nodeVal dp).property
  simp only [h32, List.map_const', List.sum_replicate, smul_eq_mul, Nat.mul_comm]

/-! ## 4. Honest Compact Publication Shape & Full `hslots` / `hplen` / `parse_shape` Discharge -/

/-- Structural well-formedness of a Stage-8 `Publication` matching an honest non-refused core run
with three Merkle trees `nodeVal 0, 1, 2` (C1, C2, folded). -/
structure HonestCompactPub (pub : Publication) (nodeVal : Nat → Nat × Nat → Array U8 32#usize) : Prop where
  highZero : SemanticRowsHighZero pub.records
  r27_len : (recordPayload pub.records 27).length = 29 * 32
  r28_len : (recordPayload pub.records 28).length = 32
  r29_len : (recordPayload pub.records 29).length = 224
  r30_len : (recordPayload pub.records 30).length = 256
  r31_len : (recordPayload pub.records 31).length = 2048
  q_len : pub.queries.length = 22
  q_lt : ∀ q ∈ pub.queries, q < 2 ^ 18
  ops_len : pub.openings.length = 22
  ops_c1_len : ∀ op ∈ pub.openings, op.c1.leaf.payload.length = 480
  ops_c2_len : ∀ op ∈ pub.openings, op.c2.leaf.payload.length = 128
  ops_f_len : ∀ op ∈ pub.openings, op.folded.leaf.payload.length = 128
  ops_pos : ∀ (i : Nat) (ho : i < pub.openings.length) (hq : i < pub.queries.length),
    (pub.openings[i]'ho).c1.position = pub.queries[i]'hq ∧
    (pub.openings[i]'ho).c2.position = pub.queries[i]'hq ∧
    (pub.openings[i]'ho).folded.position = (pub.queries[i]'hq) / 4
  tree_c1 : OpeningsMatchTree (pub.openings.map QueryOpening8.c1) (nodeVal 0)
  tree_c2 : OpeningsMatchTree (pub.openings.map QueryOpening8.c2) (nodeVal 1)
  tree_f : OpeningsMatchTree (pub.openings.map QueryOpening8.folded) (nodeVal 2)

private theorem compactValuesBytes_len (bs : Bytes) (h : bs.length = 29 * 32) :
    (compactValuesBytes bs).length = 29 * 16 := by
  unfold compactValuesBytes
  rw [List.length_flatMap]
  have h1 : ∀ k ∈ List.range (bs.length / 32), ((bs.drop (32 * k)).take 16).length = 16 := by
    intro k hk
    have hk' : k < 29 := by rw [h] at hk; exact List.mem_range.mp hk
    rw [List.length_take, List.length_drop, h]; omega
  rw [List.map_congr_left h1, List.map_const', List.sum_replicate, smul_eq_mul, h]
  decide

private theorem queryOpeningBytes_len (op : QueryOpening8)
    (h1 : op.c1.leaf.payload.length = 480)
    (h2 : op.c2.leaf.payload.length = 128)
    (h3 : op.folded.leaf.payload.length = 128) :
    (queryOpeningBytes op).length = 832 := by
  unfold queryOpeningBytes
  simp [h1, h2, h3, bytes]

private theorem openings_flatMap_len (pub : Publication) (nodeVal : Nat → Nat × Nat → Array U8 32#usize)
    (h : HonestCompactPub pub nodeVal) :
    (pub.openings.flatMap queryOpeningBytes).length = 18304 := by
  rw [List.length_flatMap]
  have hm : pub.openings.map (fun op => (queryOpeningBytes op).length) =
      pub.openings.map (fun _ => 832) := by
    apply List.map_congr_left
    intro op hop
    exact queryOpeningBytes_len op (h.ops_c1_len op hop) (h.ops_c2_len op hop) (h.ops_f_len op hop)
  rw [hm, List.map_const', List.sum_replicate, smul_eq_mul, h.ops_len]

private theorem slot_batch_cov (pub : Publication) (nodeVal : Nat → Nat × Nat → Array U8 32#usize)
    (h : HonestCompactPub pub nodeVal) (t b : Nat) (ht : t < 3) (hb : b < 2) :
    let batch := if b = 0 then pub.queries.take 10 else pub.queries.drop 10
    let ops := if t = 0 then pub.openings.map QueryOpening8.c1
               else if t = 1 then pub.openings.map QueryOpening8.c2
               else pub.openings.map QueryOpening8.folded
    let B := sortedUniqueIndices batch (t == 2)
    B.Pairwise (· < ·) ∧
    (suppliedPositions 18 B).length ≤ compactSlotNodes (3 * b + t) ∧
    (∀ x ∈ B, ∃ op ∈ ops, op.position = x) ∧
    (multiproofBytes ops B).length ≤ 32 * compactSlotNodes (3 * b + t) ∧
    (paddedNodeSlot ops B (compactSlotNodes (3 * b + t))).length = 32 * compactSlotNodes (3 * b + t) := by
  intro batch ops B
  have ⟨hpw, hlen, hmem⟩ := sortedUniqueIndices_props batch (t == 2)
  have hbatch_len : batch.length = if b = 0 then 10 else 12 := by
    dsimp [batch]; split_ifs <;> simp [h.q_len]
  have hBlen : B.length ≤ if b = 0 then 10 else 12 := by
    change (sortedUniqueIndices batch (t == 2)).length ≤ _
    omega
  have hbatch_ne : batch ≠ [] := by
    intro heq; rw [heq] at hbatch_len; split_ifs at hbatch_len
  have hB_ne : B ≠ [] := by
    obtain ⟨u, hu⟩ := List.exists_mem_of_ne_nil batch hbatch_ne
    intro heq
    have hin : (if (t == 2) then u / 4 else u) ∈ B := (hmem _).mpr ⟨u, hu, rfl⟩
    rw [heq] at hin; simp at hin
  have hB_lt : ∀ x ∈ B, x < if (t == 2) then 2 ^ 16 else 2 ^ 18 := by
    intro x hx
    obtain ⟨u, hu, rfl⟩ := (hmem x).mp hx
    have hu_mem : u ∈ pub.queries := by
      dsimp [batch] at hu; split_ifs at hu
      · exact List.mem_of_mem_take hu
      · exact List.mem_of_mem_drop hu
    have hult := h.q_lt u hu_mem
    cases hd : (t == 2) <;> simp <;> omega
  have hcount : (suppliedPositions 18 B).length ≤ compactSlotNodes (3 * b + t) := by
    rw [suppliedPositions_len_eq_binTotalCount 18 B hpw]
    have hcases : (b = 0 ∨ b = 1) ∧ (t = 0 ∨ t = 1 ∨ t = 2) := by omega
    rcases hcases with ⟨rfl | rfl, rfl | rfl | rfl⟩
    · exact binTotalCount_le_slot B false 10 146 hpw hB_ne (by simpa using hBlen) hB_lt (Or.inl ⟨rfl, rfl, rfl⟩)
    · exact binTotalCount_le_slot B false 10 146 hpw hB_ne (by simpa using hBlen) hB_lt (Or.inl ⟨rfl, rfl, rfl⟩)
    · exact binTotalCount_le_slot B true 10 128 hpw hB_ne (by simpa using hBlen) hB_lt (Or.inr (Or.inr (Or.inl ⟨rfl, rfl, rfl⟩)))
    · exact binTotalCount_le_slot B false 12 172 hpw hB_ne (by simpa using hBlen) hB_lt (Or.inr (Or.inl ⟨rfl, rfl, rfl⟩))
    · exact binTotalCount_le_slot B false 12 172 hpw hB_ne (by simpa using hBlen) hB_lt (Or.inr (Or.inl ⟨rfl, rfl, rfl⟩))
    · exact binTotalCount_le_slot B true 12 150 hpw hB_ne (by simpa using hBlen) hB_lt (Or.inr (Or.inr (Or.inr ⟨rfl, rfl, rfl⟩)))
  have hcov : ∀ x ∈ B, ∃ op ∈ ops, op.position = x := by
    intro x hx
    obtain ⟨u, hu, rfl⟩ := (hmem x).mp hx
    have hu_mem : u ∈ pub.queries := by
      dsimp [batch] at hu; split_ifs at hu
      · exact List.mem_of_mem_take hu
      · exact List.mem_of_mem_drop hu
    obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp hu_mem
    have hi_op : i < pub.openings.length := by rw [h.ops_len, ← h.q_len]; exact hi
    have hpos_i := h.ops_pos i hi_op hi
    have hop_mem : pub.openings[i]'hi_op ∈ pub.openings := List.getElem_mem hi_op
    have ht_cases : t = 0 ∨ t = 1 ∨ t = 2 := by omega
    rcases ht_cases with rfl | rfl | rfl
    · refine ⟨(pub.openings[i]'hi_op).c1, List.mem_map_of_mem hop_mem, ?_⟩
      simpa using hpos_i.1
    · refine ⟨(pub.openings[i]'hi_op).c2, List.mem_map_of_mem hop_mem, ?_⟩
      simpa using hpos_i.2.1
    · refine ⟨(pub.openings[i]'hi_op).folded, List.mem_map_of_mem hop_mem, ?_⟩
      simpa using hpos_i.2.2
  have htree : OpeningsMatchTree ops (nodeVal t) := by
    have ht_cases : t = 0 ∨ t = 1 ∨ t = 2 := by omega
    rcases ht_cases with rfl | rfl | rfl
    · exact h.tree_c1
    · exact h.tree_c2
    · exact h.tree_f
  have hmplen : (multiproofBytes ops B).length ≤ 32 * compactSlotNodes (3 * b + t) := by
    rw [multiproofBytes_length_eq ops (nodeVal t) htree B hpw hcov]; omega
  have hpadlen : (paddedNodeSlot ops B (compactSlotNodes (3 * b + t))).length =
      32 * compactSlotNodes (3 * b + t) := by
    unfold paddedNodeSlot; rw [List.length_append, List.length_replicate]; omega
  exact ⟨hpw, hcount, hcov, hmplen, hpadlen⟩

/-- Front + openings prefix length of `compactProofBytesOfPublication pub` is exactly `28,359` bytes. -/
private theorem compact_front_len (pub : Publication) (nodeVal : Nat → Nat × Nat → Array U8 32#usize)
    (h : HonestCompactPub pub nodeVal) :
    (compactMagicBytes ++ compactVariantBytes ++
      compactSemanticBytes pub.roots.1 pub.roots.2.1 pub.records ++
      compactValuesBytes (recordPayload pub.records 27) ++
      recordPayload pub.records 28 ++ recordPayload pub.records 29 ++
      recordPayload pub.records 30 ++ recordPayload pub.records 31 ++
      pub.openings.flatMap queryOpeningBytes).length = 28359 := by
  simp only [List.length_append, compactMagicBytes, compactVariantBytes,
    compactSemanticBytes_length _ _ _ h.highZero,
    compactValuesBytes_len _ h.r27_len, h.r28_len, h.r29_len, h.r30_len, h.r31_len,
    openings_flatMap_len pub nodeVal h]
  decide

/-- **Discharges `hplen`**: any `HonestCompactPub` yields a `57,607`-byte compact proof vector. -/
theorem compactProofVec_length_eq_57607
    (pub : Publication) (nodeVal : Nat → Nat × Nat → Array U8 32#usize)
    (h : HonestCompactPub pub nodeVal) :
    (compactProofVecOfPublication pub).val.length = 57607 ∧
    (compactProofVecOfPublication pub).val = (compactProofBytesOfPublication pub).map byteToU8 := by
  have hs0 := (slot_batch_cov pub nodeVal h 0 0 (by omega) (by omega)).2.2.2.2
  have hs1 := (slot_batch_cov pub nodeVal h 1 0 (by omega) (by omega)).2.2.2.2
  have hs2 := (slot_batch_cov pub nodeVal h 2 0 (by omega) (by omega)).2.2.2.2
  have hs3 := (slot_batch_cov pub nodeVal h 0 1 (by omega) (by omega)).2.2.2.2
  have hs4 := (slot_batch_cov pub nodeVal h 1 1 (by omega) (by omega)).2.2.2.2
  have hs5 := (slot_batch_cov pub nodeVal h 2 1 (by omega) (by omega)).2.2.2.2
  have hfront := compact_front_len pub nodeVal h
  have hlen : (compactProofBytesOfPublication pub).length = 57607 := by
    unfold compactProofBytesOfPublication
    simp only [List.length_append] at hfront ⊢
    simp only [compactSlotNodes, Nat.reduceEqDiff, ↓reduceIte,
      show (0 == 2) = false from rfl,
      show (1 == 2) = false from rfl,
      show (2 == 2) = true from rfl] at hs0 hs1 hs2 hs3 hs4 hs5
    omega
  have hfit : ((compactProofBytesOfPublication pub).map byteToU8).length ≤ Usize.max := by
    rw [List.length_map, hlen]
    exact PlatformWord.le_usize_max_of_lt_2_32 (by decide)
  unfold compactProofVecOfPublication
  rw [dif_pos hfit]
  exact ⟨by rw [alloc.vec.Vec.from_val, List.length_map, hlen], alloc.vec.Vec.from_val _ _⟩

private theorem wp_to_ok_p {α : Type _} {m : Result α} {p : α → Prop}
    (h : m ⦃ p ⦄) : ∃ v, m = ok v ∧ p v := by
  cases m with
  | ret v => exact ⟨v, rfl, (Aeneas.Std.WP.spec_ok v).mp h⟩
  | div => exact (Aeneas.Std.WP.spec_div.mp h).elim
  | vis e k => exact ((Aeneas.Std.WP.spec_vis e k).mp h).elim

private theorem slice_index_usize_p {α : Type} (s : Slice α) (k : Usize)
    (hk : k.val < s.val.length) :
    Slice.index_usize s k = ok (s.val[k.val]'hk) := by
  unfold Slice.index_usize
  simp [hk]

private theorem list_map_slice {α β : Type} (f : α → β) (l : List α) (i j : Nat) :
    (l.map f).slice i j = (l.slice i j).map f := by
  simp [List.slice, List.map_take, List.map_drop]

private theorem slice_ext {α : Type} {a b : Slice α} (h : a.val = b.val) : a = b :=
  Slice.ext a b h

private theorem slice_ne_u8_tp (s t : Slice U8) :
    core.cmp.PartialEq.ne.trait_default (Slice.Insts.CoreCmpPartialEqSlice core.cmp.PartialEqU8) s t =
      ok (decide (s.val ≠ t.val)) := by
  have hs := core.slice.cmp.PartialEqSlice.eq_homo_spec core.cmp.PartialEqU8 s t (by intro x y; simp)
  have hn := core.cmp.PartialEq.ne.trait_default.spec
    (Slice.Insts.CoreCmpPartialEqSlice core.cmp.PartialEqU8) s t hs
  cases he : core.cmp.PartialEq.ne.trait_default (Slice.Insts.CoreCmpPartialEqSlice core.cmp.PartialEqU8) s t with
  | ret b =>
    simp only [he] at hn
    congr 1
    have hneq : (s ≠ t) ↔ (s.val ≠ t.val) :=
      not_congr ⟨fun e => by rw [e], fun e => slice_ext e⟩
    cases b <;> simp_all
  | vis _ _ => simp [he] at hn
  | div => simp [he] at hn

private theorem parse_shape_ok_of_prefix
    (ps : Slice U8) (rest : List U8)
    (hps_len : ps.val.length = 57607)
    (hproof_bs : ps.val = compact.MAGIC.val ++ ([2#u8, 0#u8, 0#u8, 0#u8, 0#u8, 0#u8, 0#u8, 0#u8] ++ rest)) :
    verifier.candidate.parse_shape ps = ok (.Ok transport.Variant.S2) := by
  obtain ⟨pb, hpb_ok, hpb_val⟩ := compact_proof_bytes_eq_57607
  have hmagic_val : compact.MAGIC.val = [82#u8, 49#u8, 80#u8, 51#u8, 67#u8, 66#u8, 49#u8, 56#u8] := by
    simp [compact.MAGIC]
  have hmlen : compact.MAGIC.val.length = 8 := by rw [hmagic_val]; rfl
  unfold verifier.candidate.parse_shape
  rw [hpb_ok, bind_ok]
  have hlen_eq : Slice.len ps = pb := by
    apply UScalar.eq_of_val_eq
    simp [Slice.len, hps_len, hpb_val]
  rw [if_neg (by rw [hlen_eq]; simp)]
  let sm : Slice U8 := Slice.from compact.MAGIC.val (by rw [hmlen]; exact PlatformWord.le_usize_max_of_lt_2_32 (by decide))
  have htake8 : core.slice.index.Slice.index (core.slice.index.SliceIndexRangeToUsizeSlice U8)
      ps { «end» := 8#usize } = ok sm := by
    unfold core.slice.index.Slice.index core.slice.index.SliceIndexRangeToUsizeSlice
    dsimp only
    have hspec := core.slice.index.SliceIndexRangeToUsizeSlice.index.step_spec
      { «end» := 8#usize } ps (by simp [hps_len])
    obtain ⟨s', hs', hs'val⟩ := wp_to_ok_p hspec
    rw [hs']; apply congrArg ok; apply slice_ext
    rw [hs'val.1, Slice.from_val, hproof_bs]
    simp [List.slice, hmlen]
  rw [htake8, bind_ok]
  have hsm_eq : sm = Array.to_slice compact.MAGIC := slice_ext (by simp [sm, Array.to_slice])
  simp only [lift, bind_ok]
  have hne_magic : core.cmp.impls.PartialEqShared.ne
      (Slice.Insts.CoreCmpPartialEqSlice core.cmp.PartialEqU8) sm (Array.to_slice compact.MAGIC) = ok false := by
    unfold core.cmp.impls.PartialEqShared.ne
    change core.cmp.PartialEq.ne.trait_default (Slice.Insts.CoreCmpPartialEqSlice core.cmp.PartialEqU8) sm (Array.to_slice compact.MAGIC) = ok false
    rw [slice_ne_u8_tp, hsm_eq]; simp
  rw [hne_magic, bind_ok, if_neg (by decide)]
  have hidx8 : Slice.index_usize ps 8#usize = ok 2#u8 := by
    have hlt8 : (8#usize : Usize).val < ps.val.length := by simp [hps_len]
    rw [slice_index_usize_p ps 8#usize hlt8]
    apply congrArg ok
    have h8 : (8#usize : Usize).val = 8 := by simp
    simp only [hproof_bs, h8]
    simp [List.getElem_append_right (by omega : compact.MAGIC.val.length ≤ 8), hmlen]
  rw [hidx8, bind_ok]
  have htag : transport.Variant.tag transport.Variant.S2 = ok 2#u8 := by
    unfold transport.Variant.tag; rfl
  rw [htag, bind_ok, if_neg (by decide)]
  have hzeros7 : (Array.repeat 7#usize 0#u8).val = [0#u8, 0#u8, 0#u8, 0#u8, 0#u8, 0#u8, 0#u8] := by
    simp [Array.repeat_val]
  let sz : Slice U8 := Slice.from (Array.repeat 7#usize 0#u8).val
    (by rw [hzeros7]; exact PlatformWord.le_usize_max_of_lt_2_32 (by decide))
  have htake9_16 : core.slice.index.Slice.index (core.slice.index.SliceIndexRangeUsizeSlice U8)
      ps { start := 9#usize, «end» := 16#usize } = ok sz := by
    unfold core.slice.index.Slice.index core.slice.index.SliceIndexRangeUsizeSlice
    dsimp only
    have hspec := core.slice.index.SliceIndexRangeUsizeSlice.index.step_spec
      { start := 9#usize, «end» := 16#usize } ps (by simp) (by simp [hps_len])
    obtain ⟨s', hs', hs'val⟩ := wp_to_ok_p hspec
    rw [hs']; apply congrArg ok; apply slice_ext
    rw [hs'val.1, Slice.from_val, hzeros7, hproof_bs]
    simp only [List.slice, show (9#usize : Usize).val = 9 by simp,
      show (16#usize : Usize).val = 16 by simp]
    rw [List.drop_append, List.drop_eq_nil_of_le (by omega), List.nil_append, hmlen]
    simp
  rw [htake9_16, bind_ok]
  have hfull : core.array.Array.index (core.ops.index.IndexSlice
      (core.slice.index.SliceIndexRangeFullSlice U8)) (Array.repeat 7#usize 0#u8) () = ok sz := by
    unfold core.array.Array.index core.ops.index.IndexSlice core.slice.index.SliceIndexRangeFullSlice
    dsimp only
    unfold core.slice.index.SliceIndexRangeFullSlice.index
    apply congrArg ok
    apply slice_ext
    simp [Array.to_slice, sz]
  rw [hfull, bind_ok]
  have hne_pad : core.cmp.PartialEq.ne.trait_default
      (Slice.Insts.CoreCmpPartialEqSlice core.cmp.PartialEqU8) sz sz = ok false := by
    rw [slice_ne_u8_tp]; simp
  rw [hne_pad, bind_ok, if_neg (by decide)]

/-- **Discharges `parse_shape` (Stage 1 of `hvecs`)**: emitted `verifier.candidate.parse_shape`
unconditionally returns `ok (.Ok .S2)` on any `HonestCompactPub` compact proof. -/
theorem compactProof_parse_shape_ok
    (pub : Publication) (nodeVal : Nat → Nat × Nat → Array U8 32#usize)
    (h : HonestCompactPub pub nodeVal) :
    verifier.candidate.parse_shape (alloc.vec.Vec.deref (compactProofVecOfPublication pub)) =
      ok (.Ok transport.Variant.S2) := by
  obtain ⟨hlen, hval⟩ := compactProofVec_length_eq_57607 pub nodeVal h
  have hmagic_val : compact.MAGIC.val = [82#u8, 49#u8, 80#u8, 51#u8, 67#u8, 66#u8, 49#u8, 56#u8] := by
    simp [compact.MAGIC]
  have hmagic : compactMagicBytes.map byteToU8 = compact.MAGIC.val := by
    rw [hmagic_val]; decide
  have hvar : compactVariantBytes.map byteToU8 = [2#u8, 0#u8, 0#u8, 0#u8, 0#u8, 0#u8, 0#u8, 0#u8] := by decide
  have hdrop16 : ∀ (x : Bytes),
      (compactMagicBytes ++ (compactVariantBytes ++ x)).drop 16 = x := by
    intro x
    rw [List.drop_append, List.drop_eq_nil_of_le (by decide), List.nil_append,
      show compactMagicBytes.length = 8 from rfl,
      List.drop_append, List.drop_eq_nil_of_le (by decide), List.nil_append,
      show compactVariantBytes.length = 8 from rfl]
    simp
  have hsplit : (alloc.vec.Vec.deref (compactProofVecOfPublication pub)).val =
      compact.MAGIC.val ++ ([2#u8, 0#u8, 0#u8, 0#u8, 0#u8, 0#u8, 0#u8, 0#u8] ++
        ((compactProofBytesOfPublication pub).drop 16).map byteToU8) := by
    have hbody : compactProofBytesOfPublication pub =
        compactMagicBytes ++ (compactVariantBytes ++ (compactProofBytesOfPublication pub).drop 16) := by
      unfold compactProofBytesOfPublication
      simp only [List.append_assoc]
      rw [hdrop16]
    simp only [alloc.vec.Vec.deref, Slice.from_val, hval]
    conv_lhs => rw [hbody]
    simp only [List.map_append, hmagic, hvar]
  exact parse_shape_ok_of_prefix (alloc.vec.Vec.deref (compactProofVecOfPublication pub)) _
    (by simp [alloc.vec.Vec.deref, hlen]) hsplit

/-- Helper: exact slice of `a ++ b ++ c` at `[a.length, a.length + b.length)`. -/
private theorem list_slice_middle {α : Type} (a b c : List α) :
    (a ++ b ++ c).slice a.length (a.length + b.length) = b := by
  simp [List.slice, List.append_assoc, List.drop_append, List.take_append]

private theorem list_slice_chunk {α : Type} (a b : List α) (L : List (List α))
    (h32 : ∀ x ∈ L, x.length = 32) (k : Nat) (hk : k < L.length) :
    (L.flatMap id ++ b).slice (32 * k) (32 * k + 32) = L[k]'hk := by
  induction L generalizing k with
  | nil => simp at hk
  | cons x rest ih =>
    have hx : x.length = 32 := h32 x List.mem_cons_self
    cases k with
    | zero =>
      simp [List.slice, List.flatMap_cons, hx]
    | succ k' =>
      have hk' : k' < rest.length := by simpa using hk
      have hdrop : (x ++ rest.flatMap id ++ b).drop (32 * (k' + 1)) =
          (rest.flatMap id ++ b).drop (32 * k') := by
        rw [List.append_assoc, List.drop_append,
          List.drop_eq_nil_of_le (by rw [hx]; omega), List.nil_append, hx,
          show 32 * (k' + 1) - 32 = 32 * k' by omega]
      simp only [List.slice, List.flatMap_cons, id_eq, List.getElem_cons_succ]
      rw [show 32 * (k' + 1) + 32 - 32 * (k' + 1) = 32 by omega, hdrop]
      have ih' := ih (fun y hy => h32 y (List.mem_cons_of_mem x hy)) k' hk'
      simpa [List.slice, show 32 * k' + 32 - 32 * k' = 32 by omega] using ih'

private theorem map_byteToU8_flatMap_nodeVal (nv : Nat × Nat → Array U8 32#usize) (P : List (Nat × Nat)) :
    (P.flatMap (fun dp => (nv dp).val.map sourceByte)).map byteToU8 =
      (P.map (fun dp => (nv dp).val)).flatMap id := by
  rw [List.map_flatMap, List.flatMap_map]
  congr 1; funext dp
  rw [List.map_map, show byteToU8 ∘ sourceByte = id from funext byteToU8_sourceByte, List.map_id]; rfl

private theorem padded_slot_slice_eq (nv : Nat × Nat → Array U8 32#usize)
    (P : List (Nat × Nat)) (pad : List U8) (k : Nat) (hk : k < P.length) :
    ((P.flatMap (fun dp => (nv dp).val.map sourceByte)).map byteToU8 ++ pad).slice (32 * k) (32 * k + 32) =
      (nv (P[k]'hk)).val := by
  rw [map_byteToU8_flatMap_nodeVal]
  have hchunk := list_slice_chunk [] pad (P.map (fun dp => (nv dp).val))
    (fun x hx => by obtain ⟨dp, _, rfl⟩ := List.mem_map.mp hx; simpa using (nv dp).property)
    k (by simp [hk])
  simpa [List.getElem_map] using hchunk

private theorem slice_six_slots {α : Type} (F S0 S1 S2 S3 S4 S5 : List α)
    (hF : F.length = 28359) (h0 : S0.length = 4672) (h1 : S1.length = 4672)
    (h2 : S2.length = 4096) (h3 : S3.length = 5504) (h4 : S4.length = 5504) (h5 : S5.length = 4800)
    (b t : Nat) (hb : b < 2) (ht : t < 3) :
    (F ++ S0 ++ S1 ++ S2 ++ S3 ++ S4 ++ S5).slice (compactSlotOff (3 * b + t)) (compactSlotOff (3 * b + t + 1)) =
      if b = 0 then (if t = 0 then S0 else if t = 1 then S1 else S2)
      else (if t = 0 then S3 else if t = 1 then S4 else S5) := by
  have hcases : (b = 0 ∨ b = 1) ∧ (t = 0 ∨ t = 1 ∨ t = 2) := by omega
  rcases hcases with ⟨rfl | rfl, rfl | rfl | rfl⟩
  · have := list_slice_middle F S0 (S1 ++ S2 ++ S3 ++ S4 ++ S5)
    simpa [compactSlotOff, hF, h0, List.append_assoc] using this
  · have := list_slice_middle (F ++ S0) S1 (S2 ++ S3 ++ S4 ++ S5)
    simpa [compactSlotOff, hF, h0, h1, List.append_assoc] using this
  · have := list_slice_middle (F ++ S0 ++ S1) S2 (S3 ++ S4 ++ S5)
    simpa [compactSlotOff, hF, h0, h1, h2, List.append_assoc] using this
  · have := list_slice_middle (F ++ S0 ++ S1 ++ S2) S3 (S4 ++ S5)
    simpa [compactSlotOff, hF, h0, h1, h2, h3, List.append_assoc] using this
  · have := list_slice_middle (F ++ S0 ++ S1 ++ S2 ++ S3) S4 S5
    simpa [compactSlotOff, hF, h0, h1, h2, h3, h4, List.append_assoc] using this
  · have := list_slice_middle (F ++ S0 ++ S1 ++ S2 ++ S3 ++ S4) S5 []
    simpa [compactSlotOff, hF, h0, h1, h2, h3, h4, h5, List.append_assoc] using this

/-- **Discharges `hqbound` and `hslots` COMPLETELY** on any `HonestCompactPub` compact proof
whenever `p.queries.val.map UScalar.val = modelPub.queries`. -/
theorem compactProof_hqbound_and_hslots
    (modelPub : Publication) (nodeVal : Nat → Nat × Nat → Array U8 32#usize)
    (h : HonestCompactPub modelPub nodeVal)
    (p : verifier.Prepared)
    (hq_eq : p.queries.val.map UScalar.val = modelPub.queries) :
    (∀ u ∈ p.queries.val, u.val < 2 ^ 18) ∧
    (∀ (t : Nat) (_ : t < 3) (b : Nat) (_ : b < 2) (B : List Nat),
      B.Pairwise (· < ·) →
      (∀ q, q ∈ B ↔ ∃ u ∈ p.queries.val.slice (if b = 0 then 0 else 10) (if b = 0 then 10 else 22),
        q = if t = 2 then u.val / 4 else u.val) →
      (suppliedPositions 18 B).length ≤ compactSlotNodes (3 * b + t) ∧
      SlotMatchesTree (alloc.vec.Vec.deref (compactProofVecOfPublication modelPub))
        (3 * b + t) (suppliedPositions 18 B) (nodeVal t)) := by
  refine ⟨?_, ?_⟩
  · intro u hu
    exact h.q_lt u.val (hq_eq ▸ List.mem_map_of_mem hu)
  · intro t ht b hb B hpw hmemB
    set batch := if b = 0 then modelPub.queries.take 10 else modelPub.queries.drop 10
    set ops := if t = 0 then modelPub.openings.map QueryOpening8.c1
               else if t = 1 then modelPub.openings.map QueryOpening8.c2
               else modelPub.openings.map QueryOpening8.folded
    have hslice_map : (p.queries.val.slice (if b = 0 then 0 else 10) (if b = 0 then 10 else 22)).map UScalar.val = batch := by
      have hplen22 : p.queries.val.length = 22 := by
        have := congrArg List.length hq_eq; rwa [List.length_map, h.q_len] at this
      dsimp [batch]
      rw [← hq_eq]
      by_cases hb0 : b = 0
      · simp [hb0, List.slice, List.map_take]
      · simp [hb0, List.slice, List.map_drop, List.map_take, hplen22]
    have hB_eq : B = sortedUniqueIndices batch (t == 2) := by
      have ⟨hpw_su, _, hmem_su⟩ := sortedUniqueIndices_props batch (t == 2)
      apply pairwise_lt_eq_of_mem_iff B _ hpw hpw_su
      intro q
      rw [hmemB q, hmem_su q, ← hslice_map]
      constructor
      · rintro ⟨u, hu, rfl⟩
        refine ⟨u.val, List.mem_map_of_mem hu, ?_⟩
        by_cases ht2 : t = 2 <;> simp [ht2]
      · rintro ⟨v, hv, rfl⟩
        obtain ⟨u, hu, rfl⟩ := List.mem_map.mp hv
        refine ⟨u, hu, ?_⟩
        by_cases ht2 : t = 2 <;> simp [ht2]
    subst hB_eq
    have ⟨hpw_su, hcount, hcov, hmplen, hpadlen⟩ := slot_batch_cov modelPub nodeVal h t b ht hb
    refine ⟨hcount, ?_⟩
    -- SlotMatchesTree
    intro k hk
    obtain ⟨_, hvec_val⟩ := compactProofVec_length_eq_57607 modelPub nodeVal h
    have hfront := compact_front_len modelPub nodeVal h
    have hs0 := (slot_batch_cov modelPub nodeVal h 0 0 (by omega) (by omega)).2.2.2.2
    have hs1 := (slot_batch_cov modelPub nodeVal h 1 0 (by omega) (by omega)).2.2.2.2
    have hs2 := (slot_batch_cov modelPub nodeVal h 2 0 (by omega) (by omega)).2.2.2.2
    have hs3 := (slot_batch_cov modelPub nodeVal h 0 1 (by omega) (by omega)).2.2.2.2
    have hs4 := (slot_batch_cov modelPub nodeVal h 1 1 (by omega) (by omega)).2.2.2.2
    have hs5 := (slot_batch_cov modelPub nodeVal h 2 1 (by omega) (by omega)).2.2.2.2
    simp only [compactSlotNodes, Nat.reduceEqDiff, ↓reduceIte,
      show (0 == 2) = false from rfl,
      show (1 == 2) = false from rfl,
      show (2 == 2) = true from rfl] at hs0 hs1 hs2 hs3 hs4 hs5
    -- Extract the exact paddedNodeSlot bytes for slot `s = 3 * b + t`
    have hslot_slice :
        ((alloc.vec.Vec.deref (compactProofVecOfPublication modelPub)).val.slice
          (compactSlotOff (3 * b + t)) (compactSlotOff (3 * b + t + 1))) =
        (paddedNodeSlot ops (sortedUniqueIndices batch (t == 2)) (compactSlotNodes (3 * b + t))).map byteToU8 := by
      simp only [alloc.vec.Vec.deref, Slice.from_val, hvec_val]
      rw [list_map_slice]
      apply congrArg (List.map byteToU8)
      set F := compactMagicBytes ++ compactVariantBytes ++
        compactSemanticBytes modelPub.roots.1 modelPub.roots.2.1 modelPub.records ++
        compactValuesBytes (recordPayload modelPub.records 27) ++
        recordPayload modelPub.records 28 ++ recordPayload modelPub.records 29 ++
        recordPayload modelPub.records 30 ++ recordPayload modelPub.records 31 ++
        modelPub.openings.flatMap queryOpeningBytes
      set S0 := paddedNodeSlot (modelPub.openings.map QueryOpening8.c1) (sortedUniqueIndices (modelPub.queries.take 10) false) 146
      set S1 := paddedNodeSlot (modelPub.openings.map QueryOpening8.c2) (sortedUniqueIndices (modelPub.queries.take 10) false) 146
      set S2 := paddedNodeSlot (modelPub.openings.map QueryOpening8.folded) (sortedUniqueIndices (modelPub.queries.take 10) true) 128
      set S3 := paddedNodeSlot (modelPub.openings.map QueryOpening8.c1) (sortedUniqueIndices (modelPub.queries.drop 10) false) 172
      set S4 := paddedNodeSlot (modelPub.openings.map QueryOpening8.c2) (sortedUniqueIndices (modelPub.queries.drop 10) false) 172
      set S5 := paddedNodeSlot (modelPub.openings.map QueryOpening8.folded) (sortedUniqueIndices (modelPub.queries.drop 10) true) 150
      have hbody : compactProofBytesOfPublication modelPub = F ++ S0 ++ S1 ++ S2 ++ S3 ++ S4 ++ S5 := by
        unfold compactProofBytesOfPublication; simp only [F, S0, S1, S2, S3, S4, S5, List.append_assoc]
      rw [hbody, slice_six_slots F S0 S1 S2 S3 S4 S5 hfront hs0 hs1 hs2 hs3 hs4 hs5 b t hb ht]
      have hcases : (b = 0 ∨ b = 1) ∧ (t = 0 ∨ t = 1 ∨ t = 2) := by omega
      rcases hcases with ⟨rfl | rfl, rfl | rfl | rfl⟩ <;> rfl
    rw [hslot_slice]
    have htree : OpeningsMatchTree ops (nodeVal t) := by
      have ht_cases : t = 0 ∨ t = 1 ∨ t = 2 := by omega
      rcases ht_cases with rfl | rfl | rfl
      · exact h.tree_c1
      · exact h.tree_c2
      · exact h.tree_f
    have hmp := multiproofBytes_eq_suppliedPositions_bytes ops (nodeVal t) htree
      (sortedUniqueIndices batch (t == 2)) hpw_su hcov
    unfold paddedNodeSlot
    rw [hmp, List.map_append]
    exact padded_slot_slice_eq (nodeVal t) _ _ k hk

/-! ## 5. Vector Lengths from `final_sumcheck_vectors` -/

private theorem loop0_len (s : Slice U8) :
    ∀ (rem : Nat) (f : alloc.vec.Vec aspis_core.field.wide_exact.WideExact) (j : Usize) (out : alloc.vec.Vec aspis_core.field.wide_exact.WideExact),
      j.val + rem = 64 → f.val.length = j.val →
      verifier.candidate.one_tx.final_sumcheck_vectors_loop0 s f j = ok out →
      out.val.length = 64
  | 0, f, j, out, hsum, hlen, h => by
      unfold verifier.candidate.one_tx.final_sumcheck_vectors_loop0 at h
      rw [loop.eq_1] at h
      unfold verifier.candidate.one_tx.final_sumcheck_vectors_loop0.body at h
      dsimp only at h
      have hge : ¬ j < 64#usize := by change ¬ j.val < 64; omega
      rw [if_neg hge, bind_ok] at h
      have heq := Result.ok_injective h; subst heq; omega
  | rem + 1, f, j, out, hsum, hlen, h => by
      unfold verifier.candidate.one_tx.final_sumcheck_vectors_loop0 at h
      rw [loop.eq_1] at h
      unfold verifier.candidate.one_tx.final_sumcheck_vectors_loop0.body at h
      dsimp only at h
      have hlt : j < 64#usize := by change j.val < 64; omega
      rw [if_pos hlt] at h
      obtain ⟨cf, hbody, hloop⟩ := I1.bind_returns _ _ _ h
      obtain ⟨we, _, hbody⟩ := I1.bind_returns _ _ _ hbody
      obtain ⟨f1, hf1, hbody⟩ := I1.bind_returns _ _ _ hbody
      simp only [lift, bind_ok] at hbody
      have hcf := Result.ok_injective hbody; subst hcf; dsimp only at hloop
      have hf1_len : f1.val.length = f.val.length + 1 := by
        have hpush := I2.vec_push_eq f f1 we hf1
        rw [hpush, List.length_append]; simp
      have hj1 : (Usize.wrapping_add j 1#usize).val = j.val + 1 := by
        rw [Usize.wrapping_add_val_eq]
        have hsz : 2 ^ 32 ≤ UScalar.size .Usize := by
          have := PlatformWord.uscalar_usize_max_ge
          simp only [UScalar.size_def, UScalar.max_def] at *; omega
        rw [show (1#usize : Usize).val = 1 from rfl, Nat.mod_eq_of_lt (by omega)]
      exact loop0_len s rem f1 (Usize.wrapping_add j 1#usize) out (by omega) (by omega) hloop

private theorem loop1_len (a : Array aspis_core.field.wide_exact.WideExact 2#usize)
    (dw : weights.Weights) (kp : Array aspis_core.field.wide_exact.WideExact 7#usize) :
    ∀ (rem : Nat) (rel : alloc.vec.Vec aspis_core.field.wide_exact.WideExact) (j : Usize) (out : alloc.vec.Vec aspis_core.field.wide_exact.WideExact),
      j.val + rem = 64 → rel.val.length = j.val →
      verifier.candidate.one_tx.final_sumcheck_vectors_loop1 a dw kp rel j = ok out →
      out.val.length = 64
  | 0, rel, j, out, hsum, hlen, h => by
      unfold verifier.candidate.one_tx.final_sumcheck_vectors_loop1 at h
      rw [loop.eq_1] at h
      unfold verifier.candidate.one_tx.final_sumcheck_vectors_loop1.body at h
      dsimp only at h
      have hge : ¬ j < 64#usize := by change ¬ j.val < 64; omega
      rw [if_neg hge, bind_ok] at h
      have heq := Result.ok_injective h; subst heq; omega
  | rem + 1, rel, j, out, hsum, hlen, h => by
      unfold verifier.candidate.one_tx.final_sumcheck_vectors_loop1 at h
      rw [loop.eq_1] at h
      unfold verifier.candidate.one_tx.final_sumcheck_vectors_loop1.body at h
      dsimp only at h
      have hlt : j < 64#usize := by change j.val < 64; omega
      rw [if_pos hlt] at h
      obtain ⟨cf, hbody, hloop⟩ := I1.bind_returns _ _ _ h
      obtain ⟨w, _, hbody⟩ := I1.bind_returns _ _ _ hbody
      obtain ⟨r1, hr1, hbody⟩ := I1.bind_returns _ _ _ hbody
      simp only [lift, bind_ok] at hbody
      have hcf := Result.ok_injective hbody; subst hcf; dsimp only at hloop
      have hr1_len : r1.val.length = rel.val.length + 1 := by
        have hpush := I2.vec_push_eq rel r1 w hr1
        rw [hpush, List.length_append]; simp
      have hj1 : (Usize.wrapping_add j 1#usize).val = j.val + 1 := by
        rw [Usize.wrapping_add_val_eq]
        have hsz : 2 ^ 32 ≤ UScalar.size .Usize := by
          have := PlatformWord.uscalar_usize_max_ge
          simp only [UScalar.size_def, UScalar.max_def] at *; omega
        rw [show (1#usize : Usize).val = 1 from rfl, Nat.mod_eq_of_lt (by omega)]
      exact loop1_len a dw kp rem r1 (Usize.wrapping_add j 1#usize) out (by omega) (by omega) hloop

/-- **Discharges `hf_len` and `hrel_len`**: whenever `final_sumcheck_vectors` returns
`ok (.Ok (p, claim, rhs2, f, relation, query))`, `f.val.length = 64` and `relation.val.length = 64`. -/
theorem final_sumcheck_vectors_f_rel_len
    {H : Type} (d : aspis_core.digest.Digest32 H)
    (pub : aspis_statement.pool_v1.pair_forest_semantic_terminal.r0.Public)
    (proof : Slice U8) (hash : H)
    (p : verifier.Prepared)
    (claim rhs2 : aspis_core.field.wide_exact.WideExact)
    (f relation : alloc.vec.Vec aspis_core.field.wide_exact.WideExact)
    (query : alloc.vec.Vec aspis_core.field.QM31)
    (hvecs : verifier.candidate.one_tx.final_sumcheck_vectors d pub proof hash =
      ok (.Ok (p, claim, rhs2, f, relation, query))) :
    f.val.length = 64 ∧ relation.val.length = 64 := by
  unfold verifier.candidate.one_tx.final_sumcheck_vectors at hvecs
  obtain ⟨r, _, hvecs⟩ := I1.bind_returns _ _ _ hvecs
  obtain ⟨cf, hcf, hvecs⟩ := I1.bind_returns _ _ _ hvecs
  rcases cf with _ | _; swap; · cases r <;> simp [core.result.Result.Insts.CoreOpsTry.branch] at hcf <;> subst hcf <;> simp [core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual] at hvecs
  obtain ⟨r1, _, hvecs⟩ := I1.bind_returns _ _ _ hvecs
  obtain ⟨cf1, hcf1, hvecs⟩ := I1.bind_returns _ _ _ hvecs
  rcases cf1 with _ | _; swap; · cases r1 <;> simp [core.result.Result.Insts.CoreOpsTry.branch] at hcf1 <;> subst hcf1 <;> simp [core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual] at hvecs
  obtain ⟨⟨r2, g1⟩, _, hvecs⟩ := I1.bind_returns _ _ _ hvecs
  obtain ⟨cf2, hcf2, hvecs⟩ := I1.bind_returns _ _ _ hvecs
  rcases cf2 with val | _; swap; · cases r2 <;> simp [core.result.Result.Insts.CoreOpsTry.branch] at hcf2 <;> subst hcf2 <;> simp [core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual] at hvecs
  obtain ⟨r3, _, hvecs⟩ := I1.bind_returns _ _ _ hvecs
  obtain ⟨cf3, hcf3, hvecs⟩ := I1.bind_returns _ _ _ hvecs
  rcases cf3 with val1 | _; swap; · cases r3 <;> simp [core.result.Result.Insts.CoreOpsTry.branch] at hcf3 <;> subst hcf3 <;> simp [core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual] at hvecs
  obtain ⟨i, _, hvecs⟩ := I1.bind_returns _ _ _ hvecs
  obtain ⟨i1, _, hvecs⟩ := I1.bind_returns _ _ _ hvecs
  obtain ⟨openings, _, hvecs⟩ := I1.bind_returns _ _ _ hvecs
  obtain ⟨r4, _, hvecs⟩ := I1.bind_returns _ _ _ hvecs
  obtain ⟨cf4, hcf4, hvecs⟩ := I1.bind_returns _ _ _ hvecs
  rcases cf4 with val2 | _; swap; · cases r4 <;> simp [core.result.Result.Insts.CoreOpsTry.branch] at hcf4 <;> subst hcf4 <;> simp [core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual] at hvecs
  obtain ⟨r5, _, hvecs⟩ := I1.bind_returns _ _ _ hvecs
  obtain ⟨cf5, hcf5, hvecs⟩ := I1.bind_returns _ _ _ hvecs
  rcases cf5 with v | _; swap; · cases r5 <;> simp [core.result.Result.Insts.CoreOpsTry.branch] at hcf5 <;> subst hcf5 <;> simp [core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual] at hvecs
  obtain ⟨we, _, hvecs⟩ := I1.bind_returns _ _ _ hvecs
  obtain ⟨r6, _, hvecs⟩ := I1.bind_returns _ _ _ hvecs
  obtain ⟨cf6, hcf6, hvecs⟩ := I1.bind_returns _ _ _ hvecs
  rcases cf6 with val3 | _; swap; · cases r6 <;> simp [core.result.Result.Insts.CoreOpsTry.branch] at hcf6 <;> subst hcf6 <;> simp [core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual] at hvecs
  obtain ⟨we1, _, hvecs⟩ := I1.bind_returns _ _ _ hvecs
  obtain ⟨r7, _, hvecs⟩ := I1.bind_returns _ _ _ hvecs
  obtain ⟨cf7, hcf7, hvecs⟩ := I1.bind_returns _ _ _ hvecs
  rcases cf7 with val4 | _; swap; · cases r7 <;> simp [core.result.Result.Insts.CoreOpsTry.branch] at hcf7 <;> subst hcf7 <;> simp [core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual] at hvecs
  obtain ⟨r8, _, hvecs⟩ := I1.bind_returns _ _ _ hvecs
  obtain ⟨cf8, hcf8, hvecs⟩ := I1.bind_returns _ _ _ hvecs
  rcases cf8 with val5 | _; swap; · cases r8 <;> simp [core.result.Result.Insts.CoreOpsTry.branch] at hcf8 <;> subst hcf8 <;> simp [core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual] at hvecs
  obtain ⟨kp, _, hvecs⟩ := I1.bind_returns _ _ _ hvecs
  obtain ⟨f1, hf1, hvecs⟩ := I1.bind_returns _ _ _ hvecs
  obtain ⟨rel1, hrel1, hvecs⟩ := I1.bind_returns _ _ _ hvecs
  obtain ⟨r9, _, hvecs⟩ := I1.bind_returns _ _ _ hvecs
  obtain ⟨cf9, hcf9, hvecs⟩ := I1.bind_returns _ _ _ hvecs
  rcases cf9 with val6 | _; swap; · cases r9 <;> simp [core.result.Result.Insts.CoreOpsTry.branch] at hcf9 <;> subst hcf9 <;> simp [core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual] at hvecs
  obtain ⟨r10, _, hvecs⟩ := I1.bind_returns _ _ _ hvecs
  obtain ⟨cf10, hcf10, hvecs⟩ := I1.bind_returns _ _ _ hvecs
  rcases cf10 with val7 | _; swap; · cases r10 <;> simp [core.result.Result.Insts.CoreOpsTry.branch] at hcf10 <;> subst hcf10 <;> simp [core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual] at hvecs
  obtain ⟨⟨a, val8⟩, _, hvecs⟩ := I1.bind_returns _ _ _ hvecs
  simp only [lift, bind_ok] at hvecs
  obtain ⟨s2, _, hvecs⟩ := I1.bind_returns _ _ _ hvecs
  have hok := core.result.Result.Ok.inj (Result.ok_injective hvecs)
  have hf_eq : f1 = f := congrArg (fun t => t.2.2.2.1) hok
  have hrel_eq : rel1 = relation := congrArg (fun t => t.2.2.2.2.1) hok
  subst hf_eq hrel_eq
  exact ⟨loop0_len v.final_message 64 _ 0#usize f1 (by simp) (by simp [alloc.vec.Vec.with_capacity]) hf1,
         loop1_len val.alpha val5 kp 64 _ 0#usize rel1 (by simp) (by simp [alloc.vec.Vec.with_capacity]) hrel1⟩

/-- **Combined (2c) Theorem (`emitted_one_tx_pack_of_honest_compact`)**:
For any honest compact publication `modelPub` consistent with Merkle trees `nodeVal 0..2`,
`hplen`, `hqbound`, `hslots`, `hf_len`, and `hrel_len` are ALL discharged automatically;
given `hvecs` with `p.queries = modelPub.queries` and canonical Stage-D inputs, emitted
`one_tx::pack` returns the exact 55,815-byte G32 wire! -/
theorem emitted_one_tx_pack_of_honest_compact
    {H : Type} (d : aspis_core.digest.Digest32 H)
    (hDigTotal : ∀ h parts, ∃ out, d.digest h parts = ok out)
    (hSort : StdSortUnstableU32) (hDedup : StdVecDedupU32)
    (pub : aspis_statement.pool_v1.pair_forest_semantic_terminal.r0.Public)
    (hash : H)
    (modelPub : Publication)
    (nodeVal : Nat → Nat × Nat → Array U8 32#usize)
    (hpub : HonestCompactPub modelPub nodeVal)
    (p : verifier.Prepared)
    (claim rhs2 : aspis_core.field.wide_exact.WideExact)
    (f relation : alloc.vec.Vec aspis_core.field.wide_exact.WideExact)
    (query : alloc.vec.Vec aspis_core.field.QM31)
    (hvecs : verifier.candidate.one_tx.final_sumcheck_vectors d pub
      (alloc.vec.Vec.deref (compactProofVecOfPublication modelPub)) hash =
      ok (.Ok (p, claim, rhs2, f, relation, query)))
    (hq_eq : p.queries.val.map UScalar.val = modelPub.queries)
    (hclaim_c : CanonWide claim) (hrhs2_c : CanonWide rhs2)
    (hq_len : query.val.length = 64)
    (hf_c : AllCanonWide f.val) (hrel_c : AllCanonWide relation.val) (hq_c : AllCanonQM31 query.val) :
    ∃ (packed cert : alloc.vec.Vec U8)
      (M0 M1 M2 : List Nat)
      (cb : Array U8 64#usize)
      (lambda : aspis_core.field.QM31)
      (t1 : transcript.Transcript H)
      (cs : Fin 6 → aspis_core.field.QM31)
      (ts : Fin 7 → transcript.Transcript H)
      (rounds : List (AspisAcceptance.KQ × AspisAcceptance.EW × AspisAcceptance.EW))
      (hR : rounds.length = 6),
      verifier.candidate.one_tx.pack d pub
        (alloc.vec.Vec.deref (compactProofVecOfPublication modelPub)) hash = ok (.Ok packed) ∧
      packed.val.length = 55815 ∧
      cert.val.length = 384 ∧
      M0.Pairwise (· < ·) ∧ M1.Pairwise (· < ·) ∧ M2.Pairwise (· < ·) ∧
      (∀ q, q ∈ M0 ↔ ∃ u ∈ p.queries.val, q = u.val) ∧
      (∀ q, q ∈ M1 ↔ ∃ u ∈ p.queries.val, q = u.val) ∧
      (∀ q, q ∈ M2 ↔ ∃ u ∈ p.queries.val, q = u.val / 4) ∧
      packed.val =
        verifier.candidate.one_tx.format.MAGIC.val ++
        ((alloc.vec.Vec.deref (compactProofVecOfPublication modelPub)).val.slice 0 28359).drop 8 ++
        paddedTreeSlot 0 M0 (nodeVal 0) ++
        paddedTreeSlot 1 M1 (nodeVal 1) ++
        paddedTreeSlot 2 M2 (nodeVal 2) ++
        cert.val ∧
      cb.val.map AspisRefine.codecByte =
        AspisR33.claimsPayload (absEW claim) (absEW rhs2) ∧
      transcript.Transcript.scalar_k d { state := p.state, hash } 33#u8 (Array.to_slice cb) =
        ok (lambda, t1) ∧
      CanonQM31 lambda ∧
      ts 0 = t1 ∧
      (∀ i : Fin 6, CanonQM31 (cs i)) ∧
      (∀ i : Fin 6, ∃ s4 : Slice U8,
        s4.val = (cert.val.drop (64 * i.val)).take 64 ∧
        transcript.Transcript.scalar_k d (ts i.castSucc)
          (U8.ofNatCore (34 + i.val) (by change 34 + i.val < 2 ^ 8; omega)) s4 =
          ok (cs i, ts i.succ)) ∧
      rounds = AspisRefine.HonestFinalRowsW5.roundsFrom
        (List.ofFn (fun i : Fin 6 => absKQ (cs i))) (absWideVec f)
        (fun j => absWideSlice (alloc.vec.Vec.deref relation) j +
          AspisR1.LiteralOpeningView.eK
            (absQM31Slice (alloc.vec.Vec.deref query) j * absKQ lambda)) ∧
      cert.val.map AspisRefine.codecByte =
        AspisRefine.HonestCertificate.certificate (roundsCertPairs rounds hR) ∧
      AspisRefine.CompleteV2.Arith.HonestRounds AspisR1.LiteralOpeningView.eK rounds (absWideVec f)
        (fun j => absWideSlice (alloc.vec.Vec.deref relation) j +
          AspisR1.LiteralOpeningView.eK
            (absQM31Slice (alloc.vec.Vec.deref query) j * absKQ lambda)) := by
  have hplen : 57607 ≤ (alloc.vec.Vec.deref (compactProofVecOfPublication modelPub)).val.length := by
    simp only [alloc.vec.Vec.deref, Slice.from_val, (compactProofVec_length_eq_57607 modelPub nodeVal hpub).1]
    omega
  have ⟨hqbound, hslots⟩ := compactProof_hqbound_and_hslots modelPub nodeVal hpub p hq_eq
  have ⟨hf_len, hrel_len⟩ := final_sumcheck_vectors_f_rel_len d pub _ hash p claim rhs2 f relation query hvecs
  exact emitted_one_tx_pack_eq_g32_wire d hDigTotal hSort hDedup pub
    (alloc.vec.Vec.deref (compactProofVecOfPublication modelPub)) hash p claim rhs2 f relation query
    nodeVal hvecs hplen hqbound hclaim_c hrhs2_c hf_len hrel_len hq_len hf_c hrel_c hq_c hslots

#print axioms suppliedPositions_len_eq_binTotalCount
#print axioms multiproofBytes_eq_suppliedPositions_bytes
#print axioms compactProofVec_length_eq_57607
#print axioms compactProof_hqbound_and_hslots
#print axioms final_sumcheck_vectors_f_rel_len
#print axioms emitted_one_tx_pack_of_honest_compact

end CpTrace
end
