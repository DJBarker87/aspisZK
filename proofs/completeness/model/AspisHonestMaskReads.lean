import AspisHonestCopyHelper
import R0P.Value
import R0P.Occupancy
import R0P.Asset
import R0P.Schedule
import R0P.Path
import R0P.Digest
import R0P.Poseidon
import R0P.Copy
import R0P.SemAssembly
import R0P.PositivityChain

/-! W3: no production constraint family, no copy link and no copy-helper value reads a cell that
the prover's masks write.

Rust (branch codex/demo-relayer-20261201 at ca8ecf2f3c4, under crates/):
- aspis-prover/src/state_only_hiding.rs `apply_pool_v1_pair_forest_mask_material_v1` (1389) adds
  one mask to every cell of `pool_v1_pair_forest_relation_free_mask_cells_v1` (`add_cell_masks`,
  1178) and then overwrites, per C1 column, one "dependent" cell (`balance_trace_columns`, 1194,
  `balance_m31_copy_inactive`, 316). The dependent of a column is the last cell of that column's
  mask list on a copy-inactive row (`inactive_dependent_rows`, 1147), so it is itself a mask cell.
  The c1 writes are therefore exactly the relation-free cells.
- aspis-statement/src/pool_v1/pair_forest_hiding.rs `pool_v1_pair_forest_relation_free_mask_cell_v1`
  (328): columns 0..15, rows 0..1023; a Poseidon row (row < 57*16) is free iff its local row is
  >= 13 (`POOL_V1_PAIR_RELATION_FREE_PADDING_LOCAL_ROW_START_V1`); any other row is free iff not
  `forest_aux_cell_is_used` (307): the fee partial-bit cells, the forest path cells (base rows
  local 1,5,9,13 of blocks 57..62 at columns 0..8, and the base+1 rows), and for rows >= 1008 the
  pair profile's value and occupancy cells translated by 48 rows
  (pair_tree_hiding.rs `pool_v1_pair_aux_cell_is_relation_used_v1`).
  On every row the free columns are an upper interval `freeFrom row .. 15`; `freeFrom` below is
  that threshold. A literal transcription of the Rust functions (outside Lean, recorded in
  RECORD-W3.md) gives 3,773 cells (`POOL_V1_PAIR_FOREST_RELATION_FREE_MASK_CELLS_V1`) and the
  pinned fingerprint 0xe07edb1abe0dbb6e, and agrees with `freeFrom` cell for cell.
- The other mask outputs: the ten mask-only C1 columns (trace columns 16..25), g (27), d (28), and
  the H1 padding, added to column 26 by `apply_pool_v1_pair_forest_h1_padding_mask_v1` (599); that
  function refuses a padding that is nonzero on a copy-active row (`any_active_row_masked`), so
  column 26 changes only on copy-inactive rows. The Lean `CopyActiveRow` set has 214 rows and the
  Rust pinned active-row fingerprint 0xdf394a5a8554d09c (same check, RECORD-W3.md).

`MaskCell` is the union of all of these. `Agree A B` says A and B differ at most on mask cells.
Theorems: each production family's `Holds`, the copy family's `CHolds` at every lam and chi,
`CopyLinkBalance`, `OffPole` and the LogUp helper value on every row are the same for A and B. -/
set_option autoImplicit false
noncomputable section
namespace AspisRefine.HonestMaskReads
open R0P AspisRefine.HonestCopyHelper
variable {K : Type} [Field K]

/-- First relation-free column of a row; columns `freeFrom r .. 15` of row `r` are mask cells. -/
def freeFrom (r : Nat) : Nat :=
  if r < 912 then (if 13 ≤ r % 16 then 0 else 16)
  else if r < 1008 then
    (if r % 16 = 1 ∨ r % 16 = 5 ∨ r % 16 = 9 ∨ r % 16 = 13 then 9
     else if r % 16 = 2 ∨ r % 16 = 6 ∨ r % 16 = 10 ∨ r % 16 = 14 then 16 else 0)
  else if r = 1014 then 13
  else if r = 1015 ∨ r = 1018 then 16
  else if r = 1019 ∨ r = 1021 ∨ r = 1023 then 0
  else 11

theorem freeFrom_le (r : Nat) : freeFrom r ≤ 16 := by
  unfold freeFrom; split_ifs <;> omega

/-- Every cell any mask output writes. -/
def MaskCell (c : Fin 29) (b : Fin 1024) : Prop :=
  (c.val < 16 ∧ freeFrom b.val ≤ c.val) ∨ (16 ≤ c.val ∧ c.val ≠ 26) ∨
    (c.val = 26 ∧ ¬ CopyActiveRow b)

/-- Two traces that differ at most on mask cells. -/
def Agree (A B : Trace K) : Prop := ∀ c b, ¬ MaskCell c b → A c b = B c b

theorem Agree.symm {A B : Trace K} (h : Agree A B) : Agree B A := fun c b hc => (h c b hc).symm

theorem not_mask (c : Fin 29) (b : Fin 1024) (h : c.val < freeFrom b.val) : ¬ MaskCell c b := by
  have := freeFrom_le b.val
  rintro (⟨_, h2⟩ | ⟨h1, _⟩ | ⟨h1, _⟩) <;> omega

theorem not_mask_26 (b : Fin 1024) (hb : CopyActiveRow b) : ¬ MaskCell 26 b := by
  show ¬ ((26 < 16 ∧ _) ∨ (16 ≤ 26 ∧ 26 ≠ 26) ∨ (26 = 26 ∧ ¬ CopyActiveRow b))
  rintro (⟨h1, _⟩ | ⟨_, h2⟩ | ⟨_, h3⟩)
  · omega
  · exact h2 rfl
  · exact h3 hb

theorem cell {A B : Trace K} (h : Agree A B) (c : Fin 29) (b : Fin 1024)
    (hc : c.val < freeFrom b.val) : A c b = B c b :=
  h c b (not_mask c b hc)

/-- Rows 0..12 of a Poseidon block carry no mask cell. -/
theorem freeFrom_poseidon (r : Nat) (h1 : r / 16 < 57) (h2 : r % 16 < 13) : freeFrom r = 16 := by
  unfold freeFrom
  rw [if_pos (by omega), if_neg (by omega)]

/-! ## Poseidon -/

theorem poseidon_transport (pub : Public K) (A B : Trace K) (h : Agree A B) :
    Holds poseidonScalarFamily pub A → Holds poseidonScalarFamily pub B := by
  rw [poseidon_scalar_holds_iff, poseidon_scalar_holds_iff]
  have hs : ∀ (block : Fin 57) (r : Fin 16), r.val ≤ 12 →
      poseidonState A block r = poseidonState B block r := by
    intro block r hr
    funext lane
    show A (lane.castAdd 13) (poseidonBlockRow block r) = B (lane.castAdd 13) (poseidonBlockRow block r)
    apply cell h
    have hl := lane.isLt
    have hb := block.isLt
    simp only [Fin.coe_castAdd, poseidonBlockRow]
    rw [freeFrom_poseidon _ (by omega) (by omega)]
    omega
  intro H block row lane
  have hh := H block row lane
  have hr := row.isLt
  rwa [hs block ⟨row.val + 1, by omega⟩ (by show row.val + 1 ≤ 12; omega),
    hs block (row.castLE (by omega)) (by simp only [Fin.coe_castLE]; omega),
    hs block 12 (by decide)] at hh

/-! ## Schedule -/

theorem full_lt (v : Variant) (n : Nat) (h : ScheduleFull v n) : n < 57 := by
  rcases h with h | h | h | h | h | ⟨_, h | h⟩ <;> omega

theorem node_lt (n : Nat) (h : ScheduleNode n) : n < 57 := by
  rcases h with ⟨_, h⟩ | ⟨_, h⟩ <;> omega

theorem absorbs_lt (v : Variant) (n lane : Nat) (h : ScheduleAbsorbs v n lane) : n < 57 := by
  unfold ScheduleAbsorbs at h
  split_ifs at h
  · rcases h with ⟨_, h | h | h⟩ <;> omega
  · rcases h with h | h | h | ⟨_, h | h⟩ <;> omega
  · exact h

theorem schedule_transport (pub : Public K) (A B : Trace K) (h : Agree A B) :
    Holds scheduleFamily pub A → Holds scheduleFamily pub B := by
  rw [schedule_holds_iff, schedule_holds_iff]
  rintro ⟨h1, h2, h3⟩
  refine ⟨fun b hb hf c => ?_, fun b hb hn c => ?_, fun b hb c hc => ?_⟩
  · have := full_lt _ _ hf
    rw [← cell h (c.castAdd 13) b (by
      rw [Fin.coe_castAdd, freeFrom_poseidon _ this (by omega)]; exact c.isLt)]
    exact h1 b hb hf c
  · have := node_lt _ hn
    rw [← cell h (c.castAdd 21) b (by
      rw [Fin.coe_castAdd, freeFrom_poseidon _ this (by omega)]; have := c.isLt; omega)]
    exact h2 b hb hn c
  · have := absorbs_lt _ _ _ hc
    rw [← cell h (c.castAdd 13) b (by
      rw [Fin.coe_castAdd, freeFrom_poseidon _ this (by omega)]; exact c.isLt)]
    exact h3 b hb c hc

/-! ## Path -/

theorem path_free (b : Fin 1024) (hb : PathRow b) : freeFrom b.val = 9 := by
  obtain ⟨h1, h2, h3⟩ := hb
  unfold freeFrom
  rw [if_neg (by omega), if_pos (by omega), if_pos h3]

theorem path_succ_free (b : Fin 1024) (hb : PathRow b) : freeFrom (succRow b).val = 16 := by
  obtain ⟨h1, h2, h3⟩ := hb
  have he : (succRow b).val = b.val + 1 := by
    simp only [succRow]; exact Nat.mod_eq_of_lt (by omega)
  rw [he]
  unfold freeFrom
  rw [if_neg (by omega), if_pos (by omega), if_neg (by omega), if_pos (by omega)]

theorem path_transport (pub : Public K) (A B : Trace K) (h : Agree A B) :
    Holds pathFamily pub A → Holds pathFamily pub B := by
  rw [path_holds_iff, path_holds_iff]
  intro H b hb
  obtain ⟨a1, a2, a3⟩ := H b hb
  have hz : ∀ c : Fin 29, c.val < 9 → A c b = B c b := fun c hc =>
    cell h c b (by rw [path_free b hb]; exact hc)
  have hs : ∀ c : Fin 29, c.val < 16 → A c (succRow b) = B c (succRow b) := fun c hc =>
    cell h c (succRow b) (by rw [path_succ_free b hb]; exact hc)
  refine ⟨?_, fun i => ?_, fun i => ?_⟩
  · rw [← hz 0 (by decide)]; exact a1
  · have hi := i.isLt
    have := a2 i
    rwa [hz 0 (by decide), hs (i.castAdd 21) (by rw [Fin.coe_castAdd]; omega),
      hz ((i.addNat 1).castLE (by omega)) (by simp only [Fin.coe_castLE, Fin.coe_addNat]; omega)]
      at this
  · have hi := i.isLt
    have := a3 i
    rwa [hz 0 (by decide),
      hs ((i.natAdd 8).castLE (by omega)) (by simp only [Fin.coe_castLE, Fin.coe_natAdd]; omega),
      hz ((i.addNat 1).castLE (by omega)) (by simp only [Fin.coe_castLE, Fin.coe_addNat]; omega)]
      at this

/-! ## Value -/

theorem valueRange_congr (o o' : Openings K)
    (hz : ∀ c : Fin 16, c.val ≤ 10 → o.z c = o'.z c)
    (hs : ∀ c : Fin 16, c.val ≤ 10 → o.succ c = o'.succ c)
    (hx : ∀ c : Fin 16, c.val ≤ 10 → o.xor12 c = o'.xor12 c) :
    valueRange o = valueRange o' := by
  have z1 : ∀ i : Fin 10, o.z (i.castAdd 6) = o'.z (i.castAdd 6) := fun i =>
    hz _ (by rw [Fin.coe_castAdd]; have := i.isLt; omega)
  have s1 : ∀ i : Fin 10, o.succ (i.castAdd 6) = o'.succ (i.castAdd 6) := fun i =>
    hs _ (by rw [Fin.coe_castAdd]; have := i.isLt; omega)
  have x1 : ∀ i : Fin 10, o.xor12 (i.castAdd 6) = o'.xor12 (i.castAdd 6) := fun i =>
    hx _ (by rw [Fin.coe_castAdd]; have := i.isLt; omega)
  simp only [valueRange, valueReconstruct10, z1, s1, x1,
    hz 0 (by decide), hz 1 (by decide), hz 2 (by decide), hz 3 (by decide), hz 4 (by decide),
    hz 5 (by decide), hz 6 (by decide), hz 7 (by decide), hz 8 (by decide), hz 9 (by decide),
    hz 10 (by decide),
    hs 0 (by decide), hs 1 (by decide), hs 2 (by decide), hs 3 (by decide), hs 4 (by decide),
    hs 5 (by decide), hs 6 (by decide), hs 7 (by decide), hs 8 (by decide), hs 9 (by decide),
    hs 10 (by decide),
    hx 0 (by decide), hx 1 (by decide), hx 2 (by decide), hx 3 (by decide), hx 4 (by decide),
    hx 5 (by decide), hx 6 (by decide), hx 7 (by decide), hx 8 (by decide), hx 9 (by decide),
    hx 10 (by decide)]

theorem feePartialRange_congr' (o o' : Openings K)
    (hz : ∀ c : Fin 16, c.val < 13 → o.z c = o'.z c) (hs : o.succ = o'.succ)
    (hx : o.xor12 = o'.xor12) : feePartialRange o = feePartialRange o' := by
  have hb : ∀ n, feeBit o n = feeBit o' n := by
    intro n
    unfold feeBit
    rw [hs, hx]
    by_cases h1 : n < 10
    · simp only [if_pos h1]
      split_ifs with h
      · exact hz _ (by show 3 + n < 13; omega)
      · rfl
    · simp only [if_neg h1]
  simp only [feePartialRange, hb, hz 2 (by decide)]

theorem value_rows (b : Fin 1024) (hb : b = 1008 ∨ b = 1010 ∨ b = 1012) :
    freeFrom b.val = 11 ∧ freeFrom (succRow b).val = 11 ∧ freeFrom (xor12Row b).val = 11 := by
  rcases hb with rfl | rfl | rfl <;> exact ⟨rfl, rfl, rfl⟩

theorem value_transport (pub : Public K) (A B : Trace K) (h : Agree A B) :
    Holds valueFamily pub A → Holds valueFamily pub B := by
  rw [value_holds_rows_iff, value_holds_rows_iff]
  rintro ⟨h1, h2, h3, h4⟩
  refine ⟨fun b hb => ?_, ?_, ?_, ?_⟩
  · obtain ⟨f0, f1, f2⟩ := value_rows b hb
    have e : valueRange (rowOpenings A b) = valueRange (rowOpenings B b) := by
      apply valueRange_congr
      · intro c hc; simp only [rowOpenings]
        exact cell h _ _ (by simp only [Fin.coe_castLE]; omega)
      · intro c hc; simp only [rowOpenings]
        exact cell h _ _ (by simp only [Fin.coe_castLE]; omega)
      · intro c hc; simp only [rowOpenings]
        exact cell h _ _ (by simp only [Fin.coe_castLE]; omega)
    rw [← e]; exact h1 b hb
  · have f0 : freeFrom (1014 : Fin 1024).val = 13 := rfl
    have f1 : freeFrom (succRow (1014 : Fin 1024)).val = 16 := rfl
    have f2 : freeFrom (xor12Row (1014 : Fin 1024)).val = 16 := rfl
    have e : feePartialRange (rowOpenings A 1014) = feePartialRange (rowOpenings B 1014) := by
      apply feePartialRange_congr'
      · intro c hc; simp only [rowOpenings]
        exact cell h _ _ (by simp only [Fin.coe_castLE]; omega)
      · simp only [rowOpenings]; funext c
        exact cell h _ _ (by simp only [Fin.coe_castLE]; have := c.isLt; omega)
      · simp only [rowOpenings]; funext c
        exact cell h _ _ (by simp only [Fin.coe_castLE]; have := c.isLt; omega)
    rw [← e]; exact h2
  · rw [← cell h 0 1014 (by decide), ← cell h 1 1014 (by decide), ← cell h 2 1014 (by decide)]
    exact h3
  · rw [← cell h 0 1015 (by decide), ← cell h 1 1015 (by decide)]
    exact h4

/-! ## Asset -/

theorem asset_transport (pub : Public K) (A B : Trace K) (h : Agree A B) :
    Holds assetFamily pub A → Holds assetFamily pub B := by
  rw [asset_holds_iff, asset_holds_iff]
  rw [← cell h 1 44 (by decide), ← cell h 1 508 (by decide), ← cell h 1 460 (by decide),
    ← cell h 10 1010 (by decide)]
  exact id

/-! ## Occupancy -/

theorem occupancy_transport (pub : Public K) (A B : Trace K) (h : Agree A B) :
    Holds occupancyFamily pub A → Holds occupancyFamily pub B := by
  rw [occupancy_holds_iff, occupancy_holds_iff]
  rintro ⟨h1, h2, h3⟩
  refine ⟨fun b hb => ?_, ?_, ?_⟩
  · have hf : 10 ≤ freeFrom b.val := by rcases hb with rfl | rfl <;> decide
    have z : ∀ c : Fin 29, c.val < 10 → A c b = B c b := fun c hc => cell h c b (by omega)
    obtain ⟨a1, a2, a3, a4⟩ := h1 b hb
    rw [← z 0 (by decide), ← z 1 (by decide), ← z 9 (by decide)]
    refine ⟨a1, a2, a3, fun lane => ?_⟩
    rw [← z ⟨2+lane.val, by omega⟩ (by show 2 + lane.val < 10; have := lane.isLt; omega)]
    exact a4 lane
  · rw [← cell h 10 1017 (by decide), ← cell h 0 1017 (by decide)]
    exact h2
  · rw [← cell h 0 1018 (by decide)]
    exact h3

/-! ## Digest -/

theorem digest_row_shape (pub : Public K) (key : DigestKey) :
    (digestRow pub key).val / 16 < 57 ∧ (digestRow pub key).val % 16 < 13 := by
  cases key with
  | anchor => have e : (digestRow pub .anchor).val = 907 := rfl; omega
  | nullifier => have e : (digestRow pub .nullifier).val = 427 := rfl; omega
  | recipient => have e : (digestRow pub .recipient).val = 475 := rfl; omega
  | change => have e : (digestRow pub .change).val = 523 := rfl; omega
  | nextRoot => have e : (digestRow pub .nextRoot).val = 859 := rfl; omega
  | frontier level =>
    have e : (digestRow pub (.frontier level)).val =
        16 * (34 + level.val) + (if digestBitZero pub level then (0 : Fin 16) else 12).val := rfl
    have hl : (if digestBitZero pub level then (0 : Fin 16) else 12).val ≤ 12 := by
      split_ifs <;> decide
    have := level.isLt
    omega
  | carry =>
    have e : (digestRow pub .carry).val = 16 * (33 + digestCarry pub.nextPairIndex) + 11 := rfl
    have := digest_carry_le pub.nextPairIndex
    omega

theorem digest_read (pub : Public K) (key : DigestKey) (lane : Fin 8) :
    (digestColumn pub key lane).val < freeFrom (digestRow pub key).val := by
  obtain ⟨h1, h2⟩ := digest_row_shape pub key
  rw [freeFrom_poseidon _ h1 h2]
  have := (digestStart pub key).isLt
  have := lane.isLt
  show (digestStart pub key).val + lane.val < 16
  omega

theorem digest_transport (pub : Public K) (A B : Trace K) (h : Agree A B) :
    Holds digestFamily pub A → Holds digestFamily pub B := by
  rw [digest_holds_calls_iff, digest_holds_calls_iff]
  intro H key hk lane
  rw [← cell h _ _ (digest_read pub key lane)]
  exact H key hk lane

/-! ## Copy links -/

/-- Every kind-1 limb of the endpoint's pattern reads a column below the row's first free column. -/
def endpointClear (e : CopyEndpoint) : Bool :=
  (List.finRange 16).all fun limb =>
    (copyPatterns e.pattern).kinds limb != 1 ||
      decide (((copyPatterns e.pattern).columns limb).val < freeFrom e.row.val)

theorem links_clear :
    copyLinks.all (fun link => endpointClear link.producer && endpointClear link.consumer) = true := by
  decide

theorem endpoint_clear (e : CopyEndpoint) (he : endpointClear e = true) (limb : Fin 16)
    (hk : (copyPatterns e.pattern).kinds limb = 1) :
    (Fin.castLE (by omega) ((copyPatterns e.pattern).columns limb) : Fin 29).val <
      freeFrom e.row.val := by
  have := List.all_eq_true.mp he limb (List.mem_finRange limb)
  simp only [hk, bne_self_eq_false, Bool.false_or, decide_eq_true_eq] at this
  simpa only [Fin.coe_castLE] using this

theorem endpoint_tuple_eq (A B : Trace K) (h : Agree A B)
    (e : CopyEndpoint) (he : endpointClear e = true) (tag : Nat) :
    copyEndpointTuple A tag e = copyEndpointTuple B tag e := by
  unfold copyEndpointTuple copyPatternTuple
  congr 1
  funext limb
  split_ifs with hk
  · dsimp only
    congr 1
    exact cell h _ _ (endpoint_clear e he limb hk)
  · rfl

theorem producers_clear : ∀ link ∈ copyLinks, endpointClear link.producer = true := fun l hl => by
  have := List.all_eq_true.mp links_clear l hl
  simp only [Bool.and_eq_true] at this; exact this.1

theorem consumers_clear : ∀ link ∈ copyLinks, endpointClear link.consumer = true := fun l hl => by
  have := List.all_eq_true.mp links_clear l hl
  simp only [Bool.and_eq_true] at this; exact this.2

theorem row_values_eq (A B : Trace K) (h : Agree A B)
    (lam : K) (b : Fin 1024) (endpoint : CopyLink → CopyEndpoint)
    (hend : ∀ link ∈ copyLinks, endpointClear (endpoint link) = true) (slot : Fin 2) :
    copyRowValues A lam b endpoint slot = copyRowValues B lam b endpoint slot := by
  unfold copyRowValues
  congr 1
  apply List.map_congr_left
  intro link hl
  split_ifs
  · rw [endpoint_tuple_eq A B h _ (hend link hl)]
  · rfl

theorem copy_transport (pub : Public K) (lam chi : K) (A B : Trace K) (h : Agree A B) :
    CHolds copyFamily pub lam chi A → CHolds copyFamily pub lam chi B := by
  rw [copy_holds_iff, copy_holds_iff]
  intro H b hb
  have := H b hb
  simp only [copyDenomProd, copyRowsAt,
    row_values_eq A B h lam b CopyLink.producer producers_clear,
    row_values_eq A B h lam b CopyLink.consumer consumers_clear,
    h 26 b (not_mask_26 b hb)] at this ⊢
  exact this

theorem balance_transport (pub : Public K) (A B : Trace K) (h : Agree A B) :
    CopyLinkBalance pub A → CopyLinkBalance pub B := by
  unfold CopyLinkBalance copyProducerTuple copyConsumerTuple
  intro H link hl hw
  rw [← endpoint_tuple_eq A B h _ (producers_clear link hl),
    ← endpoint_tuple_eq A B h _ (consumers_clear link hl)]
  exact H link hl hw

/-! ## The statements -/

theorem production_ignores_masks (pub : Public K) (lam chi : K) (A B : Trace K) (h : Agree A B) :
    ProductionHolds pub lam chi A ↔ ProductionHolds pub lam chi B := by
  have one : ∀ A B : Trace K, Agree A B →
      ProductionHolds pub lam chi A → ProductionHolds pub lam chi B := by
    rintro A B h ⟨hv, ho, ha, hs, hp, hd, hq, hc⟩
    exact ⟨value_transport pub A B h hv, occupancy_transport pub A B h ho,
      asset_transport pub A B h ha, schedule_transport pub A B h hs, path_transport pub A B h hp,
      digest_transport pub A B h hd, poseidon_transport pub A B h hq,
      copy_transport pub lam chi A B h hc⟩
  exact ⟨one A B h, one B A h.symm⟩

theorem balance_ignores_masks (pub : Public K) (A B : Trace K) (h : Agree A B) :
    CopyLinkBalance pub A ↔ CopyLinkBalance pub B :=
  ⟨balance_transport pub A B h, balance_transport pub B A h.symm⟩

/-- The copy family alone, at every lam and chi. -/
theorem copy_ignores_masks (pub : Public K) (lam chi : K) (A B : Trace K) (h : Agree A B) :
    CHolds copyFamily pub lam chi A ↔ CHolds copyFamily pub lam chi B :=
  ⟨copy_transport pub lam chi A B h, copy_transport pub lam chi B A h.symm⟩

/-- The native pole test reads the same slot values. -/
theorem offPole_ignores_masks (lam chi : K) (A B : Trace K) (h : Agree A B) :
    OffPole lam chi A ↔ OffPole lam chi B := by
  unfold OffPole
  simp only [row_values_eq A B h lam _ CopyLink.producer producers_clear,
    row_values_eq A B h lam _ CopyLink.consumer consumers_clear]

/-- The LogUp helper value of every row is the same. -/
theorem rowHelper_ignores_masks (pub : Public K) (lam chi : K) (A B : Trace K) (h : Agree A B)
    (b : Fin 1024) : rowHelper pub lam chi A b = rowHelper pub lam chi B b := by
  unfold rowHelper
  simp only [row_values_eq A B h lam b CopyLink.producer producers_clear,
    row_values_eq A B h lam b CopyLink.consumer consumers_clear]

/-- Writing the helper column keeps the agreement, for any two paddings. -/
theorem agree_withHelper (pub : Public K) (lam chi : K) (padA padB : Fin 1024 → K)
    (A B : Trace K) (h : Agree A B) :
    Agree (withHelper pub lam chi padA A) (withHelper pub lam chi padB B) := by
  intro c b hm
  by_cases hc : c.val = 26
  · simp only [withHelper, if_pos hc]
    by_cases hb : CopyActiveRow b
    · rw [if_pos hb, if_pos hb]
      exact rowHelper_ignores_masks pub lam chi A B h b
    · exact absurd (Or.inr (Or.inr ⟨hc, hb⟩)) hm
  · rw [withHelper_low pub lam chi padA A c b hc, withHelper_low pub lam chi padB B c b hc]
    exact h c b hm

/-- Transfer of a W1-shaped conclusion from the unmasked to any masked trace. -/
theorem masked_of_unmasked (pub : Public K) (lam chi : K) (padT padM : Fin 1024 → K)
    (T M : Trace K) (hM : Agree M T)
    (hT : ProductionHolds pub lam chi (withHelper pub lam chi padT T) ∧
      CopyLinkBalance pub (withHelper pub lam chi padT T)) :
    ProductionHolds pub lam chi (withHelper pub lam chi padM M) ∧
      CopyLinkBalance pub (withHelper pub lam chi padM M) := by
  have hw := agree_withHelper pub lam chi padM padT M T hM
  exact ⟨(production_ignores_masks pub lam chi _ _ hw).mpr hT.1,
    (balance_ignores_masks pub _ _ hw).mpr hT.2⟩

#print axioms freeFrom_le
#print axioms poseidon_transport
#print axioms schedule_transport
#print axioms path_transport
#print axioms value_transport
#print axioms asset_transport
#print axioms occupancy_transport
#print axioms digest_transport
#print axioms links_clear
#print axioms copy_transport
#print axioms balance_transport
#print axioms production_ignores_masks
#print axioms balance_ignores_masks
#print axioms copy_ignores_masks
#print axioms offPole_ignores_masks
#print axioms rowHelper_ignores_masks
#print axioms agree_withHelper
#print axioms masked_of_unmasked
end AspisRefine.HonestMaskReads
