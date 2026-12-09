import AspisHonestHelperColumnW8
import R0P.LogUpChain

/-! W10 replacement of the uncompiled W9 module; additions only.
The interval cases select their own chunk without trying a false concrete chunk, and the
range witness is explicit. No resource limit changes.

W9, part 2 (1 December 2026): the Rust active-row list is `CopyActiveRow` (W8's `hact`),
proved in Lean, without a fingerprint.

Rust (ca8ecf2f3c4), read as written:
- crates/aspis-prover/src/state_only_hiding.rs `apply_pool_v1_pair_forest_h1_padding_mask_v1`
  calls `apply_h1_padding_mask_for_active` at `pool_v1_pair_forest_copy_active_rows()`, which is
  `active_rows(&pool_v1_pair_forest_copy_active_rows_v1()?)`. `active_rows` is the counted loop
  `active[rows[index]] = true` from all-false (`activeRows`).
- crates/aspis-statement/src/pool_v1/pair_forest_hiding.rs `pool_v1_pair_forest_copy_active_rows_v1`
  pushes the producer row, then the consumer row, of every link of
  `build_pool_v1_pair_forest_copy_row_schedule_v1()`, then `sort_unstable` and `dedup`
  (`schedRows`; the sort and dedup change the order and multiplicity only, premise `hsorted`).
- pair_forest_trace.rs `build_pool_v1_pair_forest_copy_registry_v1` builds the registry from that
  schedule, one link per schedule entry, in order, and `forest_copy_link` returns `CopyLayout`
  unless the registry link's producer and consumer rows are the schedule link's rows. So on every
  run on which the registry is built, the registry rows are the schedule rows (`hsched`).

`hact_rust`: from `RegReads` (W8's `hreg`, which already says the registry rows are those of
`R0P.copyLinks`), `hsched` and `hsorted`, the Rust active predicate is exactly `CopyActiveRow`.
The finite part is two checks over literal lists: every endpoint row of `copyLinks` is active
(the existing `R0P.copyLinks_endpoints_active`), and every active row is an endpoint row
(`activeList` is the 214 active rows read off `copyActiveRowMasks`; `active_in_list` checks
1024 rows against it in sixteen 64-row chunks, `list_endpoints` checks each listed row against
`copyLinks` in eight chunks). No fingerprint is used. -/
set_option autoImplicit false
noncomputable section
namespace AspisRefine.ActiveW10
open R0P AspisRefine.HelperColumnW8

/-! ### The Rust functions -/

/-- `active_rows(rows)`: from all-false, set each listed row. -/
def activeRows (rows : List (Fin 1024)) : Fin 1024 → Bool :=
  rows.foldl (fun a r => Function.update a r true) (fun _ => false)

/-- The rows pushed by `pool_v1_pair_forest_copy_active_rows_v1` before `sort_unstable`/`dedup`. -/
def schedRows (sched : List (Fin 2 → Fin 1024)) : List (Fin 1024) :=
  sched.flatMap (fun s => [s 0, s 1])

theorem foldl_update (rows : List (Fin 1024)) (a : Fin 1024 → Bool) (b : Fin 1024) :
    rows.foldl (fun a r => Function.update a r true) a b = true ↔ a b = true ∨ b ∈ rows := by
  induction rows generalizing a with
  | nil => simp
  | cons r rs ih =>
    rw [List.foldl_cons, ih]
    by_cases hb : b = r
    · subst hb
      simp
    · simp [Function.update_of_ne hb, hb]

theorem activeRows_spec (rows : List (Fin 1024)) (b : Fin 1024) :
    activeRows rows b = true ↔ b ∈ rows := by
  unfold activeRows
  rw [foldl_update]
  simp

theorem mem_schedRows (sched : List (Fin 2 → Fin 1024)) (b : Fin 1024) :
    b ∈ schedRows sched ↔ ∃ s ∈ sched, s 0 = b ∨ s 1 = b := by
  unfold schedRows
  simp only [List.mem_flatMap, List.mem_cons, List.not_mem_nil, or_false]
  constructor
  · rintro ⟨s, hs, h⟩
    exact ⟨s, hs, by rcases h with h | h <;> [exact Or.inl h.symm; exact Or.inr h.symm]⟩
  · rintro ⟨s, hs, h⟩
    exact ⟨s, hs, by rcases h with h | h <;> [exact Or.inl h.symm; exact Or.inr h.symm]⟩

/-! ### The finite checks -/

def activeChunk0 : List Nat := [11, 12, 27, 28, 32, 43, 44, 48, 59, 60, 64, 75, 76, 80, 91, 92, 96, 107, 108, 112, 123, 124, 128, 139, 140, 144, 155]
def activeChunk1 : List Nat := [156, 160, 171, 172, 176, 187, 188, 192, 203, 204, 208, 219, 220, 224, 235, 236, 240, 251, 252, 256, 267, 268, 272, 283, 284, 288, 299]
def activeChunk2 : List Nat := [300, 304, 315, 316, 320, 331, 332, 336, 347, 348, 352, 363, 364, 368, 379, 380, 384, 395, 396, 411, 412, 416, 428, 443, 448, 459, 460]
def activeChunk3 : List Nat := [464, 475, 491, 496, 507, 508, 512, 523, 528, 539, 540, 544, 555, 556, 560, 571, 572, 576, 587, 588, 592, 603, 604, 608, 619, 620, 624]
def activeChunk4 : List Nat := [635, 636, 640, 651, 652, 656, 667, 668, 672, 683, 684, 688, 699, 700, 704, 715, 716, 720, 731, 732, 736, 747, 748, 752, 763, 764, 768]
def activeChunk5 : List Nat := [779, 780, 784, 795, 796, 800, 811, 812, 816, 827, 828, 832, 843, 844, 848, 860, 864, 875, 876, 880, 891, 892, 896, 908, 913, 914, 917]
def activeChunk6 : List Nat := [918, 921, 922, 925, 926, 929, 930, 933, 934, 937, 938, 941, 942, 945, 946, 949, 950, 953, 954, 957, 958, 961, 962, 965, 966, 969, 970]
def activeChunk7 : List Nat := [973, 974, 977, 978, 981, 982, 985, 986, 989, 990, 993, 994, 997, 998, 1001, 1002, 1005, 1006, 1008, 1010, 1012, 1014, 1015, 1017, 1018]

/-- The 214 rows whose bit is set in `copyActiveRowMasks`, increasing. -/
def activeList : List Nat :=
  activeChunk0 ++ activeChunk1 ++ activeChunk2 ++ activeChunk3 ++ activeChunk4 ++ activeChunk5 ++ activeChunk6 ++ activeChunk7

def maskBit (n : Nat) : Bool :=
  if h : n < 1024 then (copyActiveRowMasks ⟨n / 16, by omega⟩).testBit (n % 16) else false

/-- Rows `lo .. lo+63`: every active row is in `activeList`. -/
def chunkOK (lo : Nat) : Bool :=
  (List.range' lo 64).all (fun n => !(maskBit n) || activeList.contains n)
theorem chunk0 : chunkOK 0 = true := by decide
theorem chunk1 : chunkOK 64 = true := by decide
theorem chunk2 : chunkOK 128 = true := by decide
theorem chunk3 : chunkOK 192 = true := by decide
theorem chunk4 : chunkOK 256 = true := by decide
theorem chunk5 : chunkOK 320 = true := by decide
theorem chunk6 : chunkOK 384 = true := by decide
theorem chunk7 : chunkOK 448 = true := by decide
theorem chunk8 : chunkOK 512 = true := by decide
theorem chunk9 : chunkOK 576 = true := by decide
theorem chunk10 : chunkOK 640 = true := by decide
theorem chunk11 : chunkOK 704 = true := by decide
theorem chunk12 : chunkOK 768 = true := by decide
theorem chunk13 : chunkOK 832 = true := by decide
theorem chunk14 : chunkOK 896 = true := by decide
theorem chunk15 : chunkOK 960 = true := by decide

/-- Rows of `activeList` in `copyLinks`. -/
def listOK (xs : List Nat) : Bool :=
  xs.all (fun n => copyLinks.any (fun l => l.producer.row.val == n || l.consumer.row.val == n))
theorem listChunk0 : listOK activeChunk0 = true := by decide
theorem listChunk1 : listOK activeChunk1 = true := by decide
theorem listChunk2 : listOK activeChunk2 = true := by decide
theorem listChunk3 : listOK activeChunk3 = true := by decide
theorem listChunk4 : listOK activeChunk4 = true := by decide
theorem listChunk5 : listOK activeChunk5 = true := by decide
theorem listChunk6 : listOK activeChunk6 = true := by decide
theorem listChunk7 : listOK activeChunk7 = true := by decide

theorem listOK_append (xs ys : List Nat) : listOK (xs ++ ys) = (listOK xs && listOK ys) := by
  unfold listOK
  rw [List.all_append]

theorem list_endpoints : listOK activeList = true := by
  unfold activeList
  simp only [listOK_append, listChunk0, listChunk1, listChunk2, listChunk3, listChunk4, listChunk5, listChunk6, listChunk7, Bool.and_self, Bool.and_true]

theorem active_in_list (b : Fin 1024) (hb : CopyActiveRow b) : b.val ∈ activeList := by
  have hc : chunkOK (64 * (b.val / 64)) = true := by
    have h := b.isLt
    have : b.val / 64 < 16 := by omega
    interval_cases hq : b.val / 64
    · exact chunk0
    · exact chunk1
    · exact chunk2
    · exact chunk3
    · exact chunk4
    · exact chunk5
    · exact chunk6
    · exact chunk7
    · exact chunk8
    · exact chunk9
    · exact chunk10
    · exact chunk11
    · exact chunk12
    · exact chunk13
    · exact chunk14
    · exact chunk15
  unfold chunkOK at hc
  rw [List.all_eq_true] at hc
  have hmem : b.val ∈ List.range' (64 * (b.val / 64)) 64 := by
    rw [List.mem_range']
    exact ⟨b.val - 64 * (b.val / 64), by omega, by omega⟩
  have h := hc b.val hmem
  have hbit : maskBit b.val = true := by
    unfold maskBit
    rw [dif_pos b.isLt]
    exact hb
  rw [hbit] at h
  simpa using h

theorem active_endpoint (b : Fin 1024) (hb : CopyActiveRow b) :
    ∃ l ∈ copyLinks, l.producer.row = b ∨ l.consumer.row = b := by
  have h1 := active_in_list b hb
  have h2 := list_endpoints
  unfold listOK at h2
  rw [List.all_eq_true] at h2
  have h3 := h2 b.val h1
  rw [List.any_eq_true] at h3
  obtain ⟨l, hl, he⟩ := h3
  refine ⟨l, hl, ?_⟩
  simp only [Bool.or_eq_true, beq_iff_eq] at he
  rcases he with he | he
  · exact Or.inl (Fin.ext he)
  · exact Or.inr (Fin.ext he)

theorem endpoint_iff (b : Fin 1024) :
    (∃ l ∈ copyLinks, l.producer.row = b ∨ l.consumer.row = b) ↔ CopyActiveRow b := by
  constructor
  · rintro ⟨l, hl, h | h⟩
    · rw [← h]; exact (copyLinks_endpoints_active l hl).1
    · rw [← h]; exact (copyLinks_endpoints_active l hl).2
  · exact active_endpoint b

/-! ### `hact` from the Rust run -/

variable {Q K : Type} [Field Q] [Field K] (f : Q →+* K)

theorem rows_reg (pub : Public K) (U : Trace K) (reg : List (RLink Q)) (hreg : RegReads f pub U reg) :
    reg.map RLink.row = copyLinks.map (fun l side => (ep l side).row) := by
  have h := congrArg (List.map (fun x => x.1)) hreg
  simp only [List.map_map, Function.comp_def] at h
  exact h

/-- W8's `hact`, proved: the Rust active-row predicate is `CopyActiveRow`. -/
theorem hact_rust (pub : Public K) (U : Trace K) (reg : List (RLink Q)) (hreg : RegReads f pub U reg)
    (sched : List (Fin 2 → Fin 1024)) (hsched : reg.map RLink.row = sched)
    (sorted : List (Fin 1024)) (hsorted : ∀ b, b ∈ sorted ↔ b ∈ schedRows sched) :
    ∀ b, activeRows sorted b = true ↔ CopyActiveRow b := by
  intro b
  rw [activeRows_spec, hsorted, mem_schedRows, ← hsched, rows_reg f pub U reg hreg, ← endpoint_iff]
  simp only [List.mem_map]
  constructor
  · rintro ⟨s, ⟨l, hl, rfl⟩, h⟩
    exact ⟨l, hl, h⟩
  · rintro ⟨l, hl, h⟩
    exact ⟨fun side => (ep l side).row, ⟨l, hl, rfl⟩, h⟩

#print axioms foldl_update
#print axioms activeRows_spec
#print axioms mem_schedRows
#print axioms list_endpoints
#print axioms active_in_list
#print axioms active_endpoint
#print axioms endpoint_iff
#print axioms rows_reg
#print axioms hact_rust
end AspisRefine.ActiveW10
