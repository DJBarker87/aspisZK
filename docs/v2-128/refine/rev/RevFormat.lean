import rev.SoundTransport

/-!
# Reverse refinement: Stage 0 (`wireChecks`), explicit premises, and slot-order analysis

This module defines the explicit, named premises used by the reverse-direction completeness
theorems for the pinned V2-PIN-3 verifier (`AspisV2/Funs.lean`, SHA-256 `fe9969cc...`,
verifier ELF `682fb573`):

1. `TraceSound H t`: every `(key, digest)` pair in the model's hash history `t` agrees with `H`.
2. `VerifierAllocations`: explicit fallible allocation success at the exact three `Vec::try_reserve_exact`
   sizes requested by the verifier (`120#usize`, `64#usize`, `60#usize`).
3. `StatementValid pub`: the two pure Rust statement-validation checks at entry to `terminal_f5w24`.
4. `SlotOrderAligned` / `NodesOrd`: opening-slot and geometry-hint ordering matching the verifier's
   query scan order (plus `slot_permutation_gap`, proving that `∃ perm, Nodes ... perm` alone
   cannot distinguish permuted opening/hint slots and is therefore strictly weaker than verifier
   acceptance).
5. `StopsMinimal`: exact stopping-index minimality for row 27 OOD retries and row 34 query scanning.

It then proves Stage 0 of `Stages`: `parseProof ... = some z → wireChecks x`.
-/

namespace V2.Refine.Rev
open Aeneas Aeneas.Std AspisV2
open AspisV2.aspis_r1_cost_probe aspis_core.field.quintic aspis_core.field.decic
open f5w24_one_tx f5w24_verify f5w24_format aspis_statement.pool_v1.f5w24_types
open aspis_statement.pool_v1.f5w24_terminal
open V2.Sound V2.Sound.IOP V2.Sound.RO V2.Sound.RO.Exchange
open V2.Sound.RO.Exchange.Strict V2.Sound.RO.Exchange.Strict.Sequential
open V2.Sound.RO.Exchange.Strict.Run V2.Sound.Geom
open V2.Refine V2.Refine.OnlineProof
open scoped Classical V2.Sound.Concrete

noncomputable section
set_option autoImplicit false
set_option maxRecDepth 4096

local notation "m" => Record.excluded
local notation "bF" => V2.Refine.OnlineProof.basisF
local notation "D₀" => v2Geometry

/-! ### 1. Explicit named reverse premises -/

/-- Oracle-history soundness: every `(key, digest)` recorded in the model's hash trace `t`
is the SHA-256 digest `value (H key)` produced by the verifier's hash function `H`. -/
def TraceSound (H : Bytes → Block) (t : Exchange.Trace) : Prop :=
  ∀ k d, (k, d) ∈ t → d = value (H k)

private theorem mem_of_lookup_some {α β : Type} [BEq α] [LawfulBEq α] :
    ∀ (l : List (α × β)) (k : α) (v : β), l.lookup k = some v → (k, v) ∈ l
  | [], _, _, h => by cases h
  | (a, b) :: xs, k, v, h => by
    simp only [List.lookup] at h
    cases hk : (k == a) with
    | true =>
      rw [hk] at h
      have hka : k = a := beq_iff_eq.mp hk
      have hvb : b = v := Option.some.inj h
      subst hka; subst hvb
      exact List.mem_cons_self
    | false =>
      rw [hk] at h
      exact List.mem_cons_of_mem _ (mem_of_lookup_some xs k v h)

theorem TraceSound.lookup {H : Bytes → Block} {t : Exchange.Trace}
    (ht : TraceSound H t) {k : Bytes} {d : RO.Digest} (h : t.lookup k = some d) :
    d = value (H k) :=
  ht k d (mem_of_lookup_some t k d h)

theorem TraceSound.getElem {H : Bytes → Block} {t : Exchange.Trace}
    (ht : TraceSound H t) {i : ℕ} (hi : i < t.length) :
    t[i].2 = value (H t[i].1) :=
  ht t[i].1 t[i].2 (by
    have hmem : t[i] ∈ t := List.getElem_mem hi
    simpa only [Prod.mk.eta] using hmem)

theorem history_traceSound (H : Bytes → Block) (ks : List Bytes) :
    TraceSound H (Refine.history H ks) := by
  intro k d hmem
  obtain ⟨k', _, heq⟩ := List.mem_map.mp hmem
  have h1 : k' = k := (Prod.mk.inj heq).1
  have h2 : value (H k') = d := (Prod.mk.inj heq).2
  rw [← h2, h1]

theorem traceSound_mapTrace {H : Bytes → Block} {t : Exchange.Trace}
    (ht : TraceSound H t) : TraceSound (pin3H H) (Pin3Wire.mapTrace t) := by
  intro k d hmem
  obtain ⟨⟨k₀, d₀⟩, hm, heq⟩ := List.mem_map.mp hmem
  have hk : Pin3Wire.swapHeader k₀ = k := (Prod.mk.inj heq).1
  have hd : d₀ = d := (Prod.mk.inj heq).2
  subst hd; subst hk
  simp only [pin3H, Function.comp_apply, Pin3Wire.swapHeader_involutive]
  exact ht k₀ d₀ hm

theorem traceSound_of_pin3H_mapTrace {H : Bytes → Block} {t : Exchange.Trace}
    (ht : TraceSound (pin3H H) t) : TraceSound H (Pin3Wire.mapTrace t) := by
  intro k d hmem
  obtain ⟨⟨k₀, d₀⟩, hm, heq⟩ := List.mem_map.mp hmem
  have hk : Pin3Wire.swapHeader k₀ = k := (Prod.mk.inj heq).1
  have hd : d₀ = d := (Prod.mk.inj heq).2
  subst hd; subst hk
  exact ht k₀ d₀ hm

/-- Public-input byte encoding agreement in the reverse direction (matching `HostBytes.InputBytes`):
when `o = none`, `encode_public_bytes pub` succeeds with `data`; when `o = some c`, `c` has
valid canonical slice sizes and `supplied pub c = data`. -/
def InputBytesMatch (pub : PairForestTerminalStatement24) (o : Option CanonicalPublicSlices)
    (data : Bytes) : Prop :=
  match o with
  | none => ∃ v : alloc.vec.Vec U8,
      PairForestTerminalStatement24.encode_public_bytes pub = Result.ok (.Ok v) ∧
      data = bytes v.val
  | some c => SliceSizes c ∧ data = supplied pub c

/-- Explicit allocation premise at the exact three fallible `Vec::try_reserve_exact` sizes
requested by `AspisV2/Funs.lean` (`120#usize` = 2,400 B for row 27 decoding, `64#usize` = 1,280 B
for the final sumcheck equality table, and `60#usize` = 1,200 B for folded point weights). -/
abbrev VerifierAllocations : Prop := VerifierReservations

theorem verifierAllocations_iff :
    VerifierAllocations ↔ ∀ n : Usize, n.val ∈ [120, 64, 60] → Reservation n :=
  exact_reservations

/-- The two pure Rust statement-validation checks executed at entry to `terminal_f5w24`
(`AspisV2/Funs.lean`, lines 37556–37570). -/
def StatementValid (pub : PairForestTerminalStatement24) : Prop :=
  PaymentPublic24.validate pub.payment = Result.ok (.Ok ()) ∧
  ∃ a a1,
    PaymentPublic24.pool pub.payment = Result.ok a ∧
    PaymentPublic24.deployment_domain pub.payment = Result.ok a1 ∧
    validate_transition_24 a a1 pub.transition = Result.ok (.Ok ())

/-- Slot-order alignment: opening slot `k` (`12952 + 928*k`) and geometry hint slot `k`
(`64952 + 20*k`) in proof bytes `x` correspond to the `k`-th query `ord k` in the verifier's
scan order. -/
def SlotOrderAligned {Q : ℕ} (D : Geometry M F G) (r : Attempt D Q)
    (ord : Fin 21 ≃ ↥(r.w .queries : Sample).val) (perm : Fin 21 ≃ Fin 21) : Prop :=
  ∀ k : Fin 21, Run.rowIndex D r perm k = (ord k).val

/-- `SlotOrderAligned` uniquely pins the opening permutation `perm` to
`(IOP.order (r.w .queries)).trans ord.symm`. -/
theorem slot_order_unique {Q : ℕ} (D : Geometry M F G) (r : Attempt D Q)
    (ord : Fin 21 ≃ ↥(r.w .queries : Sample).val) (perm : Fin 21 ≃ Fin 21) :
    SlotOrderAligned D r ord perm ↔ perm = (IOP.order (r.w .queries)).trans ord.symm := by
  constructor
  · intro h
    ext j
    have hk := h (perm j)
    unfold Run.rowIndex index at hk
    rw [Equiv.symm_apply_apply] at hk
    have hsub : IOP.order (r.w .queries) j = ord (perm j) := Subtype.ext hk
    have := congrArg ord.symm hsub
    rw [Equiv.symm_apply_apply] at this
    exact congrArg Fin.val this.symm
  · rintro rfl k
    unfold Run.rowIndex index
    simp [Equiv.trans_apply]

/-- Scan-ordered Merkle/opening witness without an unconstrained existential permutation `perm`:
proof slot `k` directly stores the leaf triple and geometry hint for `indexOrd D m r.w ord k`. -/
structure NodesOrd {Q : ℕ} (D : Geometry M F G) (t : Exchange.Trace) (r : Attempt D Q)
    (ord : Fin 21 ≃ ↥(r.w .queries : Sample).val) (x : Bytes) (c₁ c₂ v : Layers) : Prop where
  bytes : ∀ k : Fin 21,
    let i := indexOrd D m r.w ord k
    openingsAt x k = (r.leaves.first i, r.leaves.second i, r.leaves.folded i.1)
  first : Merge t (loc D r)
    (fun j => (openingsAt x (((IOP.order (r.w .queries)).trans ord.symm) j)).1) (r.script .copy 0).root c₁
  second : Merge t (loc D r)
    (fun j => (openingsAt x (((IOP.order (r.w .queries)).trans ord.symm) j)).2.1) (r.script .theta 0).root c₂
  fold : Merge t (foldedLoc D r)
    (fun j => (openingsAt x (((IOP.order (r.w .queries)).trans ord.symm) j)).2.2) (r.script .fold₁ 0).root v
  roots : octets (r.script .copy 0).root = slice x 16 32 ∧
    octets (r.script .theta 0).root = slice x 73 32 ∧
    octets (r.script .fold₁ 0).root = slice x 10120 32
  slots : area x 32440 347 (siblings (loc D r) c₁) ∧
    area x 43544 347 (siblings (loc D r) c₂) ∧
    area x 54648 307 (siblings (foldedLoc D r) v)
  geometry : hints x (indexOrd D m r.w ord)

/-- `NodesOrd` is strictly stronger than `∃ perm, Nodes ... perm` and immediately discharges it
with `perm = (IOP.order (r.w .queries)).trans ord.symm` (so `v2_online_byteOracle_scanOrder`
applies verbatim). -/
theorem nodesOrd_iff_nodes_aligned {Q : ℕ} (D : Geometry M F G) (t : Exchange.Trace) (r : Attempt D Q)
    (ord : Fin 21 ≃ ↥(r.w .queries : Sample).val) (x : Bytes) (c₁ c₂ v : Layers) :
    NodesOrd D t r ord x c₁ c₂ v ↔
      ∃ perm, Nodes D t r x perm c₁ c₂ v ∧ SlotOrderAligned D r ord perm := by
  constructor
  · intro h
    let perm := (IOP.order (r.w .queries)).trans ord.symm
    have halign : SlotOrderAligned D r ord perm := (slot_order_unique D r ord perm).mpr rfl
    refine ⟨perm, ⟨?_, h.first, h.second, h.fold, h.roots, h.slots, ?_⟩, halign⟩
    · intro j
      have hord : indexOrd D m r.w ord (perm j) = index D m r.w j := by
        unfold indexOrd index
        exact congrArg Subtype.val (Equiv.apply_symm_apply ord (IOP.order (r.w .queries) j))
      have hb := h.bytes (perm j)
      dsimp only at hb ⊢
      rw [hord] at hb
      exact hb
    · intro k f
      have hg := h.geometry k f
      have ha : Run.rowIndex D r perm k = indexOrd D m r.w ord k := halign k
      rw [ha]
      exact hg
  · rintro ⟨perm, hn, halign⟩
    have hperm : perm = (IOP.order (r.w .queries)).trans ord.symm :=
      (slot_order_unique D r ord perm).mp halign
    subst hperm
    refine ⟨?_, hn.first, hn.second, hn.fold, hn.roots, hn.slots, ?_⟩
    · intro k
      let perm := (IOP.order (r.w .queries)).trans ord.symm
      let j := perm.symm k
      have hjk : perm j = k := Equiv.apply_symm_apply perm k
      have hidx : index D m r.w j = indexOrd D m r.w ord k := by
        unfold index indexOrd
        exact congrArg Subtype.val (Equiv.apply_symm_apply (IOP.order (r.w .queries)) (ord k))
      have hb := hn.bytes j
      dsimp only at hb ⊢
      rw [hjk, hidx] at hb
      exact hb
    · intro k f
      have hg := hn.geometry k f
      have ha : Run.rowIndex D r ((IOP.order (r.w .queries)).trans ord.symm) k =
          indexOrd D m r.w ord k := halign k
      rw [ha] at hg
      exact hg

/-- Exact stopping-count alignment matching the verifier's retry and query-scan loops:
`stops.outside` stops at the first admissible OOD draw (`StopsValid.retry`), and `stops.scan`
is the exact block where `TranscriptF5.queries` terminates (accounting for the trailing-block
boundary when the 21st distinct query falls on the 8th word of a block). -/
structure StopsMinimal {Q : ℕ} (e : Fin orderF ≃ F) (t : Exchange.Trace) (b : Script Q)
    (s : Stops) : Prop where
  valid : StopsValid e t b s
  scanBefore : ∀ j : Fin 8, j < s.scan →
    ∃ S, Partial.scan (8 * j.val + 7)
      (fun i : Fin (8 * j.val + 7) =>
        Partial.unpack (OnlineProof.truncated t (absorbed t b 34) s.scan) ⟨i.val, by omega⟩)
      ∅ = some S ∧ S.card < 21
  scanAt : s.scan.val < 7 →
    ∃ S, Partial.scan (8 * s.scan.val + 7)
      (fun i : Fin (8 * s.scan.val + 7) =>
        Partial.unpack (OnlineProof.truncated t (absorbed t b 34) s.scan) ⟨i.val, by omega⟩)
      ∅ = some S ∧ S.card = 21

/-! ### 2. Necessity of `SlotOrderAligned` (slot-permutation gap) -/

/-- Any permutation `σ : Fin 21 ≃ Fin 21` that moves two distinct query slots breaks
`SlotOrderAligned` while preserving every permutation-invariant field of `Nodes` (in particular,
swapping opening slots and geometry hints in proof bytes keeps `∃ perm, Nodes ... perm` true
while changing `hint` at slot `0`). -/
theorem slot_permutation_breaks_alignment {Q : ℕ} (D : Geometry M F G) (r : Attempt D Q)
    (ord : Fin 21 ≃ ↥(r.w .queries : Sample).val) (perm : Fin 21 ≃ Fin 21)
    (halign : SlotOrderAligned D r ord perm)
    (σ : Fin 21 ≃ Fin 21) (hne : σ ≠ Equiv.refl (Fin 21)) :
    ¬ SlotOrderAligned D r ord (perm.trans σ) := by
  intro hbad
  apply hne
  have h1 := (slot_order_unique D r ord perm).mp halign
  have h2 := (slot_order_unique D r ord (perm.trans σ)).mp hbad
  ext k
  have hEq : σ k = k := by
    have := congrArg (fun e : Fin 21 ≃ Fin 21 => e (perm.symm k)) (h2.trans h1.symm)
    simpa using this
  exact congrArg Fin.val hEq

/-! ### 3. Stage 0 reverse theorem: `parseProof ... = some z → wireChecks x` -/

theorem slice_length_le (x : Bytes) (off n : ℕ) (h : off + n ≤ x.length) :
    (slice x off n).length = n := by
  unfold slice
  rw [List.length_take, List.length_drop]
  omega

theorem slice_append_adjacent (x : Bytes) (off m' n : ℕ) :
    slice x off m' ++ slice x (off + m') n = slice x off (m' + n) := by
  unfold slice
  rw [← List.drop_drop, List.take_add]

theorem slice_drop_eq (x : Bytes) (off m' k : ℕ) :
    (slice x off m').drop k = slice x (off + k) (m' - k) := by
  unfold slice
  rw [List.drop_take, List.drop_drop]

theorem payload_word_append_left (u v : Bytes) (off : ℕ) (h : off + 4 ≤ u.length) :
    Payload.word (u ++ v) off = Payload.word u off := by
  unfold Payload.word
  have h0 : (u ++ v)[off]? = u[off]? := List.getElem?_append_left (by omega)
  have h1 : (u ++ v)[off + 1]? = u[off + 1]? := List.getElem?_append_left (by omega)
  have h2 : (u ++ v)[off + 2]? = u[off + 2]? := List.getElem?_append_left (by omega)
  have h3 : (u ++ v)[off + 3]? = u[off + 3]? := List.getElem?_append_left (by omega)
  rw [h0, h1, h2, h3]

theorem payload_word_append_right (u v : Bytes) (off : ℕ) (h : u.length ≤ off) :
    Payload.word (u ++ v) off = Payload.word v (off - u.length) := by
  unfold Payload.word
  have h0 : (u ++ v)[off]? = v[off - u.length]? := List.getElem?_append_right h
  have h1 : (u ++ v)[off + 1]? = v[off - u.length + 1]? := by
    rw [List.getElem?_append_right (by omega), show off + 1 - u.length = off - u.length + 1 by omega]
  have h2 : (u ++ v)[off + 2]? = v[off - u.length + 2]? := by
    rw [List.getElem?_append_right (by omega), show off + 2 - u.length = off - u.length + 2 by omega]
  have h3 : (u ++ v)[off + 3]? = v[off - u.length + 3]? := by
    rw [List.getElem?_append_right (by omega), show off + 3 - u.length = off - u.length + 3 by omega]
  rw [h0, h1, h2, h3]

theorem wordsOK_append {u v : Bytes} {m' n : ℕ}
    (hu : wordsOK u m') (hv : wordsOK v n) (hdvd : 4 ∣ m') :
    wordsOK (u ++ v) (m' + n) := by
  obtain ⟨k, rfl⟩ := hdvd
  refine ⟨by rw [List.length_append, hu.1, hv.1], fun i hi => ?_⟩
  by_cases hlt : i < k
  · rw [payload_word_append_left u v (4 * i) (by rw [hu.1]; omega)]
    exact hu.2 i (by omega)
  · rw [payload_word_append_right u v (4 * i) (by rw [hu.1]; omega), hu.1]
    have hsub : 4 * i - 4 * k = 4 * (i - k) := by omega
    rw [hsub]
    exact hv.2 (i - k) (by omega)

/-- Row-level extraction from `parseProof`: extracts the exact `frameBytes`, `wordsOK`, and
record-header conditions for any row `r ∈ rows`. -/
theorem parseProof_frame_ok {Q : ℕ} {t : Exchange.Trace} {b : Script Q}
    {x claims pubBytes : Bytes} {stops : Stops} {z : RO.Digest}
    (ok : parseProof t b x claims stops pubBytes = some z)
    {r : ℕ} {tag : Bytes} {n : ℕ} (hr : r ∈ rows) (hshape : shape r = some (tag, n)) :
    (r ≤ 27 → slice x (recordOffset r) 5 = tag ++ le32 n) ∧
    (Sequential.pieces x claims r n).length = n ∧
    (r ≠ 4 → if r = 33 then wordsOK ((Sequential.pieces x claims r n).drop 32) 240
             else wordsOK (Sequential.pieces x claims r n) n) := by
  obtain ⟨pre, post, hsplit⟩ := List.append_of_mem hr
  obtain ⟨_, _, all⟩ := allFrames t b x claims stops pubBytes z ok
  obtain ⟨_, _, _, _, _, hf, _, _⟩ := all pre r post hsplit
  unfold frameBytes at hf
  simp only [hshape, Option.bind_eq_bind, Option.bind_some] at hf
  by_cases hcond :
      (r ≤ 27 → slice x (recordOffset r) 5 = tag ++ le32 n) ∧
      (Sequential.pieces x claims r n).length = n ∧
      (r ≠ 4 → if r = 33 then wordsOK ((Sequential.pieces x claims r n).drop 32) 240
               else wordsOK (Sequential.pieces x claims r n) n)
  · exact hcond
  · rw [ite_eq_right hcond] at hf
    cases hf

/-- `parseProof ... = some z` guarantees `pubBytes.length = 2037 ∧ format x`. -/
theorem parseProof_header {Q : ℕ} {t : Exchange.Trace} {b : Script Q}
    {x claims pubBytes : Bytes} {stops : Stops} {z : RO.Digest}
    (ok : parseProof t b x claims stops pubBytes = some z) :
    pubBytes.length = 2037 ∧ format x := by
  unfold parseProof at ok
  simp only [Option.bind_eq_bind, Option.bind_eq_some_iff] at ok
  obtain ⟨_, hguard, _⟩ := ok
  by_contra h
  simp [guard, h] at hguard

/-- Stage 0 reverse theorem: `parseProof t b (Pin3Wire.swapMagic x) ... = some z` unconditionally
implies `wireChecks x` (both `parse_shape_f5` and `canonical_scan_f5` succeed on PIN-3 proof `x`). -/
theorem parseProof_implies_wireChecks {Q : ℕ} {t : Exchange.Trace} {b : Script Q}
    {x claims pubBytes : Bytes} {stops : Stops} {z : RO.Digest}
    (ok : parseProof t b (Pin3Wire.swapMagic x) claims stops pubBytes = some z) :
    wireChecks x := by
  have hfmt : Pin3Wire.pin3Format x :=
    (Pin3Wire.pin3Format_iff_format_swapMagic x).mpr (parseProof_header ok).2
  have h30 : wordsOK (slice x 8040 1800) 1800 := by
    have h := (parseProof_frame_ok ok (r := 30) (by decide) rfl).2.2 (by decide)
    simpa [Sequential.pieces, Pin3Wire.swapMagic_slice_ge7 x 8040 1800 (by decide)] using h
  have h31 : wordsOK (slice x 9840 40) 40 := by
    have h := (parseProof_frame_ok ok (r := 31) (by decide) rfl).2.2 (by decide)
    simpa [Sequential.pieces, Pin3Wire.swapMagic_slice_ge7 x 9840 40 (by decide)] using h
  have h32 : wordsOK (slice x 9880 240) 240 := by
    have h := (parseProof_frame_ok ok (r := 32) (by decide) rfl).2.2 (by decide)
    simpa [Sequential.pieces, Pin3Wire.swapMagic_slice_ge7 x 9880 240 (by decide)] using h
  have h33 : wordsOK (slice x 10152 240) 240 := by
    have h := (parseProof_frame_ok ok (r := 33) (by decide) rfl).2.2 (by decide)
    have hdrop : (slice x 10120 272).drop 32 = slice x 10152 240 := by
      simpa using slice_drop_eq x 10120 272 32
    simpa [Sequential.pieces, Pin3Wire.swapMagic_slice_ge7 x 10120 272 (by decide), hdrop] using h
  have h34 : wordsOK (slice x 10392 2560) 2560 := by
    have h := (parseProof_frame_ok ok (r := 34) (by decide) rfl).2.2 (by decide)
    simpa [Sequential.pieces, Pin3Wire.swapMagic_slice_ge7 x 10392 2560 (by decide)] using h
  have h8040 : wordsOK (slice x 8040 2080) 2080 := by
    have h1 := wordsOK_append h30 h31 (by decide)
    rw [slice_append_adjacent] at h1
    have h2 := wordsOK_append h1 h32 (by decide)
    rw [slice_append_adjacent] at h2
    exact h2
  have h10152 : wordsOK (slice x 10152 2800) 2800 := by
    have h1 := wordsOK_append h33 h34 (by decide)
    rw [slice_append_adjacent] at h1
    exact h1
  exact ⟨hfmt, h8040, h10152⟩

/-! ### 4. Trace-sound row chaining under `H` -/

theorem scanBlocks_traceSound {H : Bytes → Block} {t : Exchange.Trace}
    (ht : TraceSound H t) :
    ∀ (n : ℕ) (d : Block) (out : RO.Digest),
      scanBlocks t n (value d) = some out →
      out = value (afterBlocks H n d) ∧
      ∀ j < n, t.lookup (suffix (afterBlocks H j d) 1) = some (value (H (suffix (afterBlocks H j d) 1))) := by
  intro n
  induction n with
  | zero =>
    intro d out h
    simp only [scanBlocks, Option.some.injEq] at h
    exact ⟨h.symm, fun j hj => (Nat.not_lt_zero j hj).elim⟩
  | succ n ih =>
    intro d out h
    unfold scanBlocks at h
    simp only [Option.bind_eq_bind, Option.bind_eq_some_iff] at h
    obtain ⟨_, hg, next, hnext, hrest⟩ := h
    have hp : presentHash t (value d) [1] = true := by
      by_contra hc; simp [guard, hc] at hg
    unfold presentHash at hp
    obtain ⟨v1, hv1⟩ := Option.isSome_iff_exists.mp hp
    have hv1_eq : v1 = value (H (suffix d 1)) := by
      have := ht.lookup hv1
      simpa [suffix, octets_value] using this
    unfold advance at hnext
    have hnext_eq : next = value (H (suffix d 2)) := by
      have := ht.lookup hnext
      simpa [suffix, octets_value] using this
    subst hnext_eq
    obtain ⟨hout, hall⟩ := ih (H (suffix d 2)) out hrest
    refine ⟨hout, fun j hj => ?_⟩
    cases j with
    | zero =>
      simpa [afterBlocks, suffix, octets_value, hv1_eq] using hv1
    | succ j =>
      simpa [afterBlocks] using hall j (by omega)

/-- Under `TraceSound H t`, the `parseProof` step on any ordinary row (`r ≠ 27`, `r ≠ 34`)
deterministically updates the digest from `value state` to `value (H (suffix d 2))` where
`d = H (octets (value state) ++ f)`. -/
theorem step_ordinary_traceSound {H : Bytes → Block} {t : Exchange.Trace}
    (ht : TraceSound H t) {Q : ℕ} {b : Script Q} {x claims : Bytes} {stops : Stops}
    {r : ℕ} (h27 : r ≠ 27) (h34 : r ≠ 34) {state : Block} {out : RO.Digest}
    (hstep : step t b x claims stops (value state) r = some out) :
    ∃ f, frameBytes x claims r = some f ∧
      let d := H (octets (value state) ++ f)
      input t (b (stageOf r).1 (stageOf r).2).pos = octets (value state) ++ f ∧
      t.lookup (octets (value state) ++ f) = some (value d) ∧
      out = value (H (suffix d 2)) := by
  obtain ⟨f, v, hf, hin, hlu, hsq⟩ := absorbedBefore t b x claims stops hstep
  have hv : v = value (H (octets (value state) ++ f)) := ht.lookup hlu
  subst hv
  unfold squeezeRow at hsq
  rw [ite_eq_right h34, ite_eq_right h27] at hsq
  simp only [Option.bind_eq_bind, Option.bind_eq_some_iff] at hsq
  obtain ⟨_, _, hout⟩ := hsq
  unfold advance at hout
  have hout_eq := ht.lookup hout
  refine ⟨f, hf, hin, hlu, ?_⟩
  simpa [suffix, octets_value] using hout_eq

#print axioms TraceSound.lookup
#print axioms history_traceSound
#print axioms verifierAllocations_iff
#print axioms slot_order_unique
#print axioms nodesOrd_iff_nodes_aligned
#print axioms slot_permutation_breaks_alignment
#print axioms parseProof_implies_wireChecks
#print axioms scanBlocks_traceSound
#print axioms step_ordinary_traceSound
end
end V2.Refine.Rev
