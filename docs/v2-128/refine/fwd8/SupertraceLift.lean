import fwd8.TraceFromClean
import fwd8.DecoderBridge
import fwd8.ScaledLineRefine

/-!
# Interleaved Supertrace Lifting and Scan-Order Extraction (`fwd8.SupertraceLift`)

Lifts the verifier's parsed transcript and openings from the verifier-only history
`t₀ := Refine.history H ks` to ANY clean lifted byte-oracle supertrace `t = Exchange.byteRun u Q [] y`
containing all verifier calls (`TraceContains t (value ∘ H) ks`), handling arbitrary interleaved
adversary queries and duplicate identical keys:

1. `orderedStates_of_clean_lift` & `leafInjective_of_clean_lift` & `uncontested_of_clean_lift`:
   derive `OrderedStates t Q`, `Uncontested v2EquivFDec t Q`, and `LeafInjective t` directly from
   `Exchange.Lift v2EquivFDec u Q t logL` and `RO.Clean (fun _ _ _ => False) logL` (eliminating
   `TraceConditions` and `LeafInjective`).
2. `recorded_parse_of_trace`: generalizes `RecordedParse.recorded_parse` from `history H ks` to
   any key-consistent trace `t` of length `Q`.
3. `supertrace_lift_reader`: lifts `parseProof`, `Recorded t v2EquivFDec l_t`, `StopsValid`,
   `ScanTest`, and `absorbed` agreement from `t₀` to the full interleaved supertrace `t`.
4. `queries_ordered` & `traceScanTuple_eq_lines`: proves directly from the verifier's `words_loop`
   and `blocks_loop` (`Words.lean`, `Blocks.lean`) that `partialScanOrdered` and `traceScanTuple`
   on `t` produce the verifier's scan-order 21-tuple `r.lines` (replacing `QueryOrderAligned`).
5. `supertrace_coins_eq`: proves that every coin drawn by `Online.attempt v2EquivFDec v2Geometry
   v2PackingDec t log_t success_t leaves` matches the verifier's exact values (`SourceCoins` on `t`)
   and its `packet.body` matches `t₀`'s `packet.body`, allowing direct reuse of all passed arithmetic
   theorems on `t`.
-/

open Finset
open scoped Classical V2.Sound.Concrete
noncomputable section
set_option autoImplicit false
set_option maxRecDepth 4096

namespace V2.Refine.Fwd8

open Aeneas Aeneas.Std AspisV2
open AspisV2.aspis_r1_cost_probe aspis_core.field.quintic aspis_core.field.decic
open f5w24_one_tx f5w24_verify f5w24_format aspis_statement.pool_v1.f5w24_types
open V2.Sound V2.Sound.IOP V2.Sound.RO V2.Sound.RO.Exchange
open V2.Sound.RO.Exchange.Strict V2.Sound.RO.Exchange.Strict.Sequential
open V2.Sound.RO.Exchange.Strict.Run
open V2.Sound.Geom V2.Sound.GeomDec
open V2.Refine V2.Refine.OnlineProof

/-! ### Part 1: Deriving `OrderedStates`, `Uncontested`, and `LeafInjective` from `Lift` + `Clean` -/

theorem orderedStates_of_clean_lift {Q : ℕ} {e : Fin orderF ≃ F} {u : Exchange.User}
    {t : Exchange.Trace} {logL : Log Bytes (RO.Raw (v2 e))}
    (v : Exchange.Lift e u Q t logL) (ok : Clean (fun _ _ _ => False) logL) :
    OrderedStates t Q where
  size := lift_length v
  first := fun hl => freshAt_of_lookup (lift_length v) (lift_consistent v) hl
  separate := fun hx hy hsx hely => clean_lift_separate v ok hx hy hsx hely
  earlier := fun hfa hfb hsx hcy => clean_lift_earlier v ok hfa hfb hsx hcy

theorem uncontested_of_clean_lift {Q : ℕ} {e : Fin orderF ≃ F} {u : Exchange.User}
    {t : Exchange.Trace} {logL : Log Bytes (RO.Raw (v2 e))}
    (v : Exchange.Lift e u Q t logL) :
    Uncontested e t Q :=
  clean_lift_uncontested v

theorem leafInjective_of_clean_lift {Q : ℕ} {e : Fin orderF ≃ F} {u : Exchange.User}
    {t : Exchange.Trace} {logL : Log Bytes (RO.Raw (v2 e))}
    (v : Exchange.Lift e u Q t logL) (ok : Clean (fun _ _ _ => False) logL) :
    LeafInjective t :=
  clean_lift_leaf_injective v ok

/-! ### Part 2: Generalizing `recorded_parse` to any key-consistent trace `t` of length `Q` -/

theorem original_producer_of_trace {Q : ℕ} {e : Fin orderF ≃ F} {t : Exchange.Trace}
    (hlen : t.length = Q) (hc : TraceConsistent t)
    {x : Bytes} {y : Digest} (hit : t.lookup x = some y) (free : NoSlot x) :
    ∃ a : Fin Q, producerAt e t a ∧ input t a = x ∧ output t a = y := by
  obtain ⟨a, hf⟩ := freshAt_of_lookup hlen hc hit
  have hinp : input t a = x := by unfold input; rw [hf.1]; rfl
  have hout : output t a = y := by unfold output; rw [hf.1]; rfl
  refine ⟨a, ⟨fun b hlt => by rw [hinp]; exact freshAt_lt_ne hlen hf b hlt,
    by rw [hinp]; exact hf.2, unassigned hf.1 free⟩, hinp, hout⟩

private theorem progress_push_trace {Q : ℕ} {e : Fin orderF ≃ F} {t : Exchange.Trace}
    (hlen : t.length = Q) (hc : TraceConsistent t)
    {j : Script Q} {seen : List Coord} {c : ℕ} {d : Digest} {log : List (Fin Q)}
    {p : Coord} {x : Bytes} {y root : Digest}
    (old : Progress e t j seen c d log)
    (later : c < mark p) (prev : p ≠ (.copy, 0))
    (read : input t (j p.1 p.2).pos = x)
    (hit : t.lookup x = some y) (free : NoSlot x)
    (parsed : parse x = .ask p.1 p.2 x d root) :
    ∃ l, Steps e t (mark p) l ∧ l.head?.map (output t) = some y ∧
      (∀ q ∈ p :: seen, mark q ≤ mark p ∧ Located t l j q) ∧
      l.length = log.length + 1 := by
  obtain ⟨a, prod, inp, out⟩ := original_producer_of_trace (e := e) hlen hc hit free
  have keyEq : Strict.key t a = .ask p.1 p.2 x d root := by rw [Strict.key, inp, parsed]
  refine ⟨a :: log, .push a old.steps prod ?_ later.le ?_, by simp [out], ?_, rfl⟩
  · rw [keyEq, old.head]
    rcases p with ⟨i, k⟩
    cases i <;> cases k <;> first | rfl | contradiction
  · intro i k _ labelEq
    simp only [keyEq, label, decide_eq_true_eq] at labelEq
    rw [← labelEq.1, ← labelEq.2]
    exact ⟨later, le_rfl⟩
  · intro q mem
    rcases List.mem_cons.mp mem with rfl | hq
    · exact ⟨le_rfl, ⟨a, d, root, log⟩, by rw [findSlot, keyEq, inp]; simp, inp.trans read.symm⟩
    obtain ⟨le, v, found, eq⟩ := old.known q hq
    have ne : ¬(q.1 = p.1 ∧ q.2 = p.2 ∧ x = input t a) :=
      fun he => (not_lt_of_ge le) (by rw [Prod.ext he.1 he.2.1]; exact later)
    exact ⟨le.trans later.le, v, by rw [findSlot, keyEq]; exact (ite_eq_right ne).trans found, eq⟩

private theorem clock_advance_trace {Q : ℕ} {e : Fin orderF ≃ F} {t : Exchange.Trace}
    (hlen : t.length = Q) (hc : TraceConsistent t)
    {j : Script Q} {seen : List Coord} {c : ℕ} {d : Digest} {log : List (Fin Q)}
    {x : Bytes} {y : Digest} {n : ℕ}
    (old : Progress e t j seen c d log)
    (good : ∀ p ∈ seen, Visible p)
    (hit : t.lookup x = some y) (free : NoSlot x)
    (parsed : parse x = .ask .copy n x d 0) (aux : n = 5 ∨ n = 6) :
    ∃ l, Progress e t j seen c y l ∧ l.length = log.length + 1 := by
  obtain ⟨a, prod, inp, out⟩ := original_producer_of_trace (e := e) hlen hc hit free
  have ke : Strict.key t a = .ask .copy n x d 0 := by rw [Strict.key, inp, parsed]
  refine ⟨a :: log, ⟨.push a old.steps prod ?_ le_rfl ?_, by simp [out], ?_⟩, rfl⟩
  · rw [ke, old.head]
    rcases aux with rfl | rfl <;> rfl
  · intro i k hk lab
    simp only [ke, label, decide_eq_true_eq] at lab
    rw [← lab.1, ← lab.2] at hk
    change n < 1 at hk
    omega
  · intro p hp
    obtain ⟨le, v, found, eq⟩ := old.known p hp
    have ne : ¬(p.1 = .copy ∧ p.2 = n ∧ x = input t a) := by
      intro h
      have same : p = (.copy, n) := Prod.ext h.1 h.2.1
      rcases aux with rfl | rfl
      · exact (good p hp).1 same
      · exact (good p hp).2 same
    exact ⟨le, v, by rw [findSlot, ke]; exact (ite_eq_right ne).trans found, eq⟩

private theorem clock_scan_trace {Q : ℕ} {e : Fin orderF ≃ F} {t : Exchange.Trace}
    (hlen : t.length = Q) (hc : TraceConsistent t)
    {j : Script Q} {seen : List Coord} {c : ℕ} {d : Digest} {log : List (Fin Q)}
    (old : Progress e t j seen c d log) (good : ∀ p ∈ seen, Visible p)
    {n : ℕ} {y : Digest} (hit : scanBlocks t n d = some y) :
    ∃ l, Progress e t j seen c y l ∧ l.length = log.length + n := by
  induction n generalizing d log with
  | zero => exact ⟨log, Option.some.inj hit ▸ old, rfl⟩
  | succ n ih =>
    simp only [scanBlocks, Option.bind_eq_bind, Option.bind_eq_some_iff] at hit
    obtain ⟨_, _, v, hv, next⟩ := hit
    obtain ⟨free, parsed⟩ := parse_advance d [] (by decide)
    obtain ⟨u, st, sz⟩ := clock_advance_trace hlen hc old good hv free parsed (.inr rfl)
    obtain ⟨z, fin, len⟩ := ih st next
    exact ⟨z, fin, by omega⟩

private theorem clock_squeeze_trace {Q : ℕ} {e : Fin orderF ≃ F} {t : Exchange.Trace}
    (hlen : t.length = Q) (hc : TraceConsistent t)
    {j : Script Q} {seen : List Coord} {c : ℕ} {d : Digest} {log : List (Fin Q)}
    (old : Progress e t j seen c d log) (good : ∀ p ∈ seen, Visible p)
    {r : ℕ} {s : Stops} {y : Digest} (hit : squeezeRow t s r d = some y) :
    ∃ l, Progress e t j seen c y l ∧ l.length ≤ log.length + extra r := by
  by_cases q : r = 34
  · simp only [squeezeRow, q, ↓reduceIte] at hit
    obtain ⟨l, fin, len⟩ := clock_scan_trace hlen hc old good hit
    exact ⟨l, fin, by rw [extra, ite_eq_left q]; omega⟩
  by_cases o : r = 27
  · rw [squeezeRow, ite_eq_right q, ite_eq_left o] at hit
    simp only [Option.bind_eq_bind, Option.bind_eq_some_iff] at hit
    obtain ⟨_, _, v, hv, seed⟩ := hit
    obtain ⟨free, parsed⟩ := parse_advance d (List.ofFn fun i => (s.outside i).val.toUInt8) (by simp)
    obtain ⟨u, st, sz⟩ := clock_advance_trace hlen hc old good hv free parsed (.inr rfl)
    obtain ⟨l, fin, len⟩ := clock_advance_trace hlen hc st good seed (parse_reseed v).1 (parse_reseed v).2 (.inl rfl)
    exact ⟨l, fin, by rw [extra, ite_eq_right q, ite_eq_left o]; omega⟩
  simp only [squeezeRow, q, o, ↓reduceIte, Option.bind_eq_bind, Option.bind_eq_some_iff] at hit
  obtain ⟨_, _, h⟩ := hit
  obtain ⟨free, parsed⟩ := parse_advance d [] (by decide)
  obtain ⟨l, fin, len⟩ := clock_advance_trace hlen hc old good h free parsed (.inr rfl)
  exact ⟨l, fin, by rw [extra, ite_eq_right q, ite_eq_right o, len]⟩

private theorem clock_rows_trace {Q : ℕ} {e : Fin orderF ≃ F} {t : Exchange.Trace}
    (hlen : t.length = Q) (hc : TraceConsistent t)
    {j : Script Q} {seen : List Coord} {c : ℕ} {d : Digest} {log : List (Fin Q)}
    {x claims : Bytes} {s : Stops} {z : Digest} {rs : List ℕ}
    (old : Progress e t j seen c d log) (good : ∀ p ∈ seen, Visible p)
    (order : scheduled c rs = true)
    (run : rs.foldlM (step t j x claims s) d = some z) :
    ∃ l, (∀ p ∈ seen ++ rs.map stageOf, Located t l j p) ∧
      (∃ m', Steps e t m' l) ∧ l.length ≤ log.length + budget rs := by
  induction rs generalizing seen c d log with
  | nil =>
    exact ⟨log, by simpa using fun p hp => (old.known p hp).2, ⟨c, old.steps⟩, by simp [budget]⟩
  | cons r rs ih =>
    rw [scheduled, Bool.and_eq_true, decide_eq_true_eq] at order
    obtain ⟨⟨hr, a, b, prev, later⟩, order⟩ := order
    simp only [List.foldlM_cons, Option.bind_eq_bind, Option.bind_eq_some_iff] at run
    obtain ⟨next, one, rest⟩ := run
    unfold Sequential.step at one
    simp only [Option.bind_eq_bind, Option.bind_eq_some_iff] at one
    obtain ⟨f, fr, u, gu, v, hv, hs⟩ := one
    have read : input t (j (stageOf r).1 (stageOf r).2).pos = octets d ++ f := by
      by_contra ne; simp [guard, ne] at gu
    obtain ⟨free, root, parsed⟩ := parse_frame hr fr d
    obtain ⟨l, steps, head, known, len⟩ :=
      progress_push_trace hlen hc old later prev read hv free parsed
    have good' : ∀ p ∈ stageOf r :: seen, Visible p := by
      intro p hp
      rcases List.mem_cons.mp hp with rfl | hp
      · exact ⟨a, b⟩
      exact good p hp
    obtain ⟨l', advanced, sz⟩ := clock_squeeze_trace hlen hc ⟨steps, head, known⟩ good' hs
    obtain ⟨out, loc, time, bound⟩ := ih advanced good' order rest
    refine ⟨out, ?_, time, ?_⟩
    · intro p hp
      apply loc
      simp only [List.map_cons, List.mem_append, List.mem_cons] at hp ⊢
      tauto
    · simp only [budget, List.map_cons, List.sum_cons] at bound ⊢
      omega

theorem recorded_parse_of_trace {Q : ℕ} {e : Fin orderF ≃ F} {t : Exchange.Trace}
    (hlen : t.length = Q) (hc : TraceConsistent t)
    {j : Script Q} {x claims data : Bytes} {s : Stops} {z : Digest}
    (ok : parseProof t j x claims s data = some z) :
    ∃ l : List (Fin Q), ∃ recd : Recorded t e l,
      l.length ≤ 91 ∧
      (∀ p ∈ (.copy, 0) :: rows.map stageOf,
        input t (script recd p.1 p.2).pos = input t (j p.1 p.2).pos) ∧
      parseProof t (script recd) x claims s data = some z := by
  simp only [parseProof, Option.bind_eq_bind, Option.bind_eq_some_iff] at ok
  obtain ⟨u, gu, v, gv, init, hit, run⟩ := ok
  have valid : data.length = 2037 ∧ format x := by
    by_contra bad; simp [guard, bad] at gu
  have sr : (slice x 16 32).length = 32 := by simp [slice, valid.2.1]
  have read : input t (j .copy 0).pos = header ++ data ++ slice x 16 32 := by
    by_contra bad; simp only [guard, bad, ↓reduceIte] at gv; contradiction
  obtain ⟨free, parsed⟩ := parse_initial data (slice x 16 32) valid.1 sr
  obtain ⟨a, prod, inp, out⟩ := original_producer_of_trace (e := e) hlen hc hit free
  have ke : Strict.key t a = .ask .copy 0 (header ++ data ++ slice x 16 32) 0
      (digest (header ++ data ++ slice x 16 32) (header.length + 2037)) := by
    rw [Strict.key, inp, parsed]
  have start : Progress e t j [(.copy, 0)] 1 init [a] := by
    refine ⟨.push a .nil prod (by rw [ke]; rfl) (by decide) ?_, by simp [out], ?_⟩
    · intro i k _ lab
      simp only [ke, label, decide_eq_true_eq] at lab
      rw [← lab.1, ← lab.2]; decide
    · intro p hp
      obtain rfl := List.mem_singleton.mp hp
      refine ⟨le_rfl, ⟨a, 0, digest (header ++ data ++ slice x 16 32) (header.length + 2037), []⟩, ?_, inp.trans read.symm⟩
      simp only [findSlot, ke, inp, and_self, ↓reduceIte]
  have good : ∀ p ∈ ([(.copy, 0)] : List Coord), Visible p := by
    intro p hp; obtain rfl := List.mem_singleton.mp hp; unfold Visible; decide
  obtain ⟨outL, loc, time, bound⟩ := clock_rows_trace hlen hc start good clock_order run
  rw [List.length_singleton, clock_budget] at bound
  have complete : ∀ i k, k < arity i → (findSlot t i k outL).isSome := by
    intro i k hk
    obtain ⟨a', eq, _⟩ := loc _ (clock_coverage i k hk)
    rw [eq]; rfl
  let recd : Recorded t e outL := ⟨time, by omega, complete⟩
  have same (p : Coord) (mem : p ∈ (.copy, 0) :: rows.map stageOf) :
      input t (script recd p.1 p.2).pos = input t (j p.1 p.2).pos := by
    obtain ⟨a', eq, h⟩ := loc p mem
    rw [script, eq]; exact h
  refine ⟨outL, recd, bound, same, ?_⟩
  have first : input t (script recd .copy 0).pos = header ++ data ++ slice x 16 32 :=
    (same (.copy, 0) (by simp)).trans read
  simp only [parseProof, Option.bind_eq_bind, Option.bind_eq_some_iff]
  exact ⟨u, gu, v, by rw [first]; rw [read] at gv; exact gv, init, hit,
    (read_again (fun p hp => same p (List.mem_cons_of_mem _ hp))).trans run⟩

/-! ### Part 3: Transporting `parseProof`, `StopsValid`, `ScanTest`, and `absorbed` to supertrace `t` -/

theorem history_subtrace_of_contains {H : Bytes → Block} {ks : List Bytes} {t : Exchange.Trace}
    (hsub : TraceContains t (value ∘ H) ks) :
    ∀ p ∈ Refine.history H ks, p ∈ t := by
  intro p hp
  unfold Refine.history at hp
  rw [List.mem_map] at hp
  obtain ⟨k, hk, rfl⟩ := hp
  exact hsub k (List.mem_reverse.mp hk)

theorem lookup_supertrace {t₁ t₂ : Exchange.Trace}
    (hc₂ : TraceConsistent t₂) (hsub : ∀ p ∈ t₁, p ∈ t₂)
    {k : Bytes} {d : Digest} (h : t₁.lookup k = some d) :
    t₂.lookup k = some d :=
  lookup_eq_some_of_mem_consistent hc₂ (hsub _ (mem_of_lookup_eq_some h))

private theorem presentHash_supertrace {t₁ t₂ : Exchange.Trace}
    (hc₂ : TraceConsistent t₂) (hsub : ∀ p ∈ t₁, p ∈ t₂)
    (d : Digest) (tag : Bytes) (h : presentHash t₁ d tag = true) :
    presentHash t₂ d tag = true := by
  unfold presentHash at h ⊢
  cases hl : t₁.lookup (octets d ++ tag) with
  | none => simp [hl] at h
  | some v =>
    rw [lookup_supertrace hc₂ hsub hl]
    rfl

private theorem advance_supertrace {t₁ t₂ : Exchange.Trace}
    (hc₂ : TraceConsistent t₂) (hsub : ∀ p ∈ t₁, p ∈ t₂)
    (d : Digest) (tag : Bytes) {z : Digest} (h : advance t₁ d tag = some z) :
    advance t₂ d tag = some z :=
  lookup_supertrace hc₂ hsub h

private theorem scanBlocks_supertrace {t₁ t₂ : Exchange.Trace}
    (hc₂ : TraceConsistent t₂) (hsub : ∀ p ∈ t₁, p ∈ t₂) :
    ∀ n d z, scanBlocks t₁ n d = some z → scanBlocks t₂ n d = some z
  | 0, d, z, h => h
  | n + 1, d, z, h => by
    simp only [scanBlocks, Option.bind_eq_bind, Option.bind_eq_some_iff] at h ⊢
    obtain ⟨u, hu, v, hv, rest⟩ := h
    have hp : presentHash t₁ d [1] = true := by
      by_contra hne; simp [guard, hne] at hu
    have hp₂ : presentHash t₂ d [1] = true := presentHash_supertrace hc₂ hsub d [1] hp
    exact ⟨u, by simp [guard, hp₂], v, advance_supertrace hc₂ hsub d [2] hv,
      scanBlocks_supertrace hc₂ hsub n v z rest⟩

private theorem scanState_shift {t : Exchange.Trace} {d d' : Digest}
    (hadv : advance t d [2] = some d') (k : ℕ) :
    scanState t d (k + 1) = scanState t d' k := by
  induction k with
  | zero => rw [scanState, scanState, scanState, hadv]; rfl
  | succ k ih => rw [scanState, ih]; rfl

private theorem scanState_supertrace {t₁ t₂ : Exchange.Trace}
    (hc₂ : TraceConsistent t₂) (hsub : ∀ p ∈ t₁, p ∈ t₂) :
    ∀ {m : ℕ} {d u : Digest}, scanBlocks t₁ m d = some u →
      ∀ k ≤ m, scanState t₁ d k = scanState t₂ d k
  | 0, d, _, _, k, hk => by
    obtain rfl : k = 0 := by omega
    rfl
  | m + 1, d, u, h, 0, _ => rfl
  | m + 1, d, u, h, k + 1, hk => by
    simp only [scanBlocks, Option.bind_eq_bind, Option.bind_eq_some_iff] at h
    obtain ⟨_, _, d', hadv, rest⟩ := h
    rw [scanState_shift hadv, scanState_shift (advance_supertrace hc₂ hsub d [2] hadv)]
    exact scanState_supertrace hc₂ hsub rest k (by omega)

private theorem scanWord_supertrace {t₁ t₂ : Exchange.Trace}
    (hc₂ : TraceConsistent t₂) (hsub : ∀ p ∈ t₁, p ∈ t₂)
    {m : ℕ} {d u : Digest} (hsb : scanBlocks t₁ m d = some u)
    (j : Fin 8) (hj : j.val ≤ m) {z : Digest} (h : scanWord t₁ d j = some z) :
    scanWord t₂ d j = some z := by
  unfold scanWord at h ⊢
  rw [← scanState_supertrace hc₂ hsub hsb j.val hj]
  exact lookup_supertrace hc₂ hsub h

private theorem foldlM_step_squeeze {Q : ℕ} {t : Exchange.Trace} {b : Script Q}
    {x claims : Bytes} {s : Stops} (rs : List ℕ) (d z : Digest)
    (h : rs.foldlM (Sequential.step t b x claims s) d = some z)
    (hc : TraceConsistent t) (hlen : t.length = Q) :
    ∀ r ∈ rs, ∃ u, squeezeRow t s r (absorbed t b r) = some u := by
  induction rs generalizing d with
  | nil => intro r hr; cases hr
  | cons r₀ rs ih =>
    simp only [List.foldlM_cons, Option.bind_eq_bind, Option.bind_eq_some_iff] at h
    obtain ⟨next, one, rest⟩ := h
    intro r hr
    rcases List.mem_cons.mp hr with rfl | hmem
    · unfold Sequential.step at one
      simp only [Option.bind_eq_bind, Option.bind_eq_some_iff] at one
      obtain ⟨f, _, u, gu, v, hv, hs⟩ := one
      have hin : input t (b (stageOf r).1 (stageOf r).2).pos = octets d ++ f := by
        by_contra hne; simp [guard, hne] at gu
      have hout : absorbed t b r = v := by
        unfold absorbed
        have he := entry_eq_getElem hlen (b (stageOf r).1 (stageOf r).2).pos
        have hm := mem_of_entry he
        have hin_eq : (input t (b (stageOf r).1 (stageOf r).2).pos, output t (b (stageOf r).1 (stageOf r).2).pos) ∈ t := by
          unfold input output; rw [he]; exact hm
        rw [hin] at hin_eq
        exact hc hin_eq (mem_of_lookup_eq_some hv)
      rw [hout]
      exact ⟨next, hs⟩
    · exact ih next rest r hmem

private theorem scanBlocks_queryCalls (H : Bytes → Block) :
    ∀ (n : ℕ) (d : Block),
      scanBlocks (Refine.history H (queryCalls H n d)) n (value d) =
        some (value (afterBlocks H n d))
  | 0, d => rfl
  | n + 1, d => by
    unfold scanBlocks
    have hmem1 : suffix d 1 ∈ queryCalls H (n + 1) d := by simp [queryCalls]
    have hmem2 : suffix d 2 ∈ queryCalls H (n + 1) d := by simp [queryCalls]
    have hl1 : (Refine.history H (queryCalls H (n + 1) d)).lookup (octets (value d) ++ [1]) =
        some (value (H (suffix d 1))) := by
      have hkey : octets (value d) ++ [1] = suffix d 1 := by
        unfold suffix; rw [octets_value]
      rw [hkey]
      exact lookup_event H _ _ (List.mem_reverse.mpr hmem1)
    have hl2 : advance (Refine.history H (queryCalls H (n + 1) d)) (value d) [2] =
        some (value (H (suffix d 2))) := by
      unfold advance
      have hkey : octets (value d) ++ [2] = suffix d 2 := by
        unfold suffix; rw [octets_value]
      rw [hkey]
      exact lookup_event H _ _ (List.mem_reverse.mpr hmem2)
    have hp1 : presentHash (Refine.history H (queryCalls H (n + 1) d)) (value d) [1] = true := by
      unfold presentHash; rw [hl1]; rfl
    simp only [hp1, guard, Option.pure_def, ↓reduceIte, Option.bind_eq_bind, Option.bind_some, hl2]
    have hsub : ∀ p ∈ Refine.history H (queryCalls H n (H (suffix d 2))),
        p ∈ Refine.history H (queryCalls H (n + 1) d) := by
      intro p hp
      unfold Refine.history at hp ⊢
      rw [List.mem_map] at hp ⊢
      obtain ⟨k, hk, rfl⟩ := hp
      exact ⟨k, List.mem_reverse.mpr (by simp [queryCalls, List.mem_reverse.mp hk]), rfl⟩
    have hc : TraceConsistent (Refine.history H (queryCalls H (n + 1) d)) := by
      intro k d₁ d₂ h₁ h₂
      unfold Refine.history at h₁ h₂
      rw [List.mem_map] at h₁ h₂
      obtain ⟨k₁, _, hk₁⟩ := h₁
      obtain ⟨k₂, _, hk₂⟩ := h₂
      simp [Refine.event] at hk₁ hk₂
      rw [← hk₁.2, ← hk₂.2, hk₁.1, hk₂.1]
    exact scanBlocks_supertrace hc hsub n (value (H (suffix d 2))) (value (afterBlocks H n (H (suffix d 2))))
      (scanBlocks_queryCalls H n (H (suffix d 2)))

private theorem squeezeRow_supertrace {t₁ t₂ : Exchange.Trace}
    (hc₂ : TraceConsistent t₂) (hsub : ∀ p ∈ t₁, p ∈ t₂)
    (s : Stops) (r : ℕ) (d z : Digest) (h : squeezeRow t₁ s r d = some z) :
    squeezeRow t₂ s r d = some z := by
  unfold squeezeRow at h ⊢
  split_ifs at h ⊢ with h34 h27 h30 h32
  · exact scanBlocks_supertrace hc₂ hsub _ d z h
  · simp only [Option.bind_eq_bind, Option.bind_eq_some_iff, guard, Option.pure_def,
      ite_eq_left_iff] at h ⊢
    obtain ⟨u, hu, v, hv, hr⟩ := h
    have hp : ∀ (i : Fin 3), ∀ n ≤ (s.outside i).val, presentHash t₁ d [1, i.val.toUInt8, n.toUInt8] = true := by
      by_contra hne; have hnone : (none : Option Unit) = some u := hu hne; cases hnone
    refine ⟨u, fun hne => absurd (fun i n hn => presentHash_supertrace hc₂ hsub d _ (hp i n hn)) hne,
      v, advance_supertrace hc₂ hsub d _ hv, lookup_supertrace hc₂ hsub hr⟩
  · simp only [Option.bind_eq_bind, Option.bind_eq_some_iff, guard, Option.pure_def,
      ite_eq_left_iff] at h ⊢
    obtain ⟨u, hu, hr⟩ := h
    have hp : ∀ (i : Fin 29) (j : Fin 2), presentHash t₁ d [1, (i.val + 1).toUInt8, j.val.toUInt8] = true := by
      by_contra hne; have hnone : (none : Option Unit) = some u := hu hne; cases hnone
    refine ⟨u, fun hne => absurd (fun i j => presentHash_supertrace hc₂ hsub d _ (hp i j)) hne,
      advance_supertrace hc₂ hsub d _ hr⟩
  · simp only [Option.bind_eq_bind, Option.bind_eq_some_iff] at h ⊢
    obtain ⟨u, hu, hr⟩ := h
    have hp : ∀ (j : Fin 2), presentHash t₁ d [1, j.val.toUInt8] = true := by
      by_contra hne; simp [guard, hne] at hu
    have hp₂ : ∀ (j : Fin 2), presentHash t₂ d [1, j.val.toUInt8] = true :=
      fun j => presentHash_supertrace hc₂ hsub d _ (hp j)
    exact ⟨u, by simp [guard, hp₂], advance_supertrace hc₂ hsub d _ hr⟩
  · simp only [Option.bind_eq_bind, Option.bind_eq_some_iff] at h ⊢
    obtain ⟨u, hu, hr⟩ := h
    have hp : presentHash t₁ d [1] = true := by
      by_contra hne; simp [guard, hne] at hu
    have hp₂ : presentHash t₂ d [1] = true := presentHash_supertrace hc₂ hsub d _ hp
    exact ⟨u, by simp [guard, hp₂], advance_supertrace hc₂ hsub d _ hr⟩

private theorem foldlM_step_supertrace {Q₁ Q₂ : ℕ} {t₁ t₂ : Exchange.Trace}
    (hc₂ : TraceConsistent t₂) (hsub : ∀ p ∈ t₁, p ∈ t₂)
    {b₁ : Script Q₁} {b₂ : Script Q₂} {x claims : Bytes} {s : Stops}
    (rs : List ℕ) (d z : Digest)
    (hsame : ∀ r ∈ rs, input t₂ (b₂ (stageOf r).1 (stageOf r).2).pos =
      input t₁ (b₁ (stageOf r).1 (stageOf r).2).pos)
    (h : rs.foldlM (Sequential.step t₁ b₁ x claims s) d = some z) :
    rs.foldlM (Sequential.step t₂ b₂ x claims s) d = some z := by
  induction rs generalizing d with
  | nil => exact h
  | cons r rs ih =>
    simp only [List.foldlM_cons, Option.bind_eq_bind, Option.bind_eq_some_iff] at h ⊢
    obtain ⟨next, one, rest⟩ := h
    refine ⟨next, ?_, ih next (fun r' hr' => hsame r' (List.mem_cons_of_mem _ hr')) rest⟩
    unfold Sequential.step at one ⊢
    simp only [Option.bind_eq_bind, Option.bind_eq_some_iff] at one ⊢
    obtain ⟨f, fr, u, gu, v, hv, hs⟩ := one
    refine ⟨f, fr, u, ?_, v, lookup_supertrace hc₂ hsub hv, squeezeRow_supertrace hc₂ hsub s r v next hs⟩
    rw [hsame r List.mem_cons_self]
    exact gu

/-- Transport `TraceContains` along `Pin3Wire.mapTrace`, `pin3H`, and `pin3Ks`. -/
theorem traceContains_mapTrace {H : Bytes → Block} {ks : List Bytes} {t : Exchange.Trace}
    (hsub : TraceContains t (value ∘ H) ks) :
    TraceContains (Pin3Wire.mapTrace t) (value ∘ pin3H H) (pin3Ks ks) := by
  intro k' hk'
  unfold pin3Ks at hk'
  rw [List.mem_map] at hk'
  obtain ⟨k, hk, rfl⟩ := hk'
  have hmem : (k, value (H k)) ∈ t := hsub k hk
  have hpin : pin3H H (Pin3Wire.swapHeader k) = H k := by
    simp [pin3H, Pin3Wire.swapHeader_involutive]
  rw [Function.comp_apply, hpin]
  exact List.mem_map.mpr ⟨(k, value (H k)), hmem, rfl⟩

/-- Lift `parseProof`, `Recorded`, `StopsValid`, `ScanTest`, and `absorbed` agreement from
verifier-only `t₀ := Refine.history (pin3H H) (pin3Ks ks)` to any key-consistent supertrace `t`
of length `Q` containing `pin3Ks ks` with answers `value ∘ pin3H H`. -/
theorem supertrace_lift_reader {Q : ℕ} {H : Bytes → Block} {ks : List Bytes}
    {t : Exchange.Trace} (hlen : t.length = Q) (hc : TraceConsistent t)
    (hsub : TraceContains t (value ∘ pin3H H) (pin3Ks ks))
    {x data : Bytes} {r : Values} {l₀ : List (Fin (pin3Ks ks).reverse.length)}
    {log₀ : Recorded (Refine.history (pin3H H) (pin3Ks ks)) basisF l₀} {stops : Stops} {z : Digest}
    (rd : Reader H ks x data r l₀ log₀ stops z) :
    ∃ (l_t : List (Fin Q)) (log_t : Recorded t v2EquivFDec l_t),
      l_t.length ≤ 91 ∧
      parseProof t (script log_t) (Pin3Wire.swapMagic x) r.claims stops data = some z ∧
      StopsValid v2EquivFDec t (script log_t) stops ∧
      ScanTest t (absorbed t (script log_t) 34) stops.scan r.p.queries ∧
      (∀ p ∈ (.copy, 0) :: rows.map stageOf,
        input t (script log_t p.1 p.2).pos =
          input (Refine.history (pin3H H) (pin3Ks ks)) (script log₀ p.1 p.2).pos ∧
        output t (script log_t p.1 p.2).pos =
          output (Refine.history (pin3H H) (pin3Ks ks)) (script log₀ p.1 p.2).pos) := by
  let t₀ := Refine.history (pin3H H) (pin3Ks ks)
  have hsub' : ∀ p ∈ t₀, p ∈ t := history_subtrace_of_contains hsub
  have hlen₀ : t₀.length = (pin3Ks ks).reverse.length := by simp [t₀, Refine.history]
  have hmap_idx : ∀ a₀ : Fin (pin3Ks ks).reverse.length,
      ∃ a : Fin Q, input t a = input t₀ a₀ ∧ output t a = output t₀ a₀ := by
    intro a₀
    have he := entry_eq_getElem hlen₀ a₀
    have hmem₀ : t₀[(pin3Ks ks).reverse.length - (a₀.val + 1)]'(by omega) ∈ t₀ := List.getElem_mem _
    have hmem : t₀[(pin3Ks ks).reverse.length - (a₀.val + 1)]'(by omega) ∈ t := hsub' _ hmem₀
    obtain ⟨a, hf⟩ := freshAt_of_lookup hlen hc (lookup_eq_some_of_mem_consistent hc hmem)
    refine ⟨a, ?_, ?_⟩
    · dsimp only [input]; rw [hf.1, he]; rfl
    · dsimp only [output]; rw [hf.1, he]; rfl
  choose φ hφ_in hφ_out using hmap_idx
  let j_t : Script Q := fun i k =>
    let r₀ := script log₀ i k
    ⟨φ r₀.pos, r₀.prev, r₀.root, r₀.path.map φ⟩
  have hj_in : ∀ i k, input t (j_t i k).pos = input t₀ (script log₀ i k).pos :=
    fun i k => hφ_in (script log₀ i k).pos
  have hparse_jt : parseProof t j_t (Pin3Wire.swapMagic x) r.claims stops data = some z := by
    have ok₀ := rd.parsed
    simp only [parseProof, Option.bind_eq_bind, Option.bind_eq_some_iff] at ok₀ ⊢
    obtain ⟨u, gu, v, gv, init, hit, run⟩ := ok₀
    refine ⟨u, gu, v, ?_, init, lookup_supertrace hc hsub' hit,
      foldlM_step_supertrace hc hsub' rows init z (fun r _ => hj_in _ _) run⟩
    rw [hj_in]; exact gv
  obtain ⟨l_t, log_t, hlen_lt, hsame_in, hparse_t⟩ :=
    recorded_parse_of_trace (e := v2EquivFDec) hlen hc hparse_jt
  have hsame : ∀ p ∈ (.copy, 0) :: rows.map stageOf,
      input t (script log_t p.1 p.2).pos = input t₀ (script log₀ p.1 p.2).pos ∧
      output t (script log_t p.1 p.2).pos = output t₀ (script log₀ p.1 p.2).pos := by
    intro p hp
    have hin : input t (script log_t p.1 p.2).pos = input t₀ (script log₀ p.1 p.2).pos :=
      (hsame_in p hp).trans (hj_in p.1 p.2)
    refine ⟨hin, ?_⟩
    have hmem_t : (input t (script log_t p.1 p.2).pos, output t (script log_t p.1 p.2).pos) ∈ t := by
      have he := entry_eq_getElem hlen (script log_t p.1 p.2).pos
      have hm := mem_of_entry he
      unfold input output; rw [he]; exact hm
    have hmem_t0 : (input t₀ (script log₀ p.1 p.2).pos, output t₀ (script log₀ p.1 p.2).pos) ∈ t := by
      have he := entry_eq_getElem hlen₀ (script log₀ p.1 p.2).pos
      have hm := hsub' _ (mem_of_entry he)
      unfold input output; rw [he]; exact hm
    rw [hin] at hmem_t
    exact hc hmem_t hmem_t0
  have hab_eq : ∀ r' ∈ rows, absorbed t (script log_t) r' = absorbed t₀ (script log₀) r' := by
    intro r' hr'
    exact (hsame (stageOf r') (List.mem_cons_of_mem _ (List.mem_map.mpr ⟨r', hr', rfl⟩))).2
  -- Extract `scanBlocks` on `t₀` at row 34 from `rd.parsed`
  have hsb34 : ∃ u, scanBlocks t₀ (stops.scan.val + 1) (absorbed t₀ (script log₀) 34) = some u := by
    have ok₀ := rd.parsed
    simp only [parseProof, Option.bind_eq_bind, Option.bind_eq_some_iff] at ok₀
    obtain ⟨_, _, _, _, init, _, run⟩ := ok₀
    have hc₀ : TraceConsistent t₀ := fun {k} {d₁ d₂} h₁ h₂ => hc (hsub' _ h₁) (hsub' _ h₂)
    obtain ⟨u, hu⟩ := foldlM_step_squeeze rows init z run hc₀ hlen₀ 34 (by decide)
    rw [squeezeRow, ite_eq_left rfl] at hu
    exact ⟨u, hu⟩
  obtain ⟨u34, hsb34⟩ := hsb34
  -- Helper: `OnlineProof.truncated` lifts from `t₀` to `t`
  have htrunc_lift : ∀ i v,
      Partial.unpack (OnlineProof.truncated t₀ (absorbed t₀ (script log₀) 34) stops.scan) i = some v →
      Partial.unpack (OnlineProof.truncated t (absorbed t₀ (script log₀) 34) stops.scan) i = some v := by
    intro i v hv
    unfold Partial.unpack at hv ⊢
    let idx := (@finProdFinEquiv 8 8).symm i
    change (OnlineProof.truncated t₀ (absorbed t₀ (script log₀) 34) stops.scan idx.1).map _ = some v at hv
    change (OnlineProof.truncated t (absorbed t₀ (script log₀) 34) stops.scan idx.1).map _ = some v
    cases htr : OnlineProof.truncated t₀ (absorbed t₀ (script log₀) 34) stops.scan idx.1 with
    | none =>
      rw [htr] at hv
      cases hv
    | some d' =>
      rw [htr] at hv
      have htr2 : OnlineProof.truncated t (absorbed t₀ (script log₀) 34) stops.scan idx.1 = some d' := by
        unfold OnlineProof.truncated at htr ⊢
        split_ifs at htr ⊢ with hle
        exact scanWord_supertrace hc hsub' hsb34 idx.1 (by have := Fin.le_def.mp hle; omega) htr
      rw [htr2]; exact hv
  -- Lift `StopsValid`
  have hvalid_t : StopsValid v2EquivFDec t (script log_t) stops := by
    refine ⟨?_, ?_⟩
    · intro k j hj
      have hab27 := hab_eq 27 (by decide)
      obtain ⟨d', hd', hiff⟩ := rd.valid.retry k j hj
      refine ⟨d', ?_, ?_⟩
      · rw [hab27]
        exact lookup_supertrace hc hsub' hd'
      · rw [← basisF_eq_v2EquivFDec]
        exact hiff
    · obtain ⟨q, hq⟩ := rd.valid.lines
      refine ⟨q, ?_⟩
      have hab34 := hab_eq 34 (by decide)
      rw [hab34]
      exact scan_extend 64 _ _ ∅ htrunc_lift _ hq
  -- Lift `ScanTest`
  have hscan_t : ScanTest t (absorbed t (script log_t) 34) stops.scan r.p.queries := by
    obtain ⟨set, hit, same⟩ := rd.scan
    refine ⟨set, ?_, same⟩
    have hab34 := hab_eq 34 (by decide)
    rw [hab34]
    exact scan_extend 64 _ _ ∅ htrunc_lift _ hit
  exact ⟨l_t, log_t, hlen_lt, hparse_t, hvalid_t, hscan_t, hsame⟩

/-! ### Part 4: Ordered query scan matching verifier's `r.lines` (`traceScanTuple_eq_lines`) -/

def readWordsOrdered (m' : ℕ) (xs : List U32) (acc : List U32) : Option (List U32) :=
  partialScanOrdered m' (fun j => xs[j.val]?) acc

theorem readWordsOrdered_full (m' : ℕ) (xs : List U32) (acc : List U32) (full : acc.length = 21) :
    readWordsOrdered m' xs acc = some acc := by
  cases m' <;> simp [readWordsOrdered, partialScanOrdered, full]

theorem readWordsOrdered_next (m' : ℕ) (c : U32) (xs : List U32) (acc : List U32) (lt : acc.length < 21) :
    readWordsOrdered (m' + 1) (c :: xs) acc = readWordsOrdered m' xs (pushWord acc c) := by
  unfold readWordsOrdered pushWord
  conv_lhs => unfold partialScanOrdered
  rw [ite_eq_right lt.ne]
  simp only [Fin.val_zero, List.getElem?_cons_zero, Option.bind_eq_bind, Option.bind_some]
  have hfn : (Fin.tail fun j : Fin (m' + 1) => (c :: xs)[j.val]?) = (fun j : Fin m' => xs[j.val]?) :=
    funext fun _ => rfl
  rw [hfn]
  by_cases h : c ∈ acc <;> simp [h]

private theorem words_loop_ordered (b : Block) (a : Keys) (n draws i : Usize) (k : ℕ)
    (ok : Good a n) (hd : draws.val + k ≤ 64) (hi : i.val + k = 8) :
    ∃ u v w stop, TranscriptF5.queries_loop0_loop0 a n draws b i = Result.ok (u, v, w, stop) ∧
      Good u v ∧ (if stop then v.val = 21 else w.val = draws.val + k) ∧
      ∀ (m' : ℕ) tail, readWordsOrdered (k + m') (words b i k ++ tail) (seen a n) =
        readWordsOrdered m' tail (seen u v) := by
  induction k generalizing a n draws i with
  | zero =>
    have e : i = 8#usize := UScalar.val_eq_imp _ _ (by simpa using hi)
    subst i
    refine ⟨a, n, draws, false, ?_, ok, rfl, by simp [words]⟩
    unfold TranscriptF5.queries_loop0_loop0
    rw [loop]
    simp only [word_boundary, bind_ok]
  | succ k ih =>
    have lt : i.val < 8 := by omega
    have hlen_seen : (seen a n).length = n.val := by
      rw [seen, List.length_take, a.property, UScalar.ofNatCore_val_eq, Nat.min_eq_left ok.1]
    by_cases full : n.val = 21
    · have e : n = 21#usize := UScalar.val_eq_imp _ _ full
      subst n
      refine ⟨a, 21#usize, draws, true, ?_, ok, rfl, fun m' tail => ?_⟩
      · unfold TranscriptF5.queries_loop0_loop0
        rw [loop]
        simp only [full_before_word b a draws i lt, bind_ok]
      rw [readWordsOrdered_full _ _ _ (hlen_seen.trans full),
          readWordsOrdered_full _ _ _ (hlen_seen.trans full)]
    have hn := lt_of_le_of_ne ok.1 full
    have dl : draws.val < 64 := by omega
    obtain ⟨a', n', e, o, r⟩ := good_step b a n draws i ok hn dl lt
    have dd : (inc draws).val = draws.val + 1 := next_val draws 64#usize dl
    have ii : (inc i).val = i.val + 1 := next_val i 8#usize lt
    obtain ⟨u, v, w, stop, run, g, post, rest⟩ := ih a' n' (inc draws) (inc i) o (by omega) (by omega)
    refine ⟨u, v, w, stop, ?_, g, ?_, fun m' tail => ?_⟩
    · unfold TranscriptF5.queries_loop0_loop0 at run ⊢
      rw [loop]
      simp only [e, bind_ok]
      exact run
    · rwa [dd, show draws.val + 1 + k = draws.val + (k + 1) by omega] at post
    rw [words, List.cons_append, show k + 1 + m' = k + m' + 1 by omega,
      readWordsOrdered_next _ _ _ _ (by omega), ← r]
    exact rest m' tail

private theorem blocks_loop_ordered (H : Bytes → Block) (h : SHA H) (s : SolanaDigest)
    (a : Keys) (n draws iter : Usize) (buf : Array U8 33#usize) (old d : Block)
    (k : ℕ) (hi : iter.val + k = 8) (hd : draws.val + 8 * k = 64) (ok : Good a n) :
    ∃ u v p, TranscriptF5.queries_loop0 sha s a n draws buf old d iter =
      Result.ok (u, v, afterBlocks H p d) ∧ Good u v ∧ p ≤ k ∧ (0 < k → 0 < p) ∧
      (p < k → v.val = 21) ∧
      readWordsOrdered (8 * k) (outputs H p d) (seen a n) = some (seen u v) := by
  induction k generalizing a n draws iter buf old d with
  | zero =>
    have e : iter = 8#usize := UScalar.val_eq_imp _ _ (by simpa using hi)
    subst iter
    refine ⟨a, n, 0, ?_, ok, le_rfl, by simp, by simp, ?_⟩
    · unfold TranscriptF5.queries_loop0; rw [loop]; simp only [exhausted, bind_ok, afterBlocks]
    · simp [readWordsOrdered, partialScanOrdered]
  | succ k ih =>
    have live : iter.val < 8 := by omega
    obtain ⟨u, v, w, stop, run, g, post, scan⟩ :=
      words_loop_ordered (H (suffix d 1)) a n draws 0#usize 8 ok (by omega) (by simp)
    obtain ⟨buf', step⟩ := block_body H h s a n draws iter buf old d live u v w stop run
    unfold TranscriptF5.queries_loop0
    rw [loop]
    cases stop with
    | true =>
      have eq : v.val = 21 := post
      have hlen_v : (seen u v).length = 21 := by
        rw [seen, List.length_take, u.property, UScalar.ofNatCore_val_eq, Nat.min_eq_left g.1, eq]
      refine ⟨u, v, 1, ?_, g, by omega, by omega, fun _ => eq, ?_⟩
      · simp only [step, ↓reduceIte, bind_ok, afterBlocks]
      rw [show 8 * (k + 1) = 8 + 8 * k by omega, outputs, outputs, scan,
        readWordsOrdered_full _ _ _ hlen_v]
    | false =>
      have eq : w.val = draws.val + 8 := post
      have next : (inc iter).val = iter.val + 1 := next_val iter 8#usize live
      obtain ⟨a', n', p, e, g', le, _, full, res⟩ := ih u v w (inc iter) buf' (H (suffix d 1))
        (H (suffix d 2)) (by omega) (by omega) g
      refine ⟨a', n', p + 1, ?_, g', by omega, by omega, fun lt => full (by omega), ?_⟩
      · simp only [step, Bool.false_eq_true, ↓reduceIte, bind_ok, afterBlocks]
        exact e
      rw [show 8 * (k + 1) = 8 + 8 * k by omega, outputs, scan]
      exact res

private theorem partialScanOrdered_map {I J : Type} (f : I ↪ J) :
    ∀ (n : ℕ) (x : Fin n → Option I) (acc : List I),
      (partialScanOrdered n x acc).map (List.map f) =
        partialScanOrdered n (fun i => (x i).map f) (acc.map f)
  | 0, _, _ => rfl
  | n + 1, x, acc => by
    unfold partialScanOrdered
    rw [List.length_map]
    by_cases hlen : acc.length = 21
    · simp only [hlen, ↓reduceIte, Option.map_some]
    · simp only [hlen, ↓reduceIte]
      cases e : x 0 with
      | none => simp
      | some u =>
        simp only [Option.map_some, Option.bind_eq_bind, Option.bind_some]
        have hmem : f u ∈ acc.map f ↔ u ∈ acc := by
          simp [f.injective.eq_iff]
        by_cases hm : u ∈ acc
        · simp only [hm, hmem.mpr hm, ↓reduceIte]
          exact partialScanOrdered_map f n (Fin.tail x) acc
        · simp only [hm, hmem.not.mpr hm, ↓reduceIte]
          have h := partialScanOrdered_map f n (Fin.tail x) (acc ++ [u])
          rw [List.map_append] at h
          exact h

private theorem partialScanOrdered_extend {I : Type} :
    ∀ (n : ℕ) (x y : Fin n → Option I) (acc : List I),
      (∀ i v, x i = some v → y i = some v) → ∀ (ls : List I),
      partialScanOrdered n x acc = some ls → partialScanOrdered n y acc = some ls
  | 0, _, _, _, _, _, h => h
  | n + 1, x, y, acc, ext, ls, h => by
    unfold partialScanOrdered at h ⊢
    by_cases hlen : acc.length = 21
    · simpa only [hlen, ↓reduceIte] using h
    · simp only [hlen, ↓reduceIte] at h ⊢
      cases e : x 0 with
      | none => simp [e] at h
      | some u =>
        rw [e] at h
        rw [ext 0 u e]
        simp only [Option.bind_eq_bind, Option.bind_some] at h ⊢
        exact partialScanOrdered_extend n (Fin.tail x) (Fin.tail y) _ (fun i => ext i.succ) ls h

/-- Ordered version of `Queries.queries` preserving the exact scan order `seen u v`. -/
theorem queries_ordered (H : Bytes → Block) (h : SHA H) (st : State) (data : Slice U8)
    (len : data.val.length < 2 ^ 32) :
    let key := absorbKey st 34#u8 data
    let d := H key
    ∃ u v, ∃ last : Fin 8, let p := last.val + 1
      let z := afterBlocks H p d
      TranscriptF5.queries sha st 34#u8 data = Result.ok (queryResult u v, { st with state := z }) ∧
      Good u v ∧ (v.val < 21 → p = 8) ∧
      readWordsOrdered 64 (outputs H p d) [] = some (seen u v) := by
  intro key d
  let a := Array.repeat 21#usize 0#u32
  have ok : Good a 0#usize := by simp [Good, seen]
  obtain ⟨u, v, p, e, g, le, pos, full, r⟩ := blocks_loop_ordered H h st.hash a 0#usize 0#usize 0#usize
    (Array.repeat 33#usize 0#u8) (Array.repeat 32#usize 0#u8) d 8 (by simp) (by simp) ok
  cases p with
  | zero => exact (Nat.lt_irrefl 0 (pos (by decide))).elim
  | succ p =>
    refine ⟨u, v, ⟨p, le⟩, ?_, g, ?_, ?_⟩
    · unfold a d key at e
      simp only [TranscriptF5.queries, absorb H h st 34#u8 data len, bind_ok, e, Aeneas.Std.uncurry,
        QUERIES, queryResult, d, key]
      split <;> rfl
    · intro hv
      exact le_antisymm le (le_of_not_gt (fun lt => hv.ne (full lt)))
    · simpa only [seen, UScalar.ofNatCore_val_eq, List.take_zero] using r

/-- Ordered version of `LineScan.line_scan`: maps `readWordsOrdered` on `U32` words to
`partialScanOrdered` on `Line₁` fibres. -/
theorem line_scan_ordered (H : Bytes → Block) (p : ℕ) (d : Block) (ws : List U32)
    (scan : readWordsOrdered 64 (outputs H p d) [] = some ws)
    (pr : Fin 8 → Option Digest)
    (record : ∀ j : Fin 8, j.val < p → pr j = some (value (H (suffix (afterBlocks H j.val d) 1)))) :
    ∃ ls : List Line₁, partialScanOrdered 64 (Partial.unpack pr) [] = some ls ∧
      ls.map lineIndex = ws := by
  let x := fun j : Fin 8 => probeBlock H p d j.val
  have ok := partialScanOrdered_map lineIndex 64 (Partial.unpack x) []
  rw [List.map_nil, show (fun i => (Partial.unpack x i).map lineIndex) =
      (fun i : Fin 64 => (outputs H p d)[i.val]?) from
        funext fun i => (unpack_position H p d i).symm] at ok
  rw [readWordsOrdered] at scan
  obtain ⟨ls, hls, hmap⟩ := Option.map_eq_some_iff.mp (ok.trans scan)
  refine ⟨ls, partialScanOrdered_extend 64 _ _ _ ?_ _ hls, hmap⟩
  intro i v hv
  let j := (@finProdFinEquiv 8 8).symm i
  have view (z : Fin 8 → Option Digest) : Partial.unpack z i =
      (z j.1).map (fun a => (Exchange.word.symm (digits32 a j.2)).1) := rfl
  rw [view] at hv ⊢
  by_cases lt : j.1.val < p
  · rw [record _ lt]
    simpa only [x, probeBlock, lt, ↓reduceIte] using hv
  · simp [x, probeBlock, lt] at hv

private theorem blocks_logged_ordered (H : Bytes → Block) (h : SHA H) (s : SolanaDigest)
    (a : Keys) (n draws iter : Usize) (buf : Array U8 33#usize) (old d : Block)
    (k : ℕ) (hi : iter.val + k = 8) (hd : draws.val + 8 * k = 64) (ok : Good a n) :
    ∃ u v p, Returns H (Observed.TranscriptF5_queries_loop0 s a n draws buf old d iter)
      (u, v, afterBlocks H p d) (queryCalls H p d) ∧ Good u v ∧ p ≤ k ∧ (0 < k → 0 < p) ∧
      (p < k → v.val = 21) ∧
      readWordsOrdered (8 * k) (outputs H p d) (seen a n) = some (seen u v) := by
  induction k generalizing a n draws iter buf old d with
  | zero =>
    have e : iter = 8#usize := UScalar.val_eq_imp _ _ (by simpa using hi)
    subst iter
    refine ⟨a, n, 0, ?_, ok, le_rfl, by simp, by simp, ?_⟩
    · unfold Observed.TranscriptF5_queries_loop0
      apply returns_done h
      simp only [Observed.TranscriptF5_queries_loop0_body, lt_self_iff_false, ↓reduceIte,
        returns_pure, afterBlocks, queryCalls, and_self]
    · simp [readWordsOrdered, partialScanOrdered]
  | succ k ih =>
    have live : iter.val < 8 := by omega
    obtain ⟨u, v, w, stop, run, g, post, scan⟩ :=
      words_loop_ordered (H (suffix d 1)) a n draws 0#usize 8 ok (by omega) (by simp)
    obtain ⟨buf', step⟩ := block_requests H h s a n draws iter buf old d live u v w stop run
    unfold Observed.TranscriptF5_queries_loop0
    cases stop with
    | true =>
      have eq : v.val = 21 := post
      have hlen_v : (seen u v).length = 21 := by
        rw [seen, List.length_take, u.property, UScalar.ofNatCore_val_eq, Nat.min_eq_left g.1, eq]
      refine ⟨u, v, 1, ?_, g, by omega, by omega, fun _ => eq, ?_⟩
      · apply returns_done h
        exact step
      rw [show 8 * (k + 1) = 8 + 8 * k by omega, outputs, outputs, scan,
        readWordsOrdered_full _ _ _ hlen_v]
    | false =>
      have eq : w.val = draws.val + 8 := post
      have next : (inc iter).val = iter.val + 1 := next_val iter 8#usize live
      obtain ⟨a', n', p, e, g', le, _, full, res⟩ := ih u v w (inc iter) buf' (H (suffix d 1))
        (H (suffix d 2)) (by omega) (by omega) g
      refine ⟨a', n', p + 1, ?_, g', by omega, by omega, fun lt => full (by omega), ?_⟩
      · change Returns _ _ _ ([suffix d 1, suffix d 2] ++ queryCalls H p (H (suffix d 2)))
        exact returns_cont h _ _ step e
      rw [show 8 * (k + 1) = 8 + 8 * k by omega, outputs, scan, res]

theorem query_schedule_ordered (H : Bytes → Block) (h : SHA H) (st : State) (data : Slice U8)
    (len : data.val.length < 2 ^ 32) :
    let key := absorbKey st 34#u8 data
    let d := H key
    ∃ u v, ∃ last : Fin 8, let p := last.val + 1
      Returns H (Observed.TranscriptF5_queries st 34#u8 data)
        (queryResult u v, { st with state := afterBlocks H p d }) (key :: queryCalls H p d) ∧
      Good u v ∧ (v.val < 21 → p = 8) ∧
      readWordsOrdered 64 (outputs H p d) [] = some (seen u v) := by
  intro key d
  let a := Array.repeat 21#usize 0#u32
  have ok : Good a 0#usize := by simp [Good, seen]
  obtain ⟨u, v, p, e, g, le, pos, full, r⟩ := blocks_logged_ordered H h st.hash a 0#usize 0#usize 0#usize
    (Array.repeat 33#usize 0#u8) (Array.repeat 32#usize 0#u8) d 8 (by simp) (by simp) ok
  cases p with
  | zero => exact (Nat.lt_irrefl 0 (pos (by decide))).elim
  | succ p =>
    refine ⟨u, v, ⟨p, le⟩, ?_, g, fun hv => le_antisymm le (le_of_not_gt (fun lt => hv.ne (full lt))), ?_⟩
    · unfold Observed.TranscriptF5_queries
      have init : Returns H (Observed.TranscriptF5_absorb st 34#u8 data) { st with state := d } [key] :=
        ⟨by rw [Observed.back_TranscriptF5_absorb]; exact absorb H h _ _ _ len, absorb_requests H _ _ _ len⟩
      rw [← List.append_nil (queryCalls H _ _)]
      change Returns _ _ _ ([key] ++ (queryCalls H (p + 1) d ++ []))
      apply returns_seq h init
      apply returns_seq h e
      simp only [queryResult, QUERIES]
      split
      · simp [returns_pure]
      · simp [returns_pure]
    · simpa only [seen, UScalar.ofNatCore_val_eq, List.take_zero] using r

private theorem queryCalls_swapHeader (H : Bytes → Block) :
    ∀ n d k, k ∈ queryCalls H n d → Pin3Wire.swapHeader k = k
  | 0, _, _, hk => by simp [queryCalls] at hk
  | n + 1, d, k, hk => by
    simp only [queryCalls, List.mem_cons] at hk
    rcases hk with rfl | rfl | hk
    · have hlen : (suffix d 1).length = 33 := by simp [suffix, octets]
      exact Pin3Wire.swapHeader_of_len_ne (by omega) (by omega)
    · have hlen : (suffix d 2).length = 33 := by simp [suffix, octets]
      exact Pin3Wire.swapHeader_of_len_ne (by omega) (by omega)
    · exact queryCalls_swapHeader H n (H (suffix d 2)) k hk

/-- Exact scan-order bridge: proves `traceScanTuple v2EquivFDec t (script log_t .queries 0).pos =
some r.lines`, directly matching the verifier's `r.lines` without `QueryOrderAligned`! -/
theorem traceScanTuple_eq_lines {Q : ℕ} {H : Bytes → Block}
    {r : Values} {t : Exchange.Trace} {x : Bytes}
    {l_t : List (Fin Q)} {log_t : Recorded t v2EquivFDec l_t} {stops : Stops} {data : Bytes} {z : Digest}
    (h : SHA H) (hids : ∀ j : Fin 21, (at21 r.p.queries j).val = (Exchange.line (r.lines j)).val)
    (ord : OrderedStates t Q) (uniq : Uncontested v2EquivFDec t Q)
    (hc : TraceConsistent t)
    (ok_t : parseProof t (script log_t) x r.claims stops data = some z)
    (st : State) (final_msg : Slice U8) (hlen_fm : final_msg.val.length < 2 ^ 32)
    (t5 : State) (l34 : List Bytes)
    (r34 : Returns H (Observed.TranscriptF5_queries st 34#u8 final_msg) (.Ok r.p.queries, t5) l34)
    (hlen34 : l34.length = width34 stops)
    (hab34 : absorbed t (script log_t) 34 = value (H (absorbKey st 34#u8 final_msg)))
    (hcalls_in_t : ∀ k ∈ l34, (Pin3Wire.swapHeader k, value (H k)) ∈ t) :
    traceScanTuple v2EquivFDec t (script log_t .queries 0).pos = some r.lines := by
  let key := absorbKey st 34#u8 final_msg
  let d := H key
  obtain ⟨u, v, last, ev, hgood, _, hord_w⟩ := query_schedule_ordered H h st final_msg hlen_fm
  obtain ⟨heq, hl34⟩ := r34.same ev
  rw [Prod.mk.injEq] at heq
  have hv21 : v = 21#usize := by
    by_contra hne
    simp [queryResult, hne] at heq
  subst hv21
  have hu_eq : r.p.queries = u := by simpa [queryResult] using heq.1
  subst hu_eq
  have hlast_eq : last = stops.scan := by
    have h1 := congrArg List.length hl34
    rw [hlen34, List.length_cons, query_count] at h1
    unfold width34 at h1
    exact Fin.ext (by omega)
  subst hlast_eq
  -- Show `OnlineProof.truncated t (absorbed t (script log_t) 34) stops.scan j = some (value (H (suffix (afterBlocks H j d) 1)))`
  have htrunc : ∀ j : Fin 8, j.val < stops.scan.val + 1 →
      OnlineProof.truncated t (absorbed t (script log_t) 34) stops.scan j =
        some (value (H (suffix (afterBlocks H j.val d) 1))) := by
    intro j hj
    have hle : j ≤ stops.scan := Fin.le_def.mpr (by omega)
    rw [OnlineProof.truncated, ite_eq_left hle, hab34]
    have hmem_calls : ∀ k ∈ queryCalls H (stops.scan.val + 1) d, (k, value (H k)) ∈ t := fun k hk => by
      have hm := hcalls_in_t k (hl34 ▸ List.mem_cons_of_mem _ hk)
      rwa [queryCalls_swapHeader H (stops.scan.val + 1) d k hk] at hm
    have hhist : ∀ p ∈ Refine.history H (queryCalls H (stops.scan.val + 1) d), p ∈ t := by
      intro p hp
      unfold Refine.history at hp
      rw [List.mem_map] at hp
      obtain ⟨k, hk, rfl⟩ := hp
      exact hmem_calls k (List.mem_reverse.mp hk)
    have hsw := scan_hit (H := H) (n := stops.scan.val + 1) (d := d) (ks := queryCalls H (stops.scan.val + 1) d)
      (i := j) hj (fun k hk => hk)
    exact scanWord_supertrace hc hhist (scanBlocks_queryCalls H (stops.scan.val + 1) d) j (by omega) hsw
  obtain ⟨ls, hls_trunc, hls_map⟩ :=
    line_scan_ordered H (stops.scan.val + 1) d (seen r.p.queries 21#usize) hord_w
      (OnlineProof.truncated t (absorbed t (script log_t) 34) stops.scan) htrunc
  -- Lift `partialScanOrdered` from `OnlineProof.truncated` to `probe v2EquivFDec t (script log_t .queries 0).pos .queries 0`
  have hls_probe : partialScanOrdered 64
      (Partial.unpack (probe v2EquivFDec t (script log_t .queries 0).pos .queries (0 : Fin 1))) [] = some ls := by
    refine partialScanOrdered_extend 64 _ _ [] ?_ ls hls_trunc
    intro i y hy
    unfold Partial.unpack at hy ⊢
    generalize (@finProdFinEquiv 8 8).symm i = a at hy ⊢
    dsimp only at hy ⊢
    unfold OnlineProof.truncated at hy
    split at hy
    · rename_i hle
      rw [scan_slots ord uniq ok_t a.1 hle]
      exact hy
    · contradiction
  -- Prove `ls = List.ofFn r.lines` from `ls.map lineIndex = seen r.p.queries 21#usize` and `hids`
  have hlen_seen : (seen r.p.queries 21#usize).length = 21 := by
    rw [seen, List.length_take, r.p.queries.property, UScalar.ofNatCore_val_eq, Nat.min_eq_left le_rfl]
  have hlen_ls : ls.length = 21 := by
    have h1 := congrArg List.length hls_map
    rw [List.length_map, hlen_seen] at h1
    exact h1
  unfold traceScanTuple
  rw [hls_probe]
  simp only [hlen_ls, ↓reduceDIte, Option.some.injEq]
  funext j
  have hget_map := congrArg (·[j.val]?) hls_map
  rw [List.getElem?_map, List.getElem?_eq_getElem (by omega), Option.map_some] at hget_map
  have hget_seen : (seen r.p.queries 21#usize)[j.val]? = some (at21 r.p.queries j) := by
    unfold seen at21
    rw [List.getElem?_take_of_lt (by exact j.isLt)]
    have hlt : j.val < r.p.queries.val.length := by rw [r.p.queries.property]; exact j.isLt
    rw [List.getElem?_eq_getElem hlt, Option.getD_some]
  rw [hget_seen, Option.some.injEq] at hget_map
  have hval_eq : (Exchange.line (ls[j.val]'(by omega))).val = (Exchange.line (r.lines j)).val := by
    have h1 := congrArg UScalar.val hget_map
    exact h1.trans (hids j)
  exact Exchange.line.injective (Fin.ext hval_eq)

#print axioms orderedStates_of_clean_lift
#print axioms uncontested_of_clean_lift
#print axioms leafInjective_of_clean_lift
#print axioms original_producer_of_trace
#print axioms recorded_parse_of_trace
#print axioms supertrace_lift_reader
#print axioms queries_ordered
#print axioms line_scan_ordered
#print axioms query_schedule_ordered
#print axioms traceScanTuple_eq_lines

end V2.Refine.Fwd8
