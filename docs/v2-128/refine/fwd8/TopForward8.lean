import ExplicitVerifier
import TopForward
import model.Bridge.Ordered
import fwd8.StrictFormat
import fwd8.SupertraceLift

/-!
# Repaired Forward Verifier Refinement (`fwd8.TopForward8`)

Replaces `TopForward.emitted_accepts_v2` against the refereed scaled scan-ordered model
`(v2Geometry, v2EquivFDec, v2PackingDec, v2ScaledLayout)` with `v2Codes : Codes v2Geometry`:

1. **Geometry & strict decoders**: eliminates `GeometryLineMatch`, `LayoutOpeningMatch`,
   `QueryBasisMatch`, and `CircleBasisMatch` (proved internally at `v2Geometry` and `v2ScaledLayout`),
   and concludes canonical strict decoding (`StrictFormat.parseProof_strict_openings`) on all 21
   opening slots.
2. **Exact scan-order queries**: eliminates `QueryOrderAligned`, proving
   `traceScanTuple v2EquivFDec t (script log_t .queries 0).pos = some r.lines` directly from the
   verifier's scan loops (`SupertraceLift.traceScanTuple_eq_lines`).
3. **Adaptive adversary supertrace & duplicate keys**: eliminates `TraceConditions` and
   `LeafInjective` hypotheses by deriving `OrderedStates t Q`, `Uncontested v2EquivFDec t Q`, and
   `LeafInjective t` from ANY clean `Exchange.Lift v2EquivFDec u Q t logL` supertrace containing
   the verifier's calls. `TraceContains` is a membership condition and `byteRun` returns the cached
   digest on a repeated key (`TraceFromClean.byteRun_duplicate_cached`), so the result does not
   depend on how many times the verifier queries a key. `LogsWith` is a logging semantics for
   `Program` equivalent to `Executes` under `SHA H`; like `Executes`, it records the calls of the
   `Program` tree, not of the Aeneas function, so the referee's duplicate-key residual for the
   `Program`-to-`Funs` correspondence (`probe_stateless_handler_misses_duplicate_key`) is not
   closed by it.
4. **`Explicit.*` & 9-def `library4.py` boundary**: concludes
   `Executes (Explicit.verify_unobserved_with_slices pub o b s) ps (.ok (.Ok ()))` (and `LogsWith`),
   with explicit named premises `ExactReservations` (`64` and `60`, dropping unused `120`) and
   `StdBoundary` (discharged in `emitted_accepts_v8_library4` via `stdBoundary_library4`).
-/

open Finset
open scoped Classical V2.Sound.Concrete
noncomputable section
set_option autoImplicit false
set_option maxRecDepth 4096
set_option maxHeartbeats 800000

namespace V2.Refine.Fwd8

open Aeneas Aeneas.Std AspisV2
open AspisV2.aspis_r1_cost_probe aspis_core.field.quintic aspis_core.field.decic
open f5w24_one_tx f5w24_verify f5w24_format aspis_statement.pool_v1.f5w24_types
open V2.Sound V2.Sound.IOP V2.Sound.RO V2.Sound.RO.Exchange
open V2.Sound.RO.Exchange.Strict V2.Sound.RO.Exchange.Strict.Sequential
open V2.Sound.RO.Exchange.Strict.Run
open V2.Sound.Geom V2.Sound.GeomDec
open V2.Refine V2.Refine.OnlineProof

local notation "m" => Record.excluded

/-! ### Part 1: Stateful logging semantics `LogsWith` (separating duplicate identical keys) -/

/-- Big-step logging semantics for `Program` parameterized by an arbitrary oracle `H : Bytes → Block`,
recording every `.digest p` invocation with exact multiplicity (including duplicate identical keys). -/
inductive LogsWith (H : Bytes → Block) : {α : Type} → Program α → List Parts → Result α → Prop where
  | silent {α : Type} {r : Result α} (live : r ≠ .div) : LogsWith H (.silent r) [] r
  | digest (p : Parts) : LogsWith H (.digest p) [p] (.ok (H (keyBytes p)))
  | seq {α β : Type} {x : Program α} {f : α → Program β} {a : α} {p q r}
      (first : LogsWith H x p (.ok a)) (next : LogsWith H (f a) q r) :
      LogsWith H (.seq x f) (p ++ q) r
  | abort {α β : Type} {x : Program α} {f : α → Program β} {p e}
      (first : LogsWith H x p (.fail e)) : LogsWith H (.seq x f) p (.fail e)
  | done {α β : Type} {f : α → Program (ControlFlow α β)} {a b p}
      (step : LogsWith H (f a) p (.ok (.done b))) : LogsWith H (.iter f a) p (.ok b)
  | cont {α β : Type} {f : α → Program (ControlFlow α β)} {a a' p q r}
      (step : LogsWith H (f a) p (.ok (.cont a'))) (rest : LogsWith H (.iter f a') q r) :
      LogsWith H (.iter f a) (p ++ q) r
  | error {α β : Type} {f : α → Program (ControlFlow α β)} {a e p}
      (step : LogsWith H (f a) p (.fail e)) : LogsWith H (.iter f a) p (.fail e)

unseal Result in
private theorem result_fail_ne_ok {α : Type} (e : Error) (a : α) :
    Result.fail e ≠ Result.ok a := by
  intro hc
  rw [Result.fail_eq_vis] at hc
  have h1 := congrArg (fun r => r.approx 1) hc
  cases h1

unseal Result in
private theorem result_ok_inj {α : Type} {a b : α} (h : Result.ok a = Result.ok b) : a = b := by
  have h1 := congrArg (fun r => r.approx 1) h
  cases h1
  rfl

unseal Result in
private theorem result_fail_inj {α : Type} {e₁ e₂ : Error}
    (h : @Result.fail α e₁ = Result.fail e₂) : e₁ = e₂ := by
  rw [Result.fail_eq_vis, Result.fail_eq_vis] at h
  have h1 := congrArg (fun r => r.approx 1) h
  cases h1
  rfl

/-- `LogsWith H` is deterministic in both the exact call list (with multiplicity) and the result. -/
theorem logsWith_det {H : Bytes → Block} {α : Type} {x : Program α}
    {ps₁ ps₂ : List Parts} {r₁ r₂ : Result α}
    (h₁ : LogsWith H x ps₁ r₁) (h₂ : LogsWith H x ps₂ r₂) :
    ps₁ = ps₂ ∧ r₁ = r₂ := by
  induction h₁ generalizing ps₂ with
  | silent _ =>
    cases h₂
    exact ⟨rfl, rfl⟩
  | digest p =>
    cases h₂
    exact ⟨rfl, rfl⟩
  | seq first next ih1 ih2 =>
    cases h₂ with
    | seq first₂ next₂ =>
      obtain ⟨hp1, hr1⟩ := ih1 first₂
      obtain rfl := result_ok_inj hr1
      obtain ⟨hp2, hr2⟩ := ih2 next₂
      exact ⟨by rw [hp1, hp2], hr2⟩
    | abort first₂ =>
      obtain ⟨_, hr1⟩ := ih1 first₂
      exact absurd hr1.symm (result_fail_ne_ok _ _)
  | abort first ih =>
    cases h₂ with
    | seq first₂ _ =>
      obtain ⟨_, hr1⟩ := ih first₂
      exact absurd hr1 (result_fail_ne_ok _ _)
    | abort first₂ =>
      obtain ⟨hp, he⟩ := ih first₂
      exact ⟨hp, congrArg Result.fail (result_fail_inj he)⟩
  | done step ih =>
    cases h₂ with
    | done step₂ =>
      obtain ⟨hp, hr⟩ := ih step₂
      obtain rfl := ControlFlow.done.inj (result_ok_inj hr)
      exact ⟨hp, rfl⟩
    | cont step₂ _ =>
      obtain ⟨_, hr⟩ := ih step₂
      cases result_ok_inj hr
    | error step₂ =>
      obtain ⟨_, hr⟩ := ih step₂
      exact absurd hr.symm (result_fail_ne_ok _ _)
  | cont step rest ih1 ih2 =>
    cases h₂ with
    | done step₂ =>
      obtain ⟨_, hr⟩ := ih1 step₂
      cases result_ok_inj hr
    | cont step₂ rest₂ =>
      obtain ⟨hp1, hr1⟩ := ih1 step₂
      obtain rfl := ControlFlow.cont.inj (result_ok_inj hr1)
      obtain ⟨hp2, hr2⟩ := ih2 rest₂
      exact ⟨by rw [hp1, hp2], hr2⟩
    | error step₂ =>
      obtain ⟨_, hr⟩ := ih1 step₂
      exact absurd hr.symm (result_fail_ne_ok _ _)
  | error step ih =>
    cases h₂ with
    | done step₂ =>
      obtain ⟨_, hr⟩ := ih step₂
      exact absurd hr (result_fail_ne_ok _ _)
    | cont step₂ _ =>
      obtain ⟨_, hr⟩ := ih step₂
      exact absurd hr (result_fail_ne_ok _ _)
    | error step₂ =>
      obtain ⟨hp, he⟩ := ih step₂
      exact ⟨hp, congrArg Result.fail (result_fail_inj he)⟩

/-- Under `SHA H`, `Executes` and `LogsWith H` are logically equivalent. -/
theorem executes_iff_logsWith {H : Bytes → Block} (h : SHA H) {α : Type}
    {x : Program α} {ps : List Parts} {r : Result α} :
    Executes x ps r ↔ LogsWith H x ps r := by
  constructor
  · intro ev
    induction ev with
    | silent live => exact .silent live
    | @digest p d b call read =>
      have hp := h p
      rw [call, bind_ok, read] at hp
      have hb : b = H (keyBytes p) := result_ok_inj hp
      rw [hb]
      exact .digest p
    | seq _ _ ih1 ih2 => exact .seq ih1 ih2
    | abort _ ih => exact .abort ih
    | done _ ih => exact .done ih
    | cont _ _ ih1 ih2 => exact .cont ih1 ih2
    | error _ ih => exact .error ih
  · intro lg
    induction lg with
    | silent live => exact .silent live
    | digest p =>
      have hp := h p
      rcases V2.Refine.outcome (solana_sha256_hasher.hashv p) with hdiv | ⟨e, hfail⟩ | ⟨hd, hok⟩
      · rw [hdiv, Aeneas.Std.bind_div] at hp
        exact absurd hp.symm ok_not_div
      · rw [hfail, bind_fail] at hp
        exact absurd hp (result_fail_ne_ok _ _)
      · rw [hok, bind_ok] at hp
        exact .digest hok hp
    | seq _ _ ih1 ih2 => exact .seq ih1 ih2
    | abort _ ih => exact .abort ih
    | done _ ih => exact .done ih
    | cont _ _ ih1 ih2 => exact .cont ih1 ih2
    | error _ ih => exact .error ih

/-- `LogsWith H` separates a single `.digest p` call from two consecutive identical `.digest p`
calls of a `Program`.  This concerns `Program` terms only; it does not compare the call
multiplicity of a `Program` with that of the corresponding Aeneas function. -/
theorem logsWith_separates_duplicate_key (H : Bytes → Block) (p : Parts) :
    let p1 : Program Block := Program.digest p
    let p2 : Program Block := Program.seq (Program.digest p) (fun _ => Program.digest p)
    LogsWith H p1 [p] (.ok (H (keyBytes p))) ∧
    LogsWith H p2 [p, p] (.ok (H (keyBytes p))) ∧
    ¬ LogsWith H p2 [p] (.ok (H (keyBytes p))) := by
  intro p1 p2
  refine ⟨.digest p, .seq (.digest p) (.digest p), fun hbad => ?_⟩
  have heq := (logsWith_det (.seq (.digest p) (.digest p)) hbad).1
  cases heq

/-! ### Part 2: Supertrace probes and `SupertraceCoins` at `(v2Geometry, v2EquivFDec, v2PackingDec)` -/

theorem supertrace_lookup_eq {H : Bytes → Block} {ks : List Bytes} {t : Exchange.Trace}
    (hc : TraceConsistent t) (hsub : TraceContains t (value ∘ H) ks)
    {key : Bytes} {v : Digest}
    (h₀ : ((Refine.history H ks).lookup key).isSome)
    (ht : t.lookup key = some v) :
    v = value (H key) := by
  obtain ⟨v₀, hv₀⟩ := Option.isSome_iff_exists.mp h₀
  have h1 := lookup_supertrace hc (history_subtrace_of_contains hsub) hv₀
  have h2 := Option.some.inj (ht.symm.trans h1)
  exact h2.trans (history_lookup_eq hv₀)

/-- Helper: extract a row's `squeezeRow` success on `t₀` directly from `parseProof t₀ ... = some z`. -/
private theorem parse_row_squeeze {Q : ℕ} {t : Exchange.Trace} {b : Script Q}
    {x claims data : Bytes} {s : Stops} {z : Digest}
    (hc : TraceConsistent t) (hlen : t.length = Q)
    (ok : parseProof t b x claims s data = some z)
    {r : ℕ} (hr : r ∈ rows) :
    ∃ u, squeezeRow t s r (absorbed t b r) = some u := by
  unfold parseProof at ok
  simp only [Option.bind_eq_bind, Option.bind_eq_some_iff] at ok
  obtain ⟨_, _, _, _, init, _, fold⟩ := ok
  -- Inline foldlM_step_squeeze
  have hgen : ∀ (rs : List ℕ) (d : Digest),
      rs.foldlM (Sequential.step t b x claims s) d = some z →
      ∀ r' ∈ rs, ∃ u, squeezeRow t s r' (absorbed t b r') = some u := by
    intro rs
    induction rs with
    | nil => intro _ _ r' hr'; cases hr'
    | cons r₀ rs ih =>
      intro d hf r' hr'
      simp only [List.foldlM_cons, Option.bind_eq_bind, Option.bind_eq_some_iff] at hf
      obtain ⟨next, one, rest⟩ := hf
      rcases List.mem_cons.mp hr' with rfl | hmem
      · unfold Sequential.step at one
        simp only [Option.bind_eq_bind, Option.bind_eq_some_iff] at one
        obtain ⟨f, _, u, gu, v, hv, hs⟩ := one
        have hin : input t (b (stageOf r').1 (stageOf r').2).pos = octets d ++ f := by
          by_contra hne; simp [guard, hne] at gu
        have hout : absorbed t b r' = v := by
          unfold absorbed
          have he := entry_eq_getElem hlen (b (stageOf r').1 (stageOf r').2).pos
          have hm := mem_of_entry he
          have hin_eq : (input t (b (stageOf r').1 (stageOf r').2).pos,
              output t (b (stageOf r').1 (stageOf r').2).pos) ∈ t := by
            unfold input output; rw [he]; exact hm
          rw [hin] at hin_eq
          exact hc hin_eq (mem_of_lookup_eq_some hv)
        rw [hout]; exact ⟨next, hs⟩
      · exact ih next rest r' hmem
  exact hgen rows init fold r hr

theorem probe_ordinary_supertrace {Q : ℕ} {H : Bytes → Block} {ks : List Bytes}
    {t : Exchange.Trace} {x c pub : Bytes} {s : Stops} {z : Digest}
    {l₀ : List (Fin ks.reverse.length)} {log₀ : Recorded (Refine.history H ks) basisF l₀}
    {l_t : List (Fin Q)} {log_t : Recorded t v2EquivFDec l_t}
    (ord : OrderedStates t Q) (uniq : Uncontested v2EquivFDec t Q)
    (hc : TraceConsistent t) (hsub : TraceContains t (value ∘ H) ks)
    (ok₀ : parseProof (Refine.history H ks) (script log₀) x c s pub = some z)
    (ok_t : parseProof t (script log_t) x c s pub = some z)
    {i : Test} (single : Single i) (k : Fin (v2 v2EquivFDec i).count)
    (j : Fin (width i)) (hj : j.val = 0)
    {d : Block}
    (hab₀ : absorbed (Refine.history H ks) (script log₀) (ordinaryRow i k.val) = value d)
    (hab_t : absorbed t (script log_t) (ordinaryRow i k.val) = value d) :
    probe v2EquivFDec t (script log_t i (coord i k.val)).pos i k j =
      some (value (H (suffix d 1))) := by
  obtain ⟨mem, hr, stage, adr, eq⟩ := ordinary_table (e := v2EquivFDec) i single k
  obtain ⟨o, u, hsq⟩ := row_origin ord log_t ok_t mem
  obtain ⟨a, b, d', f, g⟩ := hr
  simp only [squeezeRow, a, b, d', f, g, or_self, ↓reduceIte,
    Option.bind_eq_bind, Option.bind_eq_some_iff] at hsq
  obtain ⟨_, gu, _⟩ := hsq
  obtain ⟨v, hv⟩ := Option.isSome_iff_exists.mp (guarded gu)
  -- Show `(Refine.history H ks).lookup (suffix d 1)` is `some` via `ok₀`
  have hc₀ : TraceConsistent (Refine.history H ks) := fun {k'} {d₁ d₂} h₁ h₂ =>
    hc (history_subtrace_of_contains hsub _ h₁) (history_subtrace_of_contains hsub _ h₂)
  obtain ⟨_, hsq₀⟩ := parse_row_squeeze hc₀ (by simp [Refine.history]) ok₀ mem
  simp only [squeezeRow, a, b, d', f, g, or_self, ↓reduceIte,
    Option.bind_eq_bind, Option.bind_eq_some_iff] at hsq₀
  obtain ⟨_, gu₀, _⟩ := hsq₀
  have hsome₀ : ((Refine.history H ks).lookup (suffix d 1)).isSome := by
    have hg := guarded gu₀
    rw [hab₀] at hg
    simpa [presentHash, suffix, octets_value] using hg
  have hv_key : t.lookup (suffix d 1) = some v := by
    rw [hab_t] at hv
    simpa [suffix, octets_value] using hv
  have hval : v = value (H (suffix d 1)) := supertrace_lookup_eq hc hsub hsome₀ hv_key
  have p := OnlineProof.read_at ord uniq (at_first o) (by decide) (tail := []) (by decide)
    (addr_eq v2EquivFDec k j stage (by rw [hj]; exact adr)) hv
  rw [hval] at p
  have shift := congrArg (fun q => (script log_t q.1 q.2).pos) eq
  dsimp only at shift
  unfold startPos at p
  split_ifs at p shift <;> rw [← shift] <;> exact p

theorem probe_fold_supertrace {Q : ℕ} {H : Bytes → Block} {ks : List Bytes}
    {t : Exchange.Trace} {x c pub : Bytes} {s : Stops} {z : Digest}
    {l₀ : List (Fin ks.reverse.length)} {log₀ : Recorded (Refine.history H ks) basisF l₀}
    {l_t : List (Fin Q)} {log_t : Recorded t v2EquivFDec l_t}
    (ord : OrderedStates t Q) (uniq : Uncontested v2EquivFDec t Q)
    (hc : TraceConsistent t) (hsub : TraceContains t (value ∘ H) ks)
    (ok₀ : parseProof (Refine.history H ks) (script log₀) x c s pub = some z)
    (ok_t : parseProof t (script log_t) x c s pub = some z)
    {r : ℕ} (hr : r = 32 ∨ r = 33) {i : Test} (stage : (stageOf r).1 = i)
    (k : Fin (v2 v2EquivFDec i).count) (lt : k.val < 2)
    (j : Fin (width i)) (hj : j.val = 0)
    {d : Block}
    (hab₀ : absorbed (Refine.history H ks) (script log₀) r = value d)
    (hab_t : absorbed t (script log_t) r = value d) :
    probe v2EquivFDec t (startPos (script log_t) r) i k j =
      some (value (H (drawKey d k.val.toUInt8))) := by
  have hmem : r ∈ rows := by rcases hr with rfl | rfl <;> decide
  obtain ⟨o, u, hsq⟩ := row_origin ord log_t ok_t (r := r) hmem
  simp only [squeezeRow, show r ≠ 34 by omega, show r ≠ 27 by omega, show r ≠ 30 by omega,
    hr, ↓reduceIte, Option.bind_eq_bind, Option.bind_eq_some_iff] at hsq
  obtain ⟨_, gu, _⟩ := hsq
  obtain ⟨v, hv⟩ := Option.isSome_iff_exists.mp (guarded gu ⟨k.val, lt⟩)
  have hc₀ : TraceConsistent (Refine.history H ks) := fun {k'} {d₁ d₂} h₁ h₂ =>
    hc (history_subtrace_of_contains hsub _ h₁) (history_subtrace_of_contains hsub _ h₂)
  obtain ⟨_, hsq₀⟩ := parse_row_squeeze hc₀ (by simp [Refine.history]) ok₀ hmem
  simp only [squeezeRow, show r ≠ 34 by omega, show r ≠ 27 by omega, show r ≠ 30 by omega,
    hr, ↓reduceIte, Option.bind_eq_bind, Option.bind_eq_some_iff] at hsq₀
  obtain ⟨_, gu₀, _⟩ := hsq₀
  have hsome₀ : ((Refine.history H ks).lookup (drawKey d k.val.toUInt8)).isSome := by
    have hg := guarded gu₀ ⟨k.val, lt⟩
    rw [hab₀] at hg
    simpa [presentHash, drawKey, octets_value] using hg
  have hv_key : t.lookup (drawKey d k.val.toUInt8) = some v := by
    rw [hab_t] at hv
    simpa [drawKey, octets_value] using hv
  have hval : v = value (H (drawKey d k.val.toUInt8)) := supertrace_lookup_eq hc hsub hsome₀ hv_key
  have adr : position r [1, k.val.toUInt8] 0 = some (k.val, j.val) := by
    simp only [position, hr, ↓reduceIte, UInt8.toNat_ofNat_of_lt' (show k.val < 256 by omega), hj]
  have p := OnlineProof.read_at ord uniq (at_first o) (by decide) (tail := [k.val.toUInt8]) (by simp)
    (addr_eq v2EquivFDec k j stage adr) hv
  rw [hval] at p
  exact p

theorem probe_affine_supertrace {Q : ℕ} {H : Bytes → Block} {ks : List Bytes}
    {t : Exchange.Trace} {x c pub : Bytes} {s : Stops} {z : Digest}
    {l₀ : List (Fin ks.reverse.length)} {log₀ : Recorded (Refine.history H ks) basisF l₀}
    {l_t : List (Fin Q)} {log_t : Recorded t v2EquivFDec l_t}
    (ord : OrderedStates t Q) (uniq : Uncontested v2EquivFDec t Q)
    (hc : TraceConsistent t) (hsub : TraceContains t (value ∘ H) ks)
    (ok₀ : parseProof (Refine.history H ks) (script log₀) x c s pub = some z)
    (ok_t : parseProof t (script log_t) x c s pub = some z)
    (k : Fin 58) {d : Block}
    (hab₀ : absorbed (Refine.history H ks) (script log₀) 30 = value d)
    (hab_t : absorbed t (script log_t) 30 = value d) :
    probe v2EquivFDec t (script log_t .affineBatch 0).pos .affineBatch k (0 : Fin 1) =
      some (value (H (affineKey d (k.val / 2 + 1) (k.val % 2).toUInt8))) := by
  obtain ⟨o, u, hsq⟩ := row_origin ord log_t ok_t (r := 30) (by decide)
  simp only [squeezeRow, show ¬(30 : ℕ) = 34 by decide, show ¬(30 : ℕ) = 27 by decide, ↓reduceIte,
    Option.bind_eq_bind, Option.bind_eq_some_iff] at hsq
  obtain ⟨_, gu, _⟩ := hsq
  let i : Fin 29 := ⟨k.val / 2, by omega⟩
  let j : Fin 2 := ⟨k.val % 2, by omega⟩
  obtain ⟨v, hv⟩ := Option.isSome_iff_exists.mp (guarded gu i j)
  have hc₀ : TraceConsistent (Refine.history H ks) := fun {k'} {d₁ d₂} h₁ h₂ =>
    hc (history_subtrace_of_contains hsub _ h₁) (history_subtrace_of_contains hsub _ h₂)
  obtain ⟨_, hsq₀⟩ := parse_row_squeeze hc₀ (by simp [Refine.history]) ok₀ (by decide : 30 ∈ rows)
  simp only [squeezeRow, show ¬(30 : ℕ) = 34 by decide, show ¬(30 : ℕ) = 27 by decide, ↓reduceIte,
    Option.bind_eq_bind, Option.bind_eq_some_iff] at hsq₀
  obtain ⟨_, gu₀, _⟩ := hsq₀
  have hsome₀ : ((Refine.history H ks).lookup (affineKey d (k.val / 2 + 1) (k.val % 2).toUInt8)).isSome := by
    have hg := guarded gu₀ i j
    rw [hab₀] at hg
    simpa [presentHash, affineKey, octets_value, i, j] using hg
  have hv_key : t.lookup (affineKey d (k.val / 2 + 1) (k.val % 2).toUInt8) = some v := by
    rw [hab_t] at hv
    simpa [affineKey, octets_value, i, j] using hv
  have hval : v = value (H (affineKey d (k.val / 2 + 1) (k.val % 2).toUInt8)) :=
    supertrace_lookup_eq hc hsub hsome₀ hv_key
  have adr : position 30 [1, (i.val + 1).toUInt8, j.val.toUInt8] 0 = some (k.val, 0) := by
    simp only [position, show ¬(30 : ℕ) = 27 by decide, ↓reduceIte,
      UInt8.toNat_ofNat_of_lt' (show i.val + 1 < 256 by omega),
      UInt8.toNat_ofNat_of_lt' (show j.val < 256 by omega)]
    rw [ite_eq_left ⟨trivial, by omega, j.isLt⟩]
    unfold i j
    simp only [Nat.add_sub_cancel]
    rw [show 2 * (k.val / 2) + k.val % 2 = k.val by omega]
  have p := OnlineProof.read_at ord uniq (at_first o) (by decide)
    (tail := [(i.val + 1).toUInt8, j.val.toUInt8]) (by simp)
    (addr_eq v2EquivFDec (i := .affineBatch) k (0 : Fin 1) rfl adr) hv
  rw [hval] at p
  exact p

theorem ood_coord_supertrace {Q : ℕ} {H : Bytes → Block} {ks : List Bytes}
    {t : Exchange.Trace} {x claims data : Bytes} {stops : Stops} {z : Digest}
    {l₀ : List (Fin ks.reverse.length)} {log₀ : Recorded (Refine.history H ks) basisF l₀}
    {l_t : List (Fin Q)} {log_t : Recorded t v2EquivFDec l_t}
    (ord : OrderedStates t Q) (uniq : Uncontested v2EquivFDec t Q)
    (hc : TraceConsistent t) (hsub : TraceContains t (value ∘ H) ks)
    (ok₀ : parseProof (Refine.history H ks) (script log₀) x claims stops data = some z)
    (ok_t : parseProof t (script log_t) x claims stops data = some z)
    (valid_t : StopsValid v2EquivFDec t (script log_t) stops)
    (success : ∀ i, (Online.readCoins v2EquivFDec v2Geometry v2PackingDec t log_t i).isSome)
    (leaves : Leaves Bytes)
    {d27 : Block}
    (hab₀ : absorbed (Refine.history H ks) (script log₀) 27 = value d27)
    (hab_t : absorbed t (script log_t) 27 = value d27)
    (k : Fin 3) (ku : U8) (hku : ku.val = k.val)
    {c : U8} {pt : QuinticCirclePoint} (fk : First H d27 ku 0 c pt) :
    let a := Online.attempt v2EquivFDec v2Geometry v2PackingDec t log_t success leaves
    ((v2PackingDec .ood).symm (a.w .ood) k).val = parameter H d27 ku c.val := by
  let a := Online.attempt v2EquivFDec v2Geometry v2PackingDec t log_t success leaves
  have exec := Online.execution v2EquivFDec v2Geometry v2PackingDec t log_t success leaves
  have hk := exec.groups .ood (by decide) (by decide) k
  have hs := valid_t.retry k
  have hpr (j : Fin 16) (hle : j ≤ stops.outside k) :
      probe v2EquivFDec t (script log_t .ood 0).pos .ood k j = retryWord t (value d27) k j := by
    rw [← hab_t]
    exact retry_slots ord uniq ok_t k j hle
  obtain ⟨y, hy, _, hres⟩ := retry_result (e := v2EquivFDec)
    (probe v2EquivFDec t (script log_t .ood 0).pos .ood k) (stops.outside k)
    (fun j hle => by rw [hpr j hle, ← hab_t]; exact hs j hle)
  have heq := Option.some.inj (hk.symm.trans hres)
  have hkey (j : Fin 16) :
      octets (value d27) ++ [1, k.val.toUInt8, j.val.toUInt8] = attemptKey d27 ku j.val := by
    unfold attemptKey byte
    rw [hku]
  have hc₀ : TraceConsistent (Refine.history H ks) := fun {k'} {d₁ d₂} h₁ h₂ =>
    hc (history_subtrace_of_contains hsub _ h₁) (history_subtrace_of_contains hsub _ h₂)
  obtain ⟨_, hsq₀⟩ := parse_row_squeeze hc₀ (by simp [Refine.history]) ok₀ (by decide : 27 ∈ rows)
  simp only [squeezeRow, show ¬(27 : ℕ) = 34 by decide, ↓reduceIte,
    Option.bind_eq_bind, Option.bind_eq_some_iff] at hsq₀
  obtain ⟨_, gu₀, _⟩ := hsq₀
  have hmem (j : Fin 16) (hle : j ≤ stops.outside k) :
      ∃ d', probe v2EquivFDec t (script log_t .ood 0).pos .ood k j = some d' ∧
        d' = value (H (attemptKey d27 ku j.val)) ∧
        (RO.reduce v2EquivFDec d' ∈ m ↔ j < stops.outside k) := by
    obtain ⟨d', hd', hiff⟩ := hs j hle
    have hpr' : probe v2EquivFDec t (script log_t .ood 0).pos .ood k j = some d' := by
      rw [hpr j hle, ← hab_t]; exact hd'
    rw [hab_t, retryWord, hkey j] at hd'
    have hsome₀ : ((Refine.history H ks).lookup (attemptKey d27 ku j.val)).isSome := by
      have hg := guarded gu₀ k j.val (Fin.le_def.mp hle)
      rw [hab₀] at hg
      unfold presentHash at hg
      rw [hkey j] at hg
      exact hg
    exact ⟨d', hpr', supertrace_lookup_eq hc hsub hsome₀ hd', hiff⟩
  have hred_eq (x : Digest) : RO.reduce v2EquivFDec x = RO.reduce sampleBasis x := by
    rw [← basisF_eq_v2EquivFDec]; exact reduce_basis x
  have hstop : (stops.outside k).val = c.val := by
    by_contra hne
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · obtain ⟨d', _, hval, hiff⟩ := hmem (stops.outside k) le_rfl
      have hnot : RO.reduce v2EquivFDec d' ∉ m := mt hiff.mp (lt_irrefl _)
      rw [hval, hred_eq] at hnot
      exact hnot (fk.2.2.1 (stops.outside k).val (Nat.zero_le _) hlt)
    · let cj : Fin 16 := ⟨c.val, fk.2.1⟩
      have hle : cj ≤ stops.outside k := le_of_lt hgt
      obtain ⟨d', _, hval, hiff⟩ := hmem cj hle
      have hin : RO.reduce v2EquivFDec d' ∈ m := hiff.mpr hgt
      rw [hval, hred_eq] at hin
      exact fk.2.2.2.1 hin
  obtain ⟨d', hd', hval, _⟩ := hmem (stops.outside k) le_rfl
  rw [hd', Option.some.injEq] at hy
  subst y
  have hval' := congrArg Subtype.val heq
  change ((v2PackingDec .ood).symm (a.w .ood) k).val = RO.reduce v2EquivFDec d' at hval'
  dsimp only
  rw [hval', hval, hred_eq, hstop]
  rfl

/-- All coin-agreement equations on the supertrace `t` with `(v2Geometry, v2EquivFDec, v2PackingDec)`. -/
structure SupertraceCoins {Q : ℕ} (H : Bytes → Block)
    (b : Slice U8) (s : SolanaDigest) (ks : List Bytes) (r : Values)
    (t : Exchange.Trace) {l_t : List (Fin Q)} (log_t : Recorded t v2EquivFDec l_t)
    (success : ∀ i, (Online.readCoins v2EquivFDec v2Geometry v2PackingDec t log_t i).isSome)
    (leaves : Leaves Bytes) : Prop where
  outside : let a := Online.attempt v2EquivFDec v2Geometry v2PackingDec t log_t success leaves
            let pts := points v2Geometry m a.w
            pts.1 ≠ pts.2.1 ∧ pts.1 ≠ pts.2.2 ∧ pts.2.1 ≠ pts.2.2
  ood_onCircle : let a := Online.attempt v2EquivFDec v2Geometry v2PackingDec t log_t success leaves
                 let pts := points v2Geometry m a.w
                 let ts : Fin 3 → F := fun k => match k.val with | 0 => pts.1 | 1 => pts.2.1 | _ => pts.2.2
                 ∀ k : Fin 3, ∃ pt, r.p.z.val[k.val]? = some pt ∧ onCircle (ts k) pt
  affine : let a := Online.attempt v2EquivFDec v2Geometry v2PackingDec t log_t success leaves
           ∀ j : Fin 29, ∃ z, r.g.val[j.val + 1]? = some z ∧ CanonG z ∧
             (a.w .affineBatch : Coeff G) j = absG z
  kappa : let a := Online.attempt v2EquivFDec v2Geometry v2PackingDec t log_t success leaves
          a.w .kappa = absF r.p.kappa
  fold₀ : let a := Online.attempt v2EquivFDec v2Geometry v2PackingDec t log_t success leaves
          (a.w .fold₀ : G) = absG r.u
  fold₁ : let a := Online.attempt v2EquivFDec v2Geometry v2PackingDec t log_t success leaves
          (a.w .fold₁ : G) = absG r.v
  residual : let a := Online.attempt v2EquivFDec v2Geometry v2PackingDec t log_t success leaves
             a.w .residual = absF r.p.rho
  finalBatch : let a := Online.attempt v2EquivFDec v2Geometry v2PackingDec t log_t success leaves
    ∀ pre mid, ks = pre ++ mid ++ callsOf (Observed.merged_merkle_f5 b r.p r.root s) H →
      FinalEvidence H r.p r.msg r.claim r.rhs r.geo r.cert s r.w mid →
      ∀ v, LastRun H r s mid v → a.w .finalBatch = absF v.coin
  finalRounds : let a := Online.attempt v2EquivFDec v2Geometry v2PackingDec t log_t success leaves
    ∀ pre mid, ks = pre ++ mid ++ callsOf (Observed.merged_merkle_f5 b r.p r.root s) H →
      FinalEvidence H r.p r.msg r.claim r.rhs r.geo r.cert s r.w mid →
      ∀ v, LastRun H r s mid v → ∀ j : Fin 6, (a.w .finalRounds : Fin 6 → F) j = atCoin v.qs j

theorem pairToG_apply (a b : F) :
    pairToG (a, b) = algebraMap F G a + AdjoinRoot.root (quadratic F) * algebraMap F G b := by
  calc pairToG (a, b) = foldEquiv ![a, b] := rfl
    _ = decicPair ![a, b] := by rw [decicPair_eq_foldEquiv]
    _ = _ := by rw [decicPair_apply]; rfl

private theorem v2PackingDec_affine_apply_symm (c : Coeff G) (j : Fin 29) :
    c j = algebraMap F G ((inRounds v2EquivFDec v2Geometry v2PackingDec .affineBatch).symm c
        (⟨2 * j.val, by omega⟩ : Fin 58)) +
      AdjoinRoot.root (quadratic F) *
        algebraMap F G ((inRounds v2EquivFDec v2Geometry v2PackingDec .affineBatch).symm c
          (⟨2 * j.val + 1, by omega⟩ : Fin 58)) := by
  have h : (v2PackingDec .affineBatch) ((v2PackingDec .affineBatch).symm c) = c :=
    Equiv.apply_symm_apply (v2PackingDec .affineBatch) c
  calc c j = (v2PackingDec .affineBatch) ((v2PackingDec .affineBatch).symm c) j := by rw [h]
    _ = _ := by
      rw [inRounds_v2PackingDec]
      exact pairToG_apply _ _

private theorem v2PackingDec_fold₀_apply (f : Fin 2 → F) :
    (v2PackingDec .fold₀ f : G) =
      algebraMap F G (f 0) + AdjoinRoot.root (quadratic F) * algebraMap F G (f 1) :=
  pairToG_apply (f 0) (f 1)

private theorem v2PackingDec_fold₁_apply (f : Fin 2 → F) :
    (v2PackingDec .fold₁ f : G) =
      algebraMap F G (f 0) + AdjoinRoot.root (quadratic F) * algebraMap F G (f 1) :=
  pairToG_apply (f 0) (f 1)

theorem supertrace_coins {Q : ℕ} {H : Bytes → Block} {b : Slice U8} {s : SolanaDigest}
    {ks : List Bytes} {r : Values} {x data : Bytes} {stops : Stops} {z : Digest}
    {t : Exchange.Trace}
    {l₀ : List (Fin (pin3Ks ks).reverse.length)}
    {log₀ : Recorded (Refine.history (pin3H H) (pin3Ks ks)) basisF l₀}
    {l_t : List (Fin Q)} {log_t : Recorded t v2EquivFDec l_t}
    (ord : OrderedStates t Q) (uniq : Uncontested v2EquivFDec t Q)
    (hc : TraceConsistent t) (hsub : TraceContains t (value ∘ pin3H H) (pin3Ks ks))
    (ok₀ : parseProof (Refine.history (pin3H H) (pin3Ks ks)) (script log₀) x r.claims stops data = some z)
    (ok_t : parseProof t (script log_t) x r.claims stops data = some z)
    (valid_t : StopsValid v2EquivFDec t (script log_t) stops)
    (hab_eq : ∀ row ∈ rows,
      absorbed t (script log_t) row = absorbed (Refine.history (pin3H H) (pin3Ks ks)) (script log₀) row)
    (ab : AbsorbedMatch H ks log₀ b s r)
    (success : ∀ i, (Online.readCoins v2EquivFDec v2Geometry v2PackingDec t log_t i).isSome)
    (leaves : Leaves Bytes) :
    SupertraceCoins H b s ks r t log_t success leaves := by
  let a := Online.attempt v2EquivFDec v2Geometry v2PackingDec t log_t success leaves
  have exec := Online.execution v2EquivFDec v2Geometry v2PackingDec t log_t success leaves
  have hred_eq (w : Digest) : RO.reduce v2EquivFDec w = RO.reduce sampleBasis w := by
    rw [← basisF_eq_v2EquivFDec]; exact reduce_basis w
  -- OOD coordinates
  obtain ⟨last, tail, d27, u, v, w, ca, cb, cc, _, fa, fb, fc, diff, hpz, hab27₀⟩ := ab.ood
  have hab27_t : absorbed t (script log_t) 27 = value d27 := (hab_eq 27 (by decide)).trans hab27₀
  have ho0 := ood_coord_supertrace ord uniq hc hsub ok₀ ok_t valid_t success leaves hab27₀ hab27_t
    (0 : Fin 3) 0#u8 rfl (pin3H_first fa)
  have ho1 := ood_coord_supertrace ord uniq hc hsub ok₀ ok_t valid_t success leaves hab27₀ hab27_t
    (1 : Fin 3) 1#u8 rfl (pin3H_first fb)
  have ho2 := ood_coord_supertrace ord uniq hc hsub ok₀ ok_t valid_t success leaves hab27₀ hab27_t
    (2 : Fin 3) 2#u8 rfl (pin3H_first fc)
  have hpts : points v2Geometry m a.w = (((v2PackingDec .ood).symm (a.w .ood) (0 : Fin 3)).val,
      ((v2PackingDec .ood).symm (a.w .ood) (1 : Fin 3)).val,
      ((v2PackingDec .ood).symm (a.w .ood) (2 : Fin 3)).val) := by
    unfold points; rcases a.w .ood with ⟨p1, p2, p3⟩; rfl
  have houtside : let pts := points v2Geometry m a.w
      pts.1 ≠ pts.2.1 ∧ pts.1 ≠ pts.2.2 ∧ pts.2.1 ≠ pts.2.2 := by
    dsimp only; rw [hpts, ho0, ho1, ho2]
    exact distinct_params (pin3H_first fa).2.2.2.2 (pin3H_first fb).2.2.2.2 (pin3H_first fc).2.2.2.2 diff
  have hood_onCircle : let pts := points v2Geometry m a.w
      let ts : Fin 3 → F := fun k => match k.val with | 0 => pts.1 | 1 => pts.2.1 | _ => pts.2.2
      ∀ k : Fin 3, ∃ pt, r.p.z.val[k.val]? = some pt ∧ onCircle (ts k) pt := by
    intro _ _ k
    fin_cases k
    · refine ⟨u, by rw [hpz]; rfl, ?_⟩
      change onCircle (points v2Geometry m a.w).1 u
      rw [hpts, ho0]; exact (pin3H_first fa).2.2.2.2
    · refine ⟨v, by rw [hpz]; rfl, ?_⟩
      change onCircle (points v2Geometry m a.w).2.1 v
      rw [hpts, ho1]; exact (pin3H_first fb).2.2.2.2
    · refine ⟨w, by rw [hpz]; rfl, ?_⟩
      change onCircle (points v2Geometry m a.w).2.2 w
      rw [hpts, ho2]; exact (pin3H_first fc).2.2.2.2
  -- Affine batch
  obtain ⟨d30, hpref, hab30₀⟩ := ab.affine
  have hab30_t : absorbed t (script log_t) 30 = value d30 := (hab_eq 30 (by decide)).trans hab30₀
  have haffine : ∀ j : Fin 29, ∃ gv, r.g.val[j.val + 1]? = some gv ∧ CanonG gv ∧
      (a.w .affineBatch : Coeff G) j = absG gv := by
    intro j
    obtain ⟨gv, hgv, cgv, vgv⟩ := pin3H_batchPrefix hpref (j.val + 1) (by omega)
    refine ⟨gv, hgv, cgv, ?_⟩
    have hstream := exec.groups .affineBatch (by decide) (by decide)
    let k0 : Fin 58 := ⟨2 * j.val, by omega⟩
    let k1 : Fin 58 := ⟨2 * j.val + 1, by omega⟩
    obtain ⟨y0, hy0, r0⟩ := hstream k0
    obtain ⟨y1, hy1, r1⟩ := hstream k1
    have p0 := probe_affine_supertrace ord uniq hc hsub ok₀ ok_t k0 hab30₀ hab30_t
    have p1 := probe_affine_supertrace ord uniq hc hsub ok₀ ok_t k1 hab30₀ hab30_t
    have ey0 := Option.some.inj (hy0.symm.trans p0)
    have ey1 := Option.some.inj (hy1.symm.trans p1)
    rw [ey0] at r0; rw [ey1] at r1
    have hf := v2PackingDec_affine_apply_symm (a.w .affineBatch) j
    have hr0 := r0.symm.trans (hred_eq _)
    have hr1 := r1.symm.trans (hred_eq _)
    have e0 : k0.val / 2 + 1 = j.val + 1 := by dsimp [k0]; omega
    have m0 : (k0.val % 2).toUInt8 = 0 := by have : k0.val % 2 = 0 := by dsimp [k0]; omega
                                             rw [this]; decide
    have e1 : k1.val / 2 + 1 = j.val + 1 := by dsimp [k1]; omega
    have m1 : (k1.val % 2).toUInt8 = 1 := by have : k1.val % 2 = 1 := by dsimp [k1]; omega
                                             rw [this]; decide
    change (a.w .affineBatch : Coeff G) j = absG gv
    rw [hf, hr0, hr1, e0, m0, e1, m1, vgv, weight, ite_eq_right (by omega), pairedCoin]
  -- Kappa & residual
  obtain ⟨d31, hkap, hab31₀⟩ := ab.kappa
  have hab31_t : absorbed t (script log_t) 31 = value d31 := (hab_eq 31 (by decide)).trans hab31₀
  have hkappa : a.w .kappa = absF r.p.kappa := by
    obtain ⟨y, hy, ry⟩ := exec.groups .kappa (by decide) (by decide) (0 : Fin 1)
    have hs : Single .kappa := ⟨by decide, by decide, by decide, by decide, by decide⟩
    have p := probe_ordinary_supertrace ord uniq hc hsub ok₀ ok_t (i := .kappa) hs (0 : Fin 1) (0 : Fin 1) rfl hab31₀ hab31_t
    have ey := Option.some.inj (hy.symm.trans p)
    subst ey
    have ha : (a.w .kappa : F) = (inRounds v2EquivFDec v2Geometry v2PackingDec .kappa).symm (a.w .kappa) (0 : Fin 1) :=
      (Equiv.apply_symm_apply (v2PackingDec .kappa) (a.w .kappa)).symm
    change (a.w .kappa : F) = absF r.p.kappa
    rw [ha, ← ry, hred_eq, hkap, ← pin3H_ordinaryCoin H d31, ordinaryCoin]
  obtain ⟨d35, hrho, hab35₀⟩ := ab.residual
  have hab35_t : absorbed t (script log_t) 35 = value d35 := (hab_eq 35 (by decide)).trans hab35₀
  have hresidual : a.w .residual = absF r.p.rho := by
    obtain ⟨y, hy, ry⟩ := exec.groups .residual (by decide) (by decide) (0 : Fin 1)
    have hs : Single .residual := ⟨by decide, by decide, by decide, by decide, by decide⟩
    have p := probe_ordinary_supertrace ord uniq hc hsub ok₀ ok_t (i := .residual) hs (0 : Fin 1) (0 : Fin 1) rfl hab35₀ hab35_t
    have ey := Option.some.inj (hy.symm.trans p)
    subst ey
    have ha : (a.w .residual : F) = (inRounds v2EquivFDec v2Geometry v2PackingDec .residual).symm (a.w .residual) (0 : Fin 1) :=
      (Equiv.apply_symm_apply (v2PackingDec .residual) (a.w .residual)).symm
    change (a.w .residual : F) = absF r.p.rho
    rw [ha, ← ry, hred_eq, hrho, ← pin3H_ordinaryCoin H d35, ordinaryCoin]
  -- Folds
  obtain ⟨d32, hu, hab32₀⟩ := ab.fold₀
  have hab32_t : absorbed t (script log_t) 32 = value d32 := (hab_eq 32 (by decide)).trans hab32₀
  have hfold₀ : (a.w .fold₀ : G) = absG r.u := by
    have hstream := exec.groups .fold₀ (by decide) (by decide)
    obtain ⟨y0, hy0, r0⟩ := hstream (0 : Fin 2)
    obtain ⟨y1, hy1, r1⟩ := hstream (1 : Fin 2)
    have p0 := probe_fold_supertrace ord uniq hc hsub ok₀ ok_t (r := 32) (.inl rfl) (i := .fold₀) rfl (0 : Fin 2) (by decide) (0 : Fin 1) rfl hab32₀ hab32_t
    have p1 := probe_fold_supertrace ord uniq hc hsub ok₀ ok_t (r := 32) (.inl rfl) (i := .fold₀) rfl (1 : Fin 2) (by decide) (0 : Fin 1) rfl hab32₀ hab32_t
    have ey0 := Option.some.inj (hy0.symm.trans p0)
    have ey1 := Option.some.inj (hy1.symm.trans p1)
    subst ey0 ey1
    let f : Fin 2 → F := (inRounds v2EquivFDec v2Geometry v2PackingDec .fold₀).symm (a.w .fold₀)
    have hf : (a.w .fold₀ : G) = algebraMap F G (f 0) + AdjoinRoot.root (quadratic F) * algebraMap F G (f 1) :=
      (Equiv.apply_symm_apply (v2PackingDec .fold₀) (a.w .fold₀)).symm.trans (v2PackingDec_fold₀_apply f)
    have hr0 : f 0 = RO.reduce sampleBasis (value (H (drawKey d32 0))) :=
      r0.symm.trans ((hred_eq _).trans (congrArg (fun b => RO.reduce sampleBasis (value b)) (pin3H_drawKey H d32 0)))
    have hr1 : f 1 = RO.reduce sampleBasis (value (H (drawKey d32 1))) :=
      r1.symm.trans ((hred_eq _).trans (congrArg (fun b => RO.reduce sampleBasis (value b)) (pin3H_drawKey H d32 1)))
    change (a.w .fold₀ : G) = absG r.u
    rw [hf, hr0, hr1, hu, pairedCoin]
  obtain ⟨d33, hv, hab33₀⟩ := ab.fold₁
  have hab33_t : absorbed t (script log_t) 33 = value d33 := (hab_eq 33 (by decide)).trans hab33₀
  have hfold₁ : (a.w .fold₁ : G) = absG r.v := by
    have hstream := exec.groups .fold₁ (by decide) (by decide)
    obtain ⟨y0, hy0, r0⟩ := hstream (0 : Fin 2)
    obtain ⟨y1, hy1, r1⟩ := hstream (1 : Fin 2)
    have p0 := probe_fold_supertrace ord uniq hc hsub ok₀ ok_t (r := 33) (.inr rfl) (i := .fold₁) rfl (0 : Fin 2) (by decide) (0 : Fin 1) rfl hab33₀ hab33_t
    have p1 := probe_fold_supertrace ord uniq hc hsub ok₀ ok_t (r := 33) (.inr rfl) (i := .fold₁) rfl (1 : Fin 2) (by decide) (0 : Fin 1) rfl hab33₀ hab33_t
    have ey0 := Option.some.inj (hy0.symm.trans p0)
    have ey1 := Option.some.inj (hy1.symm.trans p1)
    subst ey0 ey1
    let f : Fin 2 → F := (inRounds v2EquivFDec v2Geometry v2PackingDec .fold₁).symm (a.w .fold₁)
    have hf : (a.w .fold₁ : G) = algebraMap F G (f 0) + AdjoinRoot.root (quadratic F) * algebraMap F G (f 1) :=
      (Equiv.apply_symm_apply (v2PackingDec .fold₁) (a.w .fold₁)).symm.trans (v2PackingDec_fold₁_apply f)
    have hr0 : f 0 = RO.reduce sampleBasis (value (H (drawKey d33 0))) :=
      r0.symm.trans ((hred_eq _).trans (congrArg (fun b => RO.reduce sampleBasis (value b)) (pin3H_drawKey H d33 0)))
    have hr1 : f 1 = RO.reduce sampleBasis (value (H (drawKey d33 1))) :=
      r1.symm.trans ((hred_eq _).trans (congrArg (fun b => RO.reduce sampleBasis (value b)) (pin3H_drawKey H d33 1)))
    change (a.w .fold₁ : G) = absG r.v
    rw [hf, hr0, hr1, hv, pairedCoin]
  -- Final batch & final rounds
  have hfinB : ∀ pre mid, ks = pre ++ mid ++ callsOf (Observed.merged_merkle_f5 b r.p r.root s) H →
      FinalEvidence H r.p r.msg r.claim r.rhs r.geo r.cert s r.w mid →
      ∀ v', LastRun H r s mid v' → a.w .finalBatch = absF v'.coin := by
    intro pre mid order fin v' lrun
    obtain ⟨d49, hcoin, hab49₀⟩ := (ab.final pre mid order fin v' lrun).1
    have hab49_t : absorbed t (script log_t) 49 = value d49 := (hab_eq 49 (by decide)).trans hab49₀
    obtain ⟨y, hy, ry⟩ := exec.groups .finalBatch (by decide) (by decide) (0 : Fin 1)
    have hs : Single .finalBatch := ⟨by decide, by decide, by decide, by decide, by decide⟩
    have p := probe_ordinary_supertrace ord uniq hc hsub ok₀ ok_t (i := .finalBatch) hs (0 : Fin 1) (0 : Fin 1) rfl hab49₀ hab49_t
    have ey := Option.some.inj (hy.symm.trans p)
    subst ey
    have ha : (a.w .finalBatch : F) = (inRounds v2EquivFDec v2Geometry v2PackingDec .finalBatch).symm (a.w .finalBatch) (0 : Fin 1) :=
      (Equiv.apply_symm_apply (v2PackingDec .finalBatch) (a.w .finalBatch)).symm
    change (a.w .finalBatch : F) = absF v'.coin
    rw [ha, ← ry, hred_eq, hcoin, ← pin3H_ordinaryCoin H d49, ordinaryCoin]
  have hfinR : ∀ pre mid, ks = pre ++ mid ++ callsOf (Observed.merged_merkle_f5 b r.p r.root s) H →
      FinalEvidence H r.p r.msg r.claim r.rhs r.geo r.cert s r.w mid →
      ∀ v', LastRun H r s mid v' → ∀ j : Fin 6, (a.w .finalRounds : Fin 6 → F) j = atCoin v'.qs j := by
    intro pre mid order fin v' lrun j
    obtain ⟨dj, hqj, habj₀⟩ := (ab.final pre mid order fin v' lrun).2 j
    have hmem : 50 + j.val ∈ rows := by simp [rows]; omega
    have habj_t : absorbed t (script log_t) (50 + j.val) = value dj := (hab_eq (50 + j.val) hmem).trans habj₀
    obtain ⟨y, hy, ry⟩ := exec.finalWords j
    have hs : Single .finalRounds := ⟨by decide, by decide, by decide, by decide, by decide⟩
    have p := probe_ordinary_supertrace ord uniq hc hsub ok₀ ok_t (i := .finalRounds) hs j (0 : Fin 1) rfl habj₀ habj_t
    have ey := Option.some.inj (hy.symm.trans p)
    subst ey
    rw [← ry, hred_eq, hqj, ← pin3H_ordinaryCoin H dj, ordinaryCoin]
  exact ⟨houtside, hood_onCircle, haffine, hkappa, hfold₀, hfold₁, hresidual, hfinB, hfinR⟩

/-! ### Part 3: Extracting row-34 query evidence alongside `source_log_absorbed` -/

private theorem source_log_with_queries {H : Bytes → Block} (h : SHA H)
    {pub o b s data} (inputs : PublicMatch pub o data)
    (ok : verify_unobserved_with_slices sha pub o b s = Result.ok (.Ok ())) :
    ∃ ps r, let ks := ps.map keyBytes
      Executes (Code.aspis_r1_cost_probe.f5w24_one_tx.verify_unobserved_with_slices
        pub o b s) ps (.ok (.Ok ())) ∧
      ks = Requests pub o b s H ∧
      Source H pub o b s ks r ∧
      ∃ l log stops z, Reader H ks (bytes b.val) data r l log stops z ∧
        AbsorbedMatch H ks log b s r ∧
        ∃ (st34 : State) (final_msg : Slice U8) (t5 : State) (l34 : List Bytes),
          final_msg.val.length < 2 ^ 32 ∧
          Returns H (Observed.TranscriptF5_queries st34 34#u8 final_msg) (.Ok r.p.queries, t5) l34 ∧
          l34.length = width34 stops ∧
          absorbed (Refine.history (pin3H H) (pin3Ks ks)) (script log) 34 =
            value (H (absorbKey st34 34#u8 final_msg)) ∧
          (∀ k ∈ l34, k ∈ ks) := by
  obtain ⟨ps, ev, eq⟩ := (verifier_execution H h pub o b s _ (.ok (.Ok ()))).mpr ⟨ok, by simp, rfl⟩
  have valid := verifier_format pub o b s ok
  have len := valid.1.1
  rw [bytes_length] at len
  obtain ⟨p, g, msg, claim, rhs, geo, cert, w, root, lines, pre, mid, order, prep, sampled, rel, trees, ce, fin⟩ :=
    accepted_log H h pub o b s ps ev
  have phases := prep_phases H h pub o b s _ _ p _ len prep
  have coins := prepared_coins h phases len
  have cp := prepared_canonical H h pub o b s _ g p pre valid coins.1 prep
  have cr := relation_canonical coins rel
  obtain ⟨u, v, arr, folds, final⟩ := fin cp coins.2.2.1 cr
  obtain ⟨_, _, _, cc, _⟩ := two_folds valid rel cp coins.2.2.1
  obtain ⟨_, z, rfl, _, c₀, c₁, finish⟩ := final_positions final cc cr _ ce _ _ _ order
  let r : Values := ⟨p, g, msg, claim, rhs, geo, cert, w, root, lines, u, v⟩
  have src : Source H pub o b s (ps.map keyBytes) r :=
    ⟨valid, coins, sampled, rel, ⟨cp, cc, cr⟩, arr, folds, c₀, c₁, pre, mid, order, prep, final, trees⟩
  obtain ⟨sz, head⟩ := initial_match h inputs len prep
  obtain ⟨_, _, _, _, _, _, _, _, _, _, _, nm, _⟩ := final
  -- Unpack `phases` once to obtain `stops`, `PrepBlocks`, `StopEvidence`, and exact `r34` evidence.
  obtain ⟨initial, vals, tail, last, seed, ood, inactive, first_s, second_s, final_msg,
    st0, t₁, t₂, t₃, t₄, t₅, t₆, u_p, v_p, win, eo, ed, ef, ec, el, ea, ps_eq,
    l27, seedCalls, l30, l31, l32, l33, l34, l35, r27, rseed, r30, r31, r32, r33, r34, r35, order_p⟩ := phases
  obtain ⟨init, tagged, _, rfl, size_t, chain, _, _, fr⟩ := win
  obtain ⟨out, o_seg, k27, h27, retry⟩ := outside_row h s last (fun c => (fr c).2) r27 rseed
  obtain ⟨lt_fm, ff⟩ := final_frame _ _ valid el
  have hlen_fm : final_msg.val.length < 2 ^ 32 := by rw [lt_fm]; decide
  obtain ⟨scan, q_seg, k34, h34, scanOk⟩ := scan_row h hlen_fm ff r34
  let stops : Stops := ⟨out, scan⟩
  have a_seg := one_affine h stops (short_section len (by decide) (by decide) eo) (frame30 _ _ valid eo) r30
  have d_seg := one_short h stops 31#u8 (by decide) (short_section len (by decide) (by decide) ed) (frame31 _ _ valid ed) r31
  have f_seg := one_pair_row h stops 32#u8 (by decide) (short_section len (by decide) (by decide) ef) (frame32 _ _ valid ef) r32
  have c_seg := one_pair_row h stops 33#u8 (by decide) (short_section len (by decide) (by decide) ec) (frame33 _ _ valid ec) r33
  have z_seg := one_short h stops 35#u8 (by decide) (by simp) (frame35 (bytes b.val)) r35
  have u27 := o_seg scan
  have u34 := q_seg out
  have all := u27.cons (a_seg.cons (d_seg.cons (f_seg.cons (c_seg.cons (u34.cons z_seg.last)))))
  -- Exact calls and coin values for rows 27, 30, 31, 32, 33, 35 (as in `prepare_absorbed`)
  obtain ⟨u0, v0, w0, ca, cb, cc, fa, fb, fc, diff, hpz, _, hl27⟩ := outside_run h s last tail r27
  obtain ⟨g0, ev30, hpref30⟩ := affine_run H h st0 ood (short_section len (by decide) (by decide) eo)
  obtain ⟨eq30, hl30⟩ := r30.same ev30
  have hg0 : g = g0 := (Prod.mk.inj eq30).1
  subst hg0
  obtain ⟨kap0, ev31, _, hkap0⟩ := scalar_log H h t₁ 31#u8 inactive (short_section len (by decide) (by decide) ed)
  obtain ⟨eq31, hl31⟩ := r31.same ev31
  have hkap1 : p.kappa = kap0 := (Prod.mk.inj eq31).1
  obtain ⟨u1, ev32⟩ := pair_run H h t₂ 32#u8 first_s (short_section len (by decide) (by decide) ef)
  obtain ⟨eq32, hl32⟩ := r32.same ev32
  obtain ⟨u2, ev32', _, hu2⟩ := fold_pair H h t₂ 32#u8 first_s (short_section len (by decide) (by decide) ef)
  have hu_eq : u_p = u2 := by
    have h1 := r32.1; rw [Observed.back_TranscriptF5_scalar_g] at h1
    rw [h1, Result.ok.injEq, Prod.mk.injEq] at ev32'; exact ev32'.1
  obtain ⟨v1, ev33⟩ := pair_run H h t₃ 33#u8 second_s (short_section len (by decide) (by decide) ec)
  obtain ⟨eq33, hl33⟩ := r33.same ev33
  obtain ⟨v2, ev33', _, hv2⟩ := fold_pair H h t₃ 33#u8 second_s (short_section len (by decide) (by decide) ec)
  have hv_eq : v_p = v2 := by
    have h1 := r33.1; rw [Observed.back_TranscriptF5_scalar_g] at h1
    rw [h1, Result.ok.injEq, Prod.mk.injEq] at ev33'; exact ev33'.1
  obtain ⟨rho0, ev35, _, hrho0⟩ := scalar_log H h t₅ 35#u8 (Array.to_slice (Std.Array.empty U8)) (by simp)
  obtain ⟨eq35, hl35⟩ := r35.same ev35
  have hrho1 : p.rho = rho0 := (Prod.mk.inj eq35).1
  -- Exact head of `l34` is `absorbKey t₄ 34#u8 final_msg`
  have hl34_head : l34.head? = some (absorbKey t₄ 34#u8 final_msg) := by
    obtain ⟨_, _, _, ev34, _, _, _⟩ := query_schedule_ordered H h t₄ final_msg hlen_fm
    obtain ⟨_, hl34_eq⟩ := r34.same ev34
    rw [hl34_eq]; rfl
  have hk34_eq : k34 = absorbKey t₄ 34#u8 final_msg := Option.some.inj (h34.symm.trans hl34_head)
  rw [← List.append_assoc l27 seedCalls] at order_p
  have np : pre.length = preparedSize stops := by
    rw [order_p, List.length_append, List.length_cons, size_t, List.length_append, u27.1]
    simp only [List.length_append, a_seg.1, d_seg.1, f_seg.1, c_seg.1, u34.1, z_seg.1, stops, preparedSize]
    omega
  have evStops : StopEvidence H pre stops p.queries := by
    intro post'
    rw [order_p]
    refine ⟨k27, k34, ?_, ?_, retry _ (fun key hk => by simp [hk]), scanOk _ (fun key hk => by simp [hk])⟩
    · simpa only [List.append_assoc] using at_head h27 (init :: tagged)
        (seedCalls ++ l30 ++ l31 ++ l32 ++ l33 ++ l34 ++ l35 ++ post') (n := 82)
        (by rw [List.length_cons, size_t])
    · simpa only [List.append_assoc] using at_head h34
        ((init :: tagged) ++ (l27 ++ seedCalls) ++ l30 ++ l31 ++ l32 ++ l33) (l35 ++ post')
        (n := 82 + width27 stops + 71) (by
          rw [List.length_append, List.length_append, List.length_append, List.length_append,
            List.length_append, u27.1, List.length_cons, size_t, a_seg.1, d_seg.1, f_seg.1, c_seg.1])
  have pb : PrepBlocks H pre stops p g := by
    constructor
    · intro post'
      refine ⟨last, tail, u0, v0, w0, ca, cb, cc, ?_, fa, fb, fc, diff, hpz⟩
      rw [order_p]
      have hh27 : l27.head? = some (row27 last tail) := by rw [hl27]; rfl
      simpa only [List.append_assoc] using at_head hh27 (init :: tagged)
        (seedCalls ++ l30 ++ l31 ++ l32 ++ l33 ++ l34 ++ l35 ++ post') (n := 82)
        (by rw [List.length_cons, size_t])
    · intro post'
      refine ⟨absorbKey st0 30#u8 ood, ?_, hpref30⟩
      rw [order_p]
      have hh30 : l30.head? = some (absorbKey st0 30#u8 ood) := by rw [hl30]; rfl
      simpa only [List.append_assoc] using at_head hh30 ((init :: tagged) ++ (l27 ++ seedCalls))
        (l31 ++ l32 ++ l33 ++ l34 ++ l35 ++ post') (n := 82 + width27 stops)
        (by rw [List.length_append, List.length_cons, size_t, u27.1])
    · intro post'
      refine ⟨absorbKey t₁ 31#u8 inactive, ?_, hkap1 ▸ hkap0⟩
      rw [order_p]
      have hh31 : l31.head? = some (absorbKey t₁ 31#u8 inactive) := by rw [hl31]; rfl
      simpa only [List.append_assoc] using at_head hh31
        ((init :: tagged) ++ (l27 ++ seedCalls) ++ l30)
        (l32 ++ l33 ++ l34 ++ l35 ++ post') (n := 82 + width27 stops + 60)
        (by rw [List.length_append, List.length_append, List.length_cons, size_t, u27.1, a_seg.1])
    · intro post'
      refine ⟨absorbKey t₂ 32#u8 first_s, u_p, v_p, ea, ?_, hu_eq ▸ hu2⟩
      rw [order_p]
      have hh32 : l32.head? = some (absorbKey t₂ 32#u8 first_s) := by rw [hl32]; rfl
      simpa only [List.append_assoc] using at_head hh32
        ((init :: tagged) ++ (l27 ++ seedCalls) ++ l30 ++ l31)
        (l33 ++ l34 ++ l35 ++ post') (n := 82 + width27 stops + 63)
        (by rw [List.length_append, List.length_append, List.length_append,
              List.length_cons, size_t, u27.1, a_seg.1, d_seg.1])
    · intro post'
      refine ⟨absorbKey t₃ 33#u8 second_s, u_p, v_p, ea, ?_, hv_eq ▸ hv2⟩
      rw [order_p]
      have hh33 : l33.head? = some (absorbKey t₃ 33#u8 second_s) := by rw [hl33]; rfl
      simpa only [List.append_assoc] using at_head hh33
        ((init :: tagged) ++ (l27 ++ seedCalls) ++ l30 ++ l31 ++ l32)
        (l34 ++ l35 ++ post') (n := 82 + width27 stops + 67)
        (by rw [List.length_append, List.length_append, List.length_append,
              List.length_append, List.length_cons, size_t, u27.1, a_seg.1, d_seg.1, f_seg.1])
    · intro post'
      refine ⟨absorbKey t₅ 35#u8 (Array.to_slice (Std.Array.empty U8)), ?_, hrho1 ▸ hrho0⟩
      rw [order_p]
      have hh35 : l35.head? = some (absorbKey t₅ 35#u8 (Array.to_slice (Std.Array.empty U8))) := by
        rw [hl35]; rfl
      simpa only [List.append_assoc] using at_head hh35
        ((init :: tagged) ++ (l27 ++ seedCalls) ++ l30 ++ l31 ++ l32 ++ l33 ++ l34) post'
        (n := 82 + width27 stops + 71 + width34 stops)
        (by rw [List.length_append, List.length_append, List.length_append,
              List.length_append, List.length_append, List.length_append,
              List.length_cons, size_t, u27.1, a_seg.1, d_seg.1, f_seg.1, c_seg.1, u34.1])
  -- Construct `Reader` and `AbsorbedMatch` (as in `source_log_absorbed`)
  let ks := ps.map keyBytes
  let post := callsOf (Observed.merged_merkle_f5 b p root s) H
  have size_ks : preparedSize stops + 21 ≤ ks.length := by
    change preparedSize stops + 21 ≤ (ps.map keyBytes).length
    rw [order, List.length_append, List.length_append, nm, np]; omega
  obtain ⟨j, pos, _⟩ := make_positions stops ks.reverse.length (by simpa using size_ks) (fun _ _ => (0, 0, []))
  have save := pos
  obtain ⟨start, early, slots, f_pos, r50⟩ := pos
  have head' : ks.head? = some init := by simp [ks, order, order_p]
  have rows₁ := chain.steps r.claims stops ks [init]
    ((l27 ++ seedCalls ++ l30 ++ l31 ++ l32 ++ l33 ++ l34 ++ l35) ++ mid ++ post)
    (by simp [ks, order, order_p, post, List.append_assoc]) j (fun i _ hi => early i hi)
  have seg : Segment H (bytes b.val) stops last p.state
      (l27 ++ seedCalls ++ l30 ++ l31 ++ l32 ++ l33 ++ l34 ++ l35) (windows stops) := by
    rw [ps_eq]
    have all' := all
    simp only [List.append_assoc] at all' ⊢
    exact all'
  have rows₂ := seg r.claims ks (init :: tagged) (mid ++ post)
    (by simp [ks, order, order_p, post, List.append_assoc]) j
    (by rw [List.length_cons, size_t]; exact slots)
  rw [← np] at f_pos r50
  have first_h : ks.head? = some (Pin3Wire.pin3Header ++ data ++ slice (bytes b.val) 16 32) := by
    simp [ks, order, List.head?_append, head]
  have parsed := parse_rows H (bytes b.val) r.claims ks stops j init last p.state z valid head'
    start rows₁ rows₂ (finish stops j f_pos r50) data sz (Option.some.inj (head'.symm.trans first_h))
  rw [Pin3Wire.pin3ParseProof_eq_parseProof, mapTrace_history] at parsed
  have hlenEq : ks.reverse.length = (pin3Ks ks).reverse.length := by simp [pin3Ks]
  let j' : Script (pin3Ks ks).reverse.length := castScript hlenEq j
  have parsed' : parseProof (Refine.history (pin3H H) (pin3Ks ks)) j'
      (Pin3Wire.swapMagic (bytes b.val)) r.claims stops data = some z := by
    rw [castScript_parseProof]; exact parsed
  obtain ⟨l, log, short, same, okParse⟩ := recorded_parse (e := basisF) parsed'
  let sk : Script (pin3Ks ks).reverse.length := script log
  let k0 : Script ks.reverse.length := castScript hlenEq.symm sk
  have same0 : ∀ q ∈ (.copy, 0) :: rows.map stageOf,
      input (Refine.history H ks) (k0 q.1 q.2).pos =
      input (Refine.history H ks) (j q.1 q.2).pos := by
    intro q hq
    have hq' : input (Refine.history (pin3H H) (pin3Ks ks)) (sk q.1 q.2).pos =
        input (Refine.history (pin3H H) (pin3Ks ks)) (j' q.1 q.2).pos := same q hq
    rw [← mapTrace_history, ← castScript_input hlenEq.symm _ sk,
        castScript_input hlenEq _ j] at hq'
    exact input_eq_of_mapTrace hq'
  obtain ⟨validStops0, scanTest0⟩ := stops_at evStops (order.trans (List.append_assoc ..)) save same0
  have validStops : StopsValid basisF (Refine.history (pin3H H) (pin3Ks ks)) sk stops := by
    rw [← mapTrace_history, ← castScript_stopsValid hlenEq.symm]
    exact stopsValid_mapTrace validStops0
  have scanTest : ScanTest (Refine.history (pin3H H) (pin3Ks ks))
      (absorbed (Refine.history (pin3H H) (pin3Ks ks)) sk 34) stops.scan p.queries := by
    rw [← mapTrace_history, ← castScript_absorbed hlenEq.symm, absorbed_mapTrace]
    exact scanTest_mapTrace scanTest0
  have ab := absorbed_at order np nm arr pb save same (r := r)
  -- Row 34 absorbed digest and membership of all `l34` calls in `ks`
  have hab34 : absorbed (Refine.history (pin3H H) (pin3Ks ks)) (script log) 34 =
      value (H (absorbKey t₄ 34#u8 final_msg)) := by
    have hreq34 : RequestAt ks (82 + width27 stops + 71) (absorbKey t₄ 34#u8 final_msg) := by
      have hks_exp : ks = ((init :: tagged) ++ (l27 ++ seedCalls) ++ l30 ++ l31 ++ l32 ++ l33) ++
          l34 ++ (l35 ++ (mid ++ post)) := by
        change ps.map keyBytes = _
        rw [order, order_p]; simp [post, List.append_assoc]
      rw [hks_exp]
      simpa only [List.append_assoc] using at_head hl34_head
        ((init :: tagged) ++ (l27 ++ seedCalls) ++ l30 ++ l31 ++ l32 ++ l33)
        (l35 ++ (mid ++ post)) (n := 82 + width27 stops + 71) (by
          rw [List.length_append, List.length_append, List.length_append, List.length_append,
            List.length_append, u27.1, List.length_cons, size_t, a_seg.1, d_seg.1, f_seg.1, c_seg.1])
    obtain ⟨_, _, _, _, _, p34, _, _⟩ := slots
    have hs34 := same0 (stageOf 34) (List.mem_cons_of_mem _ (List.mem_map.mpr ⟨34, by decide, rfl⟩))
    have hout34 : output (Refine.history (pin3H H) (pin3Ks ks)) (sk (stageOf 34).1 (stageOf 34).2).pos =
        output (Refine.history H ks) (k0 (stageOf 34).1 (stageOf 34).2).pos := by
      rw [← mapTrace_history, ← castScript_output hlenEq.symm _ sk]
      exact Pin3Wire.mapTrace_output (Refine.history H ks) (k0 (stageOf 34).1 (stageOf 34).2).pos
    exact hout34.trans (request_value hreq34 p34 hs34)
  have hsub34 : ∀ k ∈ l34, k ∈ ks := by
    intro k hk
    change k ∈ ps.map keyBytes
    rw [order, order_p]
    simp [hk]
  exact ⟨ps, r, ev, eq, src, l, log, stops, z, ⟨short, okParse, validStops, scanTest⟩, ab,
    t₄, final_msg, t₅, l34, hlen_fm, r34, u34.1, hab34, hsub34⟩

/-! ### Part 4: Supertrace leaves, nodes, semantic running, fold inputs, and final checks -/

private theorem supertrace_leaves_and_nodes {Q : ℕ} {H : Bytes → Block}
    {pub : PairForestTerminalStatement24} {o : Option CanonicalPublicSlices}
    {b : Slice U8} {s : SolanaDigest} {ks : List Bytes} {r : Values}
    {stops : Stops} {data : Bytes} {z : Digest} {t : Exchange.Trace}
    {l_t : List (Fin Q)} {log_t : Recorded t v2EquivFDec l_t}
    (h : SHA H) (src : Source H pub o b s ks r)
    (ord : OrderedStates t Q) (uniq : Uncontested v2EquivFDec t Q)
    (hLeaf : LeafInjective t) (hsub : TraceContains t (value ∘ pin3H H) (pin3Ks ks))
    (ok_t : parseProof t (script log_t) (Pin3Wire.swapMagic (bytes b.val)) r.claims stops data = some z)
    (scan_t : ScanTest t (absorbed t (script log_t) 34) stops.scan r.p.queries)
    (success : ∀ i, (Online.readCoins v2EquivFDec v2Geometry v2PackingDec t log_t i).isSome) :
    ∃ leaves : Leaves Bytes,
      LeavesAt (bytes b.val) r.lines leaves ∧
      ∃ perm c₁ c₂ wv, Run.Nodes v2Geometry t
        (Online.attempt v2EquivFDec v2Geometry v2PackingDec t log_t success leaves)
        (Pin3Wire.swapMagic (bytes b.val)) perm c₁ c₂ wv := by
  obtain ⟨pre, mid, order, _, _, trees⟩ := src.phases
  have len := src.wire.1.1
  rw [bytes_length] at len
  rw [Observed.back_merged_merkle_f5] at trees
  obtain ⟨sorted, r0, r1, rf, _, _, _, _, _, _, merges₀⟩ :=
    exact_openings h s b (by omega) r.p r.root r.lines src.sample.1 trees (pre ++ mid)
  rw [← order] at merges₀
  obtain ⟨h0, h1, h2, m0, m1, mf, s0, s1, sf⟩ := merges₀
  have hsub' : ∀ p ∈ Refine.history (pin3H H) (pin3Ks ks), p ∈ t :=
    history_subtrace_of_contains hsub
  have m0' := merge_mapTrace m0; rw [mapTrace_history] at m0'
  have m1' := merge_mapTrace m1; rw [mapTrace_history] at m1'
  have mf' := merge_mapTrace mf; rw [mapTrace_history] at mf'
  have merges_t : OpeningMerges t b r.p r.root r.lines sorted :=
    ⟨h0, h1, h2, merge_of_subtrace hsub' m0', merge_of_subtrace hsub' m1',
      merge_of_subtrace hsub' mf', s0, s1, sf⟩
  -- Query alignment for `order_rows` using `v2EquivFDec` and `v2PackingDec`
  have halign : ∀ leaves : Leaves Bytes,
      let a := Online.attempt v2EquivFDec v2Geometry v2PackingDec t log_t success leaves
      ∃ perm : Rows, ∀ j, IOP.index v2Geometry m a.w j = r.lines (perm j) := by
    intro leaves a
    obtain ⟨set, hit, same⟩ := scan_t
    have hq := query_read ord uniq ok_t (q := set) hit
    have g := (Online.execution v2EquivFDec v2Geometry v2PackingDec t log_t success leaves).groups
      .queries (by decide) (by decide)
    let pos := (script log_t .queries 0).pos
    let read := Partial.scan 64 (Partial.unpack (probe v2EquivFDec t pos .queries (0 : Fin 1))) ∅
    change read = some set.val at hq
    change read = some (((v2PackingDec .queries).symm (a.w .queries) (0 : Fin 1) : Sample).val) at g
    have hq_id : ((v2PackingDec .queries).symm (a.w .queries) (0 : Fin 1) : Sample) = a.w .queries := by
      have h1 := v2PackingDec_queries ((v2PackingDec .queries).symm (a.w .queries))
      rw [Equiv.apply_symm_apply] at h1
      exact h1.symm
    rw [hq_id] at g
    have hval : (a.w .queries : Sample).val = set.val := Option.some.inj (g.symm.trans hq)
    apply order_rows v2Geometry a.w r.p.queries r.lines src.sample.1
    rw [hval]
    exact same
  obtain ⟨perm0, align0⟩ := halign ⟨fun _ => [], fun _ => [], fun _ => []⟩
  obtain ⟨leaves, consistent⟩ := leaves_from_consistent
    (lines_injective v2Geometry _ r.lines perm0 align0)
    (folded_leaves_consistent (merge_of_subtrace hsub' mf') hLeaf)
  obtain ⟨perm, align⟩ := halign leaves
  have roots := wire_roots h src
  have geo := (source_geometry src).2
  have hnodes0 := node_match (att := Online.attempt v2EquivFDec v2Geometry v2PackingDec t log_t success leaves)
    merges_t (by
      have hr := recorded_roots log_t ok_t
      unfold ScriptRoots at hr ⊢
      rw [Pin3Wire.swapMagic_slice_ge7 _ 16 32 (by decide),
          Pin3Wire.swapMagic_slice_ge7 _ 73 32 (by decide),
          Pin3Wire.swapMagic_slice_ge7 _ 10120 32 (by decide)] at hr
      exact hr)
    roots.first roots.second roots.folded perm ⟨align, consistent⟩ geo
  obtain ⟨c1, c2, c3, hnd⟩ := hnodes0
  refine ⟨leaves, consistent, perm, c1, c2, c3, ?_⟩
  refine ⟨fun j => (openingsAt_swapMagic _ _).trans (hnd.bytes j), ?_, ?_, ?_, ?_, ?_, hints_swapMagic hnd.geometry⟩
  · simpa only [openingsAt_swapMagic] using hnd.first
  · simpa only [openingsAt_swapMagic] using hnd.second
  · simpa only [openingsAt_swapMagic] using hnd.fold
  · rw [Pin3Wire.swapMagic_slice_ge7 _ 16 32 (by decide),
        Pin3Wire.swapMagic_slice_ge7 _ 73 32 (by decide),
        Pin3Wire.swapMagic_slice_ge7 _ 10120 32 (by decide)]
    exact hnd.roots
  · exact ⟨area_swapMagic (by decide) hnd.slots.1, area_swapMagic (by decide) hnd.slots.2.1,
      area_swapMagic (by decide) hnd.slots.2.2⟩

private theorem supertrace_semantic_running {Q : ℕ} {H : Bytes → Block}
    {pub : PairForestTerminalStatement24} {o : Option CanonicalPublicSlices}
    {b : Slice U8} {s : SolanaDigest} {ks : List Bytes} {r : Values}
    {data : Bytes} {stops : Stops} {z : Digest} {t : Exchange.Trace}
    {l₀ : List (Fin (pin3Ks ks).reverse.length)}
    {log₀ : Recorded (Refine.history (pin3H H) (pin3Ks ks)) basisF l₀}
    {l_t : List (Fin Q)} {log_t : Recorded t v2EquivFDec l_t}
    {success : ∀ i, (Online.readCoins v2EquivFDec v2Geometry v2PackingDec t log_t i).isSome}
    {leaves : Leaves Bytes}
    (h : SHA H) (inputs : PublicMatch pub o data)
    (pay : Payment.Public)
    (hStmt : StatementMatch pub pay.toStatement)
    (hChunks : SliceAsChunks)
    (src : Source H pub o b s ks r)
    (ord : OrderedStates t Q) (uniq : Uncontested v2EquivFDec t Q)
    (hc : TraceConsistent t) (hsub : TraceContains t (value ∘ pin3H H) (pin3Ks ks))
    (ok₀ : parseProof (Refine.history (pin3H H) (pin3Ks ks)) (script log₀)
      (Pin3Wire.swapMagic (bytes b.val)) r.claims stops data = some z)
    (ok_t : parseProof t (script log_t) (Pin3Wire.swapMagic (bytes b.val)) r.claims stops data = some z)
    (hab_eq : ∀ row ∈ rows,
      absorbed t (script log_t) row = absorbed (Refine.history (pin3H H) (pin3Ks ks)) (script log₀) row) :
    let a := packet v2Geometry t
      (Online.attempt v2EquivFDec v2Geometry v2PackingDec t log_t success leaves)
    IOP.Sequential.running (fun j : Fin 10 => sem (a.body .masked j.val))
      (a.w .masked) (scaledMessages v2Geometry v2ScaledLayout a).total 10 =
      terminal v2Geometry (Payment.Pin3.completeAir pay.toStatement v2Geometry) m a.w
        (scaledMessages v2Geometry v2ScaledLayout a).answers := by
  let att := Online.attempt v2EquivFDec v2Geometry v2PackingDec t log_t success leaves
  let a := packet v2Geometry t att
  have exec := Online.execution v2EquivFDec v2Geometry v2PackingDec t log_t success leaves
  have hred_eq (w : Digest) : RO.reduce v2EquivFDec w = RO.reduce sampleBasis w := by
    rw [← basisF_eq_v2EquivFDec]; exact reduce_basis w
  have len := src.wire.1.1
  rw [bytes_length] at len
  obtain ⟨pre, mid, order, prep, _, _⟩ := src.phases
  obtain ⟨_, hhead⟩ := initial_match h inputs len prep
  obtain ⟨sem_sl, initial, vals, last, tail_ks, esem, hpre_eq, ⟨hst⟩⟩ :=
    prep_has_state_terminal h pub o b s _ r.g r.p pre len prep
  rcases hst with ⟨init, pos, sum, wide, tail, data27, s4, s5, rem_s, claims_arr, termVal, mask,
    eta, qmul, qadd, hks_st, hrows_st, htail_st, hparse_st, hdec_st, hs4_st, hchunks_st, htry_st,
    hterm_st, hmask_st, heta_st, hmul_st, hadd_st, heq_st⟩
  obtain ⟨u_sem, eu_sem, sz_sem, eq_sem⟩ := region b 16#usize 8040#usize 8024 (by decide) (by simp; omega)
  unfold sectionAt at esem
  rw [esem, Result.ok.injEq] at eu_sem
  subst u_sem
  have hinit_match : init = Pin3Wire.pin3Header ++ data ++ slice (bytes b.val) 16 32 := by
    have h1 : pre.head? = some init := by rw [hpre_eq, hks_st]; rfl
    exact Option.some.inj (h1.symm.trans hhead)
  obtain ⟨hpos_end, chain, hvals_rows⟩ := read_rows_samples h sem_sl sz_sem eq_sem s (H init)
    (Array.repeat 17#usize Quintic.ZERO) (Array.repeat 10#usize Quintic.ZERO)
    last wide r.p.point_alpha sum pos _ ⟨hrows_st, rfl⟩
  obtain ⟨csum, vsum⟩ := read_rows_running H h (bytes b.val) r.claims sem_sl sz_sem eq_sem s
    (H init) (Array.repeat 17#usize Quintic.ZERO) (Array.repeat 10#usize Quintic.ZERO)
    last wide r.p.point_alpha sum pos _ ⟨hrows_st, rfl⟩
  have hks_eq : ks = (init :: callsOf (Observed.read_rows sem_sl s (H init)
      (Array.repeat 17#usize Quintic.ZERO) (Array.repeat 10#usize Quintic.ZERO)) H) ++
      (tail_ks ++ mid ++ callsOf (Observed.merged_merkle_f5 b r.p r.root s) H) := by
    rw [order, hpre_eq, hks_st]; simp [List.append_assoc]
  have hab₀ := early_absorbed_match hks_eq chain.size chain hinit_match ok₀
  have hrow_coin : ∀ (row : ℕ) (hrow : row < 27),
      ∃ kr, (callsOf (Observed.read_rows sem_sl s (H init)
          (Array.repeat 17#usize Quintic.ZERO) (Array.repeat 10#usize Quintic.ZERO)) H)[3 * row]? = some kr ∧
        absorbed (Refine.history (pin3H H) (pin3Ks ks)) (script log₀) row = value (H kr) ∧
        absorbed t (script log_t) row = value (H kr) := by
    intro row hrow
    obtain ⟨kr, hkr, habr⟩ := hab₀ row hrow
    have hmem : row ∈ rows := by simp [rows]; omega
    exact ⟨kr, hkr, habr, (hab_eq row hmem).trans habr⟩
  -- Masked coins (`point_alpha`)
  have halpha : ∀ j : Fin 10, ∃ q, r.p.point_alpha.val[j.val]? = some q ∧ CanonF q ∧
      absF q = (att.w .masked : Fin 10 → F) j := by
    intro j
    obtain ⟨kr1, hkr1, _, ha1⟩ := hvals_rows (17 + j.val) (by omega)
    obtain ⟨q, hq, cq, vq⟩ := ha1 (by omega)
    obtain ⟨kr2, hkr2, habj₀, habj_t⟩ := hrow_coin (17 + j.val) (by omega)
    rw [hkr1, Option.some.injEq] at hkr2; subst kr2
    obtain ⟨y, hy, ry⟩ := exec.semanticWords j
    have hs : Single .masked := ⟨by decide, by decide, by decide, by decide, by decide⟩
    have hp := probe_ordinary_supertrace ord uniq hc hsub ok₀ ok_t (i := .masked) hs j (0 : Fin 1) rfl habj₀ habj_t
    have ey := Option.some.inj (hy.symm.trans hp)
    subst ey
    refine ⟨q, by simpa [Nat.add_sub_cancel_left] using hq, cq, ?_⟩
    rw [vq, ← pin3H_ordinaryCoin H (H kr1), ordinaryCoin, ← hred_eq, ry]
  -- Wide coins
  have hwide_eq : ∀ j : Fin 10, ∃ q, wide.val[j.val]? = some q ∧ CanonF q ∧
      absF q = (att.w .equality : Fin 10 → F) j := by
    intro j
    obtain ⟨kr1, hkr1, hw1, _⟩ := hvals_rows (5 + j.val) (by omega)
    obtain ⟨q, hq, cq, vq⟩ := hw1 (by omega)
    obtain ⟨kr2, hkr2, habj₀, habj_t⟩ := hrow_coin (5 + j.val) (by omega)
    rw [hkr1, Option.some.injEq] at hkr2; subst kr2
    have hidx : wideSlot (5 + j.val) = j.val := by
      unfold wideSlot; rw [ite_eq_right (by omega), ite_eq_right (by omega)]; omega
    rw [hidx] at hq
    obtain ⟨y, hy, ry⟩ := exec.groups .equality (by decide) (by decide) j
    have hs : Single .equality := ⟨by decide, by decide, by decide, by decide, by decide⟩
    have hp := probe_ordinary_supertrace ord uniq hc hsub ok₀ ok_t (i := .equality) hs j (0 : Fin 1) rfl habj₀ habj_t
    have ey := Option.some.inj (hy.symm.trans hp)
    subst ey
    exact ⟨q, hq, cq, by rw [vq, ← pin3H_ordinaryCoin H (H kr1), ordinaryCoin, ← hred_eq, ry]; rfl⟩
  have hwide_mu : ∃ q, wide.val[10]? = some q ∧ CanonF q ∧ absF q = att.w .mu := by
    obtain ⟨kr1, hkr1, hw1, _⟩ := hvals_rows 15 (by decide)
    obtain ⟨q, hq, cq, vq⟩ := hw1 (by decide)
    obtain ⟨kr2, hkr2, habj₀, habj_t⟩ := hrow_coin 15 (by decide)
    rw [hkr1, Option.some.injEq] at hkr2; subst kr2
    obtain ⟨y, hy, ry⟩ := exec.groups .mu (by decide) (by decide) (0 : Fin 1)
    have hs : Single .mu := ⟨by decide, by decide, by decide, by decide, by decide⟩
    have hp := probe_ordinary_supertrace ord uniq hc hsub ok₀ ok_t (i := .mu) hs (0 : Fin 1) (0 : Fin 1) rfl habj₀ habj_t
    have ey := Option.some.inj (hy.symm.trans hp)
    subst ey
    exact ⟨q, by simpa [wideSlot] using hq, cq, by rw [vq, ← pin3H_ordinaryCoin H (H kr1), ordinaryCoin, ← hred_eq, ry]; rfl⟩
  have hwide_eta : ∃ q, wide.val[11]? = some q ∧ CanonF q ∧ absF q = att.w .eta := by
    obtain ⟨kr1, hkr1, hw1, _⟩ := hvals_rows 16 (by decide)
    obtain ⟨q, hq, cq, vq⟩ := hw1 (by decide)
    obtain ⟨kr2, hkr2, habj₀, habj_t⟩ := hrow_coin 16 (by decide)
    rw [hkr1, Option.some.injEq] at hkr2; subst kr2
    obtain ⟨y, hy, ry⟩ := exec.groups .eta (by decide) (by decide) (0 : Fin 1)
    have hs : Single .eta := ⟨by decide, by decide, by decide, by decide, by decide⟩
    have hp := probe_ordinary_supertrace ord uniq hc hsub ok₀ ok_t (i := .eta) hs (0 : Fin 1) (0 : Fin 1) rfl habj₀ habj_t
    have ey := Option.some.inj (hy.symm.trans hp)
    subst ey
    exact ⟨q, by simpa [wideSlot] using hq, cq, by rw [vq, ← pin3H_ordinaryCoin H (H kr1), ordinaryCoin, ← hred_eq, ry]; rfl⟩
  have hwide_theta : ∃ q, wide.val[12]? = some q ∧ CanonF q ∧ absF q = att.w .theta := by
    obtain ⟨kr1, hkr1, hw1, _⟩ := hvals_rows 4 (by decide)
    obtain ⟨q, hq, cq, vq⟩ := hw1 (by decide)
    obtain ⟨kr2, hkr2, habj₀, habj_t⟩ := hrow_coin 4 (by decide)
    rw [hkr1, Option.some.injEq] at hkr2; subst kr2
    obtain ⟨y, hy, ry⟩ := exec.groups .theta (by decide) (by decide) (0 : Fin 1)
    have hs : Single .theta := ⟨by decide, by decide, by decide, by decide, by decide⟩
    have hp := probe_ordinary_supertrace ord uniq hc hsub ok₀ ok_t (i := .theta) hs (0 : Fin 1) (0 : Fin 1) rfl habj₀ habj_t
    have ey := Option.some.inj (hy.symm.trans hp)
    subst ey
    exact ⟨q, by simpa [wideSlot] using hq, cq, by rw [vq, ← pin3H_ordinaryCoin H (H kr1), ordinaryCoin, ← hred_eq, ry]; rfl⟩
  have hwide_copy : ∀ k : Fin 4, ∃ q, wide.val[13 + k.val]? = some q ∧ CanonF q ∧
      absF q = ((v2PackingDec .copy).symm (att.w .copy) k) := by
    intro k
    obtain ⟨kr1, hkr1, hw1, _⟩ := hvals_rows k.val (by omega)
    obtain ⟨q, hq, cq, vq⟩ := hw1 (by omega)
    obtain ⟨kr2, hkr2, habj₀, habj_t⟩ := hrow_coin k.val (by omega)
    rw [hkr1, Option.some.injEq] at hkr2; subst kr2
    have hidx : wideSlot k.val = 13 + k.val := by unfold wideSlot; rw [ite_eq_left (by omega)]
    rw [hidx] at hq
    obtain ⟨y, hy, ry⟩ := exec.groups .copy (by decide) (by decide) k
    have hs : Single .copy := ⟨by decide, by decide, by decide, by decide, by decide⟩
    have hp := probe_ordinary_supertrace ord uniq hc hsub ok₀ ok_t (i := .copy) hs k (0 : Fin 1) rfl habj₀ habj_t
    have ey := Option.some.inj (hy.symm.trans hp)
    subst ey
    exact ⟨q, hq, cq, by rw [vq, ← pin3H_ordinaryCoin H (H kr1), ordinaryCoin, ← hred_eq, ry]; rfl⟩
  -- Row 27 answers & terminal check
  have htail_bytes : bytes tail.val = rowRecord (bytes b.val) 27#u8 := by
    have hle : pos.val ≤ sem_sl.val.length := by omega
    have ht := htail_st
    simp only [semanticTail, core.slice.index.Slice.index,
      core.slice.index.SliceIndexRangeFromUsizeSlice.index, hle, ↓reduceIte, Result.ok.injEq] at ht
    have htv : tail.val = sem_sl.val.drop pos.val := by rw [← ht]; simp [Slice.drop]
    rw [htv, bytes, List.map_drop, ← bytes, eq_sem, hpos_end]
    simp only [rowRecord, slice, recordOffset, tagged, List.drop_take, List.drop_drop]; rfl
  obtain ⟨hdata27, hdec120, _⟩ := last_record (bytes b.val) r.claims last tail data27 vals
    htail_bytes hparse_st hdec_st
  have hb27 : a.body .ood 0 = pieces (bytes b.val) r.claims 27 2400 :=
    (boundBody t (script log_t) (Pin3Wire.swapMagic (bytes b.val)) r.claims stops data z ok_t 27 [3] 2400
      (by decide) rfl (by decide)).trans (Pin3Wire.pieces_swapMagic _ _ _ _)
  have hvals_len : vals.val.length = 120 := hdec120.1
  have hvals_at : ∀ (k : Fin 4) (c : Fin 30),
      ∃ q, vals.val[30 * k.val + c.val]? = some q ∧ CanonF q ∧
        absF q = (scaledMessages v2Geometry v2ScaledLayout a).answers (Fin.castLE (by decide : 4 ≤ 7) k) c := by
    intro k c
    obtain ⟨q, hq, cq, vq⟩ := hdec120.2 (30 * k.val + c.val) (by omega)
    refine ⟨q, hq, cq, ?_⟩
    rw [vq, hdata27]
    simp only [scaledMessages, readAnswers, Fin.val_castLE, ite_eq_left k.isLt, hb27]
  have hv_sl : vals.slice.val = vals.val := rfl
  have hs4_val : s4.val = vals.val.take 90 := by
    have h90 : (Usize.wrapping_mul 3#usize COLS).val = 90 := by
      have hS : 90 < UScalar.size .Usize := UScalar.hSize 90#usize
      unfold COLS
      rw [Usize.wrapping_mul_val_eq, UScalar.ofNatCore_val_eq, UScalar.ofNatCore_val_eq,
        Nat.mod_eq_of_lt (by omega)]
    have hlt90 : 90 ≤ vals.slice.length := by change 90 ≤ vals.slice.val.length; rw [hv_sl]; omega
    have hidx := hs4_st
    simp only [alloc.vec.Vec.index, core.slice.index.SliceIndexRangeToUsizeSlice.index, h90,
      hlt90, ↓reduceIte, Result.ok.injEq] at hidx
    rw [← hidx]; simp only [Slice.from_val, List.slice, List.drop_zero, Nat.sub_zero, hv_sl]
  have hs4_len : s4.val.length = 90 := by rw [hs4_val, List.length_take, hvals_len]; decide
  obtain ⟨rows_c, rem_c, ech, _, hlen_rows, hrows_at⟩ := hChunks s4 hs4_len
  rw [hchunks_st, Result.ok.injEq, Prod.mk.injEq] at ech
  obtain ⟨rfl, rfl⟩ := ech
  have hclaims_val : claims_arr.val = s5.val := by
    have hlen3 : s5.len = 3#usize := UScalar.eq_of_val_eq (by simpa [Slice.len] using hlen_rows)
    have htr := htry_st
    simp [core.array.TryFromSharedArraySlice.try_from, hlen3] at htr
    rw [← htr]; simp
  have hclaims_at : ∀ k : Fin 3, ∀ c : Fin 30,
      ∃ row q, claims_arr.val[k.val]? = some row ∧ row.val[c.val]? = some q ∧
        CanonF q ∧ absF q = (scaledMessages v2Geometry v2ScaledLayout a).answers (Fin.castLE (by decide : 4 ≤ 7) ⟨k.val, by omega⟩) c := by
    intro k c
    obtain ⟨row, hrow, hrow_val⟩ := hrows_at k
    obtain ⟨q, hq, cq, vq⟩ := hvals_at ⟨k.val, by omega⟩ c
    refine ⟨row, q, by rw [hclaims_val]; exact hrow, ?_, cq, vq⟩
    rw [hrow_val, hs4_val, List.getElem?_take_of_lt c.isLt, List.getElem?_drop,
      List.getElem?_take_of_lt (by omega)]
    exact hq
  have h119 : (Usize.wrapping_add (Usize.wrapping_mul 3#usize COLS) 29#usize).val = 119 := by
    have hS : 120 < UScalar.size .Usize := UScalar.hSize 120#usize
    have h90_lt : 3 * 30 < UScalar.size .Usize := by omega
    unfold COLS
    rw [Usize.wrapping_add_val_eq, Usize.wrapping_mul_val_eq, UScalar.ofNatCore_val_eq,
      UScalar.ofNatCore_val_eq, UScalar.ofNatCore_val_eq, Nat.mod_eq_of_lt h90_lt,
      Nat.mod_eq_of_lt (by omega)]
  obtain ⟨qmask, hqmask, cmask, vmask⟩ := hvals_at 3 29
  have hmask_eq : mask = qmask := by
    have hm := hmask_st
    have hq119 : vals.val[119]? = some qmask := hqmask
    have h119' : (3 * COLS.val + 29) % Usize.size = 119 := by simpa using h119
    simp [alloc.vec.Vec.index, core.slice.index.Usize.index, Slice.index_usize] at hm
    rw [h119', hv_sl, hq119, Result.ok.injEq] at hm
    exact hm.symm
  subst hmask_eq
  obtain ⟨qeta, hqeta, ceta, veta⟩ := hwide_eta
  have heta_eq : eta = qeta := by
    have he := heta_st
    have hget : wide[(11#usize)]? = some qeta := hqeta
    unfold Array.index_usize at he
    rw [hget] at he
    simp only [Result.ok.injEq] at he
    exact he.symm
  subst heta_eq
  obtain ⟨q0, hq0, cq0, vq0⟩ := hwide_copy 0
  obtain ⟨q1, hq1, cq1, vq1⟩ := hwide_copy 1
  obtain ⟨q2, hq2, cq2, vq2⟩ := hwide_copy 2
  obtain ⟨q3, hq3, cq3, vq3⟩ := hwide_copy 3
  have hcopy_unpack :
      ((v2PackingDec .copy).symm (att.w .copy) (0 : Fin 4)) = (att.w .copy : Challenges F).1.1 ∧
      ((v2PackingDec .copy).symm (att.w .copy) (1 : Fin 4)) = (att.w .copy : Challenges F).1.2 ∧
      ((v2PackingDec .copy).symm (att.w .copy) (2 : Fin 4)) = (att.w .copy : Challenges F).2.1 ∧
      ((v2PackingDec .copy).symm (att.w .copy) (3 : Fin 4)) = (att.w .copy : Challenges F).2.2 := by
    rcases (att.w .copy : Challenges F) with ⟨⟨z0, z1⟩, ⟨z2, z3⟩⟩
    exact ⟨rfl, rfl, rfl, rfl⟩
  obtain ⟨cterm, vterm⟩ := terminal_f5w24_refines pub pay hStmt claims_arr r.p.point_alpha wide termVal
    (a.w .copy) (a.w .theta) (a.w .equality) (a.w .mu) (a.w .masked)
    (fun i => (scaledMessages v2Geometry v2ScaledLayout a).answers (Fin.castLE (by decide : 4 ≤ 7) i))
    hterm_st hclaims_at halpha hwide_eq hwide_mu hwide_theta
    ⟨q0, q1, q2, q3, hq0, cq0, vq0.trans hcopy_unpack.1, hq1, cq1, vq1.trans hcopy_unpack.2.1,
      hq2, cq2, vq2.trans hcopy_unpack.2.2.1, hq3, cq3, vq3.trans hcopy_unpack.2.2.2⟩
  obtain ⟨qm, eqm, cqm, vqm⟩ := f_mul eta termVal ceta cterm
  rw [hmul_st, Result.ok.injEq] at eqm; subst eqm
  obtain ⟨qa, eqa, _, vqa⟩ := f_add mask qmul cmask cqm
  rw [hadd_st, Result.ok.injEq] at eqa; subst eqa
  have hbody16 : a.body .eta 0 = pieces (bytes b.val) r.claims 16 20 :=
    (boundBody t (script log_t) (Pin3Wire.swapMagic (bytes b.val)) r.claims stops data z ok_t 16 [2] 20
      (by decide) rfl (by decide)).trans (Pin3Wire.pieces_swapMagic _ _ _ _)
  have hbody_m : ∀ j : Fin 10, a.body .masked j.val = pieces (bytes b.val) r.claims (17 + j.val) 540 := by
    intro j
    have hmem : 17 + j.val ∈ rows := by simp [rows]; omega
    have hshape : shape (17 + j.val) = some ([2], 540) := by
      have := j.isLt; interval_cases h : j.val <;> decide
    have hst_j : stageOf (17 + j.val) = (.masked, j.val) := by
      unfold stageOf; rw [ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_left (by omega)]; simp
    have hbb := boundBody t (script log_t) (Pin3Wire.swapMagic (bytes b.val)) r.claims stops data z ok_t (17 + j.val)
      [2] 540 hmem hshape (by rw [hst_j]; exact j.isLt)
    rw [hst_j, Pin3Wire.pieces_swapMagic] at hbb; exact hbb
  have halpha_get : (fun j : Fin 10 => absF (r.p.point_alpha.val[j.val]?.getD Quintic.ZERO)) = a.w .masked := by
    funext j; obtain ⟨q, hq, _, vq⟩ := halpha j; rw [hq, Option.getD_some, vq]; rfl
  have hraw_eq : (fun j : Fin 10 => sem (a.body .masked j.val)) =
      (fun j : Fin 10 => sem (pieces (bytes b.val) r.claims (17 + j.val) 540)) := by
    funext j; rw [hbody_m j]
  have htot_eq : (scaledMessages v2Geometry v2ScaledLayout a).total = readF (pieces (bytes b.val) r.claims 16 20) 0 := by
    simp only [scaledMessages, hbody16]
  change IOP.Sequential.running (fun j : Fin 10 => sem (a.body .masked j.val))
      (a.w .masked) (scaledMessages v2Geometry v2ScaledLayout a).total 10 =
      terminal v2Geometry (Payment.Pin3.completeAir pay.toStatement v2Geometry) m a.w
        (scaledMessages v2Geometry v2ScaledLayout a).answers
  rw [hraw_eq, htot_eq, ← halpha_get, ← vsum, heq_st, vqa, vmask, vqm, veta, vterm]
  simp only [terminal, Payment.Pin3.completeAir, Payment.Pin3.terminalAt]; rfl

private theorem supertrace_masked_coins {Q : ℕ} {H : Bytes → Block}
    {pub : PairForestTerminalStatement24} {o : Option CanonicalPublicSlices}
    {b : Slice U8} {s : SolanaDigest} {ks : List Bytes} {r : Values}
    {data : Bytes} {stops : Stops} {z : Digest} {t : Exchange.Trace}
    {l₀ : List (Fin (pin3Ks ks).reverse.length)}
    {log₀ : Recorded (Refine.history (pin3H H) (pin3Ks ks)) basisF l₀}
    {l_t : List (Fin Q)} {log_t : Recorded t v2EquivFDec l_t}
    {success : ∀ i, (Online.readCoins v2EquivFDec v2Geometry v2PackingDec t log_t i).isSome}
    {leaves : Leaves Bytes}
    (h : SHA H) (inputs : PublicMatch pub o data) (src : Source H pub o b s ks r)
    (ord : OrderedStates t Q) (uniq : Uncontested v2EquivFDec t Q)
    (hc : TraceConsistent t) (hsub : TraceContains t (value ∘ pin3H H) (pin3Ks ks))
    (ok₀ : parseProof (Refine.history (pin3H H) (pin3Ks ks)) (script log₀)
      (Pin3Wire.swapMagic (bytes b.val)) r.claims stops data = some z)
    (ok_t : parseProof t (script log_t) (Pin3Wire.swapMagic (bytes b.val)) r.claims stops data = some z)
    (hab_eq : ∀ row ∈ rows,
      absorbed t (script log_t) row = absorbed (Refine.history (pin3H H) (pin3Ks ks)) (script log₀) row) :
    let att := Online.attempt v2EquivFDec v2Geometry v2PackingDec t log_t success leaves
    ∀ j : Fin 10, ∃ q, r.p.point_alpha.val[j.val]? = some q ∧ CanonF q ∧
      absF q = (att.w .masked : Fin 10 → F) j := by
  let att := Online.attempt v2EquivFDec v2Geometry v2PackingDec t log_t success leaves
  have exec := Online.execution v2EquivFDec v2Geometry v2PackingDec t log_t success leaves
  have hred_eq (w : Digest) : RO.reduce v2EquivFDec w = RO.reduce sampleBasis w := by
    rw [← basisF_eq_v2EquivFDec]; exact reduce_basis w
  have len := src.wire.1.1
  rw [bytes_length] at len
  obtain ⟨pre, mid, order, prep, _, _⟩ := src.phases
  obtain ⟨_, hhead⟩ := initial_match h inputs len prep
  obtain ⟨sem_sl, initial, vals, last, tail_ks, esem, hpre_eq, ⟨hst⟩⟩ :=
    prep_has_state_terminal h pub o b s _ r.g r.p pre len prep
  rcases hst with ⟨init, pos, sum, wide, _, _, _, _, _, _, _, _, _, _, _, hks_st, hrows_st, _⟩
  obtain ⟨u_sem, eu_sem, sz_sem, eq_sem⟩ := region b 16#usize 8040#usize 8024 (by decide) (by simp; omega)
  unfold sectionAt at esem
  rw [esem, Result.ok.injEq] at eu_sem; subst u_sem
  have hinit_match : init = Pin3Wire.pin3Header ++ data ++ slice (bytes b.val) 16 32 := by
    have h1 : pre.head? = some init := by rw [hpre_eq, hks_st]; rfl
    exact Option.some.inj (h1.symm.trans hhead)
  obtain ⟨_, chain, hvals_rows⟩ := read_rows_samples h sem_sl sz_sem eq_sem s (H init)
    (Array.repeat 17#usize Quintic.ZERO) (Array.repeat 10#usize Quintic.ZERO)
    last wide r.p.point_alpha sum pos _ ⟨hrows_st, rfl⟩
  have hks_eq : ks = (init :: callsOf (Observed.read_rows sem_sl s (H init)
      (Array.repeat 17#usize Quintic.ZERO) (Array.repeat 10#usize Quintic.ZERO)) H) ++
      (tail_ks ++ mid ++ callsOf (Observed.merged_merkle_f5 b r.p r.root s) H) := by
    rw [order, hpre_eq, hks_st]; simp [List.append_assoc]
  have hab₀ := early_absorbed_match hks_eq chain.size chain hinit_match ok₀
  dsimp only
  intro j
  obtain ⟨kr1, hkr1, _, ha1⟩ := hvals_rows (17 + j.val) (by omega)
  obtain ⟨q, hq, cq, vq⟩ := ha1 (by omega)
  obtain ⟨kr2, hkr2, habj₀⟩ := hab₀ (17 + j.val) (by omega)
  rw [hkr1, Option.some.injEq] at hkr2; subst kr2
  have hmem : 17 + j.val ∈ rows := by simp [rows]; omega
  have habj_t := (hab_eq (17 + j.val) hmem).trans habj₀
  obtain ⟨y, hy, ry⟩ := exec.semanticWords j
  have hs : Single .masked := ⟨by decide, by decide, by decide, by decide, by decide⟩
  have hp := probe_ordinary_supertrace ord uniq hc hsub ok₀ ok_t (i := .masked) hs j (0 : Fin 1) rfl habj₀ habj_t
  have ey := Option.some.inj (hy.symm.trans hp)
  subst ey
  exact ⟨q, by simpa [Nat.add_sub_cancel_left] using hq, cq,
    by rw [vq, ← pin3H_ordinaryCoin H (H kr1), ordinaryCoin, ← hred_eq, ry]⟩

private theorem supertrace_fold_inputs {Q : ℕ} {H : Bytes → Block}
    {pub : PairForestTerminalStatement24} {o : Option CanonicalPublicSlices}
    {b : Slice U8} {s : SolanaDigest} {ks : List Bytes} {r : Values}
    {data : Bytes} {stops : Stops} {z : Digest} {t : Exchange.Trace}
    {l_t : List (Fin Q)} {log_t : Recorded t v2EquivFDec l_t}
    {success : ∀ i, (Online.readCoins v2EquivFDec v2Geometry v2PackingDec t log_t i).isSome}
    {leaves : Leaves Bytes}
    (h : SHA H) (src : Source H pub o b s ks r)
    (ok_t : parseProof t (script log_t) (Pin3Wire.swapMagic (bytes b.val)) r.claims stops data = some z)
    (coins : SupertraceCoins H b s ks r t log_t success leaves) :
    FoldInputs v2Geometry (packet v2Geometry t
      (Online.attempt v2EquivFDec v2Geometry v2PackingDec t log_t success leaves)) r := by
  let att := Online.attempt v2EquivFDec v2Geometry v2PackingDec t log_t success leaves
  let a := packet v2Geometry t att
  refine ⟨?_, coins.fold₀, coins.fold₁⟩
  rw [firstClaim_eq_commuted v2Geometry_e_eq a]
  obtain ⟨pre, mid, _, prep, _, _⟩ := src.phases
  have hval := prepared_claim_value h src.wire src.coins.1 src.coins.2.2.2
    (fun j : Fin 29 => (a.w .affineBatch : Coeff G) j) coins.affine prep
  have hb27 : a.body .ood 0 = pieces (bytes b.val) [] 27 2400 := by
    have h1 := (boundBody t (script log_t) (Pin3Wire.swapMagic (bytes b.val)) r.claims stops data z ok_t 27
      [3] 2400 (by decide) rfl (by decide)).trans (Pin3Wire.pieces_swapMagic _ _ _ _)
    change bodies t (script log_t) .ood 0 = pieces (bytes b.val) r.claims 27 2400 at h1
    rw [show a.body .ood 0 = bodies t (script log_t) .ood 0 from rfl, h1]; rfl
  have hb30 : a.body .affineBatch 0 = slice (bytes b.val) 8040 1800 :=
    (boundBody t (script log_t) (Pin3Wire.swapMagic (bytes b.val)) r.claims stops data z ok_t 30 [] 1800
      (by decide) rfl (by decide)).trans (Pin3Wire.swapMagic_slice_ge7 _ _ _ (by decide))
  have hb31 : a.body .kappa 0 = slice (bytes b.val) 9840 40 :=
    (boundBody t (script log_t) (Pin3Wire.swapMagic (bytes b.val)) r.claims stops data z ok_t 31 [] 40
      (by decide) rfl (by decide)).trans (Pin3Wire.swapMagic_slice_ge7 _ _ _ (by decide))
  have hkap : a.w .kappa = absF r.p.kappa := coins.kappa
  rw [hb27, hb30, hb31, hkap, hval]

private theorem supertrace_final_message {Q : ℕ} {H : Bytes → Block}
    {pub : PairForestTerminalStatement24} {o : Option CanonicalPublicSlices}
    {b : Slice U8} {s : SolanaDigest} {ks : List Bytes} {r : Values}
    {data : Bytes} {stops : Stops} {z : Digest} {t : Exchange.Trace}
    {l_t : List (Fin Q)} {log_t : Recorded t v2EquivFDec l_t}
    {success : ∀ i, (Online.readCoins v2EquivFDec v2Geometry v2PackingDec t log_t i).isSome}
    {leaves : Leaves Bytes} {pre mid : List Bytes} {v : LastValues}
    (hSlice : SliceContents) (hres64 : Reservation 64#usize) (pay : Payment.Public)
    (src : Source H pub o b s ks r)
    (ok_t : parseProof t (script log_t) (Pin3Wire.swapMagic (bytes b.val)) r.claims stops data = some z)
    (coins : SupertraceCoins H b s ks r t log_t success leaves)
    (order : ks = pre ++ mid ++ callsOf (Observed.merged_merkle_f5 b r.p r.root s) H)
    (fin : FinalEvidence H r.p r.msg r.claim r.rhs r.geo r.cert s r.w mid)
    (lrun : LastRun H r s mid v)
    (cqs : ∀ i < 6, ∃ q, v.qs.val[i]? = some q ∧ CanonF q) :
    let a := packet v2Geometry t
      (Online.attempt v2EquivFDec v2Geometry v2PackingDec t log_t success leaves)
    CanonG v.f ∧
    a.w .finalBatch = absF v.coin ∧
    lastPoint v2Geometry m a.w = (fun j => algebraMap F G (atCoin v.qs j)) ∧
    (Payment.Pin3.completeAir pay.toStatement v2Geometry).finalEval
      (scaledMessages v2Geometry v2ScaledLayout a).final (lastPoint v2Geometry m a.w) = absG v.f := by
  let att := Online.attempt v2EquivFDec v2Geometry v2PackingDec t log_t success leaves
  let a := packet v2Geometry t att
  have hbatch : a.w .finalBatch = absF v.coin := coins.finalBatch pre mid order fin v lrun
  have hrounds : lastPoint v2Geometry m a.w = fun j => algebraMap F G (atCoin v.qs j) := by
    funext j
    change v2Geometry.e ((att.w .finalRounds : Fin 6 → F) j) = _
    rw [v2Geometry_e_eq, coins.finalRounds pre mid order fin v lrun j]
  obtain ⟨_, _, _, _, _, _, hprod, _⟩ := lrun
  obtain ⟨buf, digits, sdata, view, table, _, _, _, heq_tab, has_sl, htry, hmap, hf_run, _⟩ := hprod
  obtain ⟨hlen_buf, hbuf_val, _⟩ := equality_tables_refines hres64 v.qs cqs heq_tab
  obtain ⟨s', es', hs'⟩ := hSlice buf
  rw [has_sl, Result.ok.injEq] at es'; subst s'
  have hlen_s : sdata.len = 64#usize := UScalar.eq_of_val_eq (by simpa [Slice.len, hs'] using hlen_buf)
  simp only [core.array.TryFromSharedArraySlice.try_from, hlen_s, ↓reduceDIte, Result.ok.injEq] at htry
  subst view
  simp only [core.result.Result.map_err, Result.ok.injEq, core.result.Result.Ok.injEq] at hmap
  subst table
  let tab : Array Quintic 64#usize := Array.from sdata.val (by rw [hs', hlen_buf]; rfl)
  have htab_val : ∀ i < 64, ∃ q, tab.val[i]? = some q ∧
      CanonF q ∧ absF q = eqProd (fun k => if h : k < 6 then atCoin v.qs ⟨k, h⟩ else 0) 6 i := by
    intro i hi
    obtain ⟨q, eq_q, cq, rq⟩ := hbuf_val i hi
    refine ⟨q, by simpa [tab, hs'] using eq_q, cq, ?_⟩
    rw [rq]
    apply eqProd_congr
    · intro k hk
      have hlt : k < v.qs.val.length := by rw [v.qs.property]; exact hk
      simp only [hk, ↓reduceDIte, atCoin, List.getElem?_eq_getElem hlt, Option.map_some, Option.getD_some]
    · intro _ _; rfl
  have hmsg_bytes : bytes r.msg.val = slice (bytes b.val) 10392 2560 := by
    have len := src.wire.1.1; rw [bytes_length] at len
    obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, emsg, _⟩ := src.rel
    obtain ⟨s0, es0, _, hbytes0⟩ := region b 10392#usize 12952#usize 2560 (by simp) (by simp; omega)
    unfold sectionAt at emsg; rw [emsg, Result.ok.injEq] at es0; subst s0
    simpa [UScalar.ofNatCore_val_eq] using hbytes0
  have hmsg_ok : wordsOK (bytes r.msg.val) 2560 := by
    rw [hmsg_bytes]
    have h2 := checked_window _ _ 60 2560 src.wire.2.2 (by decide)
    simpa [slice, List.drop_take, List.drop_drop, List.take_take] using h2
  obtain ⟨cf, hfeval⟩ := final_message_at_g_refines r.msg hmsg_ok _ (atCoin v.qs) htab_val hf_run
  have hbody34 : a.body .queries 0 = bytes r.msg.val := by
    have hb34 := (boundBody t (script log_t) (Pin3Wire.swapMagic (bytes b.val)) r.claims stops data z ok_t 34 [] 2560
      (by decide) rfl (by decide)).trans (Pin3Wire.swapMagic_slice_ge7 _ _ _ (by decide))
    change bodies t (script log_t) .queries 0 = slice (bytes b.val) 10392 2560 at hb34
    rw [show a.body .queries 0 = bodies t (script log_t) .queries 0 from rfl, hb34, hmsg_bytes]
  refine ⟨cf, hbatch, hrounds, ?_⟩
  change Cube.evaluate 6 (Payload.decode (a.body .queries 0)) (lastPoint v2Geometry m a.w) = absG v.f
  rw [hbody34, hrounds, hfeval]

private theorem supertrace_folded_weight {Q : ℕ} {H : Bytes → Block}
    {pub : PairForestTerminalStatement24} {o : Option CanonicalPublicSlices}
    {b : Slice U8} {s : SolanaDigest} {ks : List Bytes} {r : Values}
    {t : Exchange.Trace}
    {l_t : List (Fin Q)} {log_t : Recorded t v2EquivFDec l_t}
    {success : ∀ i, (Online.readCoins v2EquivFDec v2Geometry v2PackingDec t log_t i).isSome}
    {leaves : Leaves Bytes} {pre mid : List Bytes} {v : LastValues}
    (hres60 : Reservation 60#usize) (hres64 : Reservation 64#usize)
    (hSlice : SliceContents) (hMapF : ArrayMapFactor)
    (pay : Payment.Public) (src : Source H pub o b s ks r)
    (coins : SupertraceCoins H b s ks r t log_t success leaves)
    (hmasked : let att := Online.attempt v2EquivFDec v2Geometry v2PackingDec t log_t success leaves
      ∀ j : Fin 10, ∃ q, r.p.point_alpha.val[j.val]? = some q ∧ CanonF q ∧
        absF q = (att.w .masked : Fin 10 → F) j)
    (order : ks = pre ++ mid ++ callsOf (Observed.merged_merkle_f5 b r.p r.root s) H)
    (fin : FinalEvidence H r.p r.msg r.claim r.rhs r.geo r.cert s r.w mid)
    (lrun : LastRun H r s mid v)
    (cqs : ∀ i < 6, ∃ q, v.qs.val[i]? = some q ∧ CanonF q) :
    let a := packet v2Geometry t
      (Online.attempt v2EquivFDec v2Geometry v2PackingDec t log_t success leaves)
    CanonG v.a ∧
    Cube.evaluate 6 (folded v2Geometry (Payment.Pin3.completeAir pay.toStatement v2Geometry) m a.w)
      (lastPoint v2Geometry m a.w) = absG v.a := by
  let att := Online.attempt v2EquivFDec v2Geometry v2PackingDec t log_t success leaves
  have hprod : ProductCheck r.p r.msg r.geo r.w v.qs v.coin v.current v.f v.a v.q := by
    obtain ⟨_, _, _, _, _, _, hp, _⟩ := lrun; exact hp
  obtain ⟨buf, digits, sliceData, view, table, weights_w, _, _,
    heq_tab, has_slice, htry, hmap_err, _, hnew, hat, _, _, _, _⟩ := hprod
  obtain ⟨hlen_buf, hbuf_eq, hdig⟩ := equality_tables_refines hres64 v.qs cqs heq_tab
  obtain ⟨sd, esd, vsd⟩ := hSlice buf
  rw [has_slice, Result.ok.injEq] at esd; subst sd
  have htable_val : table.val = buf.val := by
    have hlen_sd : sliceData.len = 64#usize := UScalar.eq_of_val_eq (by simpa [Slice.len, vsd] using hlen_buf)
    simp only [core.array.TryFromSharedArraySlice.try_from, hlen_sd, ↓reduceDIte, Result.ok.injEq] at htry
    subst view
    simp only [core.result.Result.map_err, Result.ok.injEq, core.result.Result.Ok.injEq] at hmap_err
    subst table; simpa using vsd
  have halpha_c : ∀ i < 10, ∃ q, r.p.point_alpha.val[i]? = some q ∧ CanonF q := fun i hi => by
    obtain ⟨q, hq, cq, _⟩ := hmasked ⟨i, hi⟩; exact ⟨q, hq, cq⟩
  let ood := points v2Geometry m att.w
  let ts : Fin 3 → F := fun k => match k.val with | 0 => ood.1 | 1 => ood.2.1 | _ => ood.2.2
  obtain ⟨w_new, ew_new, _, hwf_new, hpts_new⟩ :=
    point_weights_new_refines hres60 r.p.point_alpha r.p.z ts halpha_c coins.ood_onCircle
  rw [hnew, Result.ok.injEq, core.result.Result.Ok.injEq] at ew_new; subst w_new
  let rVal : ℕ → F := fun i => if hi : i < 6 then (att.w .finalRounds : Fin 6 → F) ⟨i, hi⟩ else 0
  have hr_match : ∀ i < 6, ∃ x, v.qs.val[i]? = some x ∧ CanonF x ∧ absF x = rVal i := by
    intro i hi
    obtain ⟨x, hx, cx⟩ := cqs i hi
    refine ⟨x, hx, cx, ?_⟩
    simp only [rVal, dite_eq_left hi]
    rw [coins.finalRounds pre mid order fin v lrun ⟨i, hi⟩]
    unfold atCoin
    have hlt : i < v.qs.val.length := by rw [v.qs.property]; exact hi
    rw [List.getElem?_eq_getElem hlt, Option.some.injEq] at hx; rw [hx]
  have hr_get : ∀ i < 6, (v.qs.val[i]?.map absF).getD 0 = rVal i := by
    intro i hi; obtain ⟨x, hx, _, vx⟩ := hr_match i hi; rw [hx, Option.map_some, Option.getD_some, vx]
  have htab_eq : ∀ u < 64, ∃ q, table.val[u]? = some q ∧ CanonF q ∧ absF q = eqProd rVal 6 u := by
    intro u hu
    obtain ⟨q, hq, cq, vq⟩ := hbuf_eq u hu
    exact ⟨q, by rw [htable_val]; exact hq, cq, by rw [vq]; exact eqProd_congr hr_get (fun _ _ => rfl)⟩
  have hdig_eq : ∀ d < 3, ∃ arr, digits.val[d]? = some arr ∧
      ∀ c < 4, ∃ q, arr.val[c]? = some q ∧ CanonF q ∧ absF q = digitWeight rVal d c := by
    intro d hd
    obtain ⟨arr, harr, hc⟩ := hdig d hd
    refine ⟨arr, harr, fun c hc_lt => ?_⟩
    obtain ⟨q, hq, cq, vq⟩ := hc c hc_lt
    refine ⟨q, hq, cq, ?_⟩
    rw [vq]; unfold digitWeight; dsimp only
    rw [hr_get (2 * d) (by omega), hr_get (2 * d + 1) (by omega)]
  have hpts_x : (fun i : Fin 10 => absF (r.p.point_alpha.val[i.val]?.getD Quintic.ZERO)) = att.w .masked := by
    funext i; obtain ⟨q, hq, _, vq⟩ := hmasked i; rw [hq, Option.getD_some, vq]
  have hpts_new' : ∀ j : Fin 3, ∃ pt, weights_w.points.val[j.val]? = some pt ∧
      ∀ i : Fin 10, ∃ q, pt.val[i.val]? = some q ∧ CanonF q ∧
        absF q = V2.ZK.Concrete.shifted ⟨att.w .masked, 0, 0, 0, 0, 0, 0⟩ j.val i := by
    simpa only [hpts_x] using hpts_new
  obtain ⟨out, eout, cout, vout⟩ :=
    at_table_g_refines hMapF weights_w r.p.alpha r.p.kappa v.qs table digits
      ⟨att.w .masked, 0, 0, 0, 0, 0, 0⟩ ts rVal r.u r.v src.pair
      (src.coins.2.2.1 r.u (by rw [src.pair]; simp))
      (src.coins.2.2.1 r.v (by rw [src.pair]; simp))
      src.coins.1 hr_match htab_eq hdig_eq hwf_new hpts_new'
  rw [hat, Result.ok.injEq] at eout; subst out
  refine ⟨cout, ?_⟩
  show Cube.evaluate 6 (IOP.folded v2Geometry (Payment.Pin3.completeAir pay.toStatement v2Geometry) m att.w)
    (lastPoint v2Geometry m att.w) = absG v.a
  rw [cube_evaluate_folded_eq v2Geometry_e_eq v2Geometry_circleBasisMatch pay att.w, vout,
    coins.fold₀, coins.fold₁, coins.kappa]
  rfl

private theorem scaled_packet_second_claim {Q : ℕ} {H : Bytes → Block}
    {pub : PairForestTerminalStatement24} {o : Option CanonicalPublicSlices}
    {b : Slice U8} {s : SolanaDigest} {ks : List Bytes} {r : Values}
    {stops : Stops} {data : Bytes} {z : Digest} {t : Exchange.Trace}
    {att : Attempt v2Geometry Q}
    (src : Source H pub o b s ks r)
    (ok : parseProof t att.script (Pin3Wire.swapMagic (bytes b.val)) r.claims stops data = some z)
    (agree : FoldInputs v2Geometry (packet v2Geometry t att) r) :
    readG r.claims 0 = secondOut v2Geometry m
      (scaledMessages v2Geometry v2ScaledLayout (packet v2Geometry t att)) att.w := by
  have f : bodies t att.script .fold₀ 0 = slice (bytes b.val) 9880 240 :=
    (boundBody _ _ _ _ _ _ _ ok 32 [] 240 (by decide) rfl (by decide)).trans
      (Pin3Wire.swapMagic_slice_ge7 _ _ _ (by decide))
  have g : bodies t att.script .fold₁ 0 = slice (bytes b.val) 10120 272 :=
    (boundBody _ _ _ _ _ _ _ ok 33 [] 272 (by decide) rfl (by decide)).trans
      (Pin3Wire.swapMagic_slice_ge7 _ _ _ (by decide))
  rw [src.claims₀, src.folds]
  let a := packet v2Geometry t att
  change _ = (secondPoly v2Geometry a).val.eval (show G from a.w .fold₁)
  have e₀ : a.body .fold₀ 0 = _ := f
  have e₁ : a.body .fold₁ 0 = _ := g
  rw [secondPoly, firstPoly, e₀, e₁, agree.initial, agree.u, agree.v]
  rfl

private theorem scaled_ordered_certificate (a : Packet v2Geometry)
    (ord : Fin 21 → Line₁)
    (u : readG (a.body .finalBatch 0) 0 = secondOut v2Geometry m (scaledMessages v2Geometry v2ScaledLayout a) a.w)
    (v : readG (a.body .finalBatch 0) 1 = orderedQueryClaim v2Geometry m (scaledMessages v2Geometry v2ScaledLayout a) a.w ord) :
    Chain (fun i => ((scaledMessages v2Geometry v2ScaledLayout a).certificate i).val)
      (lastPoint v2Geometry m a.w)
      (orderedLastClaim v2Geometry m (scaledMessages v2Geometry v2ScaledLayout a) a.w ord)
      (IOP.Sequential.running (fun j : Fin 6 => quad (a.body .finalRounds j.val))
        (lastPoint v2Geometry m a.w) (startLast v2Geometry a) 6) := by
  rw [orderedLastClaim, ← u, ← v]
  exact IOP.Sequential.boundaries (n := 5) _ _ _

private theorem scaled_ordered_semantic (a : Packet v2Geometry) :
    Chain (fun i => ((scaledMessages v2Geometry v2ScaledLayout a).semantic i).val)
      (a.w .masked) (scaledMessages v2Geometry v2ScaledLayout a).total
      (IOP.Sequential.running (fun j : Fin 10 => sem (a.body .masked j.val))
        (a.w .masked) (scaledMessages v2Geometry v2ScaledLayout a).total 10) :=
  IOP.Sequential.boundaries (n := 9) _ _ _

/-! ### Part 5: Top-level repaired forward refinement (`emitted_accepts_v8` & `_library4`) -/

/-- Repaired forward verifier refinement theorem at the real V2 circle geometry `v2Geometry`
(`v2Codes : Codes v2Geometry`), computable decoders `v2EquivFDec` / `v2PackingDec`, real-wire
scaled layout `v2ScaledLayout`, exact scan-order query tuple `r.lines`, and ANY clean adaptive
`Exchange.Lift` supertrace `t` containing the verifier's oracle calls.

The hypotheses `GeometryLineMatch`, `LayoutOpeningMatch`, `QueryBasisMatch`, `CircleBasisMatch`,
`QueryOrderAligned`, `TraceConditions`, `LeafInjective` and the unused `Reservation 120#usize` of
`TopForward.emitted_accepts_v2` do not occur. -/
theorem emitted_accepts_v8 {Q : ℕ} {H : Bytes → Block}
    {pub : PairForestTerminalStatement24} {o : Option CanonicalPublicSlices}
    {b : Slice U8} {s : SolanaDigest}
    (h : SHA H)
    (pay : Payment.Public) (env : Envelope)
    (inputs : PublicMatch pub o (publicBytes pay env))
    (hStmt : StatementMatch pub pay.toStatement)
    (hRes : ExactReservations)
    (hStd : StdBoundary)
    {u : Exchange.User} {t : Exchange.Trace} {logL : Log Bytes (RO.Raw (v2 v2EquivFDec))}
    (v : Exchange.Lift v2EquivFDec u Q (Pin3Wire.mapTrace t) logL)
    (okL : Clean (fun _ _ _ => False) logL)
    (hsub : TraceContains t (value ∘ H) (Requests pub o b s H))
    (ok : verify_unobserved_with_slices sha pub o b s = Result.ok (.Ok ())) :
    ∃ ps r, let ks := ps.map keyBytes
      Executes (Explicit.verify_unobserved_with_slices pub o b s) ps (.ok (.Ok ())) ∧
      LogsWith H (Explicit.verify_unobserved_with_slices pub o b s) ps (.ok (.Ok ())) ∧
      ks = Requests pub o b s H ∧ Source H pub o b s ks r ∧
      (∀ j : Fin 21,
        (decodeC1LeafStrict (openingsAt (bytes b.val) j).1).isSome ∧
        (decodeC2LeafStrict (openingsAt (bytes b.val) j).2.1).isSome ∧
        (decodeFoldLeafStrict (openingsAt (bytes b.val) j).2.2).isSome) ∧
      ∃ (l_t : List (Fin Q)) (log_t : Recorded (Pin3Wire.mapTrace t) v2EquivFDec l_t)
        (stops : Stops) (z : Digest),
        l_t.length ≤ 91 ∧
        parseProof (Pin3Wire.mapTrace t) (script log_t)
          (Pin3Wire.swapMagic (bytes b.val)) r.claims stops (publicBytes pay env) = some z ∧
        ∃ (success : ∀ i, (Online.readCoins v2EquivFDec v2Geometry v2PackingDec
            (Pin3Wire.mapTrace t) log_t i).isSome)
          (leaves : Leaves Bytes),
          let att := Online.attempt v2EquivFDec v2Geometry v2PackingDec
            (Pin3Wire.mapTrace t) log_t success leaves
          Read v2EquivFDec v2Geometry (inRounds v2EquivFDec v2Geometry v2PackingDec)
            (Pin3Wire.mapTrace t)
            (Sequential.claim v2Geometry v2ScaledLayout.pathsLayout (Pin3Wire.mapTrace t) att) ∧
          ordered (Pin3Wire.mapTrace t) (script log_t) ∧
          traceScanTuple v2EquivFDec (Pin3Wire.mapTrace t) (script log_t .queries 0).pos =
            some r.lines ∧
          Pin3.orderedScaledOnlineAccepted v2Geometry v2EquivFDec v2PackingDec v2ScaledLayout
            (Pin3Wire.mapTrace t) log_t success leaves pay env
            (Pin3Wire.swapMagic (bytes b.val)) r.claims stops r.lines := by
  obtain ⟨ps, r, ev, eq, src, l₀, log₀, stops, z, rd, ab,
    st34, final_msg, t5, l34, hlen_fm, r34, hlen34, hab34₀, hsub34⟩ :=
    source_log_with_queries h inputs ok
  have eq' : ps.map keyBytes = Requests pub o b s H := eq
  rw [← eq'] at hsub
  let ks := ps.map keyBytes
  let t' := Pin3Wire.mapTrace t
  have hsub' : TraceContains t' (value ∘ pin3H H) (pin3Ks ks) := traceContains_mapTrace hsub
  have hlen_t : t'.length = Q := lift_length v
  have hc : TraceConsistent t' := lift_consistent v
  have ord : OrderedStates t' Q := orderedStates_of_clean_lift v okL
  have uniq : Uncontested v2EquivFDec t' Q := uncontested_of_clean_lift v
  have hLeaf : LeafInjective t' := leafInjective_of_clean_lift v okL
  obtain ⟨l_t, log_t, hlen_lt, hparse_t, hvalid_t, hscan_t, hsame⟩ :=
    supertrace_lift_reader hlen_t hc hsub' rd
  have hab_eq : ∀ row ∈ rows,
      absorbed t' (script log_t) row = absorbed (Refine.history (pin3H H) (pin3Ks ks)) (script log₀) row :=
    fun row hrow => (hsame (stageOf row) (List.mem_cons_of_mem _ (List.mem_map.mpr ⟨row, hrow, rfl⟩))).2
  have success := reservations_read ord uniq hparse_t hvalid_t v2Geometry v2PackingDec
  obtain ⟨leaves, consistent, nodes⟩ :=
    supertrace_leaves_and_nodes h src ord uniq hLeaf hsub' hparse_t hscan_t success
  let att := Online.attempt v2EquivFDec v2Geometry v2PackingDec t' log_t success leaves
  let a := packet v2Geometry t' att
  have coins := supertrace_coins ord uniq hc hsub' rd.parsed hparse_t hvalid_t hab_eq ab success leaves
  have hmasked := supertrace_masked_coins (success := success) (leaves := leaves) h inputs src ord uniq hc hsub' rd.parsed hparse_t hab_eq
  -- Exact scan-order query tuple
  have htrace_scan : traceScanTuple v2EquivFDec t' (script log_t .queries 0).pos = some r.lines :=
    traceScanTuple_eq_lines h src.sample.1 ord uniq hc hparse_t st34 final_msg hlen_fm t5 l34 r34
      hlen34 ((hab_eq 34 (by decide)).trans hab34₀) (fun k hk =>
        List.mem_map.mpr ⟨(k, value (H k)), hsub k (hsub34 k hk), rfl⟩)
  -- Read & ordered
  obtain ⟨hread, hord⟩ := Online.checked v2EquivFDec v2Geometry v2PackingDec v2ScaledLayout.pathsLayout
    t' log_t success leaves _ _ _ _ _ hparse_t
  -- Strict leaf decoding on all 21 openings
  have hstrict : ∀ j : Fin 21,
      (decodeC1LeafStrict (openingsAt (bytes b.val) j).1).isSome ∧
      (decodeC2LeafStrict (openingsAt (bytes b.val) j).2.1).isSome ∧
      (decodeFoldLeafStrict (openingsAt (bytes b.val) j).2.2).isSome := by
    have h0 := parseProof_strict_openings hparse_t
    intro j
    simpa only [openingsAt_swapMagic] using h0 j
  -- Semantic running endpoint
  have hpay := supertrace_semantic_running (success := success) (leaves := leaves) h inputs pay hStmt hStd.sliceAsChunks src
    ord uniq hc hsub' rd.parsed hparse_t hab_eq
  -- Fold inputs and claim 0 (`secondOut`)
  have hfoldIn := supertrace_fold_inputs h src hparse_t coins
  have hclaim0 : readG r.claims 0 = secondOut v2Geometry m (scaledMessages v2Geometry v2ScaledLayout a) att.w :=
    scaled_packet_second_claim src hparse_t hfoldIn
  -- Scaled scan-ordered line endpoint and claim 1 (`orderedQueryClaim`)
  obtain ⟨hline, hclaim1⟩ := scaled_ordered_line_endpoint src
    (scaledMessages v2Geometry v2ScaledLayout a) leaves att.w consistent
    coins.affine coins.fold₀ coins.fold₁ coins.residual
  -- Canonical final evidence (reusing `TopForward.final_evidence_canon` & execution uniqueness)
  obtain ⟨run, _, logRuns⟩ := (verifier_execution H h pub o b s _ _).mp ⟨ps, ev, rfl⟩
  have len := src.wire.1.1; rw [bytes_length] at len
  obtain ⟨p', g', msg', claim', rhs', geo', cert', w', root', rel', prep', fin', trees', order'⟩ :=
    verifier_segments H h pub o b s _
      ⟨(Observed.back_verify_unobserved_with_slices _ _ _ _).trans run, logRuns⟩
  obtain ⟨pre, mid, order, prep, fin, _⟩ := src.phases
  have hprep_same := prep.same ⟨prep', rfl⟩
  have hp_eq : r.p = p' := core.result.Result.Ok.inj (Prod.mk.inj hprep_same.1).1
  have hg_eq : r.g = g' := (Prod.mk.inj hprep_same.1).2
  have hpre_eq : pre = _ := hprep_same.2
  have hrel_eq : r.msg = msg' ∧ r.claim = claim' ∧ r.rhs = rhs' ∧ r.geo = geo' ∧
      r.cert = cert' ∧ r.w = w' := by
    subst hp_eq hg_eq
    obtain ⟨h1, o1, pr1, j1, l1, r01, d01, f1, r11, d11, fl1, ar1,
      eh1, eg1, ew1, eo1, epr1, ej1, el1, er01, ed01, ef1, er11, ed11, ec1, em1, ece1, _⟩ := src.rel
    obtain ⟨h2, o2, pr2, j2, l2, r02, d02, f2, r12, d12, fl2, ar2,
      eh2, eg2, ew2, eo2, epr2, ej2, el2, er02, ed02, ef2, er12, ed12, ec2, em2, ece2, _⟩ := rel'
    rw [eh1, Result.ok.injEq] at eh2; subst eh2
    rw [eg1, Result.ok.injEq, core.result.Result.Ok.injEq] at eg2; subst eg2
    rw [ew1, Result.ok.injEq] at ew2; subst ew2
    rw [eo1, Result.ok.injEq] at eo2; subst eo2
    rw [epr1, Result.ok.injEq, core.result.Result.Ok.injEq] at epr2; subst epr2
    rw [ej1, Result.ok.injEq, core.result.Result.Ok.injEq] at ej2; subst ej2
    rw [el1, Result.ok.injEq, Prod.mk.injEq, Prod.mk.injEq] at el2
    rw [er01, Result.ok.injEq] at er02; subst er02
    rw [ed01, Result.ok.injEq] at ed02; subst ed02
    rw [ef1, Result.ok.injEq, core.result.Result.Ok.injEq] at ef2; subst ef2
    rw [er11, Result.ok.injEq] at er12; subst er12
    rw [ed11, Result.ok.injEq] at ed12; subst ed12
    rw [ec1, Result.ok.injEq, core.result.Result.Ok.injEq] at ec2; subst ec2
    rw [em1, Result.ok.injEq] at em2; subst em2
    rw [ece1, Result.ok.injEq] at ece2; subst ece2
    exact ⟨rfl, rfl, el2.2.2, rfl, rfl, rfl⟩
  obtain ⟨hmsg, hclaim, hrhs, hgeo, hcert, hw⟩ := hrel_eq
  have hcert_len : r.cert.val.length = 480 := by
    obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, ec, _⟩ := src.rel
    obtain ⟨d, ed, dl, _⟩ := region b 64472#usize 64952#usize 480 (by decide) (by simp; omega)
    unfold sectionAt at ec; rw [ec, Result.ok.injEq] at ed; exact ed ▸ dl
  have hmid_eq : mid = callsOf (Observed.final_sumcheck_checks_f5 p' msg' claim' rhs' geo' cert' s w') H := by
    have hroot_eq : r.root = root' := by
      subst hp_eq
      obtain ⟨_, _, _, _, _, _, _, _, _, _, fl1, ar1, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, efl1, ear1, er1⟩ := src.rel
      obtain ⟨_, _, _, _, _, _, _, _, _, _, fl2, ar2, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, efl2, ear2, er2⟩ := rel'
      rw [efl1, Result.ok.injEq] at efl2; subst efl2
      rw [ear1, Result.ok.injEq] at ear2; subst ear2
      rw [er1, Result.ok.injEq] at er2; exact er2
    rw [← hp_eq, ← hroot_eq, ← hpre_eq] at order'
    simpa [hp_eq, List.append_assoc] using order.symm.trans order'
  have finalC : FinalEvidenceCanon H r.p r.msg r.claim r.rhs r.geo r.cert s r.w mid := by
    rw [hp_eq, hmsg, hclaim, hrhs, hgeo, hcert, hw, hmid_eq]
    exact final_evidence_canon H h p' msg' claim' rhs' geo' cert' s w' _ ⟨fin', rfl⟩
      (hclaim ▸ src.canonical.2.1) (hrhs ▸ src.canonical.2.2) (hcert ▸ hcert_len)
  -- Scaled scan-ordered product endpoint
  have hprod := scaled_ordered_product_endpoint (att := att) src hparse_t finalC fun v' lrun cqs => by
    obtain ⟨cf, hbatch, hrounds, hmsgEval⟩ :=
      supertrace_final_message hStd.sliceContents hRes.1 pay src hparse_t coins order fin lrun cqs
    obtain ⟨cq, hqEval⟩ :=
      scaled_ordered_query_weight hRes.1 hStd.arrayMapWiden pay src a.w coins.residual
        (coins.finalRounds pre mid order fin v' lrun) lrun cqs
    obtain ⟨ca, hfoldEval⟩ :=
      supertrace_folded_weight hRes.2 hRes.1 hStd.sliceContents hStd.arrayMapFactor pay src
        coins hmasked order fin lrun cqs
    have hwtEval : (Payment.Pin3.completeAir pay.toStatement v2Geometry).finalEval
        (orderedLastWeight v2Geometry (Payment.Pin3.completeAir pay.toStatement v2Geometry) m a.w r.lines)
        (lastPoint v2Geometry m a.w) =
        absG v'.a + algebraMap F G (absF v'.q * absF v'.coin) := by
      rw [orderedLastWeight_eval_split, hfoldEval, hqEval, hbatch, v2Geometry_e_eq, map_mul, mul_comm]
    exact ⟨⟨cf, ca, cq⟩, hbatch, hrounds, hmsgEval, hwtEval⟩
  -- Assemble `OrderedAccept` on `scaledFill v2ScaledLayout (scaledClaim ...).messages att.leaves`
  have hsame_cl : a.body .finalBatch 0 = r.claims := claimBytes _ _ _ _ _ _ _ hparse_t
  have hcert_eq := scaled_ordered_certificate a r.lines
    (by rw [hsame_cl]; exact hclaim0) (by rw [hsame_cl]; exact hclaim1)
  have hacc : OrderedAccept v2Geometry (Payment.Pin3.completeAir pay.toStatement v2Geometry) m
      (scaledFill v2ScaledLayout (scaledClaim v2Geometry v2ScaledLayout t' att).messages att.leaves)
      att.w r.lines := by
    change OrderedAccept v2Geometry (Payment.Pin3.completeAir pay.toStatement v2Geometry) m
      (scaledMessages v2Geometry v2ScaledLayout a) a.w r.lines
    refine ⟨?_, coins.outside, fourth four_ne _ _, fourth four_ne _ _, hline, ?_⟩
    · rw [← hpay]; exact scaled_ordered_semantic a
    · rw [← hprod]; exact hcert_eq
  -- Transport `Executes` from `Code.*` to `Explicit.*` and attach `LogsWith H`
  have ev_explicit : Executes (Explicit.verify_unobserved_with_slices pub o b s) ps (.ok (.Ok ())) := by
    rwa [Explicit.exact_verify_unobserved_with_slices]
  have lg_explicit : LogsWith H (Explicit.verify_unobserved_with_slices pub o b s) ps (.ok (.Ok ())) :=
    (executes_iff_logsWith h).mp ev_explicit
  exact ⟨ps, r, ev_explicit, lg_explicit, eq, src, hstrict, l_t, log_t, stops, z, hlen_lt, hparse_t,
    success, leaves, hread, hord, htrace_scan,
    ⟨by rw [hparse_t]; simp, htrace_scan, nodes, hclaim0, hclaim1, hacc⟩⟩

/-- Specialization of `emitted_accepts_v8` under the 9-definition `library4.py` `FunsExternal.lean`
instantiation, discharging `StdBoundary` internally via `stdBoundary_library4`. -/
theorem emitted_accepts_v8_library4 {Q : ℕ} {H : Bytes → Block}
    {pub : PairForestTerminalStatement24} {o : Option CanonicalPublicSlices}
    {b : Slice U8} {s : SolanaDigest}
    (h : SHA H)
    (pay : Payment.Public) (env : Envelope)
    (inputs : PublicMatch pub o (publicBytes pay env))
    (hStmt : StatementMatch pub pay.toStatement)
    (hRes : ExactReservations)
    {u : Exchange.User} {t : Exchange.Trace} {logL : Log Bytes (RO.Raw (v2 v2EquivFDec))}
    (v : Exchange.Lift v2EquivFDec u Q (Pin3Wire.mapTrace t) logL)
    (okL : Clean (fun _ _ _ => False) logL)
    (hsub : TraceContains t (value ∘ H) (Requests pub o b s H))
    (ok : verify_unobserved_with_slices sha pub o b s = Result.ok (.Ok ())) :
    ∃ ps r, let ks := ps.map keyBytes
      Executes (Explicit.verify_unobserved_with_slices pub o b s) ps (.ok (.Ok ())) ∧
      LogsWith H (Explicit.verify_unobserved_with_slices pub o b s) ps (.ok (.Ok ())) ∧
      ks = Requests pub o b s H ∧ Source H pub o b s ks r ∧
      (∀ j : Fin 21,
        (decodeC1LeafStrict (openingsAt (bytes b.val) j).1).isSome ∧
        (decodeC2LeafStrict (openingsAt (bytes b.val) j).2.1).isSome ∧
        (decodeFoldLeafStrict (openingsAt (bytes b.val) j).2.2).isSome) ∧
      ∃ (l_t : List (Fin Q)) (log_t : Recorded (Pin3Wire.mapTrace t) v2EquivFDec l_t)
        (stops : Stops) (z : Digest),
        l_t.length ≤ 91 ∧
        parseProof (Pin3Wire.mapTrace t) (script log_t)
          (Pin3Wire.swapMagic (bytes b.val)) r.claims stops (publicBytes pay env) = some z ∧
        ∃ (success : ∀ i, (Online.readCoins v2EquivFDec v2Geometry v2PackingDec
            (Pin3Wire.mapTrace t) log_t i).isSome)
          (leaves : Leaves Bytes),
          let att := Online.attempt v2EquivFDec v2Geometry v2PackingDec
            (Pin3Wire.mapTrace t) log_t success leaves
          Read v2EquivFDec v2Geometry (inRounds v2EquivFDec v2Geometry v2PackingDec)
            (Pin3Wire.mapTrace t)
            (Sequential.claim v2Geometry v2ScaledLayout.pathsLayout (Pin3Wire.mapTrace t) att) ∧
          ordered (Pin3Wire.mapTrace t) (script log_t) ∧
          traceScanTuple v2EquivFDec (Pin3Wire.mapTrace t) (script log_t .queries 0).pos =
            some r.lines ∧
          Pin3.orderedScaledOnlineAccepted v2Geometry v2EquivFDec v2PackingDec v2ScaledLayout
            (Pin3Wire.mapTrace t) log_t success leaves pay env
            (Pin3Wire.swapMagic (bytes b.val)) r.claims stops r.lines :=
  emitted_accepts_v8 h pay env inputs hStmt hRes stdBoundary_library4 v okL hsub ok

#print axioms logsWith_det
#print axioms executes_iff_logsWith
#print axioms logsWith_separates_duplicate_key
#print axioms supertrace_coins
#print axioms emitted_accepts_v8
#print axioms emitted_accepts_v8_library4

end V2.Refine.Fwd8
