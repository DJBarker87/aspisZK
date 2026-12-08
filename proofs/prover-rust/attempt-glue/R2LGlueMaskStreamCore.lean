import R2LGlueBalanceOk
import R2LEffectsGmMaskMaterial
import R2LMaterialCursorInitial
import PlatformWord

set_option autoImplicit false
set_option maxHeartbeats 800000
set_option maxRecDepth 4096
set_option backward.isDefEq.respectTransparency false

noncomputable section
namespace PTOP.R2L.Glue
open Aeneas Aeneas.Std Result ProverAspis Classical
open aspis_core.state_only_hiding aspis_prover.state_only_hiding aspis_prover.state_only_entropy
open AspisV8R19.DuplexFrames AspisV8R19.SourceDuplexStep
open AspisV8R19.MemoizedProgramLaw AspisV8R19.OracleProgramOps
open PVSim.Prelude PVSim.Causal
open PTOP.R2L PTOP.R2L.Gm PTOP.R2L.Material

/-!
# Stage 2 Mask-Stream Composition (`buildMaskMaterialProgram` → `HonestPrelude.stream`)

Proves that `buildMaskMaterialProgram` on any `(cells, active)` with `active[0] = false`
and `first_inactive_row active = ok 0#usize` executes the exact `HonestPrelude.stream H false mseed N initial`
for `N = cells.val.length + 10 * 1024 + 4 * 1024 + 4 * countInactiveNonDepFrom active 0#usize 0 1024`,
preserving exact read lists on both exhaustion and success.
-/

/-- Canonical `SeedExpander Hash` determined by `(H, seed, s)`. -/
def maskExpanderOf (H : Hash) (seed : State) (s : Cursor) : SeedExpander Hash :=
  { hash := H
    seed := sourceState seed
    counter := ⟨BitVec.ofNat 64 s.counter⟩
    block := sourceState s.block
    word := ⟨BitVec.ofNat System.Platform.numBits s.word⟩ }

/-- Canonical `M31` (`U32`) determined by `v : Nat`. -/
def m31Of (v : Nat) : aspis_core.field.M31 := ⟨BitVec.ofNat 32 v⟩

/-- Valid cursor invariant: counter fits in `U64` and `word ≤ 8`. -/
def CursorValid (s : Cursor) : Prop := s.counter < 2 ^ 64 ∧ s.word ≤ 8

theorem cursorValid_initial : CursorValid initial := by
  refine ⟨by decide, by decide⟩

theorem mask_expander_at_of_valid (_platform : I1.PlatformWord64) (H : Hash) (seed : State)
    (s : Cursor) (hv : CursorValid s) :
    MaskCursorAt H seed (maskExpanderOf H seed s) s := by
  refine ⟨rfl, rfl, ?_, rfl, ?_, hv.2⟩
  · change (BitVec.ofNat 64 s.counter).toNat = s.counter
    rw [BitVec.toNat_ofNat]; exact Nat.mod_eq_of_lt hv.1
  · change (BitVec.ofNat System.Platform.numBits s.word).toNat = s.word
    rw [BitVec.toNat_ofNat]
    exact PlatformWord.mod_two_pow_numBits_of_lt_2_32 (by have := hv.2; omega)

theorem cursorValid_sample (H : Hash) (source : Bool) (seed : State) :
    ∀ k (s : Cursor), CursorValid s → CursorValid (sample H source seed k s).cursor
  | 0, _, hv => hv
  | k + 1, s, hv => by
    unfold sample
    have hstep : CursorValid (PVSim.Prelude.next H source seed s).2.1 := by
      unfold PVSim.Prelude.next
      split_ifs with hw
      · exact ⟨Nat.mod_lt _ (by decide), by simp⟩
      · exact ⟨hv.1, by simp; have := hv.2; omega⟩
    dsimp only
    split_ifs
    · exact hstep
    · exact cursorValid_sample H source seed k _ hstep

theorem cursorValid_stream (H : Hash) (source : Bool) (seed : State) :
    ∀ n (s : Cursor), CursorValid s → CursorValid (stream H source seed n s).cursor
  | 0, _, hv => hv
  | n + 1, s, hv => by
    unfold stream
    have hs := cursorValid_sample H source seed 16 s hv
    dsimp only
    cases (sample H source seed 16 s).value with
    | none => exact hs
    | some _ => exact cursorValid_stream H source seed n _ hs

theorem mask_expander_eq_of_at (H : Hash) (seed : State)
    (st : SeedExpander Hash) (s : Cursor) (hat : MaskCursorAt H seed st s) :
    st = maskExpanderOf H seed s := by
  rcases hat with ⟨hh, hsd, hc, hb, hw, _⟩
  cases st with
  | mk h sd c blk w =>
    dsimp only at hh hsd hc hb hw
    subst hh; subst hsd; subst hb
    congr 1
    · apply UScalar.eq_of_val_eq
      change c.val = (BitVec.ofNat 64 s.counter).toNat
      rw [BitVec.toNat_ofNat, ← hc]
      exact (Nat.mod_eq_of_lt c.bv.isLt).symm
    · apply UScalar.eq_of_val_eq
      change w.val = (BitVec.ofNat System.Platform.numBits s.word).toNat
      rw [BitVec.toNat_ofNat, ← hw]
      exact (Nat.mod_eq_of_lt w.bv.isLt).symm

theorem m31_eq_of_scalar_result {r : core.result.Result aspis_core.field.M31 StateOnlyMaskBuildError}
    {v : Nat} (hs : ScalarResultAt r (some v)) :
    r = .Ok (m31Of v) := by
  obtain ⟨w, rfl, hwv⟩ := hs
  congr 1
  apply UScalar.eq_of_val_eq
  change w.val = (BitVec.ofNat 32 v).toNat
  rw [BitVec.toNat_ofNat, ← hwv]
  exact (Nat.mod_eq_of_lt w.bv.isLt).symm

private theorem resultProgram_eq_nativeStep {α β : Type} (r : Result α)
    (k : α → Program Bytes State (Result β)) :
    resultProgram r k = nativeStep r k := by
  cases r <;> rfl

theorem maskWordProgram_eq_maskCursorWord {A : Type} (self : SeedExpander Hash)
    (next : U32 × SeedExpander Hash → Program Bytes State (Result A)) :
    maskWordProgram self next = maskCursorWord self next := by
  unfold maskWordProgram maskCursorWord
  split
  · exact congrArg _ (funext fun _ => resultProgram_eq_nativeStep _ _)
  · exact resultProgram_eq_nativeStep _ _

theorem rejectMaskProgram_eq_maskCursorReject {A : Type} :
    ∀ n (self : SeedExpander Hash)
      (next : (core.result.Result aspis_core.field.M31 StateOnlyMaskBuildError) × SeedExpander Hash →
        Program Bytes State (Result A)),
      rejectMaskProgram n self next = maskCursorReject n self next
  | 0, _, _ => rfl
  | n + 1, self, next => by
    unfold rejectMaskProgram maskCursorReject
    rw [maskWordProgram_eq_maskCursorWord]
    congr 1; funext pair
    dsimp only
    split_ifs
    · rfl
    · exact rejectMaskProgram_eq_maskCursorReject n pair.2 next

/-- Exact `eval H` reduction of one 16-try rejection sample (`rejectMaskProgram 16`)
into `HonestPrelude.sample H false seed 16 s`. -/
theorem rejectMask16_eval {A : Type} (platform : I1.PlatformWord64)
    (H : Hash) (seed : State) (s : Cursor) (hv : CursorValid s)
    (next : (core.result.Result aspis_core.field.M31 StateOnlyMaskBuildError) × SeedExpander Hash →
      Program Bytes State (Result A)) :
    let smp := sample H false seed 16 s
    let r : core.result.Result aspis_core.field.M31 StateOnlyMaskBuildError :=
      match smp.value with
      | none => .Err .MaskSampleExhausted
      | some v => .Ok (m31Of v)
    let p := eval H (next (r, maskExpanderOf H seed smp.cursor))
    eval H (rejectMaskProgram 16 (maskExpanderOf H seed s) next) =
      (reads H smp.trace ++ p.1, p.2) := by
  rw [rejectMaskProgram_eq_maskCursorReject]
  have hprog := mask_reject_model platform H seed 16 (maskExpanderOf H seed s) s
    (mask_expander_at_of_valid platform H seed s hv) next
    (fun val t =>
      match val with
      | none => next (.Err .MaskSampleExhausted, maskExpanderOf H seed t)
      | some v => next (.Ok (m31Of v), maskExpanderOf H seed t))
    (fun r st val t hat hsc => by
      have hst := mask_expander_eq_of_at H seed st t hat
      subst hst
      cases val with
      | none =>
        change r = .Err .MaskSampleExhausted at hsc
        subst hsc; rfl
      | some v =>
        have hr := m31_eq_of_scalar_result hsc
        subst hr; rfl)
  rw [hprog, eval_bind, sampleCode_eval]
  dsimp only
  cases (sample H false seed 16 s).value <;> rfl

/-- Exact `HonestPrelude.stream` split for `n1 + n2`. -/
theorem stream_add (H : Hash) (source : Bool) (seed : State) (n1 n2 : Nat) :
    ∀ s : Cursor,
      let st1 := stream H source seed n1 s
      let st2 := stream H source seed n2 st1.cursor
      let st12 := stream H source seed (n1 + n2) s
      match st1.value with
      | none => st12 = st1
      | some xs =>
        st12.trace = st1.trace ++ st2.trace ∧
        st12.value = st2.value.map (xs ++ ·) ∧
        st12.cursor = st2.cursor := by
  induction n1 with
  | zero => intro s; simp [stream]
  | succ m ih =>
    intro s
    simp only [Nat.succ_add, stream]
    cases hval : (sample H source seed 16 s).value with
    | none => rfl
    | some v =>
      have hrec := ih (sample H source seed 16 s).cursor
      dsimp only at hrec
      cases hst1 : (stream H source seed m (sample H source seed 16 s).cursor).value with
      | none =>
        rw [hst1] at hrec
        simp [hrec, hst1]
      | some xs =>
        rw [hst1] at hrec
        rcases hrec with ⟨htr, hv, hcur⟩
        refine ⟨by rw [htr, List.append_assoc], ?_, hcur⟩
        rw [hv]
        cases (stream H source seed n2 (stream H source seed m (sample H source seed 16 s).cursor).cursor).value <;>
          simp

private theorem vec_push_ok {α : Type} (_platform : I1.PlatformWord64)
    (v : alloc.vec.Vec α) (x : α) (hlen : v.val.length < 100000) :
    ∃ v', alloc.vec.Vec.push v x = ok v' ∧ v'.val.length = v.val.length + 1 := by
  have hle : v.val.length + 1 ≤ Usize.max :=
    PlatformWord.le_usize_max_of_lt_2_32 (by omega)
  unfold alloc.vec.Vec.push
  simp only [hle, decide_true, Bool.or_true, ↓reduceDIte]
  exact ⟨_, rfl, by simp⟩

/-- `fillValuesProgram (rejectMaskProgram 16) n` consumes exactly `n` samples from
`HonestPrelude.stream H false seed n s`. -/
theorem fillValues_rejectMask_eval {A : Type} (platform : I1.PlatformWord64)
    (H : Hash) (seed : State) :
    ∀ n (s : Cursor), CursorValid s →
    ∀ (values : alloc.vec.Vec aspis_core.field.M31), values.val.length + n < 100000 →
    ∀ (next : (core.result.Result Unit StateOnlyMaskBuildError) × SeedExpander Hash ×
        alloc.vec.Vec aspis_core.field.M31 → Program Bytes State (Result A)),
      let st := stream H false seed n s
      match st.value with
      | none =>
        ∃ v',
          eval H (fillValuesProgram (rejectMaskProgram 16) n (maskExpanderOf H seed s) values next) =
            let p := eval H (next (.Err .MaskSampleExhausted, maskExpanderOf H seed st.cursor, v'))
            (reads H st.trace ++ p.1, p.2)
      | some _ =>
        ∃ v', v'.val.length = values.val.length + n ∧
          eval H (fillValuesProgram (rejectMaskProgram 16) n (maskExpanderOf H seed s) values next) =
            let p := eval H (next (.Ok (), maskExpanderOf H seed st.cursor, v'))
            (reads H st.trace ++ p.1, p.2) := by
  intro n
  induction n with
  | zero =>
    intro s _ values _ next
    exact ⟨values, by simp, by simp [fillValuesProgram, stream, reads]⟩
  | succ m ih =>
    intro s hv values hlen next
    dsimp only [fillValuesProgram, stream]
    rw [rejectMask16_eval platform H seed s hv]
    have hv1 := cursorValid_sample H false seed 16 s hv
    cases hval : (sample H false seed 16 s).value with
    | none =>
      exact ⟨values, rfl⟩
    | some w =>
      obtain ⟨v1, hpush, hlen1⟩ := vec_push_ok platform values (m31Of w) (by omega)
      simp only [hpush, result_program_ok]
      have hrec := ih (sample H false seed 16 s).cursor hv1 v1 (by omega) next
      dsimp only at hrec
      cases hst : (stream H false seed m (sample H false seed 16 s).cursor).value with
      | none =>
        rw [hst] at hrec
        obtain ⟨v', heq⟩ := hrec
        refine ⟨v', ?_⟩
        rw [heq]; simp [reads, List.append_assoc]
      | some xs =>
        rw [hst] at hrec
        obtain ⟨v', hlv', heq⟩ := hrec
        refine ⟨v', by omega, ?_⟩
        rw [heq]; simp [reads, List.append_assoc]

/-- One `maskQM31Program` call consumes exactly `4` M31 samples from `HonestPrelude.stream`. -/
theorem maskQM31_eval {A : Type} (platform : I1.PlatformWord64)
    (H : Hash) (seed : State) (s : Cursor) (hv : CursorValid s)
    (next : (core.result.Result aspis_core.field.QM31 StateOnlyMaskBuildError) × SeedExpander Hash →
      Program Bytes State (Result A)) :
    let st := stream H false seed 4 s
    match st.value with
    | none =>
      eval H (maskQM31Program (maskExpanderOf H seed s) next) =
        let p := eval H (next (.Err .MaskSampleExhausted, maskExpanderOf H seed st.cursor))
        (reads H st.trace ++ p.1, p.2)
    | some _ =>
      ∃ q : aspis_core.field.QM31,
        eval H (maskQM31Program (maskExpanderOf H seed s) next) =
          let p := eval H (next (.Ok q, maskExpanderOf H seed st.cursor))
          (reads H st.trace ++ p.1, p.2) := by
  dsimp only [maskQM31Program, stream]
  rw [rejectMask16_eval platform H seed s hv]
  have hv1 := cursorValid_sample H false seed 16 s hv
  cases h1 : (sample H false seed 16 s).value with
  | none => rfl
  | some a =>
    dsimp only
    rw [rejectMask16_eval platform H seed _ hv1]
    have hv2 := cursorValid_sample H false seed 16 _ hv1
    cases h2 : (sample H false seed 16 _).value with
    | none => simp [reads, List.append_assoc]
    | some b =>
      dsimp only
      rw [rejectMask16_eval platform H seed _ hv2]
      have hv3 := cursorValid_sample H false seed 16 _ hv2
      cases h3 : (sample H false seed 16 _).value with
      | none => simp [reads, List.append_assoc]
      | some c =>
        dsimp only
        rw [rejectMask16_eval platform H seed _ hv3]
        cases h4 : (sample H false seed 16 _).value with
        | none => simp [reads, List.append_assoc]
        | some d =>
          refine ⟨{ c0 := { a := m31Of a, b := m31Of b }, c1 := { a := m31Of c, b := m31Of d } }, ?_⟩
          simp [reads, List.append_assoc]

/-- `fillValuesProgram maskQM31Program n` consumes exactly `4 * n` M31 samples. -/
theorem fillValues_maskQM31_eval {A : Type} (platform : I1.PlatformWord64)
    (H : Hash) (seed : State) :
    ∀ n (s : Cursor), CursorValid s →
    ∀ (values : alloc.vec.Vec aspis_core.field.QM31), values.val.length + n < 100000 →
    ∀ (next : (core.result.Result Unit StateOnlyMaskBuildError) × SeedExpander Hash ×
        alloc.vec.Vec aspis_core.field.QM31 → Program Bytes State (Result A)),
      let st := stream H false seed (4 * n) s
      match st.value with
      | none =>
        ∃ v',
          eval H (fillValuesProgram maskQM31Program n (maskExpanderOf H seed s) values next) =
            let p := eval H (next (.Err .MaskSampleExhausted, maskExpanderOf H seed st.cursor, v'))
            (reads H st.trace ++ p.1, p.2)
      | some _ =>
        ∃ v', v'.val.length = values.val.length + n ∧
          eval H (fillValuesProgram maskQM31Program n (maskExpanderOf H seed s) values next) =
            let p := eval H (next (.Ok (), maskExpanderOf H seed st.cursor, v'))
            (reads H st.trace ++ p.1, p.2) := by
  intro n
  induction n with
  | zero =>
    intro s _ values _ next
    exact ⟨values, by simp, by simp [fillValuesProgram, stream, reads]⟩
  | succ m ih =>
    intro s hv values hlen next
    have h4 : 4 * (m + 1) = 4 + 4 * m := by omega
    have hadd := stream_add H false seed 4 (4 * m) s
    rw [← h4] at hadd
    dsimp only at hadd
    have hm := @maskQM31_eval A platform H seed s hv (fun pair =>
      match pair.1 with
      | .Err error => next (.Err error, pair.2, values)
      | .Ok item =>
        resultProgram (alloc.vec.Vec.push values item) fun appended =>
          fillValuesProgram maskQM31Program m pair.2 appended next)
    dsimp only at hm
    dsimp only [fillValuesProgram]
    cases hst4 : (stream H false seed 4 s).value with
    | none =>
      rw [hst4] at hadd hm
      rw [hadd, hst4]
      exact ⟨values, hm⟩
    | some xs =>
      rw [hst4] at hadd hm
      rcases hadd with ⟨htr, hval, hcur⟩
      obtain ⟨q, hq⟩ := hm
      obtain ⟨v1, hpush, hlen1⟩ := vec_push_ok platform values q (by omega)
      have hv1 := cursorValid_stream H false seed 4 s hv
      have hrec := ih (stream H false seed 4 s).cursor hv1 v1 (by omega) next
      dsimp only at hrec
      cases hstR : (stream H false seed (4 * m) (stream H false seed 4 s).cursor).value with
      | none =>
        rw [hstR] at hrec hval
        simp only [Option.map_none] at hval
        rw [hval]
        obtain ⟨v', heq⟩ := hrec
        refine ⟨v', ?_⟩
        erw [hq]; simp only [hpush, result_program_ok]
        rw [heq, htr, hcur]; simp [reads, List.append_assoc]
      | some ys =>
        rw [hstR] at hrec hval
        simp only [Option.map_some] at hval
        rw [hval]
        obtain ⟨v', hlv', heq⟩ := hrec
        refine ⟨v', by omega, ?_⟩
        erw [hq]; simp only [hpush, result_program_ok]
        rw [heq, htr, hcur]; simp [reads, List.append_assoc]

/-- Count of inactive non-dependent rows starting at `row` for `n` steps (non-recursive). -/
def countInactiveFrom (active : Aeneas.Std.Array Bool 1024#usize) (dep : Usize)
    (n row : Nat) : Nat :=
  (List.range' row n).countP (fun r => !active.val[r]! && decide (r ≠ dep.val))

private theorem countInactiveFrom_zero (active : Aeneas.Std.Array Bool 1024#usize)
    (dep : Usize) (row : Nat) : countInactiveFrom active dep 0 row = 0 := rfl

private theorem countInactiveFrom_succ (active : Aeneas.Std.Array Bool 1024#usize)
    (dep : Usize) (n row : Nat) :
    countInactiveFrom active dep (n + 1) row =
      (if !active.val[row]! && decide (row ≠ dep.val) then 1 else 0) +
        countInactiveFrom active dep n (row + 1) := by
  unfold countInactiveFrom
  rw [List.range'_succ, List.countP_cons]
  cases (!active.val[row]! && decide (row ≠ dep.val)) <;> simp <;> omega

private theorem msc_usize_wrapping_add_val (_platform : I1.PlatformWord64) (a b : Usize)
    (h : a.val + b.val < 1000000) :
    (Usize.wrapping_add a b).val = a.val + b.val :=
  PlatformWord.usize_wrapping_add_val a b (by omega)

/-- `paddingValuesProgram active dep n` consumes exactly `4 * countInactiveFrom active dep n row.val`
M31 samples. -/
theorem paddingValues_eval {A : Type} (platform : I1.PlatformWord64)
    (H : Hash) (seed : State) (active : Aeneas.Std.Array Bool 1024#usize) (dep : Usize) :
    ∀ n (s : Cursor), CursorValid s →
    ∀ (values : alloc.vec.Vec aspis_core.field.QM31) (row : Usize),
      row.val + n = 1024 → values.val.length + n < 100000 →
    ∀ (next : (core.result.Result (alloc.vec.Vec aspis_core.field.QM31) StateOnlyMaskBuildError) ×
        SeedExpander Hash → Program Bytes State (Result A)),
      let st := stream H false seed (4 * countInactiveFrom active dep n row.val) s
      match st.value with
      | none =>
        eval H (paddingValuesProgram active dep n (maskExpanderOf H seed s) values row next) =
          let p := eval H (next (.Err .MaskSampleExhausted, maskExpanderOf H seed st.cursor))
          (reads H st.trace ++ p.1, p.2)
      | some _ =>
        ∃ v', v'.val.length = values.val.length + n ∧
          eval H (paddingValuesProgram active dep n (maskExpanderOf H seed s) values row next) =
            let p := eval H (next (.Ok v', maskExpanderOf H seed st.cursor))
            (reads H st.trace ++ p.1, p.2) := by
  intro n
  induction n with
  | zero =>
    intro s _ values row _ _ next
    exact ⟨values, by simp, by simp [paddingValuesProgram, countInactiveFrom, stream, reads]⟩
  | succ m ih =>
    intro s hv values row hrow hlen next
    have hlen_a : active.val.length = 1024 := by
      simp [show (1024#usize).val = 1024 from rfl]
    have hget_a : Aeneas.Std.Array.index_usize active row = ok (active.val[row.val]'(by omega)) := by
      unfold Aeneas.Std.Array.index_usize
      rw [Array.getElem?_Usize_eq, List.getElem?_eq_getElem (by omega)]
    have hget_bang : active.val[row.val]! = active.val[row.val]'(by omega) := by
      simp [List.getElem!_eq_getElem?_getD, List.getElem?_eq_getElem (by omega : row.val < active.val.length)]
    have hrow1 := msc_usize_wrapping_add_val platform row 1#usize (by simp; omega)
    dsimp only [paddingValuesProgram]
    rw [countInactiveFrom_succ, hget_a, result_program_ok, hget_bang]
    cases hact : active.val[row.val]'(by omega)
    · -- active[row] = false
      simp only [Bool.false_eq_true, ↓reduceIte, Bool.not_false, Bool.true_and]
      by_cases hne : row.val ≠ dep.val
      · have hne_u : (row != dep) = true := by
          unfold bne
          have hb : (row == dep) = false := by
            rw [beq_eq_false_iff_ne]; intro heq; exact hne (congrArg UScalar.val heq)
          simp [hb]
        simp only [decide_eq_true hne, ↓reduceIte, hne_u]
        have h4 : 4 * (1 + countInactiveFrom active dep m (row.val + 1)) =
            4 + 4 * countInactiveFrom active dep m (row.val + 1) := by omega
        have hadd := stream_add H false seed 4 (4 * countInactiveFrom active dep m (row.val + 1)) s
        rw [← h4] at hadd
        dsimp only at hadd
        have hm := @maskQM31_eval A platform H seed s hv (fun pair =>
          match pair.1 with
          | .Err e => next (.Err e, pair.2)
          | .Ok value =>
            resultProgram (alloc.vec.Vec.push values value) fun appended =>
              paddingValuesProgram active dep m pair.2 appended (Usize.wrapping_add row 1#usize) next)
        dsimp only at hm
        cases hst4 : (stream H false seed 4 s).value with
        | none =>
          rw [hst4] at hadd hm
          rw [hadd, hst4]
          exact hm
        | some xs =>
          rw [hst4] at hadd hm
          rcases hadd with ⟨htr, hval, hcur⟩
          obtain ⟨q, hq⟩ := hm
          obtain ⟨v1, hpush, hlen1⟩ := vec_push_ok platform values q (by omega)
          have hv1 := cursorValid_stream H false seed 4 s hv
          have hrec := ih (stream H false seed 4 s).cursor hv1 v1 (Usize.wrapping_add row 1#usize)
            (by rw [hrow1]; simp; omega) (by omega) next
          rw [hrow1] at hrec
          simp only [show (1#usize).val = 1 from rfl] at hrec
          cases hstR : (stream H false seed (4 * countInactiveFrom active dep m (row.val + 1))
              (stream H false seed 4 s).cursor).value with
          | none =>
            rw [hstR] at hrec hval
            simp only [Option.map_none] at hval
            rw [hval]
            erw [hq]; simp only [hpush, result_program_ok]
            rw [hrec, htr, hcur]; simp [reads, List.append_assoc]
          | some ys =>
            rw [hstR] at hrec hval
            simp only [Option.map_some] at hval
            rw [hval]
            obtain ⟨v', hlv', heq⟩ := hrec
            refine ⟨v', by omega, ?_⟩
            erw [hq]; simp only [hpush, result_program_ok]
            rw [heq, htr, hcur]; simp [reads, List.append_assoc]
      · have hne_u : (row != dep) = false := by
          simp [bne_iff_ne]; exact UScalar.eq_of_val_eq (by omega)
        simp only [hne, decide_false, ↓reduceIte, hne_u, Bool.false_eq_true, Nat.zero_add]
        obtain ⟨v1, hpush, hlen1⟩ := vec_push_ok platform values aspis_core.field.QM31.ZERO (by omega)
        simp only [hpush, result_program_ok]
        have hrec := ih s hv v1 (Usize.wrapping_add row 1#usize)
          (by rw [hrow1]; simp; omega) (by omega) next
        rw [hrow1] at hrec
        simp only [show (1#usize).val = 1 from rfl] at hrec
        cases hstR : (stream H false seed (4 * countInactiveFrom active dep m (row.val + 1)) s).value with
        | none => rw [hstR] at hrec; exact hrec
        | some ys =>
          rw [hstR] at hrec
          obtain ⟨v', hlv', heq⟩ := hrec
          exact ⟨v', by omega, heq⟩
    · -- active[row] = true
      simp only [↓reduceIte, Bool.not_true, Bool.false_and, Bool.false_eq_true, Nat.zero_add]
      obtain ⟨v1, hpush, hlen1⟩ := vec_push_ok platform values aspis_core.field.QM31.ZERO (by omega)
      simp only [hpush, result_program_ok]
      have hrec := ih s hv v1 (Usize.wrapping_add row 1#usize)
        (by rw [hrow1]; simp; omega) (by omega) next
      rw [hrow1] at hrec
      simp only [show (1#usize).val = 1 from rfl] at hrec
      cases hstR : (stream H false seed (4 * countInactiveFrom active dep m (row.val + 1)) s).value with
      | none => rw [hstR] at hrec; exact hrec
      | some ys =>
        rw [hstR] at hrec
        obtain ⟨v', hlv', heq⟩ := hrec
        exact ⟨v', by omega, heq⟩

/-- Generic `sampleColumnProgram` consumes exactly `1024` M31 samples when `active[0] = false`. -/
theorem sampleColumn_eval {A : Type} (platform : I1.PlatformWord64)
    (H : Hash) (seed : State) (active : Aeneas.Std.Array Bool 1024#usize)
    (hact0 : active.val[0]! = false) (s : Cursor) (hv : CursorValid s)
    (next : (core.result.Result (alloc.vec.Vec aspis_core.field.M31) StateOnlyMaskBuildError) ×
        SeedExpander Hash → Program Bytes State (Result A)) :
    let st := stream H false seed 1024 s
    match st.value with
    | none =>
      eval H (sampleColumnProgram (maskExpanderOf H seed s) active 0#usize next) =
        let p := eval H (next (.Err .MaskSampleExhausted, maskExpanderOf H seed st.cursor))
        (reads H st.trace ++ p.1, p.2)
    | some _ =>
      ∃ col : alloc.vec.Vec aspis_core.field.M31,
        eval H (sampleColumnProgram (maskExpanderOf H seed s) active 0#usize next) =
          let p := eval H (next (.Ok col, maskExpanderOf H seed st.cursor))
          (reads H st.trace ++ p.1, p.2) := by
  dsimp only [sampleColumnProgram]
  have hfv := @fillValues_rejectMask_eval A platform H seed 1024 s hv
    (alloc.vec.Vec.with_capacity aspis_core.field.M31 1024#usize)
    (by simp [alloc.vec.Vec.with_capacity])
    (fun triple =>
      match triple.1 with
      | .Err e => next (.Err e, triple.2.1)
      | .Ok _ =>
        let (slice, giveBack) := alloc.vec.Vec.deref_mut triple.2.2
        resultProgram (Material.balanceM31Table slice 0#usize active) fun bres =>
          match bres.1 with
          | .Ok _ => next (.Ok (giveBack bres.2), triple.2.1)
          | .Err e => next (.Err e, triple.2.1))
  dsimp only at hfv
  cases hst : (stream H false seed 1024 s).value with
  | none =>
    rw [hst] at hfv
    obtain ⟨v', heq⟩ := hfv
    exact heq
  | some xs =>
    rw [hst] at hfv
    obtain ⟨v', hlv', heq⟩ := hfv
    simp only [alloc.vec.Vec.with_capacity, List.length_nil, Nat.zero_add] at hlv'
    have hdm : (alloc.vec.Vec.deref_mut v').1.val.length = 1024 := by
      cases v'; exact hlv'
    obtain ⟨bal, hbal⟩ := balanceM31Table_ok platform (alloc.vec.Vec.deref_mut v').1 hdm
      0#usize (by decide) active (by simpa using hact0)
    refine ⟨(alloc.vec.Vec.deref_mut v').2 bal, ?_⟩
    erw [heq]; simp only [hbal, result_program_ok]

/-- `sampleColumnsProgram` (10 sequential columns) consumes exactly `10 * 1024` M31 samples. -/
theorem sampleColumns_eval {A : Type} (platform : I1.PlatformWord64)
    (H : Hash) (seed : State) (active : Aeneas.Std.Array Bool 1024#usize)
    (hact0 : active.val[0]! = false) (s : Cursor) (hv : CursorValid s)
    (next : (core.result.Result (Aeneas.Std.Array (alloc.vec.Vec aspis_core.field.M31) 10#usize)
        StateOnlyMaskBuildError) × SeedExpander Hash → Program Bytes State (Result A)) :
    let st := stream H false seed (10 * 1024) s
    match st.value with
    | none =>
      eval H (sampleColumnsProgram (maskExpanderOf H seed s) active 0#usize next) =
        let p := eval H (next (.Err .MaskSampleExhausted, maskExpanderOf H seed st.cursor))
        (reads H st.trace ++ p.1, p.2)
    | some _ =>
      ∃ cols : Aeneas.Std.Array (alloc.vec.Vec aspis_core.field.M31) 10#usize,
        eval H (sampleColumnsProgram (maskExpanderOf H seed s) active 0#usize next) =
          let p := eval H (next (.Ok cols, maskExpanderOf H seed st.cursor))
          (reads H st.trace ++ p.1, p.2) := by
  have step : ∀ (k : Nat) (s0 : Cursor) (hv0 : CursorValid s0)
      (tail : alloc.vec.Vec aspis_core.field.M31 → SeedExpander Hash →
        ((core.result.Result (Aeneas.Std.Array (alloc.vec.Vec aspis_core.field.M31) 10#usize)
          StateOnlyMaskBuildError) × SeedExpander Hash → Program Bytes State (Result A)) →
        Program Bytes State (Result A))
      (htail : ∀ col s1 (hv1 : CursorValid s1),
        let st2 := stream H false seed (k * 1024) s1
        match st2.value with
        | none =>
          eval H (tail col (maskExpanderOf H seed s1) next) =
            let p := eval H (next (.Err .MaskSampleExhausted, maskExpanderOf H seed st2.cursor))
            (reads H st2.trace ++ p.1, p.2)
        | some _ =>
          ∃ cols,
            eval H (tail col (maskExpanderOf H seed s1) next) =
              let p := eval H (next (.Ok cols, maskExpanderOf H seed st2.cursor))
              (reads H st2.trace ++ p.1, p.2)),
      let st := stream H false seed ((k + 1) * 1024) s0
      match st.value with
      | none =>
        eval H (sampleThenProgram (sampleColumnProgram (maskExpanderOf H seed s0) active 0#usize) tail next) =
          let p := eval H (next (.Err .MaskSampleExhausted, maskExpanderOf H seed st.cursor))
          (reads H st.trace ++ p.1, p.2)
      | some _ =>
        ∃ cols,
          eval H (sampleThenProgram (sampleColumnProgram (maskExpanderOf H seed s0) active 0#usize) tail next) =
            let p := eval H (next (.Ok cols, maskExpanderOf H seed st.cursor))
            (reads H st.trace ++ p.1, p.2) := by
    intro k s0 hv0 tail htail
    have hmul : (k + 1) * 1024 = 1024 + k * 1024 := by omega
    have hadd := stream_add H false seed 1024 (k * 1024) s0
    rw [← hmul] at hadd; dsimp only at hadd
    have hcol := @sampleColumn_eval A platform H seed active hact0 s0 hv0 (fun pair =>
      match pair.1 with
      | .Ok v => tail v pair.2 next
      | .Err e => next (.Err e, pair.2))
    dsimp only at hcol
    dsimp only [sampleThenProgram]
    cases hst1 : (stream H false seed 1024 s0).value with
    | none =>
      rw [hst1] at hadd hcol; rw [hadd, hst1]; exact hcol
    | some xs =>
      rw [hst1] at hadd hcol
      rcases hadd with ⟨htr, hval, hcur⟩
      obtain ⟨col, hceq⟩ := hcol
      have hv1 := cursorValid_stream H false seed 1024 s0 hv0
      have ht := htail col (stream H false seed 1024 s0).cursor hv1
      dsimp only at ht
      cases hst2 : (stream H false seed (k * 1024) (stream H false seed 1024 s0).cursor).value with
      | none =>
        rw [hst2] at ht hval; simp only [Option.map_none] at hval
        rw [hval]; erw [hceq, ht]; rw [htr, hcur]; simp [reads, List.append_assoc]
      | some ys =>
        rw [hst2] at ht hval; simp only [Option.map_some] at hval
        rw [hval]; obtain ⟨cols, hteq⟩ := ht
        exact ⟨cols, by erw [hceq, hteq]; rw [htr, hcur]; simp [reads, List.append_assoc]⟩
  unfold sampleColumnsProgram
  refine step 9 s hv _ (fun v0 s1 hv1 => ?_)
  refine step 8 s1 hv1 _ (fun v1 s2 hv2 => ?_)
  refine step 7 s2 hv2 _ (fun v2 s3 hv3 => ?_)
  refine step 6 s3 hv3 _ (fun v3 s4 hv4 => ?_)
  refine step 5 s4 hv4 _ (fun v4 s5 hv5 => ?_)
  refine step 4 s5 hv5 _ (fun v5 s6 hv6 => ?_)
  refine step 3 s6 hv6 _ (fun v6 s7 hv7 => ?_)
  refine step 2 s7 hv7 _ (fun v7 s8 hv8 => ?_)
  refine step 1 s8 hv8 _ (fun v8 s9 hv9 => ?_)
  refine step 0 s9 hv9 _ (fun v9 s10 _ => ?_)
  exact ⟨Aeneas.Std.Array.make 10#usize [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9],
    by simp [stream, reads]⟩

/-- `sampleGProgram` consumes exactly `4 * 1024` M31 samples when `active[0] = false`. -/
theorem sampleG_eval {A : Type} (platform : I1.PlatformWord64)
    (H : Hash) (seed : State) (active : Aeneas.Std.Array Bool 1024#usize)
    (hact0 : active.val[0]! = false) (s : Cursor) (hv : CursorValid s)
    (next : (core.result.Result (alloc.vec.Vec aspis_core.field.QM31) StateOnlyMaskBuildError) ×
        SeedExpander Hash → Program Bytes State (Result A)) :
    let st := stream H false seed (4 * 1024) s
    match st.value with
    | none =>
      eval H (sampleGProgram (maskExpanderOf H seed s) active 0#usize next) =
        let p := eval H (next (.Err .MaskSampleExhausted, maskExpanderOf H seed st.cursor))
        (reads H st.trace ++ p.1, p.2)
    | some _ =>
      ∃ g : alloc.vec.Vec aspis_core.field.QM31,
        eval H (sampleGProgram (maskExpanderOf H seed s) active 0#usize next) =
          let p := eval H (next (.Ok g, maskExpanderOf H seed st.cursor))
          (reads H st.trace ++ p.1, p.2) := by
  dsimp only [sampleGProgram]
  have hfv := @fillValues_maskQM31_eval A platform H seed 1024 s hv
    (alloc.vec.Vec.with_capacity aspis_core.field.QM31 1024#usize)
    (by simp [alloc.vec.Vec.with_capacity])
    (fun triple =>
      match triple.1 with
      | .Err e => next (.Err e, triple.2.1)
      | .Ok _ =>
        let (slice, giveBack) := alloc.vec.Vec.deref_mut triple.2.2
        resultProgram (Material.balanceTable slice 0#usize active) fun bres =>
          match bres.1 with
          | .Ok _ => next (.Ok (giveBack bres.2), triple.2.1)
          | .Err e => next (.Err e, triple.2.1))
  dsimp only at hfv
  cases hst : (stream H false seed (4 * 1024) s).value with
  | none =>
    rw [hst] at hfv
    obtain ⟨v', heq⟩ := hfv
    exact heq
  | some xs =>
    rw [hst] at hfv
    obtain ⟨v', hlv', heq⟩ := hfv
    simp only [alloc.vec.Vec.with_capacity, List.length_nil, Nat.zero_add] at hlv'
    have hdm : (alloc.vec.Vec.deref_mut v').1.val.length = 1024 := by
      cases v'; exact hlv'
    obtain ⟨bal, hbal⟩ := balanceTable_ok platform (alloc.vec.Vec.deref_mut v').1 hdm
      0#usize (by decide) active (by simpa using hact0)
    refine ⟨(alloc.vec.Vec.deref_mut v').2 bal, ?_⟩
    erw [heq]; simp only [hbal, result_program_ok]

/-- `samplePaddingProgram` consumes exactly `4 * countInactiveFrom active 0#usize 1024 0` M31 samples. -/
theorem samplePadding_eval {A : Type} (platform : I1.PlatformWord64)
    (H : Hash) (seed : State) (active : Aeneas.Std.Array Bool 1024#usize)
    (hact0 : active.val[0]! = false) (s : Cursor) (hv : CursorValid s)
    (next : (core.result.Result (alloc.vec.Vec aspis_core.field.QM31) StateOnlyMaskBuildError) ×
        SeedExpander Hash → Program Bytes State (Result A)) :
    let st := stream H false seed (4 * countInactiveFrom active 0#usize 1024 0) s
    match st.value with
    | none =>
      eval H (samplePaddingProgram (maskExpanderOf H seed s) active 0#usize next) =
        let p := eval H (next (.Err .MaskSampleExhausted, maskExpanderOf H seed st.cursor))
        (reads H st.trace ++ p.1, p.2)
    | some _ =>
      ∃ pad : alloc.vec.Vec aspis_core.field.QM31,
        eval H (samplePaddingProgram (maskExpanderOf H seed s) active 0#usize next) =
          let p := eval H (next (.Ok pad, maskExpanderOf H seed st.cursor))
          (reads H st.trace ++ p.1, p.2) := by
  have h0add : (0#usize).val + 1024 = 1024 := Nat.zero_add 1024
  have hpv := @paddingValues_eval A platform H seed active 0#usize 1024 s hv
    (alloc.vec.Vec.with_capacity aspis_core.field.QM31 1024#usize) 0#usize
    h0add (by simp [alloc.vec.Vec.with_capacity])
    (fun pair =>
      match pair.1 with
      | .Err e => next (.Err e, pair.2)
      | .Ok values =>
        let (slice, giveBack) := alloc.vec.Vec.deref_mut values
        resultProgram (Material.balanceTable slice 0#usize active) fun bres =>
          match bres.1 with
          | .Ok _ => next (.Ok (giveBack bres.2), pair.2)
          | .Err e => next (.Err e, pair.2))
  dsimp only at hpv
  have h0v : (0#usize).val = 0 := rfl
  rw [h0v] at hpv
  dsimp only
  cases hst : (stream H false seed (4 * countInactiveFrom active 0#usize 1024 0) s).value with
  | none =>
    rw [hst] at hpv; exact hpv
  | some xs =>
    rw [hst] at hpv
    obtain ⟨v', hlv', heq⟩ := hpv
    simp only [alloc.vec.Vec.with_capacity, List.length_nil, Nat.zero_add] at hlv'
    have hdm : (alloc.vec.Vec.deref_mut v').1.val.length = 1024 := by
      cases v'; exact hlv'
    obtain ⟨bal, hbal⟩ := balanceTable_ok platform (alloc.vec.Vec.deref_mut v').1 hdm
      0#usize (by decide) active (by simpa using hact0)
    refine ⟨(alloc.vec.Vec.deref_mut v').2 bal, ?_⟩
    unfold samplePaddingProgram
    erw [heq]; simp only [hbal, result_program_ok]

/-- `countInactiveFrom active dep 1024 0` equals `(List.range' 0 1024).countP ...`. -/
theorem countInactiveFrom_eq_range (active : Aeneas.Std.Array Bool 1024#usize) (dep : Usize)
    (n row : Nat) :
    countInactiveFrom active dep n row =
      (List.range' row n).countP (fun r => !active.val[r]! && decide (r ≠ dep.val)) := rfl

/-- Complete `buildMaskMaterialProgram` stream theorem on `PreReservedNonce` (`consumed := false`):
for any `cells` (`< 100000`) and `active` with `active[0] = false` and `first_inactive_row active = ok 0#usize`,
the total M31 sample count is `cells.val.length + 10 * 1024 + 4 * 1024 + 4 * countInactiveFrom active 0#usize 1024 0`. -/
theorem buildMaskMaterial_eval_stream {A : Type} (platform : I1.PlatformWord64)
    (H : Hash) (ctx : Context) (root : State) (hroot : nonzero root)
    (cells : Slice aspis_statement.trace_v4.TraceCell) (hcells : cells.val.length < 100000)
    (active : Aeneas.Std.Array Bool 1024#usize)
    (hact0 : active.val[0]! = false) (hfirst : first_inactive_row active = ok 0#usize)
    (next : (core.result.Result StateOnlyMaskMaterial StateOnlyMaskBuildError) × PreReservedNonce →
      Program Bytes State (Result A)) :
    let context := timedSourceContext (sourceState ctx.digest) (sourceState ctx.nonce)
    let pre : PreReservedNonce :=
      { statement_digest := context.statement_digest, mask_nonce := context.mask_nonce, consumed := false }
    let preDone : PreReservedNonce :=
      { statement_digest := context.statement_digest, mask_nonce := context.mask_nonce, consumed := true }
    let seedFrame := maskFrame ctx root
    let mseed := answer H seedFrame
    let N := cells.val.length + 10 * 1024 + 4 * 1024 + 4 * countInactiveFrom active 0#usize 1024 0
    let st := stream H false mseed N initial
    match st.value with
    | none =>
      eval H (buildMaskMaterialProgram
        PreReservedNonce.Insts.Aspis_proverState_only_hidingStateOnlyMaskNonceStore
        H (sourceState ctx.binding) context (sourceState root) pre cells active next) =
        let p := eval H (next (.Err .MaskSampleExhausted, preDone))
        (reads H (seedFrame :: st.trace) ++ p.1, p.2)
    | some _ =>
      ∃ mat : StateOnlyMaskMaterial,
        eval H (buildMaskMaterialProgram
          PreReservedNonce.Insts.Aspis_proverState_only_hidingStateOnlyMaskNonceStore
          H (sourceState ctx.binding) context (sourceState root) pre cells active next) =
          let p := eval H (next (.Ok mat, preDone))
          (reads H (seedFrame :: st.trace) ++ p.1, p.2) := by
  intro context pre preDone seedFrame mseed N st
  have hrsv : StateOnlyMaskNonceStore.reserve
      PreReservedNonce.Insts.Aspis_proverState_only_hidingStateOnlyMaskNonceStore
      pre context.statement_digest context.mask_nonce = ok (true, preDone) := by
    simp [PreReservedNonce.Insts.Aspis_proverState_only_hidingStateOnlyMaskNonceStore,
      PreReservedNonce.Insts.Aspis_proverState_only_hidingStateOnlyMaskNonceStore.reserve,
      core.array.equality.PartialEqArray.ne, byte_array_eq, pre, preDone]
  have hstart : eval H (buildMaskMaterialProgram
      PreReservedNonce.Insts.Aspis_proverState_only_hidingStateOnlyMaskNonceStore
      H (sourceState ctx.binding) context (sourceState root) pre cells active next) =
      let p := eval H (sampleCellsProgram (maskExpanderOf H mseed initial) (Slice.len cells) fun r1 =>
        match r1.1 with
        | .Err e => next (.Err e, preDone)
        | .Ok val1 =>
          sampleColumnsProgram r1.2 active 0#usize fun r2 =>
            match r2.1 with
            | .Err e => next (.Err e, preDone)
            | .Ok val2 =>
              sampleGProgram r2.2 active 0#usize fun r3 =>
                match r3.1 with
                | .Err e => next (.Err e, preDone)
                | .Ok val3 =>
                  samplePaddingProgram r3.2 active 0#usize fun r4 =>
                    match r4.1 with
                    | .Err e => next (.Err e, preDone)
                    | .Ok val4 =>
                      next (.Ok (StateOnlyMaskMaterial.mk val1 val2 val3 val4 context.mask_nonce), preDone))
      ((seedFrame.address, H seedFrame.address) :: p.1, p.2) := by
    unfold buildMaskMaterialProgram
    erw [hrsv, result_program_ok]
    simp only [↓reduceIte]
    rw [mask_seed_model_program, if_pos hroot]
    simp only [eval, hfirst, result_program_ok]
    have hexp0 : SeedExpander.mk H (sourceState mseed) 0#u64
        (Aeneas.Std.Array.repeat 32#usize 0#u8) 8#usize =
        maskExpanderOf H mseed initial := by
      have hat0 : MaskCursorAt H mseed
          (SeedExpander.mk H (sourceState mseed) 0#u64
            (Aeneas.Std.Array.repeat 32#usize 0#u8) 8#usize) initial :=
        mask_initial_at H mseed _ (mask_expander_new oracleDigest H (sourceState mseed))
      exact mask_expander_eq_of_at H mseed _ initial hat0
    erw [hexp0]; rfl
  -- Chain the 4 streams: n1 = cells.val.length, n2 = 10 * 1024, n3 = 4 * 1024, n4 = 4 * padCount
  let n1 := cells.val.length
  let n2 := 10 * 1024
  let n3 := 4 * 1024
  let n4 := 4 * countInactiveFrom active 0#usize 1024 0
  have hN : N = n1 + (n2 + (n3 + n4)) := by dsimp only [N, n1, n2, n3, n4]; omega
  have hadd1 := stream_add H false mseed n1 (n2 + (n3 + n4)) initial
  rw [← hN] at hadd1; dsimp only at hadd1
  -- Step 1: sampleCellsProgram
  have hlen_c : (Slice.len cells).val = n1 := by simp [Slice.len, n1]
  let kCells := fun (triple : (core.result.Result Unit StateOnlyMaskBuildError) × SeedExpander Hash ×
      alloc.vec.Vec aspis_core.field.M31) =>
    match triple.1 with
    | .Ok _ =>
      sampleColumnsProgram triple.2.1 active 0#usize fun r2 =>
        match r2.1 with
        | .Err e => next (.Err e, preDone)
        | .Ok val2 =>
          sampleGProgram r2.2 active 0#usize fun r3 =>
            match r3.1 with
            | .Err e => next (.Err e, preDone)
            | .Ok val3 =>
              samplePaddingProgram r3.2 active 0#usize fun r4 =>
                match r4.1 with
                | .Err e => next (.Err e, preDone)
                | .Ok val4 =>
                  next (.Ok (StateOnlyMaskMaterial.mk triple.2.2 val2 val3 val4 context.mask_nonce), preDone)
    | .Err e => next (.Err e, preDone)
  have hfv1 := @fillValues_rejectMask_eval A platform H mseed n1 initial cursorValid_initial
    (alloc.vec.Vec.with_capacity aspis_core.field.M31 (Slice.len cells))
    (by simp [alloc.vec.Vec.with_capacity, n1, hcells]) kCells
  dsimp only at hfv1
  cases hst1 : (stream H false mseed n1 initial).value with
  | none =>
    rw [hst1] at hadd1 hfv1
    obtain ⟨v1, heq1⟩ := hfv1
    change (match st.value with | none => _ | some _ => _)
    rw [show st = stream H false mseed n1 initial from hadd1, hst1, hstart]
    simp only [sampleCellsProgram, hlen_c]
    simp only [reads, List.map_cons, List.cons_append]
    exact congrArg (fun p => ((seedFrame.address, H seedFrame.address) :: p.1, p.2)) heq1
  | some xs1 =>
    rw [hst1] at hadd1 hfv1
    rcases hadd1 with ⟨htr1, hval1, hcur1⟩
    obtain ⟨v1, _, heq1⟩ := hfv1
    let s1 := (stream H false mseed n1 initial).cursor
    have hv1 : CursorValid s1 := cursorValid_stream H false mseed n1 initial cursorValid_initial
    -- Step 2: sampleColumnsProgram
    have hadd2 := stream_add H false mseed n2 (n3 + n4) s1
    dsimp only at hadd2
    let kCols : (core.result.Result (Aeneas.Std.Array (alloc.vec.Vec aspis_core.field.M31) 10#usize)
        StateOnlyMaskBuildError) × SeedExpander Hash → Program Bytes State (Result A) := fun r2 =>
      match r2.1 with
      | .Err e => next (.Err e, preDone)
      | .Ok val2 =>
        sampleGProgram r2.2 active 0#usize fun r3 =>
          match r3.1 with
          | .Err e => next (.Err e, preDone)
          | .Ok val3 =>
            samplePaddingProgram r3.2 active 0#usize fun r4 =>
              match r4.1 with
              | .Err e => next (.Err e, preDone)
              | .Ok val4 =>
                next (.Ok (StateOnlyMaskMaterial.mk v1 val2 val3 val4 context.mask_nonce), preDone)
    have hcols := @sampleColumns_eval A platform H mseed active hact0 s1 hv1 kCols
    dsimp only at hcols
    cases hst2 : (stream H false mseed n2 s1).value with
    | none =>
      rw [hst2] at hadd2 hcols
      have hst_val : st.value = none := by rw [hval1, hadd2, hst2]; rfl
      have hst_tr : st.trace = (stream H false mseed n1 initial).trace ++ (stream H false mseed n2 s1).trace := by
        rw [htr1, hadd2]
      change (match st.value with | none => _ | some _ => _)
      rw [hst_val, hst_tr, hstart]
      simp only [sampleCellsProgram, hlen_c]
      erw [heq1, hcols]
      simp [reads, answer, List.append_assoc, kCols, n2]
    | some xs2 =>
      rw [hst2] at hadd2 hcols
      rcases hadd2 with ⟨htr2, hval2, hcur2⟩
      obtain ⟨cols, heq2⟩ := hcols
      let s2 := (stream H false mseed n2 s1).cursor
      have hv2 : CursorValid s2 := cursorValid_stream H false mseed n2 s1 hv1
      -- Step 3: sampleGProgram
      have hadd3 := stream_add H false mseed n3 n4 s2
      dsimp only at hadd3
      let kG : (core.result.Result (alloc.vec.Vec aspis_core.field.QM31)
          StateOnlyMaskBuildError) × SeedExpander Hash → Program Bytes State (Result A) := fun r3 =>
        match r3.1 with
        | .Err e => next (.Err e, preDone)
        | .Ok val3 =>
          samplePaddingProgram r3.2 active 0#usize fun r4 =>
            match r4.1 with
            | .Err e => next (.Err e, preDone)
            | .Ok val4 =>
              next (.Ok (StateOnlyMaskMaterial.mk v1 cols val3 val4 context.mask_nonce), preDone)
      have hg := @sampleG_eval A platform H mseed active hact0 s2 hv2 kG
      dsimp only at hg
      cases hst3 : (stream H false mseed n3 s2).value with
      | none =>
        rw [hst3] at hadd3 hg
        have hst_val : st.value = none := by rw [hval1, hval2, hadd3, hst3]; rfl
        have hst_tr : st.trace = (stream H false mseed n1 initial).trace ++
            (stream H false mseed n2 s1).trace ++ (stream H false mseed n3 s2).trace := by
          rw [htr1, htr2, hadd3, List.append_assoc]
        change (match st.value with | none => _ | some _ => _)
        rw [hst_val, hst_tr, hstart]
        simp only [sampleCellsProgram, hlen_c]
        erw [heq1, heq2, hg]
        simp [reads, answer, List.append_assoc, kG, n2, n3]
      | some xs3 =>
        rw [hst3] at hadd3 hg
        rcases hadd3 with ⟨htr3, hval3, hcur3⟩
        obtain ⟨g, heq3⟩ := hg
        let s3 := (stream H false mseed n3 s2).cursor
        have hv3 : CursorValid s3 := cursorValid_stream H false mseed n3 s2 hv2
        -- Step 4: samplePaddingProgram
        let kPad : (core.result.Result (alloc.vec.Vec aspis_core.field.QM31)
            StateOnlyMaskBuildError) × SeedExpander Hash → Program Bytes State (Result A) := fun r4 =>
          match r4.1 with
          | .Err e => next (.Err e, preDone)
          | .Ok val4 =>
            next (.Ok (StateOnlyMaskMaterial.mk v1 cols g val4 context.mask_nonce), preDone)
        have hpad := @samplePadding_eval A platform H mseed active hact0 s3 hv3 kPad
        dsimp only at hpad
        cases hst4 : (stream H false mseed n4 s3).value with
        | none =>
          rw [hst4] at hval3 hpad
          have hst_val : st.value = none := by rw [hval1, hval2, hval3]; rfl
          have hst_tr : st.trace = (stream H false mseed n1 initial).trace ++
              (stream H false mseed n2 s1).trace ++ (stream H false mseed n3 s2).trace ++
              (stream H false mseed n4 s3).trace := by
            rw [htr1, htr2, htr3, List.append_assoc, List.append_assoc]
          change (match st.value with | none => _ | some _ => _)
          rw [hst_val, hst_tr, hstart]
          simp only [sampleCellsProgram, hlen_c]
          erw [heq1, heq2, heq3, hpad]
          simp [reads, answer, List.append_assoc, kPad, n2, n3, n4]
        | some xs4 =>
          rw [hst4] at hval3 hpad
          obtain ⟨pad, heq4⟩ := hpad
          have hst_val : st.value = some (xs1 ++ (xs2 ++ (xs3 ++ xs4))) := by
            rw [hval1, hval2, hval3]; simp
          have hst_tr : st.trace = (stream H false mseed n1 initial).trace ++
              (stream H false mseed n2 s1).trace ++ (stream H false mseed n3 s2).trace ++
              (stream H false mseed n4 s3).trace := by
            rw [htr1, htr2, htr3, List.append_assoc, List.append_assoc]
          change (match st.value with | none => _ | some _ => _)
          rw [hst_val, hst_tr, hstart]
          refine ⟨StateOnlyMaskMaterial.mk v1 cols g pad context.mask_nonce, ?_⟩
          simp only [sampleCellsProgram, hlen_c]
          erw [heq1, heq2, heq3, heq4]
          simp [reads, answer, List.append_assoc, kPad, n2, n3, n4]

#print axioms buildMaskMaterial_eval_stream

end PTOP.R2L.Glue
