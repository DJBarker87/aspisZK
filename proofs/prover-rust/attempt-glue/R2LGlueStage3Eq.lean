import R2LGlueMaskStreamCore
import R2LEffectsGmSourceD
import PlatformWord

set_option autoImplicit false
set_option maxHeartbeats 800000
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
# Stage 3 Exact Read List & Outcome (`zeroFactorDProgram` → `HonestPrelude.stream true 4096`)

Proves that `zeroFactorDProgram` reads `[bindingFrame ctx, dSeed]` followed by
`HonestPrelude.stream H true dseed 4096 initial`, with exact read lists on both
`d`-exhaustion (`none`) and success (`some`, followed by pure `balanceZeroFactorD`).
-/

private theorem resultProgram_eq_nativeStep3 {α β : Type} (r : Result α)
    (k : α → Program Bytes State (Result β)) :
    resultProgram r k = nativeStep r k := by
  cases r <;> rfl

theorem sourceWordProgram_eq_sourceCursorWord {A : Type} (self : Profile21SourceExpander Hash)
    (next : U32 × Profile21SourceExpander Hash → Program Bytes State (Result A)) :
    sourceWordProgram self next = sourceCursorWord self next := by
  unfold sourceWordProgram sourceCursorWord
  split
  · refine (resultProgram_eq_nativeStep3 _ _).trans ?_
    exact congrArg _ (funext fun _ => congrArg _ (funext fun _ => resultProgram_eq_nativeStep3 _ _))
  · exact resultProgram_eq_nativeStep3 _ _

/-- One `sourceWordProgram` step advances `PVSim.Prelude.next H true seed s` while preserving
`SourceCursorAt`. -/
theorem sourceWord_eval {A : Type} (platform : I1.PlatformWord64)
    (H : Hash) (seed : State) (self : Profile21SourceExpander Hash) (s : Cursor)
    (hat : SourceCursorAt H seed self s)
    (next : U32 × Profile21SourceExpander Hash → Program Bytes State (Result A)) :
    let step := PVSim.Prelude.next H true seed s
    ∃ (w : U32) (st : Profile21SourceExpander Hash),
      (w &&& 2147483647#u32).val = step.1 ∧
      SourceCursorAt H seed st step.2.1 ∧
      eval H (sourceWordProgram self next) =
        let p := eval H (next (w, st))
        (reads H step.2.2 ++ p.1, p.2) := by
  rw [sourceWordProgram_eq_sourceCursorWord]
  have hat0 := hat
  rcases hat with ⟨hh, hsd, hc, hb, hwv, hbound⟩
  by_cases refresh : s.word = 8
  · have hw : self.word = 8#usize := UScalar.eq_of_val_eq (by rw [hwv, refresh]; rfl)
    rw [source_cursor_refresh platform self seed hsd hw]
    let blk := H (ExtraFrame.expand true seed self.counter.val).address
    let w := core.num.U32.from_le_bytes (cachedBytes (sourceState blk) 0)
    let st := { self with counter := core.num.U64.wrapping_add self.counter 1#u64,
                          block := sourceState blk, word := 1#usize }
    have hst : SourceCursorAt H seed st (PVSim.Prelude.next H true seed s).2.1 := by
      unfold PVSim.Prelude.next; rw [if_pos refresh]; dsimp only [st]
      have h1 := source_at_refresh H seed self s hat0 blk
      simpa only [hc, blk, answer] using h1
    refine ⟨w, st, ?_, hst, ?_⟩
    · unfold PVSim.Prelude.next; rw [if_pos refresh]; dsimp only
      simpa only [w, blk, hc, answer] using cached_candidate blk 0 (by omega)
    · unfold PVSim.Prelude.next; rw [if_pos refresh]; dsimp only
      simp only [eval, reads, answer, hc, blk, w, st, List.map_cons, List.map_nil, List.cons_append,
        List.nil_append]
  · have hw : self.word.val < 8 := by omega
    rw [source_cursor_cached platform self hw]
    let w := core.num.U32.from_le_bytes (cachedBytes self.block self.word.val)
    let st := { self with word := Usize.wrapping_add self.word 1#usize }
    have hst : SourceCursorAt H seed st (PVSim.Prelude.next H true seed s).2.1 := by
      unfold PVSim.Prelude.next; rw [if_neg refresh]; dsimp only
      exact source_at_cached H seed self s hat0 (by omega)
    refine ⟨w, st, ?_, hst, ?_⟩
    · unfold PVSim.Prelude.next; rw [if_neg refresh]; dsimp only [w]
      rw [hb, hwv]; exact cached_candidate s.block s.word (by omega)
    · unfold PVSim.Prelude.next; rw [if_neg refresh]; dsimp only [w, st]
      simp only [reads, List.map_nil, List.nil_append]

/-- `rejectSourceProgram k` advances `HonestPrelude.sample H true seed k s`. -/
theorem rejectSource_eval {A : Type} (platform : I1.PlatformWord64)
    (H : Hash) (seed : State) :
    ∀ k (self : Profile21SourceExpander Hash) (s : Cursor),
      SourceCursorAt H seed self s →
      ∀ (next : (core.result.Result aspis_core.field.M31 StateOnlyMaskBuildError) ×
          Profile21SourceExpander Hash → Program Bytes State (Result A)),
        let smp := sample H true seed k s
        ∃ st : Profile21SourceExpander Hash, SourceCursorAt H seed st smp.cursor ∧
          eval H (rejectSourceProgram k self next) =
            let r := match smp.value with
              | none => .Err .MaskSampleExhausted
              | some v => .Ok (m31Of v)
            let p := eval H (next (r, st))
            (reads H smp.trace ++ p.1, p.2) := by
  intro k
  induction k with
  | zero =>
    intro self s hat next
    exact ⟨self, hat, by simp [rejectSourceProgram, sample, reads]⟩
  | succ m ih =>
    intro self s hat next
    dsimp only [rejectSourceProgram, sample]
    obtain ⟨w, st1, hwv, hat1, heq1⟩ := @sourceWord_eval A platform H seed self s hat _
    dsimp only at hwv hat1 heq1
    have hacc : (w &&& 2147483647#u32 < aspis_core.field.P) ↔
        (PVSim.Prelude.next H true seed s).1 < modulus := by
      rw [← hwv]; simp only [UScalar.lt_equiv, aspis_core.field.P, modulus]; rfl
    by_cases hlt : (PVSim.Prelude.next H true seed s).1 < modulus
    · have hlt' : w &&& 2147483647#u32 < aspis_core.field.P := hacc.mpr hlt
      have hm31 : w &&& 2147483647#u32 = m31Of (PVSim.Prelude.next H true seed s).1 := by
        apply UScalar.eq_of_val_eq
        change (w &&& 2147483647#u32).val = (BitVec.ofNat 32 (PVSim.Prelude.next H true seed s).1).toNat
        rw [BitVec.toNat_ofNat, ← hwv]
        exact (Nat.mod_eq_of_lt (w &&& 2147483647#u32).bv.isLt).symm
      refine ⟨st1, by rw [if_pos hlt]; exact hat1, ?_⟩
      rw [if_pos hlt]
      dsimp only
      rw [heq1, if_pos hlt', hm31]
    · have hlt' : ¬ (w &&& 2147483647#u32 < aspis_core.field.P) := fun h => hlt (hacc.mp h)
      obtain ⟨stF, hatF, heqF⟩ := ih st1 (PVSim.Prelude.next H true seed s).2.1 hat1 next
      refine ⟨stF, by rw [if_neg hlt]; exact hatF, ?_⟩
      rw [if_neg hlt]
      dsimp only
      rw [heq1, if_neg hlt', heqF]
      simp [reads, List.append_assoc]

/-- One `sourceQM31Program` call consumes `4` M31 samples from `HonestPrelude.stream H true seed 4 s`. -/
theorem sourceQM31_eval {A : Type} (platform : I1.PlatformWord64)
    (H : Hash) (seed : State) (self : Profile21SourceExpander Hash) (s : Cursor)
    (hat : SourceCursorAt H seed self s)
    (next : (core.result.Result aspis_core.field.QM31 StateOnlyMaskBuildError) ×
      Profile21SourceExpander Hash → Program Bytes State (Result A)) :
    let st := stream H true seed 4 s
    match st.value with
    | none =>
      ∃ exp', SourceCursorAt H seed exp' st.cursor ∧
        eval H (sourceQM31Program self next) =
          let p := eval H (next (.Err .MaskSampleExhausted, exp'))
          (reads H st.trace ++ p.1, p.2)
    | some _ =>
      ∃ (q : aspis_core.field.QM31) (exp' : Profile21SourceExpander Hash),
        SourceCursorAt H seed exp' st.cursor ∧
        eval H (sourceQM31Program self next) =
          let p := eval H (next (.Ok q, exp'))
          (reads H st.trace ++ p.1, p.2) := by
  dsimp only [sourceQM31Program, stream]
  obtain ⟨e1, ha1, h1⟩ := @rejectSource_eval A platform H seed 16 self s hat _
  cases hv1 : (sample H true seed 16 s).value with
  | none =>
    rw [hv1] at h1
    exact ⟨e1, ha1, h1⟩
  | some a =>
    rw [hv1] at h1
    dsimp only at h1 ⊢
    obtain ⟨e2, ha2, h2⟩ := @rejectSource_eval A platform H seed 16 e1 _ ha1 _
    cases hv2 : (sample H true seed 16 _).value with
    | none =>
      rw [hv2] at h2
      exact ⟨e2, ha2, by rw [h1, h2]; simp [reads, List.append_assoc]⟩
    | some b =>
      rw [hv2] at h2
      dsimp only at h2 ⊢
      obtain ⟨e3, ha3, h3⟩ := @rejectSource_eval A platform H seed 16 e2 _ ha2 _
      cases hv3 : (sample H true seed 16 _).value with
      | none =>
        rw [hv3] at h3
        exact ⟨e3, ha3, by rw [h1, h2, h3]; simp [reads, List.append_assoc]⟩
      | some c =>
        rw [hv3] at h3
        dsimp only at h3 ⊢
        obtain ⟨e4, ha4, h4⟩ := @rejectSource_eval A platform H seed 16 e3 _ ha3 _
        cases hv4 : (sample H true seed 16 _).value with
        | none =>
          rw [hv4] at h4
          exact ⟨e4, ha4, by rw [h1, h2, h3, h4]; simp [reads, List.append_assoc]⟩
        | some d =>
          rw [hv4] at h4
          refine ⟨{ c0 := { a := m31Of a, b := m31Of b }, c1 := { a := m31Of c, b := m31Of d } },
            e4, ha4, ?_⟩
          rw [h1, h2, h3, h4]; simp [reads, List.append_assoc]

private theorem vec_push_ok3 {α : Type} (_platform : I1.PlatformWord64)
    (v : alloc.vec.Vec α) (x : α) (hlen : v.val.length < 100000) :
    ∃ v', alloc.vec.Vec.push v x = ok v' ∧ v'.val.length = v.val.length + 1 := by
  have hle : v.val.length + 1 ≤ Usize.max :=
    PlatformWord.le_usize_max_of_lt_2_32 (by omega)
  unfold alloc.vec.Vec.push
  simp only [hle, decide_true, Bool.or_true, ↓reduceDIte]
  exact ⟨_, rfl, by simp⟩

/-- `sampleValuesProgram n` consumes `4 * n` M31 samples from `HonestPrelude.stream H true seed (4 * n) s`. -/
theorem sampleValues_eval {A : Type} (platform : I1.PlatformWord64)
    (H : Hash) (seed : State) :
    ∀ n (self : Profile21SourceExpander Hash) (s : Cursor),
      SourceCursorAt H seed self s →
      ∀ (values : alloc.vec.Vec aspis_core.field.QM31), values.val.length + n < 100000 →
      ∀ (next : (core.result.Result Unit StateOnlyMaskBuildError) ×
          Profile21SourceExpander Hash × alloc.vec.Vec aspis_core.field.QM31 →
          Program Bytes State (Result A)),
        let st := stream H true seed (4 * n) s
        match st.value with
        | none =>
          ∃ exp' v', SourceCursorAt H seed exp' st.cursor ∧
            eval H (sampleValuesProgram n self values next) =
              let p := eval H (next (.Err .MaskSampleExhausted, exp', v'))
              (reads H st.trace ++ p.1, p.2)
        | some _ =>
          ∃ exp' v', SourceCursorAt H seed exp' st.cursor ∧
            v'.val.length = values.val.length + n ∧
            eval H (sampleValuesProgram n self values next) =
              let p := eval H (next (.Ok (), exp', v'))
              (reads H st.trace ++ p.1, p.2) := by
  intro n
  induction n with
  | zero =>
    intro self s hat values _ next
    exact ⟨self, values, hat, by simp, by simp [sampleValuesProgram, stream, reads]⟩
  | succ m ih =>
    intro self s hat values hlen next
    have h4 : 4 * (m + 1) = 4 + 4 * m := by omega
    have hadd := stream_add H true seed 4 (4 * m) s
    rw [← h4] at hadd; dsimp only at hadd
    have hm := @sourceQM31_eval A platform H seed self s hat (fun pair =>
      match pair.1 with
      | .Err e => next (.Err e, pair.2, values)
      | .Ok value =>
        resultProgram (alloc.vec.Vec.push values value) fun appended =>
          sampleValuesProgram m pair.2 appended next)
    dsimp only at hm
    dsimp only [sampleValuesProgram]
    cases hst4 : (stream H true seed 4 s).value with
    | none =>
      rw [hst4] at hadd hm
      rw [hadd, hst4]
      obtain ⟨e1, ha1, heq1⟩ := hm
      exact ⟨e1, values, ha1, heq1⟩
    | some xs =>
      rw [hst4] at hadd hm
      rcases hadd with ⟨htr, hval, hcur⟩
      obtain ⟨q, e1, ha1, hq⟩ := hm
      obtain ⟨v1, hpush, hlen1⟩ := vec_push_ok3 platform values q (by omega)
      have hrec := ih e1 (stream H true seed 4 s).cursor ha1 v1 (by omega) next
      dsimp only at hrec
      cases hstR : (stream H true seed (4 * m) (stream H true seed 4 s).cursor).value with
      | none =>
        rw [hstR] at hrec hval
        simp only [Option.map_none] at hval
        rw [hval]
        obtain ⟨e', v', ha', heq⟩ := hrec
        refine ⟨e', v', by rw [hcur]; exact ha', ?_⟩
        erw [hq]; simp only [hpush, result_program_ok]
        rw [heq, htr]; simp [reads, List.append_assoc]
      | some ys =>
        rw [hstR] at hrec hval
        simp only [Option.map_some] at hval
        rw [hval]
        obtain ⟨e', v', ha', hlv', heq⟩ := hrec
        refine ⟨e', v', by rw [hcur]; exact ha', by omega, ?_⟩
        erw [hq]; simp only [hpush, result_program_ok]
        rw [heq, htr]; simp [reads, List.append_assoc]

/-- Exact Stage 3 (`zeroFactorDProgram`) evaluation at `n = 4096` M31 samples (`1024` QM31s):
- Exhaustion (`ds.value = none`): reads `reads H ([af, df] ++ ds.trace)`, returns `.Err .MaskSampleExhausted`.
- Success (`ds.value = some _`): reads `reads H ([af, df] ++ ds.trace)`, returns `balanceZeroFactorD masks sampled`
  with `sampled.val.length = 1024`. -/
theorem zeroFactorDProgram_4096_eq (platform : I1.PlatformWord64)
    (H : Hash) (ctx : Context) (root : State)
    (reserved : ReservedStateOnlyAttemptSecrets) (masks : Aeneas.Std.Array U16 64#usize)
    (hval : ReservedStateOnlyAttemptSecrets.validate_pool_v1_context reserved
      (timedSourceContext (sourceState ctx.digest) (sourceState ctx.nonce)) = ok (.Ok ()))
    (hbind : reserved.precommit_binding = sourceState ctx.binding)
    (hsrc : zeroize.Zeroizing.Insts.CoreConvertAsRef.as_ref
      (Aeneas.Std.Array.Insts.CoreConvertAsRefSlice U8 32#usize)
      (ProverAspis.Array.Insts.ZeroizeZeroize 32#usize
        (zeroize.Zeroize.Blanket U8.Insts.ZeroizeDefaultIsZeroes))
      reserved.source_mask_seed =
      ok (Aeneas.Std.Array.to_slice (sourceState (answer H (sourceFrame ctx root)))))
    (exp0 : Profile21SourceExpander Hash)
    (hnew : Profile21SourceExpander.new oracleDigest H
      (sourceState (answer H (.dSeed (answer H (bindingFrame ctx)) (answer H (sourceFrame ctx root))))) =
      ok exp0)
    (hderef : zeroize.Zeroizing.Insts.CoreOpsDerefDeref.deref
      (ProverAspis.Array.Insts.ZeroizeZeroize 32#usize
        (zeroize.Zeroize.Blanket U8.Insts.ZeroizeDefaultIsZeroes)) exp0.seed =
      ok (sourceState (answer H (.dSeed (answer H (bindingFrame ctx)) (answer H (sourceFrame ctx root)))))) :
    let af := bindingFrame ctx
    let df := ExtraFrame.dSeed (answer H af) (answer H (sourceFrame ctx root))
    let ds := stream H true (answer H df) 4096 initial
    let ev := eval H (zeroFactorDProgram H reserved
      (timedSourceContext (sourceState ctx.digest) (sourceState ctx.nonce))
      PINNED_POOL_V1_PAIR_FOREST_HIDING_LAYOUT_FACTOR_FINGERPRINT_V1 masks
      (fun out => .done (ok out)))
    (ds.value = none → ev = (reads H ([af, df] ++ ds.trace), ok (.Err .MaskSampleExhausted))) ∧
    ((∃ xs, ds.value = some xs) →
      ∃ sampled : alloc.vec.Vec aspis_core.field.QM31,
        sampled.val.length = 1024 ∧
        ev = (reads H ([af, df] ++ ds.trace), balanceZeroFactorD masks sampled)) := by
  intro af df ds ev
  have hat0 : SourceCursorAt H (answer H df) exp0 initial :=
    source_initial_at H (answer H df) exp0 hnew hderef
  have hfp : ((timedSourceContext (sourceState ctx.digest) (sourceState ctx.nonce)).layout_factor_fingerprint !=
      PINNED_POOL_V1_PAIR_FOREST_HIDING_LAYOUT_FACTOR_FINGERPRINT_V1) = false := by
    simp [timedSourceContext]
  have hstart : ev =
      let p := eval H (sampleValuesProgram 1024 exp0
        (alloc.vec.Vec.with_capacity aspis_core.field.QM31 1024#usize) fun sres =>
        match sres.1 with
        | .Err e => .done (ok (.Err e))
        | .Ok _ => resultProgram (balanceZeroFactorD masks sres.2.2) (fun out => .done (ok out)))
      (reads H [af, df] ++ p.1, p.2) := by
    dsimp only [ev]
    unfold zeroFactorDProgram
    rw [hval, result_program_ok]
    simp only [hfp, Bool.false_eq_true, ↓reduceIte, hbind]
    rw [private_binding_model_program ctx.binding ctx.digest ctx.nonce]
    simp only [eval, hsrc, result_program_ok]
    have hdf_addr : digestAddress (Gm.dSeedParts (sourceState (answer H af))
        (Aeneas.Std.Array.to_slice (sourceState (answer H (sourceFrame ctx root))))) = df.address :=
      source_d_seed_address (answer H af) (answer H (sourceFrame ctx root))
    have hbind_eq : H (ExtraFrame.attemptBinding ctx.binding ctx.digest ctx.nonce).address = answer H af := rfl
    rw [hbind_eq, hdf_addr]
    have hd_eq : H df.address = answer H df := rfl
    have hev_ask : eval H (.ask df.address fun dseed =>
        resultProgram (Profile21SourceExpander.new oracleDigest H (sourceState dseed)) fun expander =>
          sampleValuesProgram 1024 expander
            (alloc.vec.Vec.with_capacity aspis_core.field.QM31 1024#usize) fun sres =>
            match sres.1 with
            | .Err e => .done (ok (.Err e))
            | .Ok _ => resultProgram (balanceZeroFactorD masks sres.2.2) (fun out => .done (ok out))) =
        let p := eval H (sampleValuesProgram 1024 exp0
          (alloc.vec.Vec.with_capacity aspis_core.field.QM31 1024#usize) fun sres =>
          match sres.1 with
          | .Err e => .done (ok (.Err e))
          | .Ok _ => resultProgram (balanceZeroFactorD masks sres.2.2) (fun out => .done (ok out)))
        ((df.address, answer H df) :: p.1, p.2) := by
      conv_lhs => unfold eval
      dsimp only; rw [hd_eq, hnew, result_program_ok]
    exact congrArg (fun p => ((af.address, answer H af) :: p.1, p.2)) hev_ask
  have hsv := @sampleValues_eval (core.result.Result (alloc.vec.Vec aspis_core.field.QM31) StateOnlyMaskBuildError)
    platform H (answer H df) 1024 exp0 initial hat0
    (alloc.vec.Vec.with_capacity aspis_core.field.QM31 1024#usize)
    (by simp [alloc.vec.Vec.with_capacity])
    (fun sres =>
      match sres.1 with
      | .Err e => .done (ok (.Err e))
      | .Ok _ => resultProgram (balanceZeroFactorD masks sres.2.2) (fun out => .done (ok out)))
  dsimp only at hsv
  constructor
  · intro hnone
    dsimp only [ds] at hnone ⊢
    rw [show (4 * 1024 : Nat) = 4096 from rfl] at hsv
    rw [hnone] at hsv
    obtain ⟨_, _, _, heq⟩ := hsv
    rw [hstart, heq]
    simp only [eval, reads, List.map_cons, List.map_append, List.map_nil, List.cons_append,
      List.nil_append, List.append_nil]
  · rintro ⟨xs, hsome⟩
    dsimp only [ds] at hsome ⊢
    rw [show (4 * 1024 : Nat) = 4096 from rfl] at hsv
    rw [hsome] at hsv
    obtain ⟨_, sampled, _, hlen, heq⟩ := hsv
    simp only [alloc.vec.Vec.with_capacity, List.length_nil, Nat.zero_add] at hlen
    refine ⟨sampled, hlen, ?_⟩
    rw [hstart, heq]
    have hres : eval H (resultProgram (balanceZeroFactorD masks sampled) (fun out => .done (ok out))) =
        ([], balanceZeroFactorD masks sampled) := by
      rcases ledger_result_cases (balanceZeroFactorD masks sampled) with ⟨v, hv⟩ | ⟨e, he⟩ | hd
      · rw [hv, result_program_ok]; rfl
      · rw [he]; simp [resultProgram, eval]
      · rw [hd]; simp [resultProgram, eval]
    rw [hres]
    simp only [reads, List.map_cons, List.map_append, List.map_nil, List.cons_append,
      List.nil_append, List.append_nil]

#print axioms zeroFactorDProgram_4096_eq

end PTOP.R2L.Glue
