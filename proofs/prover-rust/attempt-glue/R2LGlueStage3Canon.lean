import R2LGlueStage14Values
import PlatformWord

set_option autoImplicit false
set_option maxHeartbeats 800000
set_option maxRecDepth 2048
set_option backward.isDefEq.respectTransparency false

noncomputable section
namespace PTOP.R2L.Glue
open Aeneas Aeneas.Std Result ProverAspis PVQM31
open PVSim.Causal PVSim.Prelude
open PTOP.AspisPrivacyCertificate50P
open AspisV8R19.DuplexFrames AspisV8R19.SourceDuplexStep
open AspisV8R19.MemoizedProgramLaw AspisV8R19.OracleProgramOps
open aspis_core.state_only_hiding aspis_prover.state_only_hiding aspis_prover.state_only_entropy
open aspis_statement.pool_v1.pair_forest_hiding
open PTOP.R2L PTOP.R2L.Gm PTOP.R2L.Material

/-!
# Stage 3 Canonicality (`hd_sampled_canon` Discharged) & Active Row Bit-Match

1. `sample_value_lt_modulus` & `canonM31_m31Of`: every sample from `PVSim.Prelude.sample` is `< modulus`.
2. `zeroFactorDProgram_4096_canon`: discharges `hd_sampled_canon` completely.
3. `forest_copy_active_rows_match_pinned`: proves `active.val[r]! = Nat.testBit COPY_ACTIVE_ROW_MASKS ...`.
-/

theorem sample_value_lt_modulus (H : Hash) (source : Bool) (seed : State) :
    ∀ k s v, (sample H source seed k s).value = some v → v < modulus
  | 0, _, _, h => by simp [sample] at h
  | m + 1, s, v, h => by
    dsimp only [sample] at h
    split_ifs at h with hlt
    · cases h; exact hlt
    · exact sample_value_lt_modulus H source seed m _ v h

theorem canonM31_m31Of {v : Nat} (hv : v < modulus) : CanonM31 (m31Of v) := by
  unfold CanonM31 m31Of pM31
  change (BitVec.ofNat 32 v).toNat < 2147483647
  rw [BitVec.toNat_ofNat]
  have hv' : v < 2147483647 := hv
  rw [Nat.mod_eq_of_lt (by omega : v < 2 ^ 32)]
  exact hv'

theorem vec_push_ok_val {α : Type} (_platform : I1.PlatformWord64)
    (v : alloc.vec.Vec α) (x : α) (hlen : v.val.length < 100000) :
    ∃ v', alloc.vec.Vec.push v x = ok v' ∧ v'.val = v.val ++ [x] := by
  have hle : v.val.length + 1 ≤ Usize.max :=
    PlatformWord.le_usize_max_of_lt_2_32 (by omega)
  unfold alloc.vec.Vec.push
  simp only [hle, decide_true, Bool.or_true, ↓reduceDIte]
  exact ⟨_, rfl, by simp⟩

theorem sourceQM31_eval_canon {A : Type} (platform : I1.PlatformWord64)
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
        CanonQM31 q ∧
        SourceCursorAt H seed exp' st.cursor ∧
        eval H (sourceQM31Program self next) =
          let p := eval H (next (.Ok q, exp'))
          (reads H st.trace ++ p.1, p.2) := by
  dsimp only [sourceQM31Program, stream]
  obtain ⟨e1, ha1, h1⟩ := @rejectSource_eval A platform H seed 16 self s hat _
  cases hv1 : (sample H true seed 16 s).value with
  | none => rw [hv1] at h1; exact ⟨e1, ha1, h1⟩
  | some a =>
    rw [hv1] at h1; dsimp only at h1 ⊢
    obtain ⟨e2, ha2, h2⟩ := @rejectSource_eval A platform H seed 16 e1 _ ha1 _
    cases hv2 : (sample H true seed 16 _).value with
    | none => rw [hv2] at h2; exact ⟨e2, ha2, by rw [h1, h2]; simp [reads, List.append_assoc]⟩
    | some b =>
      rw [hv2] at h2; dsimp only at h2 ⊢
      obtain ⟨e3, ha3, h3⟩ := @rejectSource_eval A platform H seed 16 e2 _ ha2 _
      cases hv3 : (sample H true seed 16 _).value with
      | none => rw [hv3] at h3; exact ⟨e3, ha3, by rw [h1, h2, h3]; simp [reads, List.append_assoc]⟩
      | some c =>
        rw [hv3] at h3; dsimp only at h3 ⊢
        obtain ⟨e4, ha4, h4⟩ := @rejectSource_eval A platform H seed 16 e3 _ ha3 _
        cases hv4 : (sample H true seed 16 _).value with
        | none => rw [hv4] at h4; exact ⟨e4, ha4, by rw [h1, h2, h3, h4]; simp [reads, List.append_assoc]⟩
        | some d =>
          rw [hv4] at h4; dsimp only at h4 ⊢
          have ha_c := canonM31_m31Of (sample_value_lt_modulus H true seed 16 _ a hv1)
          have hb_c := canonM31_m31Of (sample_value_lt_modulus H true seed 16 _ b hv2)
          have hc_c := canonM31_m31Of (sample_value_lt_modulus H true seed 16 _ c hv3)
          have hd_c := canonM31_m31Of (sample_value_lt_modulus H true seed 16 _ d hv4)
          refine ⟨⟨⟨m31Of a, m31Of b⟩, ⟨m31Of c, m31Of d⟩⟩, e4, ⟨ha_c, hb_c, hc_c, hd_c⟩, ha4, ?_⟩
          rw [h1, h2, h3, h4]; simp [reads, List.append_assoc]

theorem sampleValues_eval_canon {A : Type} (platform : I1.PlatformWord64)
    (H : Hash) (seed : State) :
    ∀ n (self : Profile21SourceExpander Hash) (s : Cursor),
      SourceCursorAt H seed self s →
      ∀ (values : alloc.vec.Vec aspis_core.field.QM31),
        values.val.length + n < 100000 →
        (∀ q ∈ values.val, CanonQM31 q) →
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
            (∀ q ∈ v'.val, CanonQM31 q) ∧
            eval H (sampleValuesProgram n self values next) =
              let p := eval H (next (.Ok (), exp', v'))
              (reads H st.trace ++ p.1, p.2) := by
  intro n
  induction n with
  | zero =>
    intro self s hat values _ hcan next
    exact ⟨self, values, hat, by simp, hcan, by simp [sampleValuesProgram, stream, reads]⟩
  | succ m ih =>
    intro self s hat values hlen hcan next
    have h4 : 4 * (m + 1) = 4 + 4 * m := by omega
    have hadd := stream_add H true seed 4 (4 * m) s
    rw [← h4] at hadd; dsimp only at hadd
    have hm := @sourceQM31_eval_canon A platform H seed self s hat (fun pair =>
      match pair.1 with
      | .Err e => next (.Err e, pair.2, values)
      | .Ok value =>
        resultProgram (alloc.vec.Vec.push values value) fun appended =>
          sampleValuesProgram m pair.2 appended next)
    dsimp only at hm
    dsimp only [sampleValuesProgram]
    cases hst4 : (stream H true seed 4 s).value with
    | none =>
      rw [hst4] at hadd hm; rw [hadd, hst4]
      obtain ⟨e1, ha1, heq1⟩ := hm
      exact ⟨e1, values, ha1, heq1⟩
    | some xs =>
      rw [hst4] at hadd hm
      rcases hadd with ⟨htr, hval, hcur⟩
      obtain ⟨q, e1, hqc, ha1, hq⟩ := hm
      obtain ⟨v1, hpush, hv1_val⟩ := vec_push_ok_val platform values q (by omega)
      have hlen1 : v1.val.length = values.val.length + 1 := by rw [hv1_val]; simp
      have hcan1 : ∀ x ∈ v1.val, CanonQM31 x := by
        intro x hx; rw [hv1_val, List.mem_append, List.mem_singleton] at hx
        rcases hx with hx | rfl
        · exact hcan x hx
        · exact hqc
      have hrec := ih e1 (stream H true seed 4 s).cursor ha1 v1 (by omega) hcan1 next
      dsimp only at hrec
      cases hstR : (stream H true seed (4 * m) (stream H true seed 4 s).cursor).value with
      | none =>
        rw [hstR] at hrec hval; simp only [Option.map_none] at hval; rw [hval]
        obtain ⟨e', v', ha', heq⟩ := hrec
        refine ⟨e', v', by rw [hcur]; exact ha', ?_⟩
        erw [hq]; simp only [hpush, result_program_ok]
        rw [heq, htr]; simp [reads, List.append_assoc]
      | some ys =>
        rw [hstR] at hrec hval; simp only [Option.map_some] at hval; rw [hval]
        obtain ⟨e', v', ha', hlv', hcv', heq⟩ := hrec
        refine ⟨e', v', by rw [hcur]; exact ha', by omega, hcv', ?_⟩
        erw [hq]; simp only [hpush, result_program_ok]
        rw [heq, htr]; simp [reads, List.append_assoc]

/-- Discharges `hd_sampled_canon` completely on every accepted Stage 3 run. -/
theorem zeroFactorDProgram_4096_canon (platform : I1.PlatformWord64)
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
      ok (sourceState (answer H (.dSeed (answer H (bindingFrame ctx)) (answer H (sourceFrame ctx root))))))
    (ds : List Nat)
    (hds : (stream H true (answer H (.dSeed (answer H (bindingFrame ctx))
      (answer H (sourceFrame ctx root)))) 4096 initial).value = some ds) :
    let af := bindingFrame ctx
    let df := ExtraFrame.dSeed (answer H af) (answer H (sourceFrame ctx root))
    ∃ sampled : alloc.vec.Vec aspis_core.field.QM31,
      sampled.val.length = 1024 ∧
      (∀ q ∈ sampled.val, CanonQM31 q) ∧
      eval H (zeroFactorDProgram H reserved
        (timedSourceContext (sourceState ctx.digest) (sourceState ctx.nonce))
        PINNED_POOL_V1_PAIR_FOREST_HIDING_LAYOUT_FACTOR_FINGERPRINT_V1 masks
        (fun out => .done (ok out))) =
        (reads H ([af, df] ++ (stream H true (answer H df) 4096 initial).trace),
          balanceZeroFactorD masks sampled) := by
  intro af df
  have hat0 : SourceCursorAt H (answer H df) exp0 initial :=
    source_initial_at H (answer H df) exp0 hnew hderef
  have hfp : ((timedSourceContext (sourceState ctx.digest) (sourceState ctx.nonce)).layout_factor_fingerprint !=
      PINNED_POOL_V1_PAIR_FOREST_HIDING_LAYOUT_FACTOR_FINGERPRINT_V1) = false := by
    simp [timedSourceContext]
  have hstart : eval H (zeroFactorDProgram H reserved
      (timedSourceContext (sourceState ctx.digest) (sourceState ctx.nonce))
      PINNED_POOL_V1_PAIR_FOREST_HIDING_LAYOUT_FACTOR_FINGERPRINT_V1 masks
      (fun out => .done (ok out))) =
      let p := eval H (sampleValuesProgram 1024 exp0
        (alloc.vec.Vec.with_capacity aspis_core.field.QM31 1024#usize) fun sres =>
        match sres.1 with
        | .Err e => .done (ok (.Err e))
        | .Ok _ => resultProgram (balanceZeroFactorD masks sres.2.2) (fun out => .done (ok out)))
      (reads H [af, df] ++ p.1, p.2) := by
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
  have hsv := @sampleValues_eval_canon
    (core.result.Result (alloc.vec.Vec aspis_core.field.QM31) StateOnlyMaskBuildError)
    platform H (answer H df) 1024 exp0 initial hat0
    (alloc.vec.Vec.with_capacity aspis_core.field.QM31 1024#usize)
    (by simp [alloc.vec.Vec.with_capacity])
    (by simp [alloc.vec.Vec.with_capacity])
    (fun sres =>
      match sres.1 with
      | .Err e => .done (ok (.Err e))
      | .Ok _ => resultProgram (balanceZeroFactorD masks sres.2.2) (fun out => .done (ok out)))
  dsimp only at hsv
  rw [show (4 * 1024 : Nat) = 4096 from rfl] at hsv
  rw [hds] at hsv
  obtain ⟨_, sampled, _, hlen, hcan, heq⟩ := hsv
  simp only [alloc.vec.Vec.with_capacity, List.length_nil, Nat.zero_add] at hlen
  refine ⟨sampled, hlen, hcan, ?_⟩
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

private def setMaskBitM (arr : List Nat) (r : Nat) : List Nat :=
  arr.set (r / 16) (arr[r / 16]! ||| (1 <<< (r % 16)))

private def expectedMaskWordsM : List Nat :=
  forestActiveNatSet.foldl setMaskBitM (List.replicate 64 0)

private theorem copy_active_row_masks_val_eq_m :
    aspis_core.r0.opening.COPY_ACTIVE_ROW_MASKS.val.map (fun x => x.val) = expectedMaskWordsM := by
  unfold aspis_core.r0.opening.COPY_ACTIVE_ROW_MASKS
  decide

private theorem foldl_setMaskBitM_len (l : List Nat) (arr : List Nat) (hlen : arr.length = 64) :
    (l.foldl setMaskBitM arr).length = 64 := by
  induction l generalizing arr with
  | nil => exact hlen
  | cons x rest ih =>
    simp only [List.foldl_cons]
    exact ih (setMaskBitM arr x) (by simp [setMaskBitM, hlen])

private theorem foldl_setMaskBitM_bit (l : List Nat) (hlt : ∀ x ∈ l, x < 1024)
    (arr : List Nat) (hlen : arr.length = 64) (w b : Nat) (hw : w < 64) (hb : b < 16) :
    Nat.testBit ((l.foldl setMaskBitM arr)[w]!) b =
      (Nat.testBit (arr[w]!) b || decide (w * 16 + b ∈ l)) := by
  induction l generalizing arr with
  | nil => simp
  | cons x rest ih =>
    have hx : x < 1024 := hlt x (List.mem_cons_self ..)
    have hrest : ∀ y ∈ rest, y < 1024 := fun y hy => hlt y (List.mem_cons_of_mem _ hy)
    simp only [List.foldl_cons, List.mem_cons]
    rw [ih hrest (setMaskBitM arr x) (by simp [setMaskBitM, hlen])]
    have hstep : Nat.testBit ((setMaskBitM arr x)[w]!) b =
        (Nat.testBit (arr[w]!) b || decide (w * 16 + b = x)) := by
      unfold setMaskBitM
      by_cases hwx : x / 16 = w
      · have hget : (arr.set (x / 16) (arr[x / 16]! ||| (1 <<< (x % 16))))[w]! =
            arr[w]! ||| (1 <<< (x % 16)) := by
          rw [hwx, List.getElem!_eq_getElem?_getD, List.getElem?_set_self (by omega)]
          rfl
        rw [hget, Nat.testBit_or, Nat.testBit_shiftLeft]
        have ht1 : ∀ k, Nat.testBit 1 k = decide (k = 0) := fun k => by
          cases k with
          | zero => decide
          | succ m => exact Nat.testBit_lt_two_pow (by
              have : 2 ≤ 2 ^ (m + 1) := Nat.le_self_pow (by omega) 2; omega)
        rw [ht1]
        have hiff : w * 16 + b = x ↔ x % 16 = b := by omega
        by_cases hmb : x % 16 = b
        · simp [hiff.mpr hmb, hmb]
        · have hne : w * 16 + b ≠ x := fun h => hmb (hiff.mp h)
          by_cases hle : x % 16 ≤ b
          · have hnz : b - x % 16 ≠ 0 := by omega
            simp [hne, hle, hnz]
          · simp [hne, hle]
      · have hget : (arr.set (x / 16) (arr[x / 16]! ||| (1 <<< (x % 16))))[w]! = arr[w]! := by
          rw [List.getElem!_eq_getElem?_getD, List.getElem?_set_ne hwx,
            ← List.getElem!_eq_getElem?_getD]
        have hne : w * 16 + b ≠ x := fun h => hwx (by omega)
        rw [hget]; simp [hne]
    rw [hstep]
    by_cases hwx : w * 16 + b = x <;> simp [hwx]

theorem copy_active_row_masks_bit_iff_forestActiveNatSet (r : Nat) (hr : r < 1024) :
    Nat.testBit (aspis_core.r0.opening.COPY_ACTIVE_ROW_MASKS.val[r / 16]!).val (r % 16) =
      decide (r ∈ forestActiveNatSet) := by
  have hw64 : r / 16 < 64 := by omega
  have hb16 : r % 16 < 16 := by omega
  have hlenM : aspis_core.r0.opening.COPY_ACTIVE_ROW_MASKS.val.length = 64 := by
    have h := congrArg List.length copy_active_row_masks_val_eq_m
    rw [List.length_map] at h
    rw [h]; exact foldl_setMaskBitM_len forestActiveNatSet (List.replicate 64 0) (by simp)
  have hvalC : (aspis_core.r0.opening.COPY_ACTIVE_ROW_MASKS.val[r / 16]!).val =
      expectedMaskWordsM[r / 16]! := by
    have hmap := congrArg (fun l => l[r / 16]?) copy_active_row_masks_val_eq_m
    rw [List.getElem?_map, List.getElem?_eq_getElem (by omega : r / 16 < _), Option.map_some] at hmap
    rw [getElem!_pos _ (r / 16) (by omega)]
    rw [List.getElem!_eq_getElem?_getD, ← hmap]; rfl
  rw [hvalC]
  unfold expectedMaskWordsM
  rw [foldl_setMaskBitM_bit forestActiveNatSet forestActiveNatSet_lt
    (List.replicate 64 0) (by simp) (r / 16) (r % 16) hw64 hb16]
  have hrep : (List.replicate 64 0)[r / 16]! = 0 := by
    rw [List.getElem!_eq_getElem?_getD, List.getElem?_replicate]; simp [hw64]
  rw [hrep]
  have hdivmod : r / 16 * 16 + r % 16 = r := by omega
  rw [hdivmod]
  simp

private theorem walk_markRow_spec_m (_platform : I1.PlatformWord64)
    (rows : Slice U16) (hlt : ∀ y ∈ rows.val, y.val < 1024)
    (hrlen : rows.val.length < 100000) :
    ∀ n (active : Array Bool 1024#usize) (idx : Usize),
      idx.val + n = rows.val.length →
      ∃ activeF : Array Bool 1024#usize,
        walk (markRow rows) n active idx = ok activeF ∧
        (∀ r, r < 1024 →
          (activeF.val[r]! = true ↔
            active.val[r]! = true ∨
              ∃ (j : Nat) (hj : j < rows.val.length), idx.val ≤ j ∧ (rows.val[j]'hj).val = r)) := by
  intro n
  induction n with
  | zero =>
    intro active idx hidx
    refine ⟨active, rfl, ?_⟩
    intro r _; constructor
    · intro h; exact Or.inl h
    · rintro (h | ⟨j, hj, hj1, _⟩)
      · exact h
      · omega
  | succ m ih =>
    intro active idx hidx
    let rowU16 := rows.val[idx.val]'(by omega)
    have hrow_lt : rowU16.val < 1024 := hlt rowU16 (List.getElem_mem _)
    have hget : Slice.index_usize rows idx = ok rowU16 := by
      unfold Slice.index_usize
      rw [Slice.getElem?_Usize_eq, List.getElem?_eq_getElem (by omega)]
    let rowUsize : Usize := core.convert.num.FromUsizeU16.from rowU16
    have hrowUsize_val : rowUsize.val = rowU16.val := by
      change (BitVec.setWidth System.Platform.numBits rowU16.bv).toNat = rowU16.val
      rw [BitVec.toNat_setWidth]
      exact PlatformWord.mod_two_pow_numBits_of_lt_2_32 (by omega)
    have hupd : ∃ active1 : Array Bool 1024#usize,
        Aeneas.Std.Array.update active rowUsize true = ok active1 ∧
        (∀ r, r < 1024 →
          active1.val[r]! = if r = rowU16.val then true else active.val[r]!) := by
      have hlen_a : active.val.length = 1024 := by
        simp [show (1024#usize).val = 1024 from rfl]
      have hlt_a : rowUsize.val < active.val.length := by omega
      unfold Aeneas.Std.Array.update
      simp only [Array.getElem?_Usize_eq, List.getElem?_eq_getElem hlt_a]
      refine ⟨_, rfl, ?_⟩
      intro r hr
      by_cases hrr : r = rowU16.val
      · subst hrr
        simp only [↓reduceIte, Array.set_val_eq, Array.from_val, hrowUsize_val]
        rw [List.getElem!_eq_getElem?_getD, List.getElem?_set_self (by omega)]; rfl
      · simp only [hrr, ↓reduceIte, Array.set_val_eq, Array.from_val, hrowUsize_val]
        rw [List.getElem!_eq_getElem?_getD, List.getElem?_set_ne (by omega),
          ← List.getElem!_eq_getElem?_getD]
    obtain ⟨active1, hupd_ok, hupd_at⟩ := hupd
    have hstep : markRow rows active idx = ok active1 := by
      unfold markRow; rw [hget]; simp only [bind_ok]; exact hupd_ok
    have hidx1 : (Usize.wrapping_add idx 1#usize).val = idx.val + 1 :=
      PlatformWord.usize_wrapping_add_one idx (by omega)
    obtain ⟨activeF, hwalkF, hiffF⟩ := ih active1 (Usize.wrapping_add idx 1#usize) (by rw [hidx1]; omega)
    refine ⟨activeF, ?_, ?_⟩
    · simp only [walk, hstep, bind_ok]; exact hwalkF
    · intro r hr
      rw [hiffF r hr, hupd_at r hr]
      constructor
      · rintro (h | ⟨j, hj, hj1, hj3⟩)
        · by_cases hrr : r = rowU16.val
          · exact Or.inr ⟨idx.val, by omega, le_refl _, hrr.symm⟩
          · simp only [hrr, ↓reduceIte] at h; exact Or.inl h
        · exact Or.inr ⟨j, hj, by rw [hidx1] at hj1; omega, hj3⟩
      · rintro (h | ⟨j, hj, hj1, hj3⟩)
        · by_cases hrr : r = rowU16.val
          · left; simp only [hrr, ↓reduceIte]
          · left; simp only [hrr, ↓reduceIte, h]
        · by_cases hji : j = idx.val
          · subst hji; left; rw [← hj3]; split
            · rfl
            · contradiction
          · right; exact ⟨j, hj, by rw [hidx1]; omega, hj3⟩

theorem forest_copy_active_rows_match_pinned
    (platform : I1.PlatformWord64)
    (contents : I2.StdVecTryReserveExactContents)
    (reserve72 : I2.StdVecTryReserveExactRows72Success)
    (sortTotal : GlueSortUnstableU16Total)
    (sortPerm : GlueSortUnstableU16Perm)
    (dedupTotal : GlueVecDedupU16Total)
    (dedupMem : GlueVecDedupU16Mem) :
    ∃ active : Array Bool 1024#usize,
      pool_v1_pair_forest_copy_active_rows = ok (.Ok active) ∧
      active.val[0]! = false ∧
      first_inactive_row active = ok 0#usize ∧
      (∀ r < 1024, active.val[r]! = decide (r ∈ forestActiveNatSet)) ∧
      (∀ r < 1024, active.val[r]! =
        Nat.testBit (aspis_core.r0.opening.COPY_ACTIVE_ROW_MASKS.val[r / 16]!).val (r % 16)) := by
  obtain ⟨rows2, hrows2, hrows2_mem, hrows2_len⟩ :=
    pool_v1_pair_forest_copy_active_rows_v1_spec platform contents reserve72
      sortTotal sortPerm dedupTotal dedupMem
  have hrows2_lt : ∀ y ∈ rows2.val, y.val < 1024 := fun y hy =>
    forestActiveNatSet_lt y.val ((hrows2_mem y).mp hy)
  have hderef : (alloc.vec.Vec.deref rows2).val = rows2.val := by simp [alloc.vec.Vec.deref]
  have hderef_len : (Slice.len (alloc.vec.Vec.deref rows2)).val = rows2.val.length := by
    simp [Slice.len, hderef]
  obtain ⟨active, hwalk, hiff⟩ := walk_markRow_spec_m platform (alloc.vec.Vec.deref rows2)
    (by simpa [hderef] using hrows2_lt) (by simpa [hderef] using hrows2_len)
    (Slice.len (alloc.vec.Vec.deref rows2)).val (Array.repeat 1024#usize false) 0#usize
    (by rw [hderef_len, hderef]; exact Nat.zero_add _)
  have hact_eq : ∀ r < 1024, active.val[r]! = decide (r ∈ forestActiveNatSet) := by
    intro r hr
    have hrep0 : (Array.repeat 1024#usize false).val[r]! = false := by
      rw [Array.repeat_val, List.getElem!_eq_getElem?_getD, List.getElem?_replicate]
      have h1024 : (1024#usize).val = 1024 := rfl
      rw [h1024, if_pos hr]; rfl
    have hiff' : active.val[r]! = true ↔ r ∈ forestActiveNatSet := by
      rw [hiff r hr, hrep0]
      constructor
      · rintro (h | ⟨j, hj, _, hjr⟩)
        · cases h
        · rw [← hjr]
          have hmem : (alloc.vec.Vec.deref rows2).val[j]'hj ∈ rows2.val := by
            rw [← hderef]; exact List.getElem_mem _
          exact (hrows2_mem _).mp hmem
      · intro hrS
        right
        let y : U16 := ⟨BitVec.ofNat 16 r⟩
        have hyv : y.val = r := by
          change (BitVec.ofNat 16 r).toNat = r
          rw [BitVec.toNat_ofNat]; exact Nat.mod_eq_of_lt (by omega)
        have hy : y ∈ (alloc.vec.Vec.deref rows2).val := by
          rw [hderef]; exact (hrows2_mem y).mpr (by rw [hyv]; exact hrS)
        obtain ⟨j, hj, hyj⟩ := List.mem_iff_getElem.mp hy
        exact ⟨j, hj, Nat.zero_le _, by rw [hyj, hyv]⟩
    by_cases hmem : r ∈ forestActiveNatSet
    · rw [hiff'.mpr hmem, decide_eq_true hmem]
    · have hf : active.val[r]! = false :=
        Bool.eq_false_iff.mpr fun ht => hmem (hiff'.mp ht)
      rw [hf, decide_eq_false hmem]
  have h0 : active.val[0]! = false := by
    rw [hact_eq 0 (by omega), decide_eq_false forestActiveNatSet_no0]
  have hrun : pool_v1_pair_forest_copy_active_rows = ok (.Ok active) := by
    rw [Material.forest_active]
    unfold forestActive
    rw [hrows2]; simp only [bind_ok]; rw [hwalk]; simp only [bind_ok]
  refine ⟨active, hrun, h0, first_inactive_row_eq_zero platform active h0, hact_eq, ?_⟩
  intro r hr
  rw [hact_eq r hr, copy_active_row_masks_bit_iff_forestActiveNatSet r hr]

#print axioms sample_value_lt_modulus
#print axioms zeroFactorDProgram_4096_canon
#print axioms forest_copy_active_rows_match_pinned

end PTOP.R2L.Glue
