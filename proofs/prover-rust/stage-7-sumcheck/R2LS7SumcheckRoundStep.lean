import R2LS7PrefixPayloads
import R2LX8ActivePoleGuard
import PlatformWord

/-!
# Stage 7 Step 2a: Single Folded-Sumcheck Round Lockstep (`R2LS7SumcheckRoundStep`)

Proves the per-round lockstep between the emitted `ProverAspis` folded sumcheck round
(`folded_round_values`, `finish_round`, `finishRoundProgram`, `prove_folded_round`) at the
real `(pub, c, eta, dc)` capture and the model's `s57Arith4` / `roundPolynomial4` / `rowCode4`
for THIS run's concrete `enc` and sampled challenge `chal`:
- `r1_wire_record_ok_shape_s7`: exact `framed4` bytes and payload length for rows 15..26;
- `folded_round_values_real_of_const_s7` / `prove_folded_round_real_of_const_s7`: transfers
  `constComposeInst` round execution directly to `realComposeInst`;
- `s57Arith4_round_common_step`: ties `roundValues`, `interpolate`, `boundaryOk`, `encodeRound`
  (equal to `enc.val.map sourceByte` for THIS round's `enc`), `SemanticTranscript.semantic`,
  `semanticTranscriptSemanticProgram`, `Array.update`, and (when the extra-mask check passes)
  `FinishRoundHonest`, `finish_round`, `finishRoundProgram`, and `acceptedRound4`.
-/

set_option autoImplicit false
set_option maxHeartbeats 800000
set_option maxRecDepth 32768
set_option backward.isDefEq.respectTransparency false
set_option linter.unusedSimpArgs false

noncomputable section
namespace PTOP.R2L.S7

open Aeneas Aeneas.Std Result ProverAspis Polynomial
open AspisV8R19.DuplexFrames AspisV8R19.SourceDuplexStep
open AspisV8R19.MemoizedProgramLaw AspisV8R19.OracleProgramOps
open AspisRR (Public History)
open AspisRR.Repaired
open PVSim PVSim.Round23 PVSim.Round23.Provenance
open PVSim.Causal PVSim.Prelude PVSim.PreludeJoin PVSim.Semantic PVSim.ConsumerBridge
open PTOP.R2L PTOP.R2L.Gm PTOP.R2L.B3 PTOP.R2L.Stages PTOP.R2L.Facts PTOP.R2L.Glue PTOP.R2L.X8
open PTOP.R2L.S57

local instance : Inhabited aspis_core.field.QM31 := ⟨aspis_core.field.QM31.ZERO⟩
local instance : Inhabited aspis_core.field.wide_exact.WideExact :=
  ⟨aspis_core.field.wide_exact.WideExact.ZERO⟩

/-! ## 1. Canonical `QM31` Equality & General Stage-7 `r1_wire.record` Framing -/

theorem canon_qm31_eq_of_abs_eq {a b : aspis_core.field.QM31}
    (ca : PVQM31.CanonQM31 a) (cb : PVQM31.CanonQM31 b)
    (heq : PVQM31.absQM31 a = PVQM31.absQM31 b) : a = b := by
  have h0 := congrArg (fun z : Pin3Fold.QM31Exact => z.re.re.val) heq
  have h1 := congrArg (fun z : Pin3Fold.QM31Exact => z.re.im.val) heq
  have h2 := congrArg (fun z : Pin3Fold.QM31Exact => z.im.re.val) heq
  have h3 := congrArg (fun z : Pin3Fold.QM31Exact => z.im.im.val) heq
  simp only [PVQM31.absQM31, PVQM31.absCM31, PVQM31.absM31, ZMod.val_natCast,
    Nat.mod_eq_of_lt ca.1.1, Nat.mod_eq_of_lt ca.1.2,
    Nat.mod_eq_of_lt ca.2.1, Nat.mod_eq_of_lt ca.2.2,
    Nat.mod_eq_of_lt cb.1.1, Nat.mod_eq_of_lt cb.1.2,
    Nat.mod_eq_of_lt cb.2.1, Nat.mod_eq_of_lt cb.2.2] at h0 h1 h2 h3
  cases a with | mk ac0 ac1 =>
  cases b with | mk bc0 bc1 =>
  cases ac0 with | mk aa ab =>
  cases ac1 with | mk ac ad =>
  cases bc0 with | mk ba bb =>
  cases bc1 with | mk bc bd =>
  simp only [aspis_core.field.QM31.mk.injEq, aspis_core.field.CM31.mk.injEq] at h0 h1 h2 h3 ⊢
  exact ⟨⟨UScalar.eq_of_val_eq h0, UScalar.eq_of_val_eq h1⟩,
         ⟨UScalar.eq_of_val_eq h2, UScalar.eq_of_val_eq h3⟩⟩

theorem qm31_ne_canon_false_s7 {a b : aspis_core.field.QM31}
    (ca : PVQM31.CanonQM31 a) (cb : PVQM31.CanonQM31 b)
    (heq : PVQM31.absQM31 a = PVQM31.absQM31 b) :
    core.cmp.PartialEq.ne.trait_default aspis_core.field.QM31.Insts.CoreCmpPartialEqQM31 a b =
      ok false := by
  have heq' : Pin3Fold.absQM31 a = Pin3Fold.absQM31 b := heq
  unfold core.cmp.PartialEq.ne.trait_default
  change (do let r ← aspis_core.field.QM31.Insts.CoreCmpPartialEqQM31.eq a b; ok !r) = ok false
  rw [Pin3Fold.qm31_eq_canon_spec a b ca cb, decide_eq_true heq']
  simp only [bind_ok, Bool.not_true]

theorem u8_sumcheck_row_val_s7 (round : U32) (hr : round.val < 10) :
    (U8.wrapping_add 15#u8 (UScalar.cast .U8 round)).val = 15 + round.val := by
  have hc : (UScalar.cast .U8 round).val = round.val := by
    rw [UScalar.cast_val_eq]
    exact Nat.mod_eq_of_lt (by change round.val < 256; omega)
  have h15 : (15#u8).val = 15 := rfl
  have h256 : 2 ^ UScalarTy.U8.numBits = 256 := rfl
  rw [U8.wrapping_add_val_eq, h15, hc, UScalar.size_def, h256]
  omega

theorem row_shape_sumcheck_s7 (round : U32) (hr : round.val < 10) :
    r1_wire.row_shape (U8.wrapping_add 15#u8 (UScalar.cast .U8 round)) =
      ok (some (2#u8, 896#usize)) := by
  have hrv := u8_sumcheck_row_val_s7 round hr
  set r := U8.wrapping_add 15#u8 (UScalar.cast .U8 round)
  have hmul : Usize.wrapping_mul 28#usize 32#usize = 896#usize := by
    apply UScalar.eq_of_val_eq
    have h28 : (28#usize).val = 28 := rfl
    have h32 : (32#usize).val = 32 := rfl
    have h896 : (896#usize).val = 896 := rfl
    rw [Pin3Fold.usize_wrapping_mul_val 28#usize 32#usize (by rw [h28, h32]; omega), h28, h32, h896]
  have hcases : r = 15#u8 ∨ r = 16#u8 ∨ r = 17#u8 ∨ r = 18#u8 ∨ r = 19#u8 ∨
      r = 20#u8 ∨ r = 21#u8 ∨ r = 22#u8 ∨ r = 23#u8 ∨ r = 24#u8 := by
    have hv : r.val = 15 ∨ r.val = 16 ∨ r.val = 17 ∨ r.val = 18 ∨ r.val = 19 ∨
        r.val = 20 ∨ r.val = 21 ∨ r.val = 22 ∨ r.val = 23 ∨ r.val = 24 := by omega
    rcases hv with h | h | h | h | h | h | h | h | h | h <;>
      [left; (right; left); (right; right; left); (right; right; right; left);
       (right; right; right; right; left); (right; right; right; right; right; left);
       (right; right; right; right; right; right; left);
       (right; right; right; right; right; right; right; left);
       (right; right; right; right; right; right; right; right; left);
       (right; right; right; right; right; right; right; right; right)] <;>
      exact UScalar.eq_of_val_eq h
  change r1_wire.row_shape r = ok (some (2#u8, 896#usize))
  rcases hcases with h | h | h | h | h | h | h | h | h | h <;>
    (rw [h]; unfold r1_wire.row_shape; split <;>
     first | contradiction | (split_ifs <;> first | (simp only [hmul, lift, bind_ok]) | (exfalso; revert ‹_›; decide)))

theorem row_shape_25_s7 (_platform : I1.PlatformWord64) :
    r1_wire.row_shape 25#u8 = ok (some (4#u8, 3712#usize)) := by
  have h3v : (3#usize).val = 3 := rfl
  have h29v : (29#usize).val = 29 := rfl
  have h87v : (87#usize).val = 87 := rfl
  have h116v : (116#usize).val = 116 := rfl
  have h32v : (32#usize).val = 32 := rfl
  have h3712v : (3712#usize).val = 3712 := rfl
  have hmax : 2 ^ 32 - 1 ≤ Usize.max := PlatformWord.usize_max_ge
  have hmax87 : (3#usize).val * (29#usize).val ≤ Usize.max := by
    rw [h3v, h29v]; omega
  have hclaims : r1_wire.CLAIMS = ok 87#usize := by
    unfold r1_wire.CLAIMS r1_wire.POINTS r1_wire.LANES
    obtain ⟨q, hq, hv⟩ := I2.spec_to_ok29 (Usize.mul_spec (x := 3#usize) (y := 29#usize) hmax87)
    rw [hq]
    exact congrArg ok (UScalar.eq_of_val_eq (by rw [hv, h3v, h29v, h87v]))
  have hlanes : r1_wire.LANES = 29#usize := by unfold r1_wire.LANES; rfl
  have hadd : Usize.wrapping_add 87#usize 29#usize = 116#usize := by
    apply UScalar.eq_of_val_eq
    rw [Pin3Fold.usize_wrapping_add_val 87#usize 29#usize (by rw [h87v, h29v]; omega), h87v, h29v, h116v]
  have hmul : Usize.wrapping_mul 116#usize 32#usize = 3712#usize := by
    apply UScalar.eq_of_val_eq
    rw [Pin3Fold.usize_wrapping_mul_val 116#usize 32#usize (by rw [h116v, h32v]; omega), h116v, h32v, h3712v]
  unfold r1_wire.row_shape
  split <;> first | contradiction | simp only [hclaims, hlanes, hadd, hmul, lift, bind_ok]

theorem row_shape_26_s7 : r1_wire.row_shape 26#u8 = ok (some (5#u8, 928#usize)) := by
  have hlanes : r1_wire.LANES = 29#usize := by unfold r1_wire.LANES; rfl
  have hmul : Usize.wrapping_mul 29#usize 32#usize = 928#usize := by
    apply UScalar.eq_of_val_eq
    have h29 : (29#usize).val = 29 := rfl
    have h32 : (32#usize).val = 32 := rfl
    have h928 : (928#usize).val = 928 := rfl
    rw [Pin3Fold.usize_wrapping_mul_val 29#usize 32#usize (by rw [h29, h32]; omega), h29, h32, h928]
  unfold r1_wire.row_shape
  split <;> first | contradiction | simp only [hlanes, hmul, lift, bind_ok]

private theorem vec_push_ok_s7 (v : alloc.vec.Vec U8) (b : U8)
    (hlen : v.val.length + 1 ≤ Usize.max) :
    ∃ v1 : alloc.vec.Vec U8, alloc.vec.Vec.push v b = ok v1 ∧ v1.val = v.val ++ [b] := by
  have hlt : v.length < Usize.max := by
    have : v.length = v.val.length := rfl
    omega
  obtain ⟨v1, hv1, hval⟩ := I2.spec_to_ok29 (alloc.vec.Vec.push_spec v b hlt)
  exact ⟨v1, hv1, hval⟩

/-- General `r1_wire.record` specification for any row whose `row_shape` is `(tagU8, sz)` with
`sz.val ≤ 4096`: proves both `payload.val.length = sz.val` and `out.val.map sourceByte =
framed4 (sourceByte tagU8) (payload.val.map sourceByte)`. -/
theorem r1_wire_record_ok_shape_s7 (_platform : I1.PlatformWord64)
    (row tagU8 : U8) (sz : Usize) (hsz : sz.val ≤ 4096)
    (hshape : r1_wire.row_shape row = ok (some (tagU8, sz)))
    (payload : Slice U8) (out : alloc.vec.Vec U8)
    (hrec : r1_wire.record row payload = ok (.Ok out)) :
    payload.val.length = sz.val ∧
    out.val.map sourceByte = framed4 (sourceByte tagU8) (payload.val.map sourceByte) := by
  have hmax : 2 ^ 32 - 1 ≤ Usize.max := PlatformWord.usize_max_ge
  unfold r1_wire.record at hrec
  rw [hshape] at hrec
  simp only [bind_ok] at hrec
  change (do
    let i := Slice.len payload
    if i != sz then ok (core.result.Result.Err (r1_wire.Error.Length row))
    else
      let i1 ← lift (Usize.wrapping_add 5#usize sz)
      let out0 := alloc.vec.Vec.with_capacity U8 i1
      let out1 ← alloc.vec.Vec.push out0 tagU8
      let i2 ← lift (UScalar.cast .U32 sz)
      let a ← lift (core.num.U32.to_le_bytes i2)
      let s ← lift (Array.to_slice a)
      let out2 ← alloc.vec.Vec.extend_from_slice core.clone.CloneU8 out1 s
      let out3 ← alloc.vec.Vec.extend_from_slice core.clone.CloneU8 out2 payload
      let s1 := alloc.vec.Vec.deref out3
      let r ← r1_wire.parse_record row s1
      let cf ← core.result.Result.Insts.CoreOpsTry.branch r
      match cf with
      | core.ops.control_flow.ControlFlow.Continue _ => ok (core.result.Result.Ok out3)
      | core.ops.control_flow.ControlFlow.Break residual =>
        core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual
          (alloc.vec.Vec U8) (core.convert.FromSame r1_wire.Error) residual) =
    ok (core.result.Result.Ok out) at hrec
  by_cases hlen : Slice.len payload = sz
  · have hbne : (Slice.len payload != sz) = false := by simp [hlen]
    simp only [hbne, Bool.false_eq_true, ↓reduceIte, lift, bind_tc_ok] at hrec
    have hlen_eq : payload.val.length = sz.val := by
      have hv := congrArg UScalar.val hlen
      simpa [Slice.len, Slice.length] using hv
    let out0 := alloc.vec.Vec.with_capacity U8 (Usize.wrapping_add 5#usize sz)
    have hout0 : out0.val = [] := by simp [out0, alloc.vec.Vec.with_capacity, alloc.vec.Vec.new]
    obtain ⟨out1, hout1, hout1_val⟩ := vec_push_ok_s7 out0 tagU8 (by rw [hout0]; simp; omega)
    let i2 := UScalar.cast .U32 sz
    let a := core.num.U32.to_le_bytes i2
    have ha4 : a.val.length = 4 := by
      have h4v : (4#usize).val = 4 := rfl
      simp [h4v]
    obtain ⟨out2, hout2, hout2_val⟩ := Pin3Con.vec_extend_u8_total out1 (Array.to_slice a) (by
      simp [hout1_val, hout0, ha4]; omega)
    obtain ⟨out3, hout3, hout3_val⟩ := Pin3Con.vec_extend_u8_total out2 payload (by
      simp [hout2_val, hout1_val, hout0, ha4, hlen_eq]; omega)
    simp only [out0, hout1, bind_ok, i2, a, hout2, hout3] at hrec
    have hout_eq : out = out3 := by
      cases hparse : r1_wire.parse_record row (alloc.vec.Vec.deref out3) with
      | vis _ _ => simp [hparse] at hrec
      | div => simp [hparse] at hrec
      | ret res =>
        cases res with
        | Ok _ =>
          simp [hparse, core.result.Result.Insts.CoreOpsTry.branch] at hrec
          exact hrec.symm
        | Err _ =>
          simp [hparse, core.result.Result.Insts.CoreOpsTry.branch,
            core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
            core.convert.FromSame] at hrec
    refine ⟨hlen_eq, ?_⟩
    rw [hout_eq, hout3_val, hout2_val, hout1_val, hout0]
    have hi2 : i2.val = payload.val.length := by
      rw [hlen_eq]
      exact PlatformWord.cast_usize_to_u32_val sz (by omega)
    simp only [List.nil_append, List.map_append, List.map_cons, List.map_nil, Array.val_to_slice,
      a, u32_le_bytes, hi2, framed4, List.length_map, List.cons_append]
  · have hbne : (Slice.len payload != sz) = true := by simp [hlen]
    simp [hbne] at hrec

/-! ## 2. Transfer of `folded_round_values` and `prove_folded_round` from `constComposeInst` -/

private theorem usize_wrapping_add_one_of_lt_s7 (a b : Usize) (hlt : a.val < b.val) :
    (Usize.wrapping_add a 1#usize).val = a.val + 1 := by
  have hb : b.val < UScalar.size .Usize := by rw [UScalar.size_def]; exact b.hBounds
  have h1 : (1#usize).val = 1 := rfl
  rw [Usize.wrapping_add_val_eq, h1]
  exact Nat.mod_eq_of_lt (by omega)

private theorem folded_sample_sum_loop_real_of_const {F : Type}
    (inst : core.ops.function.FnMut F
      ((Array (Array aspis_core.field.QM31 29#usize) 3#usize) × (Array aspis_core.field.QM31 10#usize))
      (core.result.Result aspis_core.field.QM31 r1_wire.Error))
    (compose : F)
    (hpres : ∀ arg r f', inst.call_mut compose arg = ok (r, f') → f' = compose)
    (plain absorbed : Slice aspis_core.field.QM31)
    (columns : Array (alloc.vec.Vec aspis_core.field.QM31) 29#usize)
    (round remaining : U32) (half flips : Usize) :
    ∀ (n : Nat) (point : Array aspis_core.field.QM31 10#usize)
      (value : aspis_core.field.QM31) (assignment : Usize),
      half.val - assignment.val = n →
      ∀ res,
        host_sumcheck.folded_sample_sum_loop (Pin3Con.constComposeInst inst compose)
          plain absorbed columns point round remaining half flips compose value assignment = ok res →
        host_sumcheck.folded_sample_sum_loop inst
          plain absorbed columns point round remaining half flips compose value assignment = ok res ∧
          res.2.2 = compose := by
  intro n
  induction n with
  | zero =>
    intro point value assignment hn res h
    have hge : ¬ assignment < half := by
      intro hlt; change assignment.val < half.val at hlt; omega
    unfold host_sumcheck.folded_sample_sum_loop at h ⊢
    unfold loop at h ⊢
    unfold host_sumcheck.folded_sample_sum_loop.body at h ⊢
    simp only [hge, ↓reduceIte, bind_tc_eq, bind_ok] at h ⊢
    have he := Result.ok_injective h
    subst he
    exact ⟨rfl, rfl⟩
  | succ m ih =>
    intro point value assignment hn res h
    have hlt : assignment < half := by
      change assignment.val < half.val; omega
    unfold host_sumcheck.folded_sample_sum_loop at h ⊢
    unfold loop at h
    obtain ⟨cf0, hbody, h⟩ := I1.bind_returns _ _ _ h
    unfold host_sumcheck.folded_sample_sum_loop.body at hbody
    simp only [hlt, ↓reduceIte, bind_tc_eq] at hbody
    obtain ⟨pt1, hpt1, hbody⟩ := I1.bind_returns _ _ _ hbody
    obtain ⟨claims, hclaims, hbody⟩ := I1.bind_returns _ _ _ hbody
    obtain ⟨⟨r, c1⟩, hcall, hbody⟩ := I1.bind_returns _ _ _ hbody
    have hcall' : inst.call_mut compose (claims, pt1) = ok (r, c1) := hcall
    have hc1 : c1 = compose := hpres (claims, pt1) r c1 hcall'
    subst c1
    obtain ⟨cf, hcf, hbody⟩ := I1.bind_returns _ _ _ hbody
    have hbody_inst : host_sumcheck.folded_sample_sum_loop.body inst plain absorbed columns
        round remaining half flips point compose value assignment = ok cf0 := by
      unfold host_sumcheck.folded_sample_sum_loop.body
      simp only [hlt, ↓reduceIte, bind_tc_eq, hpt1, hclaims, hcall', bind_ok]
      show (do let cf ← core.result.Result.Insts.CoreOpsTry.branch r; _) = ok cf0
      rw [hcf, bind_ok]
      exact hbody
    cases cf with
    | Continue val =>
      obtain ⟨v1, hv1, hbody⟩ := I1.bind_returns _ _ _ hbody
      simp only [lift, bind_ok] at hbody
      have he := Result.ok_injective hbody
      subst cf0
      have ha1 : (Usize.wrapping_add assignment 1#usize).val = assignment.val + 1 :=
        usize_wrapping_add_one_of_lt_s7 assignment half hlt
      obtain ⟨hrec, hres_c⟩ := ih pt1 v1 (Usize.wrapping_add assignment 1#usize) (by omega) res h
      exact ⟨Pin3Fold.loop_cont_step _ _ _ _ hbody_inst hrec, hres_c⟩
    | Break residual =>
      obtain ⟨r1, hr1, hbody⟩ := I1.bind_returns _ _ _ hbody
      have he := Result.ok_injective hbody
      subst cf0
      have he2 := Result.ok_injective h
      subst res
      exact ⟨Pin3Fold.loop_done_step _ _ _ hbody_inst, rfl⟩

private theorem folded_round_values_loop_real_of_const {F : Type}
    (inst : core.ops.function.FnMut F
      ((Array (Array aspis_core.field.QM31 29#usize) 3#usize) × (Array aspis_core.field.QM31 10#usize))
      (core.result.Result aspis_core.field.QM31 r1_wire.Error))
    (compose : F)
    (hpres : ∀ arg r f', inst.call_mut compose arg = ok (r, f') → f' = compose)
    (tables : host_sumcheck.Folded)
    (columns : Array (alloc.vec.Vec aspis_core.field.QM31) 29#usize)
    (round remaining : U32) (half flips : Usize) (flip_sample : Bool) :
    ∀ (n : Nat) (point : Array aspis_core.field.QM31 10#usize)
      (values : Array aspis_core.field.QM31 28#usize) (sample : U32),
      28 - sample.val = n →
      ∀ res,
        host_sumcheck.folded_round_values_loop (Pin3Con.constComposeInst inst compose)
          tables columns point round compose remaining half flips flip_sample values sample = ok res →
        host_sumcheck.folded_round_values_loop inst
          tables columns point round compose remaining half flips flip_sample values sample = ok res ∧
          res.2.2 = compose := by
  intro n
  induction n with
  | zero =>
    intro point values sample hn res h
    have hge : ¬ sample < 28#u32 := by
      intro hlt; change sample.val < 28 at hlt; omega
    unfold host_sumcheck.folded_round_values_loop at h ⊢
    unfold loop at h ⊢
    unfold host_sumcheck.folded_round_values_loop.body at h ⊢
    simp only [hge, ↓reduceIte, bind_tc_eq, bind_ok] at h ⊢
    have he := Result.ok_injective h
    subst he
    exact ⟨rfl, rfl⟩
  | succ m ih =>
    intro point values sample hn res h
    have hlt : sample < 28#u32 := by
      change sample.val < 28; omega
    unfold host_sumcheck.folded_round_values_loop at h ⊢
    unfold loop at h
    obtain ⟨cf0, hbody, h⟩ := I1.bind_returns _ _ _ h
    unfold host_sumcheck.folded_round_values_loop.body at hbody
    simp only [hlt, ↓reduceIte, bind_tc_eq] at hbody
    obtain ⟨c, hc, hbody⟩ := I1.bind_returns _ _ _ hbody
    obtain ⟨q, hq, hbody⟩ := I1.bind_returns _ _ _ hbody
    simp only [lift, bind_ok] at hbody
    obtain ⟨pt1, hpt1, hbody⟩ := I1.bind_returns _ _ _ hbody
    obtain ⟨plain, hplain, hbody⟩ := I1.bind_returns _ _ _ hbody
    obtain ⟨absorbed, habs, hbody⟩ := I1.bind_returns _ _ _ hbody
    obtain ⟨⟨r, pt2, c1⟩, hsum, hbody⟩ := I1.bind_returns _ _ _ hbody
    have ⟨hsum', hc1⟩ := folded_sample_sum_loop_real_of_const inst compose hpres
      (alloc.vec.Vec.deref plain) (alloc.vec.Vec.deref absorbed) columns round remaining half flips
      (half.val - (0#usize).val) pt1 aspis_core.field.QM31.ZERO 0#usize rfl (r, pt2, c1) hsum
    change c1 = compose at hc1
    subst c1
    obtain ⟨cf, hcf, hbody⟩ := I1.bind_returns _ _ _ hbody
    have hbody_inst : host_sumcheck.folded_round_values_loop.body inst tables columns
        round remaining half flips flip_sample point compose values sample = ok cf0 := by
      unfold host_sumcheck.folded_round_values_loop.body
      simp only [hlt, ↓reduceIte, bind_tc_eq, hc, hq, lift, hpt1, hplain, habs, bind_ok]
      rw [show host_sumcheck.folded_sample_sum inst (alloc.vec.Vec.deref plain) (alloc.vec.Vec.deref absorbed)
          columns pt1 round remaining half flips compose = ok (r, pt2, compose) from hsum', bind_ok]
      show (do let cf ← core.result.Result.Insts.CoreOpsTry.branch r; _) = ok cf0
      rw [hcf, bind_ok]
      exact hbody
    cases cf with
    | Continue val =>
      simp only [lift, bind_ok] at hbody
      obtain ⟨a, ha, hbody⟩ := I1.bind_returns _ _ _ hbody
      have he := Result.ok_injective hbody
      subst cf0
      have hs1 : (U32.wrapping_add sample 1#u32).val = sample.val + 1 :=
        Pin3Fold.u32_wrapping_add_val sample 1#u32 (by change sample.val + 1 < 4294967296; omega)
      obtain ⟨hrec, hres_c⟩ := ih pt2 a (U32.wrapping_add sample 1#u32) (by omega) res h
      exact ⟨Pin3Fold.loop_cont_step _ _ _ _ hbody_inst hrec, hres_c⟩
    | Break residual =>
      obtain ⟨r1, hr1, hbody⟩ := I1.bind_returns _ _ _ hbody
      have he := Result.ok_injective hbody
      subst cf0
      have he2 := Result.ok_injective h
      subst res
      exact ⟨Pin3Fold.loop_done_step _ _ _ hbody_inst, rfl⟩

theorem folded_round_values_real_of_const_s7
    (compose : RealComposeClosureType)
    (tables : host_sumcheck.Folded)
    (columns : Array (alloc.vec.Vec aspis_core.field.QM31) 29#usize)
    (point : Array aspis_core.field.QM31 10#usize)
    (round : U32)
    (res : (core.result.Result (Array aspis_core.field.QM31 28#usize) r1_wire.Error) ×
      (Array aspis_core.field.QM31 10#usize) × RealComposeClosureType)
    (h : host_sumcheck.folded_round_values (Pin3Con.constComposeInst realComposeInst compose)
      tables columns point round compose = ok res) :
    host_sumcheck.folded_round_values realComposeInst
      tables columns point round compose = ok res ∧ res.2.2 = compose := by
  have hpres : ∀ arg r f', realComposeInst.call_mut compose arg = ok (r, f') → f' = compose :=
    fun arg r f' hcall => Pin3Con.host_closure_3_preserves_capture
      oracleDigest realHelperFnOnceInst realBackendCommitments compose arg r f' hcall
  unfold host_sumcheck.folded_round_values at h ⊢
  simp only [lift, bind_ok] at h ⊢
  obtain ⟨flips, hflips, h⟩ := I1.bind_returns _ _ _ h
  rw [hflips, bind_ok]
  obtain ⟨flips1, hflips1, h⟩ := I1.bind_returns _ _ _ h
  rw [hflips1, bind_ok]
  obtain ⟨flip_s, hfs, h⟩ := I1.bind_returns _ _ _ h
  rw [hfs, bind_ok]
  exact folded_round_values_loop_real_of_const realComposeInst compose hpres tables columns round
    (U32.wrapping_sub 9#u32 round) (Usize.wrapping_shl 1#usize (U32.wrapping_sub 9#u32 round))
    flips1 flip_s (28 - (0#u32).val) point (Array.repeat 28#usize aspis_core.field.QM31.ZERO)
    0#u32 rfl res h

theorem prove_folded_round_real_of_const_s7
    (compose : RealComposeClosureType)
    (transcript : r1_wire.SemanticTranscript Hash) (output : alloc.vec.Vec U8)
    (tables : host_sumcheck.Folded)
    (columns : Array (alloc.vec.Vec aspis_core.field.QM31) 29#usize)
    (point : Array aspis_core.field.QM31 10#usize)
    (running : aspis_core.field.QM31) (round : U32)
    (res : (core.result.Result aspis_core.field.QM31 r1_wire.Error) ×
      (r1_wire.SemanticTranscript Hash) × (alloc.vec.Vec U8) ×
      host_sumcheck.Folded × (Array aspis_core.field.QM31 10#usize) × RealComposeClosureType)
    (h : host_sumcheck.prove_folded_round oracleDigest
      (Pin3Con.constComposeInst realComposeInst compose)
      transcript output tables columns point running round compose = ok res) :
    host_sumcheck.prove_folded_round oracleDigest realComposeInst
      transcript output tables columns point running round compose = ok res ∧
      res.2.2.2.2.2 = compose := by
  unfold host_sumcheck.prove_folded_round at h ⊢
  obtain ⟨⟨r, pt1, c1⟩, hrv, h⟩ := I1.bind_returns _ _ _ h
  obtain ⟨hrv', hc1⟩ := folded_round_values_real_of_const_s7 compose tables columns point round
    (r, pt1, c1) hrv
  change c1 = compose at hc1
  subst c1
  rw [hrv', bind_ok]
  show (do let cf ← core.result.Result.Insts.CoreOpsTry.branch r; _) = ok res ∧ _
  obtain ⟨cf, hcf, h⟩ := I1.bind_returns _ _ _ h
  rw [hcf, bind_ok]
  cases cf with
  | Continue val =>
    dsimp only at h ⊢
    obtain ⟨⟨r1, tr1, out1, pt2⟩, hp1, h⟩ := I1.bind_returns _ _ _ h
    rw [hp1, bind_ok]
    show (do let cf1 ← core.result.Result.Insts.CoreOpsTry.branch r1; _) = ok res ∧ _
    obtain ⟨cf1, hcf1, h⟩ := I1.bind_returns _ _ _ h
    rw [hcf1, bind_ok]
    cases cf1 with
    | Continue val1 =>
      dsimp only at h ⊢
      by_cases hlt : round < 9#u32
      · simp only [hlt, ↓reduceIte, lift, bind_ok] at h ⊢
        obtain ⟨q, hq, h⟩ := I1.bind_returns _ _ _ h
        rw [hq, bind_ok]
        obtain ⟨tab1, htab1, h⟩ := I1.bind_returns _ _ _ h
        rw [htab1, bind_ok]
        have he := Result.ok_injective h
        subst res
        exact ⟨rfl, rfl⟩
      · simp only [hlt, ↓reduceIte] at h ⊢
        have he := Result.ok_injective h
        subst res
        exact ⟨rfl, rfl⟩
    | Break residual =>
      dsimp only at h ⊢
      obtain ⟨r2, hr2, h⟩ := I1.bind_returns _ _ _ h
      rw [hr2, bind_ok]
      have he := Result.ok_injective h
      subst res
      exact ⟨rfl, rfl⟩
  | Break residual =>
    dsimp only at h ⊢
    obtain ⟨r2, hr2, h⟩ := I1.bind_returns _ _ _ h
    rw [hr2, bind_ok]
    have he := Result.ok_injective h
    subst res
    exact ⟨rfl, rfl⟩

/-! ## 3. Per-Round `s57Arith4` Lockstep for THIS Run's `enc` and `chal` -/

private theorem array28_from_q4_eq
    (v : Values4 28) (arr : Array aspis_core.field.QM31 28#usize)
    (heq : ∀ j : Fin 28, q4ToQM31 (v j) = arr.val[j.val]!) :
    Array.from ((List.finRange 28).map fun j => q4ToQM31 (v j)) (by simp) = arr := by
  apply Aeneas.Std.Array.ext
  apply List.ext_getElem
  · simp [Array.from_val, arr.property]
  · intro j hj1 hj2
    have hj28 : j < 28 := by simpa [arr.property] using hj2
    have hval : (Array.from ((List.finRange 28).map fun k => q4ToQM31 (v k)) (by simp) :
        Array aspis_core.field.QM31 28#usize).val =
        (List.finRange 28).map fun k => q4ToQM31 (v k) := Array.from_val _ _
    simp only [hval, List.getElem_map, List.getElem_finRange, Fin.eta]
    change q4ToQM31 (v ⟨j, hj28⟩) = arr.val[j]
    rw [heq ⟨j, hj28⟩, getElem!_pos arr.val j hj2]

/-- Per-round lockstep between `s57Arith4` and the emitted round operations (`interpolate`,
`state_only_boundary_sum`, `wide_values`, `encode_value_slice`, `r1_wire.record`,
`SemanticTranscript.semantic`, `Array.update`, and — when `check_extra_mask_challenges` passes —
`FinishRoundHonest`, `finish_round`, `finishRoundProgram`, and `acceptedRound4`). -/
theorem s57Arith4_round_common_step
    (platform : I1.PlatformWord64)
    (payment : I3.Payment32) (compiled : I1.Compilation)
    (noised_c1 : aspis_statement.state_only_trace.StateOnlyTraceFoundation)
    (mask_only : Array (alloc.vec.Vec aspis_core.field.M31) 10#usize)
    (d_arr g_arr : Array aspis_core.field.QM31 1024#usize)
    (columns : Array (alloc.vec.Vec aspis_core.field.QM31) 29#usize)
    (dc : Array aspis_core.field.QM31 1024#usize)
    (c : aspis_core.state_only_prefix.r0.Challenges)
    (eta : aspis_core.field.QM31)
    (H : Hash) (x : Public)
    (round : U32) (hr : round.val < 10)
    (cur : Cursor4) (halpha_len : cur.alpha.length = round.val)
    (output : alloc.vec.Vec U8)
    (running : aspis_core.field.QM31) (crun : Pin3Fold.CanonQM31 running)
    (hrun_q4 : qm31ToQ4 running = cur.running)
    (vals : Array aspis_core.field.QM31 28#usize)
    (cvals : ∀ j < 28, Pin3Fold.CanonQM31 vals.val[j]!)
    (pointMid : Array aspis_core.field.QM31 10#usize)
    (cpMid : ∀ i < 10, Pin3Fold.CanonQM31 pointMid.val[i]!)
    (hpMid : ∀ i < round.val, pointMid.val[i]! = q4ToQM31 (cur.alpha[i]!))
    (hvals_eval :
      let sp := Compile.semanticView (I3.publicOf32 payment compiled)
      let cs : Nat → Pin3Fold.QM31Exact :=
        fun i => Pin3Fold.absQM31 (q4ToQM31 (cur.alpha.getD i Semantic.zero))
      ∀ j : Nat, j < 28 →
        Pin3Fold.absQM31 vals.val[j]! =
          (Pin3Redo.hostRoundPoly sp columns c eta dc cs round.val).eval (j : Pin3Fold.QM31Exact))
    (hrun_eval :
      let sp := Compile.semanticView (I3.publicOf32 payment compiled)
      let cs : Nat → Pin3Fold.QM31Exact :=
        fun i => Pin3Fold.absQM31 (q4ToQM31 (cur.alpha.getD i Semantic.zero))
      Pin3Fold.absQM31 running =
        (Pin3Redo.hostRoundPoly sp columns c eta dc cs round.val).eval 0 +
        (Pin3Redo.hostRoundPoly sp columns c eta dc cs round.val).eval 1) :
    let a4 := s57Arith4 payment compiled noised_c1 mask_only d_arr g_arr
    let cols4 := (columns, dc, c, eta)
    let sp := Compile.semanticView (I3.publicOf32 payment compiled)
    let cs : Nat → Pin3Fold.QM31Exact :=
      fun i => Pin3Fold.absQM31 (q4ToQM31 (cur.alpha.getD i Semantic.zero))
    let P := Pin3Redo.hostRoundPoly sp columns c eta dc cs round.val
    let v := roundPolynomial4 a4 cols4 cur round.val
    let z := rowAnswers4 x H cur.state (15 + round.val) 2 (a4.encodeRound v).1
    let row := U8.wrapping_add 15#u8 (UScalar.cast .U8 round)
    let tr := ({ state := sourceState cur.state, hash := H, next_row := row } :
      r1_wire.SemanticTranscript Hash)
    ∃ (coeffs : Array aspis_core.field.QM31 28#usize)
      (q_bnd : aspis_core.field.QM31)
      (wv : Array aspis_core.field.wide_exact.WideExact 28#usize)
      (enc wire : alloc.vec.Vec U8)
      (chal : aspis_core.field.QM31)
      (tr1 : r1_wire.SemanticTranscript Hash)
      (point1 : Array aspis_core.field.QM31 10#usize),
      host_sumcheck.interpolate vals = ok coeffs ∧
      aspis_core.state_only_sumcheck.state_only_boundary_sum coeffs = ok q_bnd ∧
      core.cmp.PartialEq.ne.trait_default
        aspis_core.field.QM31.Insts.CoreCmpPartialEqQM31 q_bnd running = ok false ∧
      a4.boundaryOk v cur.running = true ∧
      host_sumcheck.wide_values coeffs = ok wv ∧
      r1_wire.encode_value_slice (Array.to_slice wv) = ok enc ∧
      enc.val.length = 896 ∧
      (a4.encodeRound v).1 = enc.val.map sourceByte ∧
      z.payload = enc.val.map sourceByte ∧
      r1_wire.record row (alloc.vec.Vec.deref enc) = ok (.Ok wire) ∧
      wire.val.length = 901 ∧
      (alloc.vec.Vec.deref wire).val.map sourceByte = framed4 2 z.payload ∧
      r1_wire.SemanticTranscript.semantic oracleDigest tr row (alloc.vec.Vec.deref wire) =
        ok (.Ok chal, tr1) ∧
      (∀ {A : Type} (k : (core.result.Result aspis_core.field.QM31 r1_wire.Error) ×
          r1_wire.SemanticTranscript Hash → Program Bytes State (Result A)),
        eval H (semanticTranscriptSemanticProgram tr row (alloc.vec.Vec.deref wire) k) =
          (z.reads x ++ (eval H (k (.Ok chal, tr1))).1, (eval H (k (.Ok chal, tr1))).2)) ∧
      tr1 = { state := sourceState z.advanced, hash := H,
              next_row := U8.wrapping_add row 1#u8 } ∧
      Pin3Fold.CanonQM31 chal ∧
      qm31ToQ4 chal = z.challenge ∧
      q4ToQM31 z.challenge = chal ∧
      Array.update pointMid (UScalar.cast .Usize round) chal = ok point1 ∧
      (∀ i < 10, Pin3Fold.CanonQM31 point1.val[i]!) ∧
      (∀ i < round.val + 1, point1.val[i]! = q4ToQM31 ((cur.alpha ++ [z.challenge])[i]!)) ∧
      Function.update cs round.val (Pin3Fold.absQM31 chal) =
        (fun i => Pin3Fold.absQM31 (q4ToQM31 ((cur.alpha ++ [z.challenge]).getD i Semantic.zero))) ∧
      (prover.check_extra_mask_challenges round point1 = ok (.Ok ()) →
        output.val.length + 901 ≤ Usize.max →
        ∃ (output1 : alloc.vec.Vec U8) (running1 : aspis_core.field.QM31),
          (∀ v' pt' cf',
            (∀ j < 28, Pin3Fold.CanonQM31 v'.val[j]!) →
            (∀ j : Nat, j < 28 → Pin3Fold.absQM31 v'.val[j]! = P.eval (j : Pin3Fold.QM31Exact)) →
            (∀ i < 10, Pin3Fold.CanonQM31 pt'.val[i]!) →
            (∀ i < round.val, pt'.val[i]! = pointMid.val[i]!) →
            host_sumcheck.interpolate v' = ok cf' →
            v' = vals → pt' = pointMid →
            Pin3Fold.FinishRoundHonest oracleDigest tr output pt' round cf' tr1 output1 chal) ∧
          output1.val.length = output.val.length + 901 ∧
          output1.val.map sourceByte = output.val.map sourceByte ++ framed4 2 z.payload ∧
          host_sumcheck.finish_round oracleDigest tr output pointMid running round vals =
            ok (.Ok running1, tr1, output1, point1) ∧
          (∀ {A : Type} (next : (core.result.Result aspis_core.field.QM31 r1_wire.Error) ×
              r1_wire.SemanticTranscript Hash × alloc.vec.Vec U8 ×
              Array aspis_core.field.QM31 10#usize → Program Bytes State (Result A)),
            eval H (finishRoundProgram tr output pointMid running round vals next) =
              (z.reads x ++ (eval H (next (.Ok running1, tr1, output1, point1))).1,
               (eval H (next (.Ok running1, tr1, output1, point1))).2)) ∧
          Pin3Fold.CanonQM31 running1 ∧
          Pin3Fold.absQM31 running1 = P.eval (Pin3Fold.absQM31 chal) ∧
          qm31ToQ4 running1 = (acceptedRound4 a4 cur v z).running) := by
  dsimp only
  set a4 := s57Arith4 payment compiled noised_c1 mask_only d_arr g_arr
  set cols4 := (columns, dc, c, eta)
  set sp := Compile.semanticView (I3.publicOf32 payment compiled)
  set cs : Nat → Pin3Fold.QM31Exact :=
    fun i => Pin3Fold.absQM31 (q4ToQM31 (cur.alpha.getD i Semantic.zero))
  set P := Pin3Redo.hostRoundPoly sp columns c eta dc cs round.val
  have hdeg : P.natDegree < 28 := (Pin3Redo.round_poly_spec sp columns c eta dc).deg cs round.val hr
  obtain ⟨coeffs, q_bnd, hinterp, ccoeffs, hbnd, cqbnd, aqbnd, heval_poly⟩ :=
    (Pin3Redo.poly_ops_spec platform).interp_boundary_eval vals P hdeg cvals hvals_eval
  have hqbnd_eq : q_bnd = running :=
    canon_qm31_eq_of_abs_eq cqbnd crun (aqbnd.trans hrun_eval.symm)
  have hne_false : core.cmp.PartialEq.ne.trait_default
      aspis_core.field.QM31.Insts.CoreCmpPartialEqQM31 q_bnd running = ok false :=
    qm31_ne_canon_false_s7 cqbnd crun (aqbnd.trans hrun_eval.symm)
  -- Match `a4.roundValues cols4 cur.alpha round.val` to `vals`
  have hrv_eq : ∀ j : Fin 28, q4ToQM31 (a4.roundValues cols4 cur.alpha round.val j) =
      vals.val[j.val]! := by
    intro j
    dsimp [a4, s57Arith4]
    set q_ch := Classical.choose (Pin3Con.exists_canon_qm31 (P.eval (j.val : Pin3Fold.QM31Exact)))
    obtain ⟨cq_ch, aq_ch⟩ :=
      Classical.choose_spec (Pin3Con.exists_canon_qm31 (P.eval (j.val : Pin3Fold.QM31Exact)))
    rw [q4ToQM31_qm31ToQ4_of_canon cq_ch]
    exact canon_qm31_eq_of_abs_eq cq_ch (cvals j.val j.isLt)
      (aq_ch.trans (hvals_eval j.val j.isLt).symm)
  have harr_vals : Array.from
      ((List.finRange 28).map fun j => q4ToQM31 (a4.roundValues cols4 cur.alpha round.val j))
      (by simp) = vals :=
    array28_from_q4_eq _ vals hrv_eq
  -- Match `v := roundPolynomial4 a4 cols4 cur round.val` to `coeffs`
  set v := roundPolynomial4 a4 cols4 cur round.val
  have hv_eq : ∀ j : Fin 28, q4ToQM31 (v j) = coeffs.val[j.val]! := by
    intro j
    let rv := a4.roundValues cols4 cur.alpha round.val
    have harr_rv : Array.from ((List.finRange 28).map fun k => q4ToQM31 (rv k)) (by simp) = vals :=
      harr_vals
    change q4ToQM31 (a4.interpolate rv j) = coeffs.val[j.val]!
    dsimp [a4, s57Arith4]
    rw [harr_rv]
    split_ifs with hp_ex
    · have hch : Classical.choose hp_ex = coeffs :=
        Result.ok_injective ((Classical.choose_spec hp_ex).symm.trans hinterp)
      rw [hch, q4ToQM31_qm31ToQ4_of_canon (ccoeffs j.val j.isLt)]
    · exact absurd ⟨coeffs, hinterp⟩ hp_ex
  have harr_coeffs : Array.from ((List.finRange 28).map fun j => q4ToQM31 (v j)) (by simp) = coeffs :=
    array28_from_q4_eq v coeffs hv_eq
  -- Match `a4.boundaryOk v cur.running = true`
  have hbnd_model : a4.boundaryOk v cur.running = true := by
    dsimp [a4, s57Arith4]
    rw [harr_coeffs]
    split_ifs with hq_ex
    · have hch : Classical.choose hq_ex = q_bnd :=
        Result.ok_injective ((Classical.choose_spec hq_ex).symm.trans hbnd)
      rw [hch, hqbnd_eq, hrun_q4]
      simp
    · exact absurd ⟨q_bnd, hbnd⟩ hq_ex
  -- Wire encoding & framing for THIS round's `coeffs` -> `wv` -> `enc` -> `wire`
  obtain ⟨wv, enc, wire, hwv, henc, hrec, hwire_len, hparse⟩ :=
    Pin3Con.encode_and_record_total_round round hr coeffs ccoeffs
  set row := U8.wrapping_add 15#u8 (UScalar.cast .U8 round)
  have h896_val : (896#usize).val = 896 := rfl
  obtain ⟨henc_len_u, hwire_bytes⟩ :=
    r1_wire_record_ok_shape_s7 platform row 2#u8 896#usize (by rw [h896_val]; omega)
      (row_shape_sumcheck_s7 round hr) (alloc.vec.Vec.deref enc) wire hrec
  have henc_len : enc.val.length = 896 := by
    simpa [alloc.vec.Vec.deref, h896_val] using henc_len_u
  have htag2 : sourceByte 2#u8 = (2 : Fin 256) := rfl
  have henc_model : (a4.encodeRound v).1 = enc.val.map sourceByte := by
    let encFn : Array aspis_core.field.QM31 28#usize → Result (alloc.vec.Vec U8) := fun poly => do
      let a ← host_sumcheck.wide_values poly
      r1_wire.encode_value_slice (Array.to_slice a)
    have hr_ok : encFn coeffs = ok enc := by
      dsimp [encFn]; rw [hwv, bind_ok, henc]
    have hr_arr : encFn (Array.from ((List.finRange 28).map fun j => q4ToQM31 (v j)) (by simp)) =
        ok enc := by
      rw [harr_coeffs]; exact hr_ok
    dsimp [a4, s57Arith4]
    split_ifs with hex
    · dsimp only
      have hspec : encFn (Array.from ((List.finRange 28).map fun j => q4ToQM31 (v j)) (by simp)) =
          ok (Classical.choose hex) := (Classical.choose_spec hex).1
      have hch : Classical.choose hex = enc :=
        Result.ok_injective (hspec.symm.trans hr_arr)
      rw [hch]
    · exfalso
      exact hex ⟨enc, hr_arr, henc_len⟩
  set z := rowAnswers4 x H cur.state (15 + round.val) 2 (a4.encodeRound v).1
  have hz_pay : z.payload = enc.val.map sourceByte := henc_model
  have hwire_framed : (alloc.vec.Vec.deref wire).val.map sourceByte = framed4 2 z.payload := by
    simpa [alloc.vec.Vec.deref, htag2, hz_pay] using hwire_bytes
  -- `SemanticTranscript.semantic` & `semanticTranscriptSemanticProgram`
  set tr : r1_wire.SemanticTranscript Hash :=
    { state := sourceState cur.state, hash := H, next_row := row }
  obtain ⟨chal, tr1, hsem_ok, cchal, _⟩ :=
    Pin3Con.semantic_total_round oracleDigest oracle_digest_total tr round hr rfl
      (alloc.vec.Vec.deref wire) (alloc.vec.Vec.deref enc) hparse
  have hrow_val : row.val = 15 + round.val := u8_sumcheck_row_val_s7 round hr
  have hwire_framed_v : (alloc.vec.Vec.deref wire).val.map sourceByte =
      framed4 2 (a4.encodeRound v).1 := hwire_framed
  obtain ⟨hparsed_ex, hq_samp, htr1_eq_raw, hchal_eq_raw⟩ :=
    semantic_transcript_semantic_ok_inv H x cur.state row (by rw [hrow_val]; omega)
      2 (a4.encodeRound v).1 (alloc.vec.Vec.deref wire) hwire_framed_v chal tr1 hsem_ok
  have hz_row_eq : rowAnswers4 x H cur.state row.val 2 (a4.encodeRound v).1 = z := by
    rw [hrow_val]
  have htr1_eq : tr1 = { state := sourceState z.advanced, hash := H,
                         next_row := U8.wrapping_add row 1#u8 } := by
    simpa [hz_row_eq] using htr1_eq_raw
  have hchal_eq : qm31EqQ4 chal z.challenge := by
    simpa [hz_row_eq, Row4.challenge] using hchal_eq_raw
  have hchal_to_q4 : qm31ToQ4 chal = z.challenge := by
    funext i
    rcases hchal_eq with ⟨h0, h1, h2, h3⟩
    fin_cases i <;> apply Fin.ext <;>
      simp [qm31ToQ4, f4, h0, h1, h2, h3, Nat.mod_eq_of_lt (z.challenge _).isLt]
  have hq4_to_chal : q4ToQM31 z.challenge = chal :=
    q4ToQM31_of_qm31EqQ4 cchal hchal_eq
  have hsem_cps : ∀ {A : Type} (k : (core.result.Result aspis_core.field.QM31 r1_wire.Error) ×
      r1_wire.SemanticTranscript Hash → Program Bytes State (Result A)),
      eval H (semanticTranscriptSemanticProgram tr row (alloc.vec.Vec.deref wire) k) =
        (z.reads x ++ (eval H (k (.Ok chal, tr1))).1, (eval H (k (.Ok chal, tr1))).2) := by
    intro A k
    apply Prod.ext
    · have h1 := stage7_semantic_row_queries_eq H x cur.state row (by rw [hrow_val]; omega)
        2 (a4.encodeRound v).1 (alloc.vec.Vec.deref wire) hparsed_ex hwire_framed_v chal hq_samp k
      dsimp only at h1 ⊢
      rw [hz_row_eq] at h1
      rw [h1, hrow_val, ← htr1_eq]
      rfl
    · rw [← semantic_transcript_semantic_source_program H tr rfl row (alloc.vec.Vec.deref wire) k,
          hsem_ok, bind_ok]
  -- `Array.update pointMid (UScalar.cast .Usize round) chal`
  have hcast_r : (UScalar.cast .Usize round).val = round.val :=
    PlatformWord.cast_u32_to_usize_val round
  have h10v : (10#usize).val = 10 := rfl
  obtain ⟨point1, hupd⟩ := Pin3Con.array_update_total' pointMid (UScalar.cast .Usize round) chal
    (by rw [hcast_r, h10v]; exact hr)
  have hpt1_val : point1.val = pointMid.val.set round.val chal := by
    have hspec := Array.update_spec pointMid (UScalar.cast .Usize round) chal
      (by simp [Array.length, hcast_r, hr])
    obtain ⟨pt', hupd', hval'⟩ := I2.spec_to_ok29 hspec
    have he := Result.ok_injective (hupd.symm.trans hupd')
    subst he
    have hv := congrArg Array.val hval'
    simpa [Array.set, hcast_r] using hv
  have hpt1_len : point1.val.length = 10 := by simp [h10v]
  have hpm_len : pointMid.val.length = 10 := by simp [h10v]
  have cp1 : ∀ i < 10, Pin3Fold.CanonQM31 point1.val[i]! := by
    intro i hi
    rw [getElem!_pos point1.val i (by omega)]
    simp only [hpt1_val, List.getElem_set]
    split_ifs with hri
    · exact cchal
    · rw [← getElem!_pos pointMid.val i (by omega)]
      exact cpMid i hi
  have hp1_alpha : ∀ i < round.val + 1,
      point1.val[i]! = q4ToQM31 ((cur.alpha ++ [z.challenge])[i]!) := by
    intro i hi
    rw [getElem!_pos point1.val i (by omega)]
    simp only [hpt1_val, List.getElem_set]
    have hlen_app : (cur.alpha ++ [z.challenge]).length = round.val + 1 := by simp [halpha_len]
    rw [getElem!_pos (cur.alpha ++ [z.challenge]) i (by omega)]
    by_cases hri : round.val = i
    · subst hri
      have hge_a : cur.alpha.length ≤ round.val := by omega
      simp only [↓reduceIte, List.getElem_append_right hge_a,
        halpha_len, Nat.sub_self, List.getElem_singleton, hq4_to_chal]
    · simp only [hri, ↓reduceIte]
      have hilt : i < round.val := by omega
      have hilt_a : i < cur.alpha.length := by omega
      rw [← getElem!_pos pointMid.val i (by omega), hpMid i hilt,
          List.getElem_append_left hilt_a, getElem!_pos cur.alpha i hilt_a]
  have hcs_upd : Function.update cs round.val (Pin3Fold.absQM31 chal) =
      (fun i => Pin3Fold.absQM31 (q4ToQM31 ((cur.alpha ++ [z.challenge]).getD i Semantic.zero))) := by
    funext i
    by_cases hri : i = round.val
    · subst hri
      simp only [Function.update_self, List.getD_eq_getElem?_getD]
      have hlen_app : round.val < (cur.alpha ++ [z.challenge]).length := by simp [halpha_len]
      have hge_a : cur.alpha.length ≤ round.val := by omega
      rw [List.getElem?_eq_getElem hlen_app, List.getElem_append_right hge_a]
      simp [halpha_len, hq4_to_chal]
    · simp only [Function.update_of_ne hri, cs, List.getD_eq_getElem?_getD]
      by_cases hilt : i < round.val
      · have hilt1 : i < cur.alpha.length := by omega
        have hilt2 : i < (cur.alpha ++ [z.challenge]).length := by simp [halpha_len]; omega
        rw [List.getElem?_eq_getElem hilt1, List.getElem?_eq_getElem hilt2,
            List.getElem_append_left hilt1]
      · have hge1 : cur.alpha.length ≤ i := by omega
        have hge2 : (cur.alpha ++ [z.challenge]).length ≤ i := by simp [halpha_len]; omega
        rw [List.getElem?_eq_none hge1, List.getElem?_eq_none hge2]
  refine ⟨coeffs, q_bnd, wv, enc, wire, chal, tr1, point1,
    hinterp, hbnd, hne_false, hbnd_model, hwv, henc, henc_len, henc_model, hz_pay,
    hrec, hwire_len, hwire_framed, hsem_ok, hsem_cps, htr1_eq,
    cchal, hchal_to_q4, hq4_to_chal, hupd, cp1, hp1_alpha, hcs_upd, ?_⟩
  intro hchk hfit
  have hwire_deref_len : (alloc.vec.Vec.deref wire).val.length = 901 := by
    simpa [alloc.vec.Vec.deref] using hwire_len
  obtain ⟨output1, hout1, hout1_val⟩ :=
    Pin3Con.vec_extend_u8_total output (alloc.vec.Vec.deref wire)
      (by rw [hwire_deref_len]; exact hfit)
  have hout1_len : output1.val.length = output.val.length + 901 := by
    rw [hout1_val, List.length_append, hwire_deref_len]
  have hout1_bytes : output1.val.map sourceByte = output.val.map sourceByte ++ framed4 2 z.payload := by
    rw [hout1_val, List.map_append, ← hwire_framed]
  obtain ⟨running1, heval1, crun1, arun1⟩ := heval_poly chal cchal
  have hidx_r : Array.index_usize point1 (UScalar.cast .Usize round) = ok chal := by
    have hlt_r : (UScalar.cast .Usize round).val < point1.val.length := by rw [hcast_r, hpt1_len]; exact hr
    obtain ⟨q_out, hq_out, hq_val⟩ := I2.spec_to_ok29
      (Array.index_usize_spec point1 (UScalar.cast .Usize round) (by simpa [Array.length] using hlt_r))
    rw [hq_out]
    apply congrArg ok
    rw [hq_val]
    change point1.val[(UScalar.cast .Usize round).val]'hlt_r = chal
    simp [hpt1_val, hcast_r]
  have hrec_raw : r1_wire.record (U8.wrapping_add 15#u8 (UScalar.cast .U8 round))
      (alloc.vec.Vec.deref enc) = ok (.Ok wire) := hrec
  have hfin_cps : ∀ {A : Type} (next : (core.result.Result aspis_core.field.QM31 r1_wire.Error) ×
      r1_wire.SemanticTranscript Hash × alloc.vec.Vec U8 ×
      Array aspis_core.field.QM31 10#usize → Program Bytes State (Result A)),
      eval H (finishRoundProgram tr output pointMid running round vals next) =
        (z.reads x ++ (eval H (next (.Ok running1, tr1, output1, point1))).1,
         (eval H (next (.Ok running1, tr1, output1, point1))).2) := by
    intro A next
    unfold finishRoundProgram
    simp only [hinterp, hbnd, hne_false, Bool.false_eq_true, ↓reduceIte,
      hwv, henc, hrec_raw, result_program_ok]
    change eval H (semanticTranscriptSemanticProgram tr row (alloc.vec.Vec.deref wire) _) = _
    rw [hsem_cps]
    simp only [hupd, hchk, hout1, hidx_r, heval1, result_program_ok]
  have hfin_ok : host_sumcheck.finish_round oracleDigest tr output pointMid running round vals =
      ok (.Ok running1, tr1, output1, point1) := by
    have hsrc := finish_round_source_program H tr rfl output pointMid running round vals
      (fun out => .done (ok out))
    have hcps2 := congrArg Prod.snd (hfin_cps (fun out => .done (ok out)))
    rw [hcps2] at hsrc
    obtain ⟨v_fr, hfr, hrest⟩ := I1.bind_returns _ _ _ hsrc
    rw [hfr]
    change ok v_fr = ok (core.result.Result.Ok running1, tr1, output1, point1) at hrest
    exact hrest
  have hrun1_q4 : qm31ToQ4 running1 = (acceptedRound4 a4 cur v z).running := by
    dsimp [acceptedRound4, a4, s57Arith4]
    rw [harr_coeffs, hq4_to_chal]
    split_ifs with hq_ex
    · have hch : Classical.choose hq_ex = running1 :=
        Result.ok_injective ((Classical.choose_spec hq_ex).symm.trans heval1)
      rw [hch]
    · exact absurd ⟨running1, heval1⟩ hq_ex
  have hhon : ∀ v' pt' cf',
      (∀ j < 28, Pin3Fold.CanonQM31 v'.val[j]!) →
      (∀ j : Nat, j < 28 → Pin3Fold.absQM31 v'.val[j]! = P.eval (j : Pin3Fold.QM31Exact)) →
      (∀ i < 10, Pin3Fold.CanonQM31 pt'.val[i]!) →
      (∀ i < round.val, pt'.val[i]! = pointMid.val[i]!) →
      host_sumcheck.interpolate v' = ok cf' →
      v' = vals → pt' = pointMid →
      Pin3Fold.FinishRoundHonest oracleDigest tr output pt' round cf' tr1 output1 chal := by
    intro v' pt' cf' _ _ _ _ hi' hv_eq' hpt_eq'
    subst hv_eq' hpt_eq'
    have hcf_eq : cf' = coeffs := Result.ok_injective (hi'.symm.trans hinterp)
    subst hcf_eq
    refine ⟨wv, enc, wire, hwv, henc, hrec, hsem_ok, cchal, ?_, hout1⟩
    intro pt1' hupd'
    have hpt1_eq : pt1' = point1 := Result.ok_injective (hupd'.symm.trans hupd)
    subst hpt1_eq
    exact hchk
  exact ⟨output1, running1, hhon, hout1_len, hout1_bytes, hfin_ok, hfin_cps, crun1, arun1, hrun1_q4⟩

#print axioms r1_wire_record_ok_shape_s7
#print axioms prove_folded_round_real_of_const_s7
#print axioms s57Arith4_round_common_step

end PTOP.R2L.S7
end
