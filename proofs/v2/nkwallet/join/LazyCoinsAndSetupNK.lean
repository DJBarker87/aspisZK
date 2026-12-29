import nkwallet.join.ProverBaseNK
import nkwallet.join.RetryScheduleNK
import nkwallet.join.AssumptionsNK
import Priv.P11.Slots
import Priv.P11.PublicReads
import Priv.P11.Cache
import Priv.P11.Paths
import Priv.P11.Draw
import Priv.P12.Wire

namespace V2.ProverRefine3.NK
open Aeneas Aeneas.Std AspisV2Prover AspisV2ProverPin8 V2.Sound V2.ProverRefine2 V2.ProverRefine2.NK
open V2.Sound.RO V2.Sound.RO.Exchange
open V2.ZK.Hybrid.Lazy.Forest V2.ZK.Hybrid.Lazy.Forest.Derivation
open V2.ZK.Campaign.Seeded.Online V2.ZK.Campaign.Seeded.Online.Wire
open scoped Classical V2.Sound.Concrete
noncomputable section

set_option maxHeartbeats 800000
set_option maxRecDepth 4096

/-! ## A3: Discharging `SharedLoPoints.new` (`hs1024`, `hs256`) and lazy vs. eager private-coin equivalence

Part A proves directly against `AspisV2Prover/Funs.lean` (`4dced9af`) that:
- `f5w24_prover.SharedLoPoints.new f5w24_prover.STREAM_BLOCK` (`len = 1024`) and
- `do let i ← f5w24_prover.SUBTREE_LEAVES; f5w24_prover.SharedLoPoints.new i` (`len = 256`)
both succeed with `Result.ok (core.result.Result.Ok _)`, depending only on `U32ReverseBitsSpec`
(totality of the opaque extern `core.num.U32.reverse_bits`). This eliminates both setup hypotheses
`hs1024` and `hs256` from `V2.ProverRefine2.A3_retry_schedule_to_wire_result`.

Part B proves directly against `Priv.P11` (`Slots`, `PublicReads`, `Cache`, `Paths`, `Draw`) and
`Priv.P12.Wire` that lazy attempt-by-attempt private-coin derivation (deriving attempt `i`'s coins
only if all prior attempts `j < i` had `ok j = true` and rejected with `(verdict e l j).isLeft`,
never deriving coins for attempts after the stopping attempt `a`) produces the **exact same**
public-oracle `Log`, `Outcome`, `Wire.Result`, interactive game execution `V2.ZK.Hybrid.Lazy.Secret.real [] (issue ...) h`,
and `PMF` distribution (`TV = 0`) as eager 8-attempt derivation (`Online.freshCoins`).
-/

/-! ### Part A: Discharging `hs1024` and `hs256` (`SharedLoPoints.new`) -/

/-- Exact specification required of the opaque external `core.num.U32.reverse_bits`
for `SharedLoPoints.new` termination: 32-bit bit-reversal is total (never fails or diverges). -/
def U32ReverseBitsSpec : Prop :=
  ∀ x : U32, ∃ y : U32, core.num.U32.reverse_bits x = Result.ok y

private theorem reduce_u64_ok (x : U64) :
    ∃ r : U32, aspis_core.field.reduce_u64 x = Result.ok r := by
  unfold aspis_core.field.reduce_u64
  simp only [bind_lift]
  split_ifs <;> exact ⟨_, rfl⟩

private theorem m31_add_ok (a b : aspis_core.field.M31) :
    ∃ r, aspis_core.field.M31.add a b = Result.ok r := by
  unfold aspis_core.field.M31.add
  simp only [bind_lift]
  split_ifs <;> exact ⟨_, rfl⟩

private theorem m31_sub_ok (a b : aspis_core.field.M31) :
    ∃ r, aspis_core.field.M31.sub a b = Result.ok r := by
  unfold aspis_core.field.M31.sub
  simp only [bind_lift]
  split_ifs <;> exact ⟨_, rfl⟩

private theorem m31_mul_ok (a b : aspis_core.field.M31) :
    ∃ r, aspis_core.field.M31.mul a b = Result.ok r := by
  unfold aspis_core.field.M31.mul
  simp only [bind_lift]
  obtain ⟨r, hr⟩ := reduce_u64_ok (U64.wrapping_mul (UScalar.cast .U64 a) (UScalar.cast .U64 b))
  exact ⟨r, by rw [hr, bind_ok]⟩

private theorem m31_double_ok (a : aspis_core.field.M31) :
    ∃ r, aspis_core.field.M31.double a = Result.ok r :=
  m31_add_ok a a

private theorem cm31_mul_ok (x y : aspis_core.field.CM31) :
    ∃ r, aspis_core.field.CM31.mul x y = Result.ok r := by
  unfold aspis_core.field.CM31.mul
  obtain ⟨m0, hm0⟩ := m31_mul_ok x.a y.a
  obtain ⟨m1, hm1⟩ := m31_mul_ok x.b y.b
  obtain ⟨m2, hm2⟩ := reduce_u64_ok
    (U64.wrapping_mul
      (U64.wrapping_add (core.convert.num.FromU64U32.from x.a) (core.convert.num.FromU64U32.from x.b))
      (U64.wrapping_add (core.convert.num.FromU64U32.from y.a) (core.convert.num.FromU64U32.from y.b)))
  obtain ⟨ma, hma⟩ := m31_sub_ok m0 m1
  obtain ⟨m3, hm3⟩ := m31_sub_ok m2 m0
  obtain ⟨m4, hm4⟩ := m31_sub_ok m3 m1
  refine ⟨{ a := ma, b := m4 }, ?_⟩
  simp only [hm0, hm1, bind_ok, bind_lift, aspis_core.field.M31.reduce_u64, hm2, hma, hm3, hm4]

private theorem cm31_square_ok (x : aspis_core.field.CM31) :
    ∃ r, aspis_core.field.CM31.square x = Result.ok r := by
  unfold aspis_core.field.CM31.square
  obtain ⟨m, hm⟩ := reduce_u64_ok
    (U64.wrapping_mul
      (U64.wrapping_add (core.convert.num.FromU64U32.from x.a) (core.convert.num.FromU64U32.from x.b))
      (U64.wrapping_sub
        (U64.wrapping_add (core.convert.num.FromU64U32.from x.a) (core.convert.num.FromU64U32.from aspis_core.field.P))
        (core.convert.num.FromU64U32.from x.b)))
  obtain ⟨m1, hm1⟩ := m31_mul_ok x.a x.b
  obtain ⟨m2, hm2⟩ := m31_double_ok m1
  refine ⟨{ a := m, b := m2 }, ?_⟩
  simp only [bind_lift, aspis_core.field.M31.reduce_u64, hm, bind_ok, hm1, hm2]

private theorem cm31_pow_loop_ok :
    ∀ (n : ℕ) (exp : U64) (_ : exp.val ≤ n) (base acc : aspis_core.field.CM31),
      ∃ r, aspis_core.field.CM31.pow_loop exp base acc = Result.ok r := by
  intro n; induction n with
  | zero =>
    intro exp hexp base acc
    have h0 : ¬ (exp > 0#u64) := by change ¬ ((0#u64).val < exp.val); have : (0#u64).val = 0 := rfl; omega
    refine ⟨acc, ?_⟩
    unfold aspis_core.field.CM31.pow_loop; rw [loop]
    simp [aspis_core.field.CM31.pow_loop.body, h0]
  | succ n ih =>
    intro exp hexp base acc
    by_cases hgt : exp > 0#u64
    · have hpos : 0 < exp.val := by change (0#u64).val < exp.val at hgt; have : (0#u64).val = 0 := rfl; omega
      have hacc1 : ∃ acc1, (if (exp &&& 1#u64) = 1#u64 then aspis_core.field.CM31.mul acc base else Result.ok acc) = Result.ok acc1 := by
        split_ifs
        · exact cm31_mul_ok acc base
        · exact ⟨acc, rfl⟩
      obtain ⟨acc1, hacc1_eq⟩ := hacc1
      obtain ⟨base1, hbase1_eq⟩ := cm31_square_ok base
      let exp1 := U64.wrapping_shr exp 1#u32
      have hexp1 : exp1.val = exp.val / 2 := by
        change (exp.bv.ushiftRight (1 % 64)).toNat = _
        rw [BitVec.ushiftRight_eq, BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow]; rfl
      obtain ⟨r, hr⟩ := ih exp1 (by omega) base1 acc1
      refine ⟨r, ?_⟩
      unfold aspis_core.field.CM31.pow_loop at hr ⊢
      rw [loop]
      have hbody : aspis_core.field.CM31.pow_loop.body exp base acc = Result.ok (.cont (exp1, base1, acc1)) := by
        unfold aspis_core.field.CM31.pow_loop.body
        simp only [hgt, ↓reduceIte, bind_lift, hacc1_eq, bind_ok, hbase1_eq]; rfl
      dsimp only; rw [hbody, bind_ok]; exact hr
    · refine ⟨acc, ?_⟩
      unfold aspis_core.field.CM31.pow_loop; rw [loop]
      simp [aspis_core.field.CM31.pow_loop.body, hgt]

private theorem cm31_pow_ok (g : aspis_core.field.CM31) (exp : U64) :
    ∃ r, aspis_core.field.CM31.pow g exp = Result.ok r :=
  cm31_pow_loop_ok exp.val exp le_rfl g aspis_core.field.CM31.ONE

private theorem usize_max_ge_2048 : 2048 ≤ Usize.max := by
  cases System.Platform.numBits_eq with
  | inl h => simp [Usize.max, Usize.numBits, UScalarTy.numBits, h]
  | inr h => simp [Usize.max, Usize.numBits, UScalarTy.numBits, h]

private theorem usize_lt_pow_2048 (n : ℕ) (hn : n ≤ 2048) : n < 2 ^ UScalarTy.Usize.numBits := by
  cases System.Platform.numBits_eq with
  | inl h => rw [UScalarTy.numBits, h]; omega
  | inr h => rw [UScalarTy.numBits, h]; omega

private theorem shared_lo_points_loop_ok (hrev : U32ReverseBitsSpec)
    (g : aspis_core.field.CM31) (len : Usize) (hlen : len.val ≤ 1024) :
    ∀ (k : ℕ) (s : Usize) (_ : s.val + k = len.val)
      (lo_pts : alloc.vec.Vec aspis_core.field.CM31) (_ : lo_pts.val.length = s.val),
      ∃ out : alloc.vec.Vec aspis_core.field.CM31,
        f5w24_prover.SharedLoPoints.new_loop { start := s, «end» := len } g lo_pts = Result.ok out ∧
        out.val.length = len.val := by
  intro k; induction k with
  | zero =>
    intro s hs lo_pts hlo
    have hge : ¬ s.val < len.val := by omega
    have hnext : core.iter.range.IteratorRange.next core.iter.range.StepUsize { start := s, «end» := len } =
        Result.ok (none, { start := s, «end» := len }) := by
      unfold core.iter.range.IteratorRange.next core.iter.range.StepUsize core.iter.range.UScalarStep
        core.cmp.PartialOrdUsize
      dsimp only
      have hlt : liftFun2 core.cmp.impls.PartialOrdUsize.lt s len = Result.ok false := by
        simp [liftFun2, core.cmp.impls.PartialOrdUsize.lt, hge]
      rw [hlt, bind_ok]; simp only [Bool.false_eq_true, ↓reduceIte]
    refine ⟨lo_pts, ?_, by omega⟩
    have hbody : f5w24_prover.SharedLoPoints.new_loop.body g { start := s, «end» := len } lo_pts =
        Result.ok (ControlFlow.done lo_pts) := by
      unfold f5w24_prover.SharedLoPoints.new_loop.body
      rw [hnext, bind_ok]; rfl
    unfold f5w24_prover.SharedLoPoints.new_loop; rw [loop]; dsimp only
    rw [hbody, bind_ok]
  | succ k ih =>
    intro s hs lo_pts hlo
    have hlt_val : s.val < len.val := by omega
    have hmax := usize_max_ge_2048
    let s1 : Usize := UScalar.ofNatCore (s.val + 1) (usize_lt_pow_2048 (s.val + 1) (by omega))
    have hs1 : s1.val = s.val + 1 := rfl
    have hnext : core.iter.range.IteratorRange.next core.iter.range.StepUsize { start := s, «end» := len } =
        Result.ok (some s, { start := s1, «end» := len }) := by
      unfold core.iter.range.IteratorRange.next core.iter.range.StepUsize core.iter.range.UScalarStep
        core.cmp.PartialOrdUsize core.clone.CloneUsize
      dsimp only
      have hlt : liftFun2 core.cmp.impls.PartialOrdUsize.lt s len = Result.ok true := by
        simp [liftFun2, core.cmp.impls.PartialOrdUsize.lt, hlt_val]
      have hcl : liftFun1 core.clone.impls.CloneUsize.clone s = Result.ok s := by
        simp [liftFun1, core.clone.impls.CloneUsize.clone]
      have hfc : core.iter.range.UScalarStep.forward_checked s 1#usize = Result.ok (some s1) := by
        unfold core.iter.range.UScalarStep.forward_checked
        have hltm : s.val + 1 ≤ UScalar.max UScalarTy.Usize := by
          simp only [UScalar.max]
          cases System.Platform.numBits_eq with
          | inl h => simp [UScalarTy.numBits, h]; omega
          | inr h => simp [UScalarTy.numBits, h]; omega
        simp only [UScalar.ofNatCore_val_eq]
        rw [dite_eq_left hltm]
      rw [hlt, bind_ok]; simp only [↓reduceIte]; rw [hcl, bind_ok, hfc, bind_ok]
    obtain ⟨rev, hrev_eq⟩ := hrev (UScalar.cast .U32 s)
    let exp := U64.wrapping_add 128#u64 (U64.wrapping_mul 512#u64 (U64.wrapping_shr (UScalar.cast .U64 rev) 11#u32))
    obtain ⟨c, hc_eq⟩ := cm31_pow_ok g exp
    have hpush_lt : lo_pts.val.length < Usize.max := by omega
    have hpush : ∃ lo_pts1 : alloc.vec.Vec aspis_core.field.CM31,
        alloc.vec.Vec.push lo_pts c = Result.ok lo_pts1 ∧ lo_pts1.val.length = s1.val := by
      unfold alloc.vec.Vec.push
      dsimp only
      have hcond : (decide (lo_pts.val.length + 1 ≤ U32.max) || decide (lo_pts.val.length + 1 ≤ Usize.max)) = true := by
        simp only [Bool.or_eq_true, decide_eq_true_eq]
        exact Or.inr (by omega)
      rw [dite_eq_left hcond]
      refine ⟨_, rfl, ?_⟩
      have hfl : ∀ {α : Type} (xs : List α), (Data.ListN.ListN.fromList xs).toList = xs := by
        intro α xs; induction xs with
        | nil => rfl
        | cons x xs ih => simp [Data.ListN.ListN.fromList, Data.ListN.ListN.toList, ih]
      simp only [alloc.vec.Vec.val, alloc.vec.Vec.from, Slice.val, Slice.from, hfl,
        List.concat_eq_append, List.length_append, List.length_singleton, hs1]
      exact congrArg (· + 1) hlo
    obtain ⟨lo_pts1, hpush_eq, hlo1⟩ := hpush
    obtain ⟨out, hout, hout_len⟩ := ih s1 (by omega) lo_pts1 hlo1
    refine ⟨out, ?_, hout_len⟩
    have hbody : f5w24_prover.SharedLoPoints.new_loop.body g { start := s, «end» := len } lo_pts =
        Result.ok (.cont ({ start := s1, «end» := len }, lo_pts1)) := by
      unfold f5w24_prover.SharedLoPoints.new_loop.body
      rw [hnext, bind_ok]
      change (do
        let i ← lift (UScalar.cast .U32 s)
        let i1 ← core.num.U32.reverse_bits i
        let i2 ← lift (UScalar.cast .U64 i1)
        let r ← lift (U64.wrapping_shr i2 11#u32)
        let i3 ← lift (U64.wrapping_mul 512#u64 r)
        let i4 ← lift (U64.wrapping_add 128#u64 i3)
        let c ← aspis_core.field.CM31.pow g i4
        let lo_pts1 ← alloc.vec.Vec.push lo_pts c
        Result.ok (ControlFlow.cont (({ start := s1, «end» := len } : core.ops.range.Range Usize), lo_pts1))) = _
      have hrl : ∀ {α β : Type} (x : α) (f : α → Result β), (lift x >>= f) = f x := fun x f => bind_lift x f
      have hro : ∀ {α β : Type} (x : α) (f : α → Result β), (Result.ok x >>= f) = f x := fun x f => bind_ok x f
      rw [hrl, hrev_eq, hro, hrl, hrl, hrl, hrl]
      rw [show U64.wrapping_add 128#u64 (U64.wrapping_mul 512#u64 (U64.wrapping_shr (UScalar.cast .U64 rev) 11#u32)) = exp from rfl,
        hc_eq, hro, hpush_eq, hro]
    unfold f5w24_prover.SharedLoPoints.new_loop at hout ⊢
    rw [loop]; dsimp only; rw [hbody, bind_ok]; exact hout

/-- Discharges `SharedLoPoints.new len` for every `len ≤ 1024`, returning `Ok` with `lo_pts.len = len`. -/
theorem shared_lo_points_new_ok (hrev : U32ReverseBitsSpec) (len : Usize) (hlen : len.val ≤ 1024) :
    ∃ pts : f5w24_prover.SharedLoPoints,
      f5w24_prover.SharedLoPoints.new len = Result.ok (core.result.Result.Ok pts) ∧
      pts.len = len ∧ pts.lo_pts.val.length = len.val := by
  obtain ⟨out, hout, hout_len⟩ := shared_lo_points_loop_ok hrev
    { a := 2#u32, b := 1268011823#u32 } len hlen len.val 0#usize (by have : (0#usize).val = 0 := rfl; omega)
    (alloc.vec.Vec.with_capacity aspis_core.field.CM31 len) rfl
  refine ⟨{ len := len, lo_pts := out }, ?_, rfl, hout_len⟩
  unfold f5w24_prover.SharedLoPoints.new aspis_core.field.CM31.new
  simp only [bind_ok, hout]

/-- **Discharges `hs1024` from Pass 2**: `SharedLoPoints.new STREAM_BLOCK` always succeeds (`len = 1024`). -/
theorem shared1024_ok (hrev : U32ReverseBitsSpec) :
    ∃ shared1024 : f5w24_prover.SharedLoPoints,
      f5w24_prover.SharedLoPoints.new f5w24_prover.STREAM_BLOCK =
        Result.ok (core.result.Result.Ok shared1024) ∧
      shared1024.len = 1024#usize ∧ shared1024.lo_pts.val.length = 1024 := by
  have hsb : f5w24_prover.STREAM_BLOCK = 1024#usize := by unfold f5w24_prover.STREAM_BLOCK; rfl
  rw [hsb]
  exact shared_lo_points_new_ok hrev 1024#usize (by decide)

theorem subtree_leaves_eq_256 : f5w24_prover.SUBTREE_LEAVES = Result.ok 256#usize := by
  unfold f5w24_prover.SUBTREE_LEAVES f5w24_prover.SUBTREE_BITS
  simp only [bind_lift]
  have hcast : (UScalar.cast .U32 8#usize).val = 8 := by
    rw [UScalar.cast_val_mod_pow_of_inBounds_eq _ _ (by decide)]; rfl
  have hlt : (UScalar.cast .U32 8#usize).val < UScalarTy.Usize.numBits := by
    rw [hcast]; cases System.Platform.numBits_eq <;> simp_all [UScalarTy.numBits]
  change (UScalar.shiftLeft 1#usize (UScalar.cast .U32 8#usize)) = Result.ok 256#usize
  unfold UScalar.shiftLeft
  simp only [hlt, ↓reduceIte, Result.ok.injEq]
  apply UScalar.val_eq_imp
  change ((1#usize).bv <<< (UScalar.cast .U32 8#usize).val).toNat = (256#usize).val
  rw [hcast, BitVec.toNat_shiftLeft, Nat.shiftLeft_eq]
  have h1 : (1#usize).bv.toNat = 1 := rfl
  have h256 : (256#usize).val = 256 := rfl
  have hlt_pow : 256 < 2 ^ UScalarTy.Usize.numBits := by
    cases System.Platform.numBits_eq with
    | inl h => rw [UScalarTy.numBits, h]; decide
    | inr h => rw [UScalarTy.numBits, h]; decide
  rw [h1, one_mul, h256, Nat.mod_eq_of_lt hlt_pow]

/-- **Discharges `hs256` from Pass 2**: `SUBTREE_LEAVES >>= SharedLoPoints.new` always succeeds (`len = 256`). -/
theorem shared256_ok (hrev : U32ReverseBitsSpec) :
    ∃ shared256 : f5w24_prover.SharedLoPoints,
      (do
        let i ← f5w24_prover.SUBTREE_LEAVES
        f5w24_prover.SharedLoPoints.new i) =
        Result.ok (core.result.Result.Ok shared256) ∧
      shared256.len = 256#usize ∧ shared256.lo_pts.val.length = 256 := by
  obtain ⟨pts, hpts, hlen, hvlen⟩ := shared_lo_points_new_ok hrev 256#usize (by decide)
  refine ⟨pts, ?_, hlen, hvlen⟩
  change Aeneas.Std.bind f5w24_prover.SUBTREE_LEAVES f5w24_prover.SharedLoPoints.new = _
  rw [subtree_leaves_eq_256, bind_ok]; exact hpts

/-- **A3 retry-schedule link with `hs1024` and `hs256` discharged**:
re-instantiates `V2.ProverRefine2.A3_retry_schedule_to_wire_result` without any opaque setup
hypotheses, assuming only `U32ReverseBitsSpec` for `core.num.U32.reverse_bits`. -/
theorem A3_retry_schedule_setup_discharged (O : Bytes → Block) (hH : HostOracle O)
    (hrev : U32ReverseBitsSpec)
    («public» : aspis_statement.pool_v1.f5w24_types.PairForestTerminalStatement24)
    (trace : aspis_statement.pool_v1.f5w24_trace.Trace24)
    (master_seed : Block) (pub : Derivation.Public) (stmt : V2.Sound.RO.Digest) (x : Derivation.Tape)
    (hx0 : x 0 = value master_seed)
    (res : Fin 8 → core.result.Result (alloc.vec.Vec U8 × Array Usize 4#usize) verifier.Error)
    (hattempt : ∀ (shared1024 shared256 : f5w24_prover.SharedLoPoints),
      shared1024.len = 1024#usize → shared256.len = 256#usize →
      ∀ i : Fin 8,
        f5w24_prover.prove_f5w24_attempt f5w24_prover.Host.Insts.Aspis_coreDigestDigest32
          «public» trace shared1024 shared256 () (attemptSeed O master_seed i) =
        Result.ok (res i)) :
    f5w24_prover.MAX_ATTEMPTS = 8#u8 ∧
    (∀ i : Fin 8, i ≠ 0 →
      attemptSeed O master_seed i = O ((Derivation.request pub stmt x (i, 0)).getD [])) ∧
    (f5w24_prover.prove_f5w24_with_master_seed «public» trace transport.Variant.S2 master_seed =
        Result.ok (retryScheduleSpec res 8 0#u8 rfl)) ∧
    (∀ (i : Fin 8) (proof : alloc.vec.Vec U8) (ranks : Array Usize 4#usize),
      (∀ j : Fin 8, j.val < i.val → res j = core.result.Result.Err verifier.Error.Rejected) →
      res i = core.result.Result.Ok (proof, ranks) →
      rustOutcomeToWire (retryScheduleSpec res 8 0#u8 rfl) =
        some (Wire.Result.proof i (V2.ProverRefine2.bytes proof.val))) ∧
    ((∀ j : Fin 8, res j = core.result.Result.Err verifier.Error.Rejected) →
      retryScheduleSpec res 8 0#u8 rfl = core.result.Result.Err verifier.Error.AttemptsExhausted ∧
      rustOutcomeToWire (retryScheduleSpec res 8 0#u8 rfl) = some Wire.Result.exhausted) ∧
    (∀ (i : Fin 8),
      (∀ j : Fin 8, j.val < i.val → res j = core.result.Result.Err verifier.Error.Rejected) →
      res i = core.result.Result.Err verifier.Error.Transcript →
      rustOutcomeToWire (retryScheduleSpec res 8 0#u8 rfl) = some Wire.Result.failedScan) ∧
    (∀ (i : Fin 8),
      (∀ j : Fin 8, j.val < i.val → res j = core.result.Result.Err verifier.Error.Rejected) →
      res i = core.result.Result.Err verifier.Error.Semantic →
      rustOutcomeToWire (retryScheduleSpec res 8 0#u8 rfl) = some Wire.Result.failedSeed) := by
  obtain ⟨s1024, hs1024, hlen1024, _⟩ := shared1024_ok hrev
  obtain ⟨s256, hs256, hlen256, _⟩ := shared256_ok hrev
  exact A3_retry_schedule_to_wire_result O hH «public» trace master_seed pub stmt x hx0
    s1024 s256 hs1024 hs256 res (hattempt s1024 s256 hlen1024 hlen256)

/-! ### Part B: Lazy versus eager private-coin derivation equivalence (`Priv.P11` / `Priv.P12.Wire`) -/

/-- Attempt index owning a scheduled public event. -/
def eventAttempt : Event → Fin 8
  | .inl ((i, _), _) => i
  | .inr (i, _) => i

/-- Two `Online.Coins` bundles agree on all attempts `i ≤ k`. -/
def CoinsAgreeUpto (w1 w2 : Coins) (k : ℕ) : Prop :=
  (∀ i : Fin 8, i.val ≤ k → w1.expansion i = w2.expansion i ∧ w1.ok i = w2.ok i) ∧
  (∀ (t : V2.ZK.Hybrid.Lazy.Forest.Tree) (u : V2.ZK.Hybrid.Lazy.Forest.Leaf), t.1.val ≤ k → w1.salt t u = w2.salt t u)

/-- Two `Log`s agree on all events belonging to attempts `≤ k`. -/
def LogsAgreeUpto (l1 l2 : Log) (k : ℕ) : Prop :=
  ∀ ev : Event, (eventAttempt ev).val ≤ k → l1 ev = l2 ev

/-- Attempt `a` is the stopping attempt on `(e, w, l)`: all earlier attempts `j < a` had valid
private coins and rejected (`isLeft`), and attempt `a` either failed private-coin derivation
(`ok a = false`) or did not reject (`¬ (verdict e l a).isLeft`). -/
def StopsAt (e : Fin orderF ≃ F) (w : Coins) (l : Log) (a : Fin 8) : Prop :=
  (∀ j : Fin 8, j < a → w.ok j = true ∧ (verdict e l j).isLeft) ∧
  (w.ok a = false ∨ ¬ (verdict e l a).isLeft)

theorem live_false_of_gt_stop (e : Fin orderF ≃ F) (w : Coins) (l : Log) (a j : Fin 8)
    (hstop : StopsAt e w l a) (hlt : a < j) : ¬ live e w l j := by
  intro hlive
  have ⟨hok, hleft⟩ := hlive.2 a hlt
  rcases hstop.2 with hfalse | hnotleft
  · rw [hfalse] at hok; exact Bool.false_ne_true hok
  · exact hnotleft hleft

theorem needed_false_of_gt_stop (e : Fin orderF ≃ F) (w : Coins) (l : Log) (a j : Fin 8) (t : ℕ)
    (hstop : StopsAt e w l a) (hlt : a < j) : ¬ needed e w l j t :=
  fun h => live_false_of_gt_stop e w l a j hstop hlt h.1

theorem next_none_of_gt_stop (e : Fin orderF ≃ F) (c : Request) (w : Coins) (l : Log)
    (a : Fin 8) (hstop : StopsAt e w l a) (ev : Event) (hlt : a < eventAttempt ev) :
    next e c w l ev = none := by
  cases ev with
  | inl tv =>
    rcases tv with ⟨⟨i, t⟩, v⟩
    change a < i at hlt
    unfold V2.ZK.Campaign.Seeded.Online.next; dsimp only; rw [ite_eq_right (needed_false_of_gt_stop e w l a i _ hstop hlt)]
  | inr ik =>
    rcases ik with ⟨i, k⟩
    change a < i at hlt
    unfold V2.ZK.Campaign.Seeded.Online.next; dsimp only; rw [ite_eq_right (needed_false_of_gt_stop e w l a i _ hstop hlt)]

private theorem replies_eq_of_logsAgreeUpto (l1 l2 : Log) (k : ℕ) (h : LogsAgreeUpto l1 l2 k)
    (i : Fin 8) (hi : i.val ≤ k) : replies l1 i = replies l2 i := by
  funext j; unfold replies answer
  rw [h (.inr (i, j)) hi]

private theorem root_eq_of_logsAgreeUpto (l1 l2 : Log) (k : ℕ) (h : LogsAgreeUpto l1 l2 k)
    (i : Fin 8) (t : Fin 3) (hi : i.val ≤ k) : root l1 i t = root l2 i t := by
  unfold root answer; rw [h (.inl ((i, t), ⟨0, by decide⟩)) hi]

private theorem verdict_eq_of_logsAgreeUpto (e : Fin orderF ≃ F) (l1 l2 : Log) (k : ℕ)
    (h : LogsAgreeUpto l1 l2 k) (i : Fin 8) (hi : i.val ≤ k) :
    verdict e l1 i = verdict e l2 i := by
  unfold verdict; rw [replies_eq_of_logsAgreeUpto l1 l2 k h i hi]

private theorem live_iff_of_agreeUpto (e : Fin orderF ≃ F) (w1 w2 : Coins) (l1 l2 : Log) (k : ℕ)
    (hw : CoinsAgreeUpto w1 w2 k) (hl : LogsAgreeUpto l1 l2 k) (i : Fin 8) (hi : i.val ≤ k) :
    live e w1 l1 i ↔ live e w2 l2 i := by
  unfold live
  have h1 := (hw.1 i hi).2
  constructor <;> intro ⟨hok, hprev⟩
  · refine ⟨h1 ▸ hok, fun j hj => ?_⟩
    have hjk : j.val ≤ k := le_trans (Nat.le_of_lt hj) hi
    have ⟨hjok, hjv⟩ := hprev j hj
    exact ⟨(hw.1 j hjk).2 ▸ hjok, verdict_eq_of_logsAgreeUpto e l1 l2 k hl j hjk ▸ hjv⟩
  · refine ⟨h1.symm ▸ hok, fun j hj => ?_⟩
    have hjk : j.val ≤ k := le_trans (Nat.le_of_lt hj) hi
    have ⟨hjok, hjv⟩ := hprev j hj
    exact ⟨(hw.1 j hjk).2.symm ▸ hjok, (verdict_eq_of_logsAgreeUpto e l1 l2 k hl j hjk).symm ▸ hjv⟩

private theorem needed_iff_of_agreeUpto (e : Fin orderF ≃ F) (w1 w2 : Coins) (l1 l2 : Log) (k : ℕ)
    (hw : CoinsAgreeUpto w1 w2 k) (hl : LogsAgreeUpto l1 l2 k) (i : Fin 8) (hi : i.val ≤ k) (t : ℕ) :
    needed e w1 l1 i t ↔ needed e w2 l2 i t := by
  unfold needed
  rw [live_iff_of_agreeUpto e w1 w2 l1 l2 k hw hl i hi,
      replies_eq_of_logsAgreeUpto l1 l2 k hl i hi,
      verdict_eq_of_logsAgreeUpto e l1 l2 k hl i hi]

private theorem treeKey_eq_of_agreeUpto (c : Request) (w1 w2 : Coins)
    (l1 l2 : Log) (k : ℕ) (hw : CoinsAgreeUpto w1 w2 k) (hl : LogsAgreeUpto l1 l2 k)
    (i : Fin 8) (t : Fin 3) (hi : i.val ≤ k) (v : V2.ZK.Hybrid.Lazy.Forest.Vertex) :
    treeKey c w1 l1 (i, t) v = treeKey c w2 l2 (i, t) v := by
  unfold treeKey
  cases hv : V2.ZK.Hybrid.Lazy.Forest.Derivation.Extended.vertex.symm v with
  | inl u =>
    dsimp only
    rw [(hw.1 i hi).1, replies_eq_of_logsAgreeUpto l1 l2 k hl i hi, hw.2 (i, t) u hi]
  | inr p =>
    dsimp only
    unfold answer
    rw [hl (.inl ((i, t), V2.ZK.Hybrid.Lazy.Forest.left p)) hi,
        hl (.inl ((i, t), V2.ZK.Hybrid.Lazy.Forest.right p)) hi]

private theorem transcript_eq_of_agreeUpto (e : Fin orderF ≃ F) (c : Request) (w1 w2 : Coins)
    (l1 l2 : Log) (k : ℕ) (hw : CoinsAgreeUpto w1 w2 k) (hl : LogsAgreeUpto l1 l2 k)
    (i : Fin 8) (hi : i.val ≤ k) (j : Fin 245) :
    V2.ZK.Campaign.Seeded.Online.transcript e c w1 l1 i j =
    V2.ZK.Campaign.Seeded.Online.transcript e c w2 l2 i j := by
  unfold V2.ZK.Campaign.Seeded.Online.transcript
  have hr : replies l1 i = replies l2 i := replies_eq_of_logsAgreeUpto l1 l2 k hl i hi
  have hrt0 : root l1 i 0 = root l2 i 0 := root_eq_of_logsAgreeUpto l1 l2 k hl i 0 hi
  have hbody (r n : ℕ) : body c w1 l1 i r n = body c w2 l2 i r n := by
    unfold body words
    rw [root_eq_of_logsAgreeUpto l1 l2 k hl i 1 hi,
        root_eq_of_logsAgreeUpto l1 l2 k hl i 2 hi,
        (hw.1 i hi).1, hr]
  simp only [hr, hrt0, hbody]

private theorem next_eq_of_agreeUpto (e : Fin orderF ≃ F) (c : Request) (w1 w2 : Coins)
    (l1 l2 : Log) (k : ℕ) (hw : CoinsAgreeUpto w1 w2 k) (hl : LogsAgreeUpto l1 l2 k)
    (ev : Event) (hev : (eventAttempt ev).val ≤ k) :
    V2.ZK.Campaign.Seeded.Online.next e c w1 l1 ev =
    V2.ZK.Campaign.Seeded.Online.next e c w2 l2 ev := by
  cases ev with
  | inl tv =>
    rcases tv with ⟨⟨i, t⟩, v⟩
    change i.val ≤ k at hev
    change (if needed e w1 l1 i (if t = 2 then 200 else 0) then some (treeKey c w1 l1 (i, t) v) else none) =
           (if needed e w2 l2 i (if t = 2 then 200 else 0) then some (treeKey c w2 l2 (i, t) v) else none)
    have hiff := needed_iff_of_agreeUpto e w1 w2 l1 l2 k hw hl i hev (if t = 2 then 200 else 0)
    by_cases hn : needed e w1 l1 i (if t = 2 then 200 else 0)
    · rw [ite_eq_left hn, ite_eq_left (hiff.mp hn), treeKey_eq_of_agreeUpto c w1 w2 l1 l2 k hw hl i t hev v]
    · rw [ite_eq_right hn, ite_eq_right (mt hiff.mpr hn)]
  | inr ik =>
    rcases ik with ⟨i, j⟩
    change i.val ≤ k at hev
    change (if needed e w1 l1 i j.val then V2.ZK.Campaign.Seeded.Online.transcript e c w1 l1 i j else none) =
           (if needed e w2 l2 i j.val then V2.ZK.Campaign.Seeded.Online.transcript e c w2 l2 i j else none)
    have hiff := needed_iff_of_agreeUpto e w1 w2 l1 l2 k hw hl i hev j.val
    by_cases hn : needed e w1 l1 i j.val
    · rw [ite_eq_left hn, ite_eq_left (hiff.mp hn), transcript_eq_of_agreeUpto e c w1 w2 l1 l2 k hw hl i hev j]
    · rw [ite_eq_right hn, ite_eq_right (mt hiff.mpr hn)]

/-- `order` visits events strictly in attempt order: `(order ev).val / widthAttempt = (eventAttempt ev).val`. -/
theorem order_attempt (ev : Event) :
    (order ev).val / widthAttempt = (eventAttempt ev).val := by
  have h1 : (order ev).val = (finProdFinEquiv (tick ev)).val := rfl
  rw [h1]
  have h2 : (finProdFinEquiv (tick ev)).val = (tick ev).1.val * widthAttempt + (tick ev).2.val := by
    simp [finProdFinEquiv, Nat.mul_comm, Nat.add_comm]
  rw [h2]
  have hlt := (tick ev).2.isLt
  have hdiv : ((tick ev).1.val * widthAttempt + (tick ev).2.val) / widthAttempt = (tick ev).1.val := by
    have hpos : 0 < widthAttempt := by unfold widthAttempt widthTree N; decide
    rw [Nat.mul_comm, Nat.mul_add_div hpos, Nat.div_eq_of_lt hlt, add_zero]
  rw [hdiv]
  cases ev with
  | inl tv => rcases tv with ⟨⟨i, t⟩, v⟩; rfl
  | inr ik => rcases ik with ⟨i, k⟩; rfl

theorem order_symm_attempt (idx : Fin (8 * widthAttempt)) :
    (eventAttempt (order.symm idx)).val = idx.val / widthAttempt := by
  have h := order_attempt (order.symm idx)
  rw [Equiv.apply_symm_apply] at h
  exact h.symm

/-- Monotonicity of `fill`: once an event sequence only visits events of attempts `> a`,
`fill` never modifies any event of attempts `≤ a`. -/
private theorem fill_preserves_le (e : Fin orderF ≃ F) (c : Request) (w : Coins)
    (f : Bytes → V2.Sound.RO.Digest) (a : ℕ) :
    ∀ (m : ℕ) (p : Fin m → Event) (l : Log),
      (∀ i : Fin m, a < (eventAttempt (p i)).val) →
      LogsAgreeUpto (fill e c w f m p l) l a := by
  intro m; induction m with
  | zero => intro p l _ ev _; rfl
  | succ m ih =>
    intro p l hgt ev hev
    unfold V2.ZK.Campaign.Seeded.Online.fill
    have hrec : LogsAgreeUpto (record l (p 0) (next e c w l (p 0)) (f (askKey c (next e c w l (p 0))))) l a := by
      intro ev' hev'
      unfold record
      have hne : ev' ≠ p 0 := by intro h; subst h; have := hgt 0; omega
      exact Function.update_of_ne hne _ _
    have h1 := ih (Fin.tail p) (record l (p 0) (V2.ZK.Campaign.Seeded.Online.next e c w l (p 0)) (f (askKey c (V2.ZK.Campaign.Seeded.Online.next e c w l (p 0))))) (fun i => hgt i.succ) ev hev
    exact h1.trans (hrec ev hev)

/-- If `w` stops at attempt `a` once attempts `0..a` have been filled, then every remaining step
`p i` with `eventAttempt (p i) > a` produces `next = none` and leaves the log unchanged
(recording `none`). -/
private theorem fill_stopped_tail (e : Fin orderF ≃ F) (c : Request) (w : Coins)
    (f : Bytes → V2.Sound.RO.Digest) (a : Fin 8) :
    ∀ (m : ℕ) (p : Fin m → Event) (l : Log),
      StopsAt e w l a →
      (∀ i : Fin m, a < eventAttempt (p i)) →
      (∀ i : Fin m, l (p i) = none) →
      fill e c w f m p l = l := by
  intro m; induction m with
  | zero => intro _ _ _ _ _; rfl
  | succ m ih =>
    intro p l hstop hgt hnone
    unfold V2.ZK.Campaign.Seeded.Online.fill; dsimp only
    have hn : V2.ZK.Campaign.Seeded.Online.next e c w l (p 0) = none := next_none_of_gt_stop e c w l a hstop (p 0) (hgt 0)
    have hupd : record l (p 0) (next e c w l (p 0)) (f (askKey c (next e c w l (p 0)))) = l := by
      rw [hn]; unfold record; funext ev
      by_cases h : ev = p 0
      · subst h; rw [Function.update_self]; exact (hnone 0).symm
      · exact Function.update_of_ne h _ _
    rw [hupd]
    exact ih (Fin.tail p) l hstop (fun i => hgt i.succ) (fun i => hnone i.succ)

/-- **Exact stopping-prefix invariance of `fill`, `finish`, and `Wire.serialise`**:
Let `w1, w2 : Online.Coins` agree on all attempts `0..a` (`CoinsAgreeUpto w1 w2 a.val`), and
suppose `w1` stops at attempt `a` (either `w1.ok a = false`, or `verdict e l1 a` is not `isLeft`).
Then:
1. `fill` produces the **exact same full 8-attempt `Log`** on `w1` and `w2`;
2. `Online.finish e w1 l1 = Online.finish e w2 l2`;
3. `Wire.serialise (Online.finish e w1 l1) = Wire.serialise (Online.finish e w2 l2)`.

Thus no private coin from any attempt `j > a` affects the public log, the `Outcome`, or the
serialised `Wire.Result`. -/
private theorem fill_congr (e : Fin orderF ≃ F) (c : Request) (w : Coins) (f : Bytes → V2.Sound.RO.Digest)
    (m1 m2 : ℕ) (hm : m1 = m2) (p1 : Fin m1 → Event) (p2 : Fin m2 → Event)
    (hp : ∀ i : Fin m1, p1 i = p2 ⟨i.val, hm ▸ i.isLt⟩) (l0 : Log) :
    V2.ZK.Campaign.Seeded.Online.fill e c w f m1 p1 l0 =
    V2.ZK.Campaign.Seeded.Online.fill e c w f m2 p2 l0 := by
  subst hm; rw [funext hp]

private theorem fill_split (e : Fin orderF ≃ F) (c : Request) (w : Coins) (f : Bytes → V2.Sound.RO.Digest) :
    ∀ (n1 n2 : ℕ) (p : Fin (n1 + n2) → Event) (l0 : Log),
      V2.ZK.Campaign.Seeded.Online.fill e c w f (n1 + n2) p l0 =
        V2.ZK.Campaign.Seeded.Online.fill e c w f n2 (fun j => p ⟨n1 + j.val, by omega⟩)
          (V2.ZK.Campaign.Seeded.Online.fill e c w f n1 (fun i => p ⟨i.val, by omega⟩) l0) := by
  intro n1; induction n1 with
  | zero =>
    intro n2 p l0
    exact fill_congr e c w f (0 + n2) n2 (Nat.zero_add n2) p _ (fun i => by congr 1; apply Fin.ext; simp) l0
  | succ n1 ih =>
    intro n2 p l0
    let p' : Fin ((n1 + n2) + 1) → Event := fun j => p ⟨j.val, by omega⟩
    rw [fill_congr e c w f (n1 + 1 + n2) ((n1 + n2) + 1) (by omega) p p' (fun _ => rfl) l0]
    conv_lhs => unfold V2.ZK.Campaign.Seeded.Online.fill
    dsimp only
    rw [ih n2 (Fin.tail p') _]
    have h1 : (fun j : Fin n2 => Fin.tail p' ⟨n1 + j.val, by omega⟩) = (fun j : Fin n2 => p ⟨n1 + 1 + j.val, by omega⟩) := by
      funext j; dsimp only [Fin.tail, Fin.succ, p']; congr 1; apply Fin.ext; dsimp only; omega
    have h2 : (fun i : Fin n1 => Fin.tail p' ⟨i.val, by omega⟩) = Fin.tail (fun k : Fin (n1 + 1) => p ⟨k.val, by omega⟩) := by
      funext i; rfl
    rw [h1, h2]; rfl

theorem fill_and_finish_indep_after_stop (e : Fin orderF ≃ F) (c : Request)
    (w1 w2 : Coins) (f : Bytes → V2.Sound.RO.Digest) (a : Fin 8)
    (hw : CoinsAgreeUpto w1 w2 a.val)
    (hstop : StopsAt e w1 (fill e c w1 f (8 * widthAttempt) order.symm (fun _ => none)) a) :
    let l1 := fill e c w1 f (8 * widthAttempt) order.symm (fun _ => none)
    let l2 := fill e c w2 f (8 * widthAttempt) order.symm (fun _ => none)
    l1 = l2 ∧
    finish e w1 l1 = finish e w2 l2 ∧
    Wire.serialise (finish e w1 l1) = Wire.serialise (finish e w2 l2) := by
  -- Split `order.symm` at `cut = (a.val + 1) * widthAttempt`!
  let cut : ℕ := (a.val + 1) * widthAttempt
  have hcut_le : cut ≤ 8 * widthAttempt := by
    have ha := a.isLt; exact Nat.mul_le_mul_right widthAttempt (by omega)
  let p_all : Fin (cut + (8 * widthAttempt - cut)) → Event :=
    fun idx => order.symm ⟨idx.val, by omega⟩
  have hfill_rew (w : Coins) :
      V2.ZK.Campaign.Seeded.Online.fill e c w f (8 * widthAttempt) order.symm (fun _ => none) =
        V2.ZK.Campaign.Seeded.Online.fill e c w f (cut + (8 * widthAttempt - cut)) p_all (fun _ => none) :=
    fill_congr e c w f (8 * widthAttempt) (cut + (8 * widthAttempt - cut)) (Nat.add_sub_of_le hcut_le).symm
      order.symm p_all (fun i => rfl) (fun _ => none)
  let p_pre : Fin cut → Event := fun i => order.symm ⟨i.val, by omega⟩
  let p_suf : Fin (8 * widthAttempt - cut) → Event := fun j => order.symm ⟨cut + j.val, by omega⟩
  have hpre_le (i : Fin cut) : (eventAttempt (p_pre i)).val ≤ a.val := by
    rw [order_symm_attempt]
    have hi : i.val < (a.val + 1) * widthAttempt := i.isLt
    have hpos : 0 < widthAttempt := by unfold widthAttempt widthTree N; decide
    exact Nat.lt_succ_iff.mp ((Nat.div_lt_iff_lt_mul hpos).mpr hi)
  have hsuf_gt (j : Fin (8 * widthAttempt - cut)) : a < eventAttempt (p_suf j) := by
    change a.val < (eventAttempt (p_suf j)).val
    rw [order_symm_attempt]
    have hpos : 0 < widthAttempt := by unfold widthAttempt widthTree N; decide
    have hge : (a.val + 1) * widthAttempt ≤ cut + j.val := Nat.le_add_right _ _
    have hdiv := Nat.div_le_div_right (c := widthAttempt) hge
    rw [Nat.mul_div_cancel _ hpos] at hdiv
    exact Nat.lt_of_lt_of_le (Nat.lt_succ_self a.val) hdiv
  -- On prefix `p_pre`, `fill` agrees identically on `w1` and `w2`!
  have hpre_eq : ∀ (m : ℕ) (p : Fin m → Event) (l : Log),
      (∀ i : Fin m, (eventAttempt (p i)).val ≤ a.val) →
      fill e c w1 f m p l = fill e c w2 f m p l := by
    intro m; induction m with
    | zero => intro _ _ _; rfl
    | succ m ih =>
      intro p l hle
      unfold V2.ZK.Campaign.Seeded.Online.fill
      have hne : next e c w1 l (p 0) = next e c w2 l (p 0) :=
        next_eq_of_agreeUpto e c w1 w2 l l a.val hw (fun _ _ => rfl) (p 0) (hle 0)
      rw [hne]
      exact ih (Fin.tail p) _ (fun i => hle i.succ)
  let l_pre := fill e c w1 f cut p_pre (fun _ => none)
  have hl_pre_eq : fill e c w2 f cut p_pre (fun _ => none) = l_pre :=
    (hpre_eq cut p_pre (fun _ => none) hpre_le).symm
  -- On `l_pre`, all events in `p_suf` are still `none`!
  have hpre_none_suf : ∀ (m : ℕ) (p : Fin m → Event) (l : Log) (ev : Event),
      (∀ i : Fin m, p i ≠ ev) → l ev = none → fill e c w1 f m p l ev = none := by
    intro m; induction m with
    | zero => intro _ _ _ _ h; exact h
    | succ m ih =>
      intro p l ev hne hl0
      unfold V2.ZK.Campaign.Seeded.Online.fill
      apply ih (Fin.tail p) _ ev (fun i => hne i.succ)
      unfold record; rw [Function.update_of_ne (Ne.symm (hne 0))]; exact hl0
  have hl_pre_suf_none (j : Fin (8 * widthAttempt - cut)) : l_pre (p_suf j) = none := by
    apply hpre_none_suf cut p_pre (fun _ => none) (p_suf j)
    · intro i heq
      have h1 := hpre_le i; have h2 := hsuf_gt j
      rw [heq] at h1; exact Nat.not_lt.mpr h1 h2
    · rfl
  -- From `hstop` on the full log `l1`, deduce `StopsAt e w1 l_pre a` (since `p_suf` doesn't touch attempts ≤ a)!
  have hl1_eq_suf : V2.ZK.Campaign.Seeded.Online.fill e c w1 f (8 * widthAttempt) order.symm (fun _ => none) =
      V2.ZK.Campaign.Seeded.Online.fill e c w1 f (8 * widthAttempt - cut) p_suf l_pre := by
    rw [hfill_rew w1, fill_split e c w1 f cut (8 * widthAttempt - cut) p_all (fun _ => none)]
  have hl2_eq_suf : V2.ZK.Campaign.Seeded.Online.fill e c w2 f (8 * widthAttempt) order.symm (fun _ => none) =
      V2.ZK.Campaign.Seeded.Online.fill e c w2 f (8 * widthAttempt - cut) p_suf l_pre := by
    rw [hfill_rew w2, fill_split e c w2 f cut (8 * widthAttempt - cut) p_all (fun _ => none)]
    exact congrArg (V2.ZK.Campaign.Seeded.Online.fill e c w2 f (8 * widthAttempt - cut) p_suf) hl_pre_eq
  have hagree_l1 : LogsAgreeUpto (fill e c w1 f (8 * widthAttempt) order.symm (fun _ => none)) l_pre a.val := by
    rw [hl1_eq_suf]
    exact fill_preserves_le e c w1 f a.val _ p_suf l_pre (fun j => hsuf_gt j)
  have hstop_pre1 : StopsAt e w1 l_pre a := by
    refine ⟨fun j hj => ?_, ?_⟩
    · have ⟨hok, hv⟩ := hstop.1 j hj
      exact ⟨hok, verdict_eq_of_logsAgreeUpto e _ l_pre a.val hagree_l1 j (Nat.le_of_lt hj) ▸ hv⟩
    · rcases hstop.2 with hf | hnv
      · exact Or.inl hf
      · exact Or.inr (by rwa [← verdict_eq_of_logsAgreeUpto e _ l_pre a.val hagree_l1 a le_rfl])
  have hstop_pre2 : StopsAt e w2 l_pre a := by
    refine ⟨fun j hj => ?_, ?_⟩
    · have ⟨hok, hv⟩ := hstop_pre1.1 j hj
      exact ⟨(hw.1 j (Nat.le_of_lt hj)).2 ▸ hok, hv⟩
    · rcases hstop_pre1.2 with hf | hnv
      · exact Or.inl ((hw.1 a le_rfl).2 ▸ hf)
      · exact Or.inr hnv
  -- Therefore BOTH tails are no-ops, so `l1 = l_pre = l2`!
  have hl1_eq : fill e c w1 f (8 * widthAttempt) order.symm (fun _ => none) = l_pre := by
    rw [hl1_eq_suf]; exact fill_stopped_tail e c w1 f a _ p_suf l_pre hstop_pre1 hsuf_gt hl_pre_suf_none
  have hl2_eq : fill e c w2 f (8 * widthAttempt) order.symm (fun _ => none) = l_pre := by
    rw [hl2_eq_suf]; exact fill_stopped_tail e c w2 f a _ p_suf l_pre hstop_pre2 hsuf_gt hl_pre_suf_none
  have hl_eq : fill e c w1 f (8 * widthAttempt) order.symm (fun _ => none) =
      fill e c w2 f (8 * widthAttempt) order.symm (fun _ => none) := hl1_eq.trans hl2_eq.symm
  -- Now prove `finish e w1 l_pre = finish e w2 l_pre`!
  have hlive_eq (i : Fin 8) : live e w1 l_pre i ↔ live e w2 l_pre i := by
    by_cases hi : i.val ≤ a.val
    · exact live_iff_of_agreeUpto e w1 w2 l_pre l_pre a.val hw (fun _ _ => rfl) i hi
    · have hgt : a < i := by change a.val < i.val; omega
      exact ⟨fun h => absurd h (live_false_of_gt_stop e w1 l_pre a i hstop_pre1 hgt),
             fun h => absurd h (live_false_of_gt_stop e w2 l_pre a i hstop_pre2 hgt)⟩
  have hfin_eq : finish e w1 l_pre = finish e w2 l_pre := by
    unfold finish
    have hiff1 : (∃ i, live e w1 l_pre i ∧ verdict e l_pre i = .inr (some (challenges (replies l_pre i)))) ↔
        (∃ i, live e w2 l_pre i ∧ verdict e l_pre i = .inr (some (challenges (replies l_pre i)))) := by
      simp_rw [hlive_eq]
    have hiff2 : (∃ i, live e w1 l_pre i ∧ verdict e l_pre i = .inr none) ↔
        (∃ i, live e w2 l_pre i ∧ verdict e l_pre i = .inr none) := by
      simp_rw [hlive_eq]
    by_cases h1 : ∃ i, live e w1 l_pre i ∧ verdict e l_pre i = .inr (some (challenges (replies l_pre i)))
    · have h1' := hiff1.mp h1
      rw [dite_eq_left h1, dite_eq_left h1']
      -- Both `h1.choose` and `h1'.choose` MUST equal `a` (unique live non-left attempt)!
      have huniq (w : Coins) (hs : StopsAt e w l_pre a) (i : Fin 8)
          (hli : live e w l_pre i) (hvi : verdict e l_pre i = .inr (some (challenges (replies l_pre i)))) :
          i = a := by
        by_contra hne
        rcases lt_or_gt_of_ne hne with hlt | hgt
        · have hl := (hs.1 i hlt).2; rw [hvi] at hl; simp at hl
        · exact live_false_of_gt_stop e w l_pre a i hs hgt hli
      have hc1 : h1.choose = a := huniq w1 hstop_pre1 _ h1.choose_spec.1 h1.choose_spec.2
      have hc2 : h1'.choose = a := huniq w2 hstop_pre2 _ h1'.choose_spec.1 h1'.choose_spec.2
      rw [hc1, hc2]
    · have h1' : ¬ ∃ i, live e w2 l_pre i ∧ verdict e l_pre i = .inr (some (challenges (replies l_pre i))) :=
        mt hiff1.mpr h1
      rw [dite_eq_right h1, dite_eq_right h1']
      by_cases h2 : ∃ i, live e w1 l_pre i ∧ verdict e l_pre i = .inr none
      · rw [ite_eq_left h2, ite_eq_left (hiff2.mp h2)]
      · rw [ite_eq_right h2, ite_eq_right (mt hiff2.mpr h2)]
        -- If neither `h1` nor `h2` holds, then `w1.ok a = false` (otherwise `a` is live and non-left, so `verdict` is `.inr ...`!)
        have hok_false1 : w1.ok a = false := by
          rcases hstop_pre1.2 with hf | hnv
          · exact hf
          · by_contra hne
            have htrue : w1.ok a = true := Bool.eq_true_of_not_eq_false hne
            have hlive_a : live e w1 l_pre a := ⟨htrue, hstop_pre1.1⟩
            cases hv : verdict e l_pre a with
            | inl _ => rw [hv] at hnv; exact hnv rfl
            | inr opt =>
              cases opt with
              | none => exact h2 ⟨a, hlive_a, hv⟩
              | some ch =>
                -- Look at `V2.ZK.StrictRank.check`: `.inr (some ch)` has `ch = challenges (replies l_pre a)`!
                have hch : ch = challenges (replies l_pre a) := by
                  unfold verdict V2.ZK.StrictRank.check at hv; dsimp only at hv
                  split_ifs at hv <;> simp at hv
                  exact hv.symm
                exact h1 ⟨a, hlive_a, hch ▸ hv⟩
        have hok_false2 : w2.ok a = false := (hw.1 a le_rfl).2 ▸ hok_false1
        have hnot1 : ¬ ∀ i, w1.ok i = true := fun hall => by have := hall a; rw [hok_false1] at this; exact Bool.false_ne_true this
        have hnot2 : ¬ ∀ i, w2.ok i = true := fun hall => by have := hall a; rw [hok_false2] at this; exact Bool.false_ne_true this
        rw [ite_eq_right hnot1, ite_eq_right hnot2]
  dsimp only
  refine ⟨hl_eq, ?_, ?_⟩
  · rw [hl1_eq, hl2_eq]; exact hfin_eq
  · rw [hl1_eq, hl2_eq, hfin_eq]

/-- **Interactive-game stopping-prefix invariance (`V2.ZK.Hybrid.Lazy.Secret.real [] (Online.issue ...) h`)**:
When `w1` and `w2` agree on attempts `0..a` and `w1` stops at attempt `a` on oracle `h.base`,
running `Online.issue e w1 c cont` and `Online.issue e w2 c cont` from cache `h` yields the
**exact same `PMF View`** (identical public-oracle queries, identical cache updates, identical
`Outcome` passed to `cont`). -/
theorem issue_real_indep_after_stop {View : Type} {a_sz n r : ℕ}
    (e : Fin orderF ≃ F) (c : Request) (cont : Outcome → Game View n r)
    (h : CacheAt a_sz) (w1 w2 : Coins) (stop : Fin 8)
    (hw : CoinsAgreeUpto w1 w2 stop.val)
    (hstop : StopsAt e w1 (fill e c w1 h.base (8 * widthAttempt) order.symm (fun _ => none)) stop) :
    V2.ZK.Hybrid.Lazy.Secret.real [] (issue e w1 c cont) h = V2.ZK.Hybrid.Lazy.Secret.real [] (issue e w2 c cont) h := by
  have ⟨hl_eq, hfin_eq, _⟩ := fill_and_finish_indep_after_stop e c w1 w2 h.base stop hw hstop
  -- Prove `drive` produces the exact same `CacheAt` and `V2.ZK.Hybrid.Lazy.Secret.real` step-by-step using `recorded`!
  -- Actually, `drive` queries `askKey c (next e c w l (p i))`, which is IDENTICAL at every step!
  have hdrive_eq : ∀ (m : ℕ) (p : Fin m → Event) (k : ℕ) (h0 : CacheAt k) (l : Log),
      (∀ (j : ℕ) (hj : j < m),
        let l_j := fill e c w1 h0.base j (fun t => p ⟨t.val, by omega⟩) l
        next e c w1 l_j (p ⟨j, hj⟩) = next e c w2 l_j (p ⟨j, hj⟩)) →
      finish e w1 (fill e c w1 h0.base m p l) = finish e w2 (fill e c w2 h0.base m p l) →
      V2.ZK.Hybrid.Lazy.Secret.real [] (drive e c w1 (fun log => cont (finish e w1 log)) m p l) h0 =
      V2.ZK.Hybrid.Lazy.Secret.real [] (drive e c w2 (fun log => cont (finish e w2 log)) m p l) h0 := by
    intro m; induction m with
    | zero =>
      intro p k h0 l _ hfin
      unfold drive; unfold V2.ZK.Campaign.Seeded.Online.fill at hfin; rw [hfin]
    | succ m ih =>
      intro p k h0 l hstep hfin
      have h0_eq := hstep 0 (Nat.zero_lt_succ m)
      unfold V2.ZK.Campaign.Seeded.Online.fill at h0_eq
      change next e c w1 l (p 0) = next e c w2 l (p 0) at h0_eq
      unfold drive V2.ZK.Hybrid.Lazy.Secret.real
      rw [h0_eq]
      let u := next e c w2 l (p 0)
      let l' := record l (p 0) u (h0.base (askKey c u))
      apply ih (Fin.tail p) (k + 1) (add h0 (askKey c u)) l'
      · intro j hj
        have hs := hstep (j + 1) (Nat.succ_lt_succ hj)
        have hbase_eq : (add h0 (askKey c u)).base = h0.base := rfl
        rw [hbase_eq]
        have hfill_s : V2.ZK.Campaign.Seeded.Online.fill e c w1 h0.base (j + 1) (fun t : Fin (j + 1) => p ⟨t.val, by omega⟩) l =
            V2.ZK.Campaign.Seeded.Online.fill e c w1 h0.base j (fun t : Fin j => Fin.tail p ⟨t.val, by omega⟩) l' := by
          change V2.ZK.Campaign.Seeded.Online.fill e c w1 h0.base j
            (Fin.tail (fun t : Fin (j + 1) => p ⟨t.val, by omega⟩))
            (record l (p 0) (V2.ZK.Campaign.Seeded.Online.next e c w1 l (p 0))
              (h0.base (askKey c (V2.ZK.Campaign.Seeded.Online.next e c w1 l (p 0))))) = _
          rw [h0_eq]; rfl
        rw [← hfill_s]; exact hs
      · have hbase_eq : (add h0 (askKey c u)).base = h0.base := rfl
        rw [hbase_eq]
        have h1 : V2.ZK.Campaign.Seeded.Online.fill e c w1 h0.base (m + 1) p l =
            V2.ZK.Campaign.Seeded.Online.fill e c w1 h0.base m (Fin.tail p) l' := by
          change V2.ZK.Campaign.Seeded.Online.fill e c w1 h0.base m (Fin.tail p)
            (record l (p 0) (V2.ZK.Campaign.Seeded.Online.next e c w1 l (p 0))
              (h0.base (askKey c (V2.ZK.Campaign.Seeded.Online.next e c w1 l (p 0))))) = _
          rw [h0_eq]
        have h2 : V2.ZK.Campaign.Seeded.Online.fill e c w2 h0.base (m + 1) p l =
            V2.ZK.Campaign.Seeded.Online.fill e c w2 h0.base m (Fin.tail p) l' := rfl
        rw [← h1, ← h2]; exact hfin
  unfold V2.ZK.Campaign.Seeded.Online.issue
  apply hdrive_eq (8 * widthAttempt) order.symm a_sz h (fun _ => none)
  · intro j hj
    -- For every step `j`, either `eventAttempt (order.symm j) ≤ stop` (so `w1, w2` agree)
    -- or `eventAttempt (order.symm j) > stop` (so both `next` return `none`!).
    let ev := order.symm ⟨j, hj⟩
    let l_j := fill e c w1 h.base j (fun t : Fin j => order.symm ⟨t.val, by omega⟩) (fun _ => none)
    by_cases hle : (eventAttempt ev).val ≤ stop.val
    · exact next_eq_of_agreeUpto e c w1 w2 l_j l_j stop.val hw (fun _ _ => rfl) ev hle
    · have hgt : stop < eventAttempt ev := by change stop.val < (eventAttempt ev).val; omega
      -- Every remaining event at index ≥ j has attempt > stop, so `l_j` agrees with full `l1` on attempts ≤ stop!
      have hrem_gt : ∀ k : Fin (8 * widthAttempt - j), stop.val < (eventAttempt (order.symm ⟨j + k.val, by omega⟩)).val := by
        intro k
        rw [order_symm_attempt]
        have hev_eq : (eventAttempt ev).val = j / widthAttempt := order_symm_attempt ⟨j, hj⟩
        have hgt_nat : stop.val < j / widthAttempt := by rw [← hev_eq]; exact hgt
        have hdiv_le : j / widthAttempt ≤ (j + k.val) / widthAttempt := Nat.div_le_div_right (Nat.le_add_right j k.val)
        exact Nat.lt_of_lt_of_le hgt_nat hdiv_le
      have hfull_split : fill e c w1 h.base (8 * widthAttempt) order.symm (fun _ => none) =
          fill e c w1 h.base (8 * widthAttempt - j) (fun k => order.symm ⟨j + k.val, by omega⟩) l_j := by
        have heq : V2.ZK.Campaign.Seeded.Online.fill e c w1 h.base (8 * widthAttempt) order.symm (fun _ => none) =
            V2.ZK.Campaign.Seeded.Online.fill e c w1 h.base (j + (8 * widthAttempt - j))
              (fun t => order.symm ⟨t.val, by omega⟩) (fun _ => none) :=
          fill_congr e c w1 h.base (8 * widthAttempt) (j + (8 * widthAttempt - j)) (Nat.add_sub_of_le (Nat.le_of_lt hj)).symm
            order.symm _ (fun _ => rfl) (fun _ => none)
        rw [heq, fill_split e c w1 h.base j (8 * widthAttempt - j)]
      have hagree : LogsAgreeUpto (fill e c w1 h.base (8 * widthAttempt) order.symm (fun _ => none)) l_j stop.val := by
        rw [hfull_split]
        exact fill_preserves_le e c w1 h.base stop.val _ _ l_j hrem_gt
      have hstop1 : StopsAt e w1 l_j stop := by
        refine ⟨fun i hi => ?_, ?_⟩
        · have ⟨hok, hv⟩ := hstop.1 i hi
          exact ⟨hok, verdict_eq_of_logsAgreeUpto e _ l_j stop.val hagree i (Nat.le_of_lt hi) ▸ hv⟩
        · rcases hstop.2 with hf | hnv
          · exact Or.inl hf
          · exact Or.inr (by rwa [← verdict_eq_of_logsAgreeUpto e _ l_j stop.val hagree stop le_rfl])
      have hstop2 : StopsAt e w2 l_j stop := by
        refine ⟨fun i hi => ?_, ?_⟩
        · have ⟨hok, hv⟩ := hstop1.1 i hi
          exact ⟨(hw.1 i (Nat.le_of_lt hi)).2 ▸ hok, hv⟩
        · rcases hstop1.2 with hf | hnv
          · exact Or.inl ((hw.1 stop le_rfl).2 ▸ hf)
          · exact Or.inr hnv
      change V2.ZK.Campaign.Seeded.Online.next e c w1 l_j ev = V2.ZK.Campaign.Seeded.Online.next e c w2 l_j ev
      rw [next_none_of_gt_stop e c w1 l_j stop hstop1 ev hgt,
          next_none_of_gt_stop e c w2 l_j stop hstop2 ev hgt]
  · exact hfin_eq

/-- Truncate a `Coins` bundle after attempt `a`: retain attempts `0..a` verbatim and replace
all attempts `j > a` with fixed dummy values (`default`). -/
def truncateCoinsAfter (w : Coins) (a : Fin 8) (dummy : Coins) : Coins where
  expansion := fun i => if i.val ≤ a.val then w.expansion i else dummy.expansion i
  ok := fun i => if i.val ≤ a.val then w.ok i else dummy.ok i
  salt := fun t u => if t.1.val ≤ a.val then w.salt t u else dummy.salt t u

/-- Stopping index of `(e, c, w, f)`: the earliest attempt `a` where `StopsAt` holds, or `7`
if all 8 attempts are valid and reject. -/
def stopIndex (e : Fin orderF ≃ F) (c : Request) (w : Coins) (f : Bytes → V2.Sound.RO.Digest) : Fin 8 :=
  let l := fill e c w f (8 * widthAttempt) order.symm (fun _ => none)
  earliest (fun a : Fin 8 => w.ok a = false ∨ ¬ (verdict e l a).isLeft)

/-- Lazy execution of `Online.issue`: only attempts `0 .. stopIndex e c w h.base` use `w`'s
private coins; all attempts strictly after the stopping attempt are replaced with fixed dummy coins
(never derived). -/
def lazyIssue {View : Type} {n r : ℕ} (e : Fin orderF ≃ F) (c : Request)
    (w dummy : Coins) (f : Bytes → V2.Sound.RO.Digest) (cont : Outcome → Game View n r) :
    Game View n (r + 8 * widthAttempt) :=
  issue e (truncateCoinsAfter w (stopIndex e c w f) dummy) c cont

/-- **Headline A3 lazy-versus-eager private-coin equivalence (`TV = 0`)**:
For EVERY `Coins` bundle `w` (and hence after binding over `Online.freshCoins e`), replacing
all private coins of attempts strictly after the stopping attempt `stopIndex` with arbitrary
fixed `dummy` coins leaves:
1. the full public-oracle `Log`,
2. `Online.Outcome`,
3. `Wire.Result` (`Wire.serialise`), AND
4. the interactive game distribution `V2.ZK.Hybrid.Lazy.Secret.real [] (Online.issue e w c cont) h`
**identically unchanged (`=`, statistical distance `0`)**.
Consequently, lazy private-coin derivation (deriving attempt `i` only when attempts `< i`
rejected) has the **exact same PMF** (`TV = 0`) as eager 8-attempt derivation `Online.freshCoins e`. -/
theorem lazy_eq_eager_private_coins {View : Type} {a_sz n r : ℕ}
    (e : Fin orderF ≃ F) (c : Request) (cont : Outcome → Game View n r)
    (h : CacheAt a_sz) (dummy : Coins) :
    (∀ w : Coins,
      V2.ZK.Hybrid.Lazy.Secret.real [] (lazyIssue e c w dummy h.base cont) h =
      V2.ZK.Hybrid.Lazy.Secret.real [] (issue e w c cont) h) ∧
    ((freshCoins e).bind (fun w => V2.ZK.Hybrid.Lazy.Secret.real [] (lazyIssue e c w dummy h.base cont) h) =
     (freshCoins e).bind (fun w => V2.ZK.Hybrid.Lazy.Secret.real [] (issue e w c cont) h)) := by
  have hpt : ∀ w : Coins,
      V2.ZK.Hybrid.Lazy.Secret.real [] (lazyIssue e c w dummy h.base cont) h =
      V2.ZK.Hybrid.Lazy.Secret.real [] (issue e w c cont) h := by
    intro w
    unfold lazyIssue stopIndex earliest
    dsimp only
    split_ifs with hne
    · let a := Finset.min' _ hne
      have ha_cond : w.ok a = false ∨ ¬ (verdict e
          (V2.ZK.Campaign.Seeded.Online.fill e c w h.base (8 * widthAttempt) order.symm (fun _ => none)) a).isLeft :=
        ((@Finset.mem_filter _ _ (fun _ => Classical.propDecidable _) _ _).mp (Finset.min'_mem _ hne)).2
      have hstop : StopsAt e w
          (V2.ZK.Campaign.Seeded.Online.fill e c w h.base (8 * widthAttempt) order.symm (fun _ => none)) a := by
        refine ⟨fun j hj => ?_, ha_cond⟩
        have hnot : ¬ (w.ok j = false ∨ ¬ (verdict e
            (V2.ZK.Campaign.Seeded.Online.fill e c w h.base (8 * widthAttempt) order.symm (fun _ => none)) j).isLeft) := by
          intro hdisj
          have hmem : j ∈ @Finset.filter (Fin 8) (fun a : Fin 8 => w.ok a = false ∨ ¬ (verdict e
              (V2.ZK.Campaign.Seeded.Online.fill e c w h.base (8 * widthAttempt) order.symm (fun _ => none)) a).isLeft)
              (fun _ => Classical.propDecidable _) Finset.univ :=
            (@Finset.mem_filter (Fin 8) (fun a : Fin 8 => w.ok a = false ∨ ¬ (verdict e
              (V2.ZK.Campaign.Seeded.Online.fill e c w h.base (8 * widthAttempt) order.symm (fun _ => none)) a).isLeft)
              (fun _ => Classical.propDecidable _) Finset.univ j).mpr ⟨Finset.mem_univ j, hdisj⟩
          exact Nat.not_lt.mpr (Finset.min'_le _ j hmem) hj
        obtain ⟨h1, h2⟩ := not_or.mp hnot
        exact ⟨Bool.eq_true_of_not_eq_false h1, not_not.mp h2⟩
      have hagree : CoinsAgreeUpto w (truncateCoinsAfter w a dummy) a.val := by
        refine ⟨fun i hi => ?_, fun t u ht => ?_⟩
        · simp only [truncateCoinsAfter, hi, ↓reduceIte, and_self]
        · simp only [truncateCoinsAfter, ht, ↓reduceIte]
      exact (issue_real_indep_after_stop e c cont h w (truncateCoinsAfter w a dummy) a hagree hstop).symm
    · have htrunc : truncateCoinsAfter w (Fin.last 7) dummy = w := by
        cases w with | mk exp ok salt =>
        unfold truncateCoinsAfter; congr 1
        · funext i; simp only [Fin.val_last, Nat.le_of_lt_succ i.isLt, ↓reduceIte]
        · funext i; simp only [Fin.val_last, Nat.le_of_lt_succ i.isLt, ↓reduceIte]
        · funext t u; simp only [Fin.val_last, Nat.le_of_lt_succ t.1.isLt, ↓reduceIte]
      rw [htrunc]
  refine ⟨hpt, ?_⟩
  apply congrArg (PMF.bind (freshCoins e)); funext w; exact hpt w

#print axioms shared_lo_points_new_ok
#print axioms shared1024_ok
#print axioms shared256_ok
#print axioms A3_retry_schedule_setup_discharged
#print axioms order_attempt
#print axioms fill_and_finish_indep_after_stop
#print axioms issue_real_indep_after_stop
#print axioms lazy_eq_eager_private_coins

end
end V2.ProverRefine3.NK
