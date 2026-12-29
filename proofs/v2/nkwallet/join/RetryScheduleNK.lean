import nkwallet.join.ProverBaseNK
import Priv.P5.RawRows
import Priv.P8.Derivation

namespace V2.ProverRefine2.NK
open Aeneas Aeneas.Std AspisV2Prover AspisV2ProverPin8 V2.Sound
open V2.Sound.RO V2.Sound.RO.Exchange V2.ZK.Hybrid.Lazy.Forest
open V2.ZK.Hybrid.Lazy.Forest.Derivation
noncomputable section

/-! ## Retry schedule, attempt seed derivation, abort behavior, and nonce store

Refines `f5w24_prover.prove_f5w24_with_master_seed`, `f5w24_prover.prove_f5w24_with_ranks`,
and `aspis_prover.state_only_hiding.InMemoryStateOnlyMaskNonceStore` against `P8/Derivation.lean`
and `P5/RawRows.lean` (`n = 8` stopping rule).
-/

theorem max_attempts_eq : f5w24_prover.MAX_ATTEMPTS = 8#u8 := by
  unfold f5w24_prover.MAX_ATTEMPTS; rfl

theorem retryDomain_eq :
    bytes (Array.make 23#usize [
      85#u8, 78#u8, 80#u8, 82#u8, 79#u8, 86#u8, 69#u8, 68#u8, 58#u8,
      86#u8, 50#u8, 58#u8, 70#u8, 53#u8, 87#u8, 50#u8, 52#u8, 58#u8,
      82#u8, 69#u8, 84#u8, 82#u8, 89#u8]).val = Derivation.retry := by
  unfold Derivation.retry Derivation.text; decide

/-- Attempt seed at attempt `i : Fin 8`: attempt `0` uses `master_seed` directly;
attempts `1..7` hash `Derivation.retry ++ octets (value master_seed) ++ [i.val.toUInt8]`,
matching `P8.Derivation.request` slot `(i, 0)` byte-for-byte. -/
def attemptSeed (O : Bytes → Block) (master_seed : Block) (i : Fin 8) : Block :=
  if i.val = 0 then master_seed
  else O (Derivation.retry ++ octets (value master_seed) ++ [i.val.toUInt8])

/-- Exact byte-for-byte equality between `attemptSeed` for `i ≠ 0` and `Derivation.request`
slot `(i, 0)` (`P8/Derivation.lean`). -/
theorem attemptSeed_matches_derivation (O : Bytes → Block) (master_seed : Block)
    (pub : Derivation.Public) (stmt : Digest) (x : Derivation.Tape)
    (hx0 : x 0 = value master_seed) (i : Fin 8) (hi : i ≠ 0) :
    attemptSeed O master_seed i =
      O ((Derivation.request pub stmt x (i, 0)).getD []) := by
  have hval : i.val ≠ 0 := fun h => hi (Fin.ext h)
  simp only [attemptSeed, hval, ↓reduceIte, Derivation.request, Fin.val_zero, hi, hx0, Option.getD_some]

/-- Pure stopping-rule model of the prover's 8-attempt retry loop from attempt index `start`,
mirroring `P5.RawRows.stop` (`n = 8`) with explicit separation between retryable `Rejected`
and fatal errors (which abort immediately without publishing a proof). -/
def retryScheduleSpec
    (res : Fin 8 → core.result.Result (alloc.vec.Vec U8 × Array Usize 4#usize) verifier.Error) :
    (k : ℕ) → (a : U8) → a.val + k = 8 →
    core.result.Result (alloc.vec.Vec U8 × Array Usize 4#usize × U8) verifier.Error
  | 0, _, _ => core.result.Result.Err verifier.Error.AttemptsExhausted
  | k + 1, a, h =>
    match res ⟨a.val, by omega⟩ with
    | core.result.Result.Ok (proof, ranks) => core.result.Result.Ok (proof, ranks, a)
    | core.result.Result.Err verifier.Error.Rejected =>
      retryScheduleSpec res k (UScalar.ofNatCore (a.val + 1) (by change a.val + 1 < 256; omega))
        (by change a.val + 1 + k = 8; omega)
    | core.result.Result.Err e => core.result.Result.Err e

/-- On abort (`AttemptsExhausted`), `retryScheduleSpec` returns `Err AttemptsExhausted`
(zero proof bytes published). -/
theorem retryScheduleSpec_all_rejected
    (res : Fin 8 → core.result.Result (alloc.vec.Vec U8 × Array Usize 4#usize) verifier.Error)
    (h : ∀ i : Fin 8, res i = core.result.Result.Err verifier.Error.Rejected) :
    retryScheduleSpec res 8 0#u8 rfl =
      core.result.Result.Err verifier.Error.AttemptsExhausted := by
  have aux : ∀ (k : ℕ) (a : U8) (ha : a.val + k = 8),
      retryScheduleSpec res k a ha = core.result.Result.Err verifier.Error.AttemptsExhausted := by
    intro k
    induction k with
    | zero => intro a ha; rfl
    | succ k ih =>
      intro a ha
      unfold retryScheduleSpec
      rw [h ⟨a.val, by omega⟩]
      exact ih _ _
  exact aux 8 0#u8 rfl

/-- First-success theorem: if attempts `0..i-1` return `Rejected` and attempt `i` returns
`Ok (proof, ranks)`, `retryScheduleSpec` returns `Ok (proof, ranks, i)`. -/
theorem retryScheduleSpec_first_ok
    (res : Fin 8 → core.result.Result (alloc.vec.Vec U8 × Array Usize 4#usize) verifier.Error)
    (i : Fin 8) (proof : alloc.vec.Vec U8) (ranks : Array Usize 4#usize)
    (hprev : ∀ j : Fin 8, j.val < i.val → res j = core.result.Result.Err verifier.Error.Rejected)
    (hok : res i = core.result.Result.Ok (proof, ranks)) :
    retryScheduleSpec res 8 0#u8 rfl =
      core.result.Result.Ok (proof, ranks,
        UScalar.ofNatCore i.val (by change i.val < 256; have := i.isLt; omega)) := by
  have aux : ∀ (k : ℕ) (a : U8) (ha : a.val + k = 8),
      a.val ≤ i.val →
      retryScheduleSpec res k a ha =
        core.result.Result.Ok (proof, ranks,
          UScalar.ofNatCore i.val (by change i.val < 256; have := i.isLt; omega)) := by
    intro k
    induction k with
    | zero => intro a ha hle; have := i.isLt; omega
    | succ k ih =>
      intro a ha hle
      unfold retryScheduleSpec
      by_cases heq : a.val = i.val
      · have hfin : (⟨a.val, by omega⟩ : Fin 8) = i := Fin.ext heq
        rw [hfin, hok]
        dsimp only
        have haeq : a = UScalar.ofNatCore i.val (by change i.val < 256; have := i.isLt; omega) :=
          UScalar.val_eq_imp a _ heq
        rw [haeq]
      · have hlt : a.val < i.val := by omega
        rw [hprev ⟨a.val, by omega⟩ hlt]
        exact ih _ _ (by change a.val + 1 ≤ i.val; omega)
  exact aux 8 0#u8 rfl (Nat.zero_le _)

/-- Immediate-abort theorem: if attempts `0..i-1` return `Rejected` and attempt `i` returns
a fatal error `e ≠ Rejected`, `retryScheduleSpec` stops at `i` and returns `Err e` without
publishing a proof. -/
theorem retryScheduleSpec_fatal_abort
    (res : Fin 8 → core.result.Result (alloc.vec.Vec U8 × Array Usize 4#usize) verifier.Error)
    (i : Fin 8) (e : verifier.Error) (hne : e ≠ verifier.Error.Rejected)
    (hprev : ∀ j : Fin 8, j.val < i.val → res j = core.result.Result.Err verifier.Error.Rejected)
    (herr : res i = core.result.Result.Err e) :
    retryScheduleSpec res 8 0#u8 rfl = core.result.Result.Err e := by
  have aux : ∀ (k : ℕ) (a : U8) (ha : a.val + k = 8),
      a.val ≤ i.val →
      retryScheduleSpec res k a ha = core.result.Result.Err e := by
    intro k
    induction k with
    | zero => intro a ha hle; have := i.isLt; omega
    | succ k ih =>
      intro a ha hle
      unfold retryScheduleSpec
      by_cases heq : a.val = i.val
      · have hfin : (⟨a.val, by omega⟩ : Fin 8) = i := Fin.ext heq
        rw [hfin, herr]
        cases e <;> simp_all
      · have hlt : a.val < i.val := by omega
        rw [hprev ⟨a.val, by omega⟩ hlt]
        exact ih _ _ (by change a.val + 1 ≤ i.val; omega)
  exact aux 8 0#u8 rfl (Nat.zero_le _)

private theorem monad_bind_ok_r {α β : Type} (x : α) (f : α → Result β) :
    (Result.ok x >>= f) = f x := bind_ok x f

private theorem step_u8_next_lt (a : U8) (ha : a.val < 8) :
    core.iter.range.IteratorRange.next core.iter.range.StepU8
      { start := a, «end» := f5w24_prover.MAX_ATTEMPTS } =
      Result.ok (some a, {
        start := UScalar.ofNatCore (a.val + 1) (by change a.val + 1 < 256; omega),
        «end» := f5w24_prover.MAX_ATTEMPTS }) := by
  have h8 : f5w24_prover.MAX_ATTEMPTS.val = 8 := by rw [max_attempts_eq]; rfl
  unfold core.iter.range.IteratorRange.next core.iter.range.StepU8 core.iter.range.UScalarStep
    core.cmp.PartialOrdU8 core.clone.CloneU8
  dsimp only
  have hlt : liftFun2 core.cmp.impls.PartialOrdU8.lt a f5w24_prover.MAX_ATTEMPTS = Result.ok true := by
    simp [liftFun2, core.cmp.impls.PartialOrdU8.lt, h8, ha]
  have hcl : liftFun1 core.clone.impls.CloneU8.clone a = Result.ok a := by
    simp [liftFun1, core.clone.impls.CloneU8.clone]
  rw [hlt, bind_ok]
  simp only [↓reduceIte]
  rw [hcl, bind_ok]
  have hfc : core.iter.range.UScalarStep.forward_checked a 1#usize =
      Result.ok (some (UScalar.ofNatCore (a.val + 1) (by change a.val + 1 < 256; omega))) := by
    unfold core.iter.range.UScalarStep.forward_checked
    have hltmax : a.val < U8.max := by rw [U8.max_eq]; omega
    simp [hltmax]
  rw [hfc, bind_ok]

private theorem step_u8_next_eq :
    core.iter.range.IteratorRange.next core.iter.range.StepU8
      { start := f5w24_prover.MAX_ATTEMPTS, «end» := f5w24_prover.MAX_ATTEMPTS } =
      Result.ok (none, { start := f5w24_prover.MAX_ATTEMPTS, «end» := f5w24_prover.MAX_ATTEMPTS }) := by
  unfold core.iter.range.IteratorRange.next core.iter.range.StepU8 core.iter.range.UScalarStep
    core.cmp.PartialOrdU8
  dsimp only
  have hlt : liftFun2 core.cmp.impls.PartialOrdU8.lt f5w24_prover.MAX_ATTEMPTS
      f5w24_prover.MAX_ATTEMPTS = Result.ok false := by
    simp [liftFun2, core.cmp.impls.PartialOrdU8.lt]
  rw [hlt, bind_ok]
  simp only [Bool.false_eq_true, ↓reduceIte]

/-- Headline refinement for `prove_f5w24_with_master_seed_loop`: under `HostOracle O`,
the Aeneas-emitted retry loop evaluates `prove_f5w24_attempt` on `attemptSeed O master_seed i`
in order `i = 0, 1, ..., 7` and returns `retryScheduleSpec res 8 0#u8 rfl`. -/
theorem retry_schedule_loop_refines (O : Bytes → Block) (hH : HostOracle O)
    («public» : aspis_statement.pool_v1.f5w24_types.PairForestTerminalStatement24)
    (trace : aspis_statement.pool_v1.f5w24_trace.Trace24)
    (master_seed : Block)
    (shared1024 shared256 : f5w24_prover.SharedLoPoints)
    (res : Fin 8 → core.result.Result (alloc.vec.Vec U8 × Array Usize 4#usize) verifier.Error)
    (hattempt : ∀ i : Fin 8,
      f5w24_prover.prove_f5w24_attempt f5w24_prover.Host.Insts.Aspis_coreDigestDigest32
        «public» trace shared1024 shared256 () (attemptSeed O master_seed i) =
      Result.ok (res i)) :
    ∀ (k : ℕ) (a : U8) (ha : a.val + k = 8),
      f5w24_prover.prove_f5w24_with_master_seed_loop
        { start := a, «end» := f5w24_prover.MAX_ATTEMPTS }
        «public» trace master_seed shared1024 shared256 =
      Result.ok (retryScheduleSpec res k a ha) := by
  intro k
  induction k with
  | zero =>
    intro a ha
    have h8 : f5w24_prover.MAX_ATTEMPTS.val = 8 := by rw [max_attempts_eq]; rfl
    have ha8 : a = f5w24_prover.MAX_ATTEMPTS := UScalar.val_eq_imp a _ (by omega)
    subst ha8
    have hbody0 : f5w24_prover.prove_f5w24_with_master_seed_loop.body «public» trace master_seed
        shared1024 shared256 { start := f5w24_prover.MAX_ATTEMPTS, «end» := f5w24_prover.MAX_ATTEMPTS } =
        Result.ok (ControlFlow.done (core.result.Result.Err verifier.Error.AttemptsExhausted)) := by
      unfold f5w24_prover.prove_f5w24_with_master_seed_loop.body
      rw [step_u8_next_eq, bind_ok]
      rfl
    unfold f5w24_prover.prove_f5w24_with_master_seed_loop
    rw [loop, hbody0, bind_ok]
    rfl
  | succ k ih =>
    intro a ha
    have halt : a.val < 8 := by omega
    let idx : Fin 8 := ⟨a.val, halt⟩
    let a' : U8 := UScalar.ofNatCore (a.val + 1) (by change a.val + 1 < 256; omega)
    have hseed : (if a = 0#u8 then Result.ok master_seed
        else do
          let s ← lift (Array.to_slice (Array.make 23#usize [
            85#u8, 78#u8, 80#u8, 82#u8, 79#u8, 86#u8, 69#u8, 68#u8, 58#u8,
            86#u8, 50#u8, 58#u8, 70#u8, 53#u8, 87#u8, 50#u8, 52#u8, 58#u8,
            82#u8, 69#u8, 84#u8, 82#u8, 89#u8]))
          let s1 ← lift (Array.to_slice master_seed)
          let s2 ← lift (Array.to_slice (Array.make 1#usize [a]))
          let s3 ← lift (Array.to_slice (Array.make 3#usize [s, s1, s2]))
          f5w24_prover.Host.Insts.Aspis_coreDigestDigest32.digest () s3) =
        Result.ok (attemptSeed O master_seed idx) := by
      by_cases h0 : a = 0#u8
      · have h0v : idx.val = 0 := by subst h0; rfl
        simp only [h0, ↓reduceIte, attemptSeed, h0v]
      · have h0v : idx.val ≠ 0 := fun h => h0 (UScalar.val_eq_imp a 0#u8 h)
        simp only [h0, ↓reduceIte, attemptSeed, h0v, bind_lift]
        unfold f5w24_prover.Host.Insts.Aspis_coreDigestDigest32.digest
        rw [hH, key_three, Array.val_to_slice, Array.val_to_slice, Array.val_to_slice,
          retryDomain_eq, ← octets_value]
        have hb : bytes (Array.make 1#usize [a]).val = [idx.val.toUInt8] := by
          simp only [Array.make_val, bytes, List.map_cons, List.map_nil, byte]
          rfl
        rw [hb]
    have hbody : f5w24_prover.prove_f5w24_with_master_seed_loop.body «public» trace master_seed
        shared1024 shared256 { start := a, «end» := f5w24_prover.MAX_ATTEMPTS } =
        Result.ok (match res idx with
          | core.result.Result.Ok (proof, ranks) =>
            ControlFlow.done (core.result.Result.Ok (proof, ranks, a))
          | core.result.Result.Err verifier.Error.Rejected =>
            ControlFlow.cont { start := a', «end» := f5w24_prover.MAX_ATTEMPTS }
          | core.result.Result.Err e =>
            ControlFlow.done (core.result.Result.Err e)) := by
      unfold f5w24_prover.prove_f5w24_with_master_seed_loop.body
      rw [step_u8_next_lt a halt, bind_ok]
      change Std.bind
        (if a = 0#u8 then Result.ok master_seed
          else do
            let s ← lift (Array.to_slice (Array.make 23#usize [
              85#u8, 78#u8, 80#u8, 82#u8, 79#u8, 86#u8, 69#u8, 68#u8, 58#u8,
              86#u8, 50#u8, 58#u8, 70#u8, 53#u8, 87#u8, 50#u8, 52#u8, 58#u8,
              82#u8, 69#u8, 84#u8, 82#u8, 89#u8]))
            let s1 ← lift (Array.to_slice master_seed)
            let s2 ← lift (Array.to_slice (Array.make 1#usize [a]))
            let s3 ← lift (Array.to_slice (Array.make 3#usize [s, s1, s2]))
            f5w24_prover.Host.Insts.Aspis_coreDigestDigest32.digest () s3)
        (fun seed => Std.bind
          (f5w24_prover.prove_f5w24_attempt f5w24_prover.Host.Insts.Aspis_coreDigestDigest32
            «public» trace shared1024 shared256 () seed)
          (fun r => match r with
            | core.result.Result.Ok p =>
              let (proof, ranks) := p
              Result.ok (ControlFlow.done (core.result.Result.Ok (proof, ranks, a)))
            | core.result.Result.Err e =>
              match e with
              | verifier.Error.Parse => Result.ok (ControlFlow.done (core.result.Result.Err verifier.Error.Parse))
              | verifier.Error.Semantic => Result.ok (ControlFlow.done (core.result.Result.Err verifier.Error.Semantic))
              | verifier.Error.Transcript => Result.ok (ControlFlow.done (core.result.Result.Err verifier.Error.Transcript))
              | verifier.Error.Relation => Result.ok (ControlFlow.done (core.result.Result.Err verifier.Error.Relation))
              | verifier.Error.Merkle => Result.ok (ControlFlow.done (core.result.Result.Err verifier.Error.Merkle))
              | verifier.Error.Query => Result.ok (ControlFlow.done (core.result.Result.Err verifier.Error.Query))
              | verifier.Error.Checkpoint => Result.ok (ControlFlow.done (core.result.Result.Err verifier.Error.Checkpoint))
              | verifier.Error.Allocation => Result.ok (ControlFlow.done (core.result.Result.Err verifier.Error.Allocation))
              | verifier.Error.Rejected =>
                Result.ok (ControlFlow.cont ({ start := a', «end» := f5w24_prover.MAX_ATTEMPTS } : core.ops.range.Range U8))
              | verifier.Error.AttemptsExhausted => Result.ok (ControlFlow.done (core.result.Result.Err verifier.Error.AttemptsExhausted))
              | verifier.Error.Entropy => Result.ok (ControlFlow.done (core.result.Result.Err verifier.Error.Entropy)))) = _
      rw [hseed, bind_ok, hattempt idx, bind_ok]
      cases res idx with
      | Ok p => rcases p with ⟨proof, ranks⟩; rfl
      | Err e => cases e <;> rfl
    unfold f5w24_prover.prove_f5w24_with_master_seed_loop
    rw [loop, hbody, bind_ok]
    unfold retryScheduleSpec
    cases hres : res idx with
    | Ok p => rcases p with ⟨proof, ranks⟩; rfl
    | Err e =>
      cases e with
      | Rejected =>
        dsimp only
        exact ih a' (by change a.val + 1 + k = 8; omega)
      | _ => rfl

/-- Headline variant-guard theorem: `prove_f5w24_with_master_seed` rejects any variant `≠ S2`
with `Err Error.Semantic` before any allocation or hashing. -/
theorem prove_f5w24_with_master_seed_rejects_non_s2
    («public» : aspis_statement.pool_v1.f5w24_types.PairForestTerminalStatement24)
    (trace : aspis_statement.pool_v1.f5w24_trace.Trace24)
    (variant : transport.Variant) (hneq : variant ≠ transport.Variant.S2)
    (master_seed : Block) :
    f5w24_prover.prove_f5w24_with_master_seed «public» trace variant master_seed =
      Result.ok (core.result.Result.Err verifier.Error.Semantic) := by
  have hne : core.cmp.PartialEq.ne.trait_default
      transport.Variant.Insts.CoreCmpPartialEqVariant variant transport.Variant.S2 =
      Result.ok true := by
    cases variant with
    | S2 => exact absurd rfl hneq
    | D =>
      unfold core.cmp.PartialEq.ne.trait_default core.cmp.PartialEq.ne.default
        transport.Variant.Insts.CoreCmpPartialEqVariant
        transport.Variant.Insts.CoreCmpPartialEqVariant.eq
      dsimp only
      rw [monad_bind_ok_r]
      simp [read_discriminant, transport.Variant.read_discriminant]
    | S1 =>
      unfold core.cmp.PartialEq.ne.trait_default core.cmp.PartialEq.ne.default
        transport.Variant.Insts.CoreCmpPartialEqVariant
        transport.Variant.Insts.CoreCmpPartialEqVariant.eq
      dsimp only
      rw [monad_bind_ok_r]
      simp [read_discriminant, transport.Variant.read_discriminant]
  unfold f5w24_prover.prove_f5w24_with_master_seed
  rw [hne, bind_ok]
  rfl

/-- Headline refinement for `prove_f5w24_with_master_seed` on `Variant.S2`: given shared
evaluation tables `shared1024`, `shared256` from `SharedLoPoints.new`, executes the exact
8-attempt schedule `retryScheduleSpec res 8 0#u8 rfl`. -/
theorem prove_f5w24_with_master_seed_refines (O : Bytes → Block) (hH : HostOracle O)
    («public» : aspis_statement.pool_v1.f5w24_types.PairForestTerminalStatement24)
    (trace : aspis_statement.pool_v1.f5w24_trace.Trace24)
    (master_seed : Block)
    (shared1024 shared256 : f5w24_prover.SharedLoPoints)
    (hs1024 : f5w24_prover.SharedLoPoints.new f5w24_prover.STREAM_BLOCK =
      Result.ok (core.result.Result.Ok shared1024))
    (hs256 : (do
        let i ← f5w24_prover.SUBTREE_LEAVES
        f5w24_prover.SharedLoPoints.new i) =
      Result.ok (core.result.Result.Ok shared256))
    (res : Fin 8 → core.result.Result (alloc.vec.Vec U8 × Array Usize 4#usize) verifier.Error)
    (hattempt : ∀ i : Fin 8,
      f5w24_prover.prove_f5w24_attempt f5w24_prover.Host.Insts.Aspis_coreDigestDigest32
        «public» trace shared1024 shared256 () (attemptSeed O master_seed i) =
      Result.ok (res i)) :
    f5w24_prover.prove_f5w24_with_master_seed «public» trace transport.Variant.S2 master_seed =
      Result.ok (retryScheduleSpec res 8 0#u8 rfl) := by
  have heq : core.cmp.PartialEq.ne.trait_default
      transport.Variant.Insts.CoreCmpPartialEqVariant transport.Variant.S2 transport.Variant.S2 =
      Result.ok false := by
    unfold core.cmp.PartialEq.ne.trait_default core.cmp.PartialEq.ne.default
      transport.Variant.Insts.CoreCmpPartialEqVariant
      transport.Variant.Insts.CoreCmpPartialEqVariant.eq
    dsimp only
    rw [monad_bind_ok_r]
    simp [read_discriminant, transport.Variant.read_discriminant]
  unfold f5w24_prover.prove_f5w24_with_master_seed
  rw [heq, bind_ok]
  simp only [Bool.false_eq_true, ↓reduceIte, hs1024, bind_ok]
  have hbr1 : core.result.Result.Insts.CoreOpsTry.branch
      (core.result.Result.Ok (E := verifier.Error) shared1024) =
      Result.ok (core.ops.control_flow.ControlFlow.Continue shared1024) := rfl
  rw [hbr1, bind_ok]
  dsimp only
  have hs256' : (do
      let i ← f5w24_prover.SUBTREE_LEAVES
      let r1 ← f5w24_prover.SharedLoPoints.new i
      let cf1 ← core.result.Result.Insts.CoreOpsTry.branch r1
      match cf1 with
      | core.ops.control_flow.ControlFlow.Continue val1 =>
        f5w24_prover.prove_f5w24_with_master_seed_loop
          { start := 0#u8, «end» := f5w24_prover.MAX_ATTEMPTS } «public» trace master_seed
          shared1024 val1
      | core.ops.control_flow.ControlFlow.Break residual =>
        core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual
          ((alloc.vec.Vec U8) × (Array Usize 4#usize) × U8)
          (core.convert.FromSame verifier.Error) residual) =
    (do
      let r1 ← (do let i ← f5w24_prover.SUBTREE_LEAVES; f5w24_prover.SharedLoPoints.new i)
      let cf1 ← core.result.Result.Insts.CoreOpsTry.branch r1
      match cf1 with
      | core.ops.control_flow.ControlFlow.Continue val1 =>
        f5w24_prover.prove_f5w24_with_master_seed_loop
          { start := 0#u8, «end» := f5w24_prover.MAX_ATTEMPTS } «public» trace master_seed
          shared1024 val1
      | core.ops.control_flow.ControlFlow.Break residual =>
        core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual
          ((alloc.vec.Vec U8) × (Array Usize 4#usize) × U8)
          (core.convert.FromSame verifier.Error) residual) := by
    simp; rfl
  apply Eq.trans hs256'
  rw [hs256, bind_ok]
  have hbr2 : core.result.Result.Insts.CoreOpsTry.branch
      (core.result.Result.Ok (E := verifier.Error) shared256) =
      Result.ok (core.ops.control_flow.ControlFlow.Continue shared256) := rfl
  rw [hbr2, bind_ok]
  exact retry_schedule_loop_refines O hH «public» trace master_seed shared1024 shared256
    res hattempt 8 0#u8 rfl

/-! ### OS entropy entry point (`prove_f5w24_with_ranks`) -/

/-- Headline entropy-failure theorem: if `getrandom.fill` returns `Err e`,
`prove_f5w24_with_ranks` aborts immediately with `Err verifier.Error.Entropy` (zero proof
bytes published, zero hash calls). -/
theorem prove_f5w24_with_ranks_entropy_failure
    («public» : aspis_statement.pool_v1.f5w24_types.PairForestTerminalStatement24)
    (trace : aspis_statement.pool_v1.f5w24_trace.Trace24)
    (variant : transport.Variant)
    (err : getrandom.error.Error) (s_out : Slice U8)
    (hfail : getrandom.fill (Array.to_slice_mut (Array.repeat 32#usize 0#u8)).1 =
      Result.ok (core.result.Result.Err err, s_out)) :
    f5w24_prover.prove_f5w24_with_ranks «public» trace variant =
      Result.ok (core.result.Result.Err verifier.Error.Entropy) := by
  unfold f5w24_prover.prove_f5w24_with_ranks
  simp only [bind_lift]
  rcases hsm : Array.to_slice_mut (Array.repeat 32#usize 0#u8) with ⟨s0, back0⟩
  rw [hsm] at hfail
  change (do
    let (r, s1) ← getrandom.fill s0
    let r1 ← core.result.Result.map_err
      f5w24_prover.prove_f5w24_with_ranks.closure.Insts.CoreOpsFunctionFnOnceTupleErrorError r ()
    let cf ← core.result.Result.Insts.CoreOpsTry.branch r1
    match cf with
    | core.ops.control_flow.ControlFlow.Continue _ =>
      f5w24_prover.prove_f5w24_with_master_seed «public» trace variant (back0 s1)
    | core.ops.control_flow.ControlFlow.Break residual =>
      core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual
        ((alloc.vec.Vec U8) × (Array Usize 4#usize) × U8)
        (core.convert.FromSame verifier.Error) residual) = _
  rw [hfail, monad_bind_ok_r]
  dsimp only
  unfold core.result.Result.map_err
    f5w24_prover.prove_f5w24_with_ranks.closure.Insts.CoreOpsFunctionFnOnceTupleErrorError
    f5w24_prover.prove_f5w24_with_ranks.closure.Insts.CoreOpsFunctionFnOnceTupleErrorError.call_once
    core.result.Result.Insts.CoreOpsTry.branch
    core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual
    core.convert.FromSame
  simp only [monad_bind_ok_r]
  rfl

/-- Headline entropy-handoff theorem: if `getrandom.fill` succeeds with 32-byte slice `s_out`,
`prove_f5w24_with_ranks` passes the exact filled 32-byte seed directly to
`prove_f5w24_with_master_seed` (with zero additional entropy calls). -/
theorem prove_f5w24_with_ranks_delegates
    («public» : aspis_statement.pool_v1.f5w24_types.PairForestTerminalStatement24)
    (trace : aspis_statement.pool_v1.f5w24_trace.Trace24)
    (variant : transport.Variant)
    (s_out : Slice U8)
    (hok : getrandom.fill (Array.to_slice_mut (Array.repeat 32#usize 0#u8)).1 =
      Result.ok (core.result.Result.Ok (), s_out)) :
    f5w24_prover.prove_f5w24_with_ranks «public» trace variant =
      f5w24_prover.prove_f5w24_with_master_seed «public» trace variant
        ((Array.to_slice_mut (Array.repeat 32#usize 0#u8)).2 s_out) := by
  unfold f5w24_prover.prove_f5w24_with_ranks
  simp only [bind_lift]
  rcases hsm : Array.to_slice_mut (Array.repeat 32#usize 0#u8) with ⟨s0, back0⟩
  rw [hsm] at hok
  change (do
    let (r, s1) ← getrandom.fill s0
    let r1 ← core.result.Result.map_err
      f5w24_prover.prove_f5w24_with_ranks.closure.Insts.CoreOpsFunctionFnOnceTupleErrorError r ()
    let cf ← core.result.Result.Insts.CoreOpsTry.branch r1
    match cf with
    | core.ops.control_flow.ControlFlow.Continue _ =>
      f5w24_prover.prove_f5w24_with_master_seed «public» trace variant (back0 s1)
    | core.ops.control_flow.ControlFlow.Break residual =>
      core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual
        ((alloc.vec.Vec U8) × (Array Usize 4#usize) × U8)
        (core.convert.FromSame verifier.Error) residual) = _
  rw [hok, monad_bind_ok_r]
  dsimp only
  unfold core.result.Result.map_err core.result.Result.Insts.CoreOpsTry.branch
  simp only [monad_bind_ok_r]

/-! ### Non-durable nonce store characterization (Assumption A4) -/

/-- Named external-stdlib premise for `BTreeSet::default` and `BTreeSet::insert` on a fresh
empty set: inserting any `(stmt_digest, mask_nonce)` pair into a newly constructed empty
`BTreeSet` returns `(true, new_set)`. -/
def FreshBTreeSetInsertSpec : Prop :=
  ∃ emptySet : alloc.collections.btree.set.BTreeSet (Block × Block) alloc.alloc.Global,
    alloc.collections.btree.set.BTreeSetTGlobal.Insts.CoreDefaultDefault.default (Block × Block) =
      Result.ok emptySet ∧
    ∀ (stmt_digest mask_nonce : Block),
      ∃ s', alloc.collections.btree.set.BTreeSet.insert
        alloc.alloc.Global.Insts.CoreAllocAllocatorClone
        (Pair.Insts.CoreCmpOrd (Array.Insts.CoreCmpOrd 32#usize core.cmp.OrdU8)
          (Array.Insts.CoreCmpOrd 32#usize core.cmp.OrdU8))
        emptySet (stmt_digest, mask_nonce) = Result.ok (true, s')

/-- Headline A4 theorem: a freshly constructed `InMemoryStateOnlyMaskNonceStore` always accepts
any `(statement_digest, mask_nonce)` pair, regardless of whether an earlier call or attempt
used the same pair. Because `prove_f5w24_attempt` instantiates `InMemoryStateOnlyMaskNonceStore::default`
inside each attempt and discards the updated store on exit, cross-call nonce freshness relies on
the fresh 256-bit `getrandom` master seed rather than durable store state (A4). -/
theorem in_memory_nonce_store_accepts_any_fresh_pair (hbt : FreshBTreeSetInsertSpec)
    (stmt_digest mask_nonce : Block) :
    ∃ store store',
      aspis_prover.state_only_hiding.InMemoryStateOnlyMaskNonceStore.Insts.CoreDefaultDefault.default =
        Result.ok store ∧
      aspis_prover.state_only_hiding.InMemoryStateOnlyMaskNonceStore.Insts.Aspis_proverState_only_hidingStateOnlyMaskNonceStore.reserve
        store stmt_digest mask_nonce = Result.ok (true, store') := by
  obtain ⟨emptySet, hdef, hins⟩ := hbt
  obtain ⟨s', hs'⟩ := hins stmt_digest mask_nonce
  refine ⟨{ seen := emptySet }, { seen := s' }, ?_, ?_⟩
  · unfold aspis_prover.state_only_hiding.InMemoryStateOnlyMaskNonceStore.Insts.CoreDefaultDefault.default
    rw [hdef, bind_ok]
  · unfold aspis_prover.state_only_hiding.InMemoryStateOnlyMaskNonceStore.Insts.Aspis_proverState_only_hidingStateOnlyMaskNonceStore.reserve
    rw [hs', bind_ok]; rfl

#print axioms max_attempts_eq
#print axioms retryDomain_eq
#print axioms attemptSeed_matches_derivation
#print axioms retryScheduleSpec_all_rejected
#print axioms retryScheduleSpec_first_ok
#print axioms retryScheduleSpec_fatal_abort
#print axioms retry_schedule_loop_refines
#print axioms prove_f5w24_with_master_seed_rejects_non_s2
#print axioms prove_f5w24_with_master_seed_refines
#print axioms prove_f5w24_with_ranks_entropy_failure
#print axioms prove_f5w24_with_ranks_delegates
#print axioms in_memory_nonce_store_accepts_any_fresh_pair

end
end V2.ProverRefine2.NK
