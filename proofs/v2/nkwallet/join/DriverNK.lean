import AspisV2ProverPin8.Funs
import Priv3.Priv.P5.RawRows

/-!
General 8-attempt stopping rule for the pinned `V2-PIN-5` translated prover
driver (`AspisV2Prover.f5w24_prover.prove_f5w24_with_master_seed` and
`prove_f5w24_with_ranks`, SHA-256 `6dd16b61...`).

Unlike `prover7/Retry7.lean`, which specialises to one withdrawal fixture,
every theorem here holds for arbitrary `PairForestTerminalStatement24`,
`Trace24`, and `master : Block` (covering both `PrivateTransfer` and
`Withdrawal`).
-/

namespace V2.Retry5.NK
open Aeneas Aeneas.Std AspisV2Prover AspisV2ProverPin8
open AspisV2Prover.aspis_statement.pool_v1.f5w24_types AspisV2Prover.aspis_statement.pool_v1.f5w24_trace AspisV2Prover.f5w24_prover AspisV2ProverPin8.f5w24_prover
open V2.ZK3.Hybrid.Lazy
noncomputable section
set_option autoImplicit false
set_option maxRecDepth 4096
set_option maxHeartbeats 600000

abbrev Block := Array Std.U8 32#usize
abbrev Output :=
  Result (core.result.Result (alloc.vec.Vec U8 × Array Usize 4#usize × U8) verifier.Error)
abbrev Trial :=
  Result (core.result.Result (alloc.vec.Vec U8 × Array Usize 4#usize) verifier.Error)

theorem max_attempts_eq_8 : f5w24_prover.MAX_ATTEMPTS = 8#u8 := by
  unfold f5w24_prover.MAX_ATTEMPTS
  rfl

theorem subtree_leaves_eq_256 : f5w24_prover.SUBTREE_LEAVES = Result.ok 256#usize := by
  unfold f5w24_prover.SUBTREE_LEAVES f5w24_prover.SUBTREE_BITS
  change (do let i ← Result.ok (UScalar.cast .U32 8#usize); 1#usize <<< i) = Result.ok 256#usize
  rw [bind_ok]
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
  rw [h1, h256]
  exact Nat.mod_eq_of_lt hlt_pow

private theorem step_u8_next_lt (a : U8) (ha : a.val < 8) :
    core.iter.range.IteratorRange.next core.iter.range.StepU8
      { start := a, «end» := f5w24_prover.MAX_ATTEMPTS } =
      Result.ok (some a, {
        start := UScalar.ofNatCore (a.val + 1) (by change a.val + 1 < 256; omega),
        «end» := f5w24_prover.MAX_ATTEMPTS }) := by
  have h8 : f5w24_prover.MAX_ATTEMPTS.val = 8 := by rw [max_attempts_eq_8]; rfl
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

/-- Seed derivation performed by the translated retry loop for attempt index `a`. -/
def seedAt (master : Block) (a : U8) : Result Block :=
  if a = 0#u8 then Result.ok master
  else do
    let s ← lift (Array.to_slice (Array.make 23#usize [
      85#u8, 78#u8, 80#u8, 82#u8, 79#u8, 86#u8, 69#u8, 68#u8, 58#u8,
      86#u8, 50#u8, 58#u8, 70#u8, 53#u8, 87#u8, 50#u8, 52#u8, 58#u8,
      82#u8, 69#u8, 84#u8, 82#u8, 89#u8]))
    let s1 ← lift (Array.to_slice master)
    let s2 ← lift (Array.to_slice (Array.make 1#usize [a]))
    let s3 ← lift (Array.to_slice (Array.make 3#usize [s, s1, s2]))
    f5w24_prover.Host.Insts.Aspis_coreDigestDigest32.digest () s3

/-- One translated attempt, preserving both `fail` and `div` outcomes. -/
def attempt (p : PairForestTerminalStatement24) (tr : Trace24) (master : Block)
    (lo hi : SharedLoPoints) (a : U8) : Trial := do
  let seed ← seedAt master a
  prove_f5w24_attempt Host.Insts.Aspis_coreDigestDigest32 p tr lo hi () seed

/-- Classify one translated attempt into retry (`.inl a`) or terminal output (`.inr (some o)`). -/
def classify (u : U8 × Trial) : U8 ⊕ Option Output :=
  match u.2.match with
  | .ok (.Err .Rejected) => .inl u.1
  | .ok (.Err e) => .inr (some (.ok (.Err e)))
  | .ok (.Ok (proof, ranks)) => .inr (some (.ok (.Ok (proof, ranks, u.1))))
  | .vis (.fail e) _ => .inr (some (.fail e))
  | .div => .inr (some .div)

/-- Exact outcome of the translated driver when stopped at `x`. -/
def finish (_ : List U8) (x : Option (Option Output)) : PMF Output :=
  PMF.pure (x.join.getD (.ok (.Err .AttemptsExhausted)))

/-- Boolean failure indicator: `false` exactly when a proof is published (`Result.ok (Ok _)`). -/
def isFailure (o : Output) : Bool :=
  match o.match with
  | .ok (.Ok _) => false
  | _ => true

@[simp] theorem isFailure_ok_ok (v : alloc.vec.Vec U8 × Array Usize 4#usize × U8) :
    isFailure (.ok (.Ok v)) = false := by
  simp [isFailure, Result.match.ok]

@[simp] theorem isFailure_ok_err (e : verifier.Error) :
    isFailure (.ok (.Err e)) = true := by
  simp [isFailure, Result.match.ok]

@[simp] theorem isFailure_fail (e : Error) :
    isFailure (.fail e) = true := by
  simp [isFailure, Result.match.fail]

@[simp] theorem isFailure_div :
    isFailure .div = true := by
  simp [isFailure, Result.match.div]

/-- Terminal failure indicator used with `stop` and `V2.ZK3.retry`. -/
def finishFail (_ : List U8) (x : Option (Option Output)) : PMF Bool :=
  PMF.pure (isFailure (x.join.getD (.ok (.Err .AttemptsExhausted))))

def step (a next : U8) (r : Trial) :
    Result (ControlFlow (core.ops.range.Range U8)
      (core.result.Result (alloc.vec.Vec U8 × Array Usize 4#usize × U8) verifier.Error)) :=
  Std.bind r fun x => match x with
  | .Ok (proof, ranks) => .ok (.done (.Ok (proof, ranks, a)))
  | .Err .Rejected => .ok (.cont ⟨next, MAX_ATTEMPTS⟩)
  | .Err e => .ok (.done (.Err e))

private theorem result_cases {α : Type} (r : Result α) :
    (∃ x, r = .ok x) ∨ (∃ e, r = .fail e) ∨ r = .div := by
  induction r using Result.cases with
  | ret x => exact .inl ⟨x, rfl⟩
  | div => exact .inr (.inr rfl)
  | vis i k =>
    cases i with
    | fail e =>
      have hk : k = PEmpty.elim := by funext x; exact x.elim
      subst k
      exact .inr (.inl ⟨e, rfl⟩)

def schedule (p : PairForestTerminalStatement24) (tr : Trace24) (master : Block)
    (lo hi : SharedLoPoints) (a : U8) (n : ℕ) (h : a.val + n = 8) (i : Fin n) : U8 × Trial :=
  let j : U8 := UScalar.ofNatCore (a.val + i.val) (by change a.val + i.val < 256; omega)
  (j, attempt p tr master lo hi j)

section LoopTheorems
variable (p : PairForestTerminalStatement24) (tr : Trace24) (master : Block)
  (lo hi : SharedLoPoints)

theorem body_eq (a : U8) (h : a.val < 8) :
    prove_f5w24_with_master_seed_loop.body p tr master lo hi ⟨a, MAX_ATTEMPTS⟩ =
      step a (UScalar.ofNatCore (a.val + 1) (by change a.val + 1 < 256; omega))
        (attempt p tr master lo hi a) := by
  unfold prove_f5w24_with_master_seed_loop.body attempt step
  rw [step_u8_next_lt _ h, bind_ok, Std.bind_assoc]
  apply congrArg (Std.bind (seedAt master a))
  funext seed
  apply congrArg
    (Std.bind (prove_f5w24_attempt Host.Insts.Aspis_coreDigestDigest32 p tr lo hi () seed))
  funext x
  cases x with
  | Ok v => cases v; rfl
  | Err e => cases e <;> rfl

/-- The translated loop equals `V2.ZK3.Hybrid.Lazy.stop` on the exact sequence of
remaining attempts, with no totality premise on unused suffixes. -/
theorem loop_stop (n : ℕ) (a : U8) (h : a.val + n = 8) (past : List U8) :
    PMF.pure (prove_f5w24_with_master_seed_loop ⟨a, MAX_ATTEMPTS⟩ p tr master lo hi) =
      stop classify finish n (schedule p tr master lo hi a n h) past := by
  induction n generalizing a past with
  | zero =>
    have e : a = MAX_ATTEMPTS := UScalar.val_eq_imp _ _ (by rw [max_attempts_eq_8]; exact h)
    subst a
    unfold prove_f5w24_with_master_seed_loop
    have body0 :
        prove_f5w24_with_master_seed_loop.body p tr master lo hi ⟨MAX_ATTEMPTS, MAX_ATTEMPTS⟩ =
          Result.ok (ControlFlow.done (core.result.Result.Err verifier.Error.AttemptsExhausted)) := by
      unfold prove_f5w24_with_master_seed_loop.body
      rw [step_u8_next_eq, bind_ok]
      rfl
    rw [loop, body0, bind_ok, stop]
    rfl
  | succ n ih =>
    have lt : a.val < 8 := by omega
    let b : U8 := UScalar.ofNatCore (a.val + 1) (by change a.val + 1 < 256; omega)
    have hb : b.val + n = 8 := by change a.val + 1 + n = 8; omega
    have head : schedule p tr master lo hi a (n + 1) h 0 = (a, attempt p tr master lo hi a) := by
      unfold schedule
      dsimp only
      have e : UScalar.ofNatCore (ty := .U8) (a.val + (0 : Fin (n + 1)).val)
          (by change a.val + 0 < 256; omega) = a := UScalar.val_eq_imp _ _ rfl
      rw [e]
    have tail :
        Fin.tail (schedule p tr master lo hi a (n + 1) h) = schedule p tr master lo hi b n hb := by
      funext i
      unfold Fin.tail schedule
      dsimp only
      have e : UScalar.ofNatCore (ty := .U8) (a.val + i.succ.val)
          (by change a.val + (i.val + 1) < 256; omega) =
          UScalar.ofNatCore (b.val + i.val) (by change a.val + 1 + i.val < 256; omega) := by
        apply UScalar.val_eq_imp
        change a.val + (i.val + 1) = a.val + 1 + i.val
        omega
      rw [e]
    unfold prove_f5w24_with_master_seed_loop
    rw [loop, body_eq _ _ _ _ _ _ lt, stop, head, tail]
    rcases result_cases (attempt p tr master lo hi a) with ⟨x, hx⟩ | ⟨e, he⟩ | hd
    · simp only [hx, step, classify, Result.match.ok, bind_ok]
      cases x with
      | Ok v => cases v; rw [bind_ok]; rfl
      | Err e =>
        cases e <;> rw [bind_ok] <;> first | rfl | exact ih b hb (past ++ [a])
    · simp only [he, step, classify, Result.match.fail, bind_fail]
      rfl
    · simp only [hd, step, classify, Result.match.div, bind_div]
      rfl

/-- Applying `isFailure` to `finish` equals `finishFail` at every stopping step. -/
theorem stop_map_isFailure {n : ℕ} (x : Fin n → U8 × Trial) (past : List U8) :
    (stop classify finish n x past).map isFailure = stop classify finishFail n x past := by
  induction n generalizing past with
  | zero => simp [stop, finish, finishFail, PMF.map_comp, PMF.pure_map]
  | succ n ih =>
    rw [stop, stop]
    cases classify (x 0) with
    | inl r => exact ih (Fin.tail x) (past ++ [r])
    | inr t => simp [finish, finishFail, PMF.pure_map]

/-- Exact driver equality for `Variant.S2` given successful table allocations. -/
theorem driver_eq (hl : SharedLoPoints.new 1024#usize = .ok (.Ok lo))
    (hh : SharedLoPoints.new 256#usize = .ok (.Ok hi)) :
    prove_f5w24_with_master_seed p tr .S2 master =
      prove_f5w24_with_master_seed_loop ⟨0#u8, MAX_ATTEMPTS⟩ p tr master lo hi := by
  have heq : core.cmp.PartialEq.ne.trait_default
      transport.Variant.Insts.CoreCmpPartialEqVariant transport.Variant.S2 transport.Variant.S2 =
      Result.ok false := by
    unfold core.cmp.PartialEq.ne.trait_default core.cmp.PartialEq.ne.default
      transport.Variant.Insts.CoreCmpPartialEqVariant
      transport.Variant.Insts.CoreCmpPartialEqVariant.eq
    dsimp only
    rw [bind_tc_ok]
    simp [read_discriminant, transport.Variant.read_discriminant]
  have br (x : SharedLoPoints) :
      core.result.Result.Insts.CoreOpsTry.branch (core.result.Result.Ok (E := verifier.Error) x) =
        Result.ok (core.ops.control_flow.ControlFlow.Continue x) := rfl
  unfold prove_f5w24_with_master_seed
  simp only [heq, bind_ok, Bool.false_eq_true, ite_false, STREAM_BLOCK, hl, hh, br,
    subtree_leaves_eq_256]

/-- General 8-attempt stopping rule for the translated `V2-PIN-5` driver. -/
theorem driver_stop (hl : SharedLoPoints.new 1024#usize = .ok (.Ok lo))
    (hh : SharedLoPoints.new 256#usize = .ok (.Ok hi)) :
    PMF.pure (prove_f5w24_with_master_seed p tr .S2 master) =
      stop classify finish 8 (schedule p tr master lo hi 0#u8 8 rfl) [] := by
  rw [driver_eq p tr master lo hi hl hh]
  exact loop_stop p tr master lo hi 8 0#u8 rfl []

/-- Failure-indicator form of the 8-attempt stopping rule. -/
theorem driver_failure_eq_stop (hl : SharedLoPoints.new 1024#usize = .ok (.Ok lo))
    (hh : SharedLoPoints.new 256#usize = .ok (.Ok hi)) :
    PMF.pure (isFailure (prove_f5w24_with_master_seed p tr .S2 master)) =
      stop classify finishFail 8 (schedule p tr master lo hi 0#u8 8 rfl) [] := by
  have h := congrArg (PMF.map isFailure) (driver_stop p tr master lo hi hl hh)
  rw [PMF.pure_map, stop_map_isFailure] at h
  exact h

/-- When no individual attempt returns `AttemptsExhausted`, the loop returns
`AttemptsExhausted` if and only if every one of the remaining attempts returns `Err Rejected`. -/
theorem loop_attempts_exhausted_iff (n : ℕ) (a : U8) (h : a.val + n = 8)
    (hno_inner : ∀ i : Fin n,
      (schedule p tr master lo hi a n h i).2 ≠ .ok (.Err .AttemptsExhausted)) :
    prove_f5w24_with_master_seed_loop ⟨a, MAX_ATTEMPTS⟩ p tr master lo hi =
        .ok (.Err .AttemptsExhausted) ↔
      ∀ i : Fin n,
        (schedule p tr master lo hi a n h i).2 = .ok (.Err .Rejected) := by
  induction n generalizing a with
  | zero =>
    have e : a = MAX_ATTEMPTS := UScalar.val_eq_imp _ _ (by rw [max_attempts_eq_8]; exact h)
    subst a
    constructor
    · intro _ i; exact i.elim0
    · intro _
      unfold prove_f5w24_with_master_seed_loop
      have body0 :
          prove_f5w24_with_master_seed_loop.body p tr master lo hi ⟨MAX_ATTEMPTS, MAX_ATTEMPTS⟩ =
            Result.ok (ControlFlow.done (core.result.Result.Err verifier.Error.AttemptsExhausted)) := by
        unfold prove_f5w24_with_master_seed_loop.body
        rw [step_u8_next_eq, bind_ok]
        rfl
      rw [loop, body0, bind_ok]
  | succ n ih =>
    have lt : a.val < 8 := by omega
    let b : U8 := UScalar.ofNatCore (a.val + 1) (by change a.val + 1 < 256; omega)
    have hb : b.val + n = 8 := by change a.val + 1 + n = 8; omega
    have head : (schedule p tr master lo hi a (n + 1) h 0).2 = attempt p tr master lo hi a := by
      unfold schedule
      dsimp only
      have e : UScalar.ofNatCore (ty := .U8) (a.val + (0 : Fin (n + 1)).val)
          (by change a.val + 0 < 256; omega) = a := UScalar.val_eq_imp _ _ rfl
      rw [e]
    have tail (i : Fin n) :
        (schedule p tr master lo hi a (n + 1) h i.succ).2 =
          (schedule p tr master lo hi b n hb i).2 := by
      unfold schedule
      dsimp only
      have e : UScalar.ofNatCore (ty := .U8) (a.val + i.succ.val)
          (by change a.val + (i.val + 1) < 256; omega) =
          UScalar.ofNatCore (b.val + i.val) (by change a.val + 1 + i.val < 256; omega) := by
        apply UScalar.val_eq_imp
        change a.val + (i.val + 1) = a.val + 1 + i.val
        omega
      rw [e]
    unfold prove_f5w24_with_master_seed_loop
    rw [loop, body_eq p tr master lo hi a lt]
    constructor
    · intro hrun i
      rcases result_cases (attempt p tr master lo hi a) with ⟨x, hx⟩ | ⟨e, he⟩ | hd
      · rw [hx, step, bind_ok] at hrun
        cases x with
        | Ok v =>
          cases v
          rw [bind_ok] at hrun
          have hm := congrArg Result.match hrun
          simp [Result.match.ok] at hm
        | Err e =>
          cases e with
          | Rejected =>
            rw [bind_ok] at hrun
            refine Fin.cases ?_ ?_ i
            · rw [head, hx]
            · intro j; rw [tail j]
              exact (ih b hb fun k => by simpa [tail k] using hno_inner k.succ).mp hrun j
          | AttemptsExhausted =>
            exact absurd (head.trans hx) (hno_inner 0)
          | _ =>
            rw [bind_ok] at hrun
            have hm := congrArg Result.match hrun
            simp [Result.match.ok] at hm
      · rw [he, step, bind_fail] at hrun
        have hm := congrArg Result.match hrun
        simp [Result.match.fail, Result.match.ok] at hm
      · rw [hd, step, bind_div] at hrun
        have hm := congrArg Result.match hrun
        simp [Result.match.div, Result.match.ok] at hm
    · intro hall
      have h0 : attempt p tr master lo hi a = .ok (.Err .Rejected) := by
        simpa [head] using hall 0
      rw [h0, step, bind_ok, bind_ok]
      exact (ih b hb fun k => by simpa [tail k] using hno_inner k.succ).mpr
        fun j => by simpa [tail j] using hall j.succ

/-- Driver-level characterisation of `Error::AttemptsExhausted` (when no individual
attempt returns `AttemptsExhausted`). -/
theorem driver_attempts_exhausted_iff (hl : SharedLoPoints.new 1024#usize = .ok (.Ok lo))
    (hh : SharedLoPoints.new 256#usize = .ok (.Ok hi))
    (hno_inner : ∀ i : Fin 8,
      (schedule p tr master lo hi 0#u8 8 rfl i).2 ≠ .ok (.Err .AttemptsExhausted)) :
    prove_f5w24_with_master_seed p tr .S2 master = .ok (.Err .AttemptsExhausted) ↔
      ∀ i : Fin 8,
        (schedule p tr master lo hi 0#u8 8 rfl i).2 = .ok (.Err .Rejected) := by
  rw [driver_eq p tr master lo hi hl hh]
  exact loop_attempts_exhausted_iff p tr master lo hi 8 0#u8 rfl hno_inner

/-- When attempt `0` publishes, the driver returns immediately with attempt index `0`
regardless of the behaviour of attempts `1..7`. -/
theorem first_attempt_success_driver {proof ranks}
    (hl : SharedLoPoints.new 1024#usize = .ok (.Ok lo))
    (hh : SharedLoPoints.new 256#usize = .ok (.Ok hi))
    (h0 : attempt p tr master lo hi 0#u8 = .ok (.Ok (proof, ranks))) :
    prove_f5w24_with_master_seed p tr .S2 master = .ok (.Ok (proof, ranks, 0#u8)) ∧
    isFailure (prove_f5w24_with_master_seed p tr .S2 master) = false := by
  have heq : prove_f5w24_with_master_seed p tr .S2 master = .ok (.Ok (proof, ranks, 0#u8)) := by
    rw [driver_eq p tr master lo hi hl hh]
    unfold prove_f5w24_with_master_seed_loop
    rw [loop, body_eq p tr master lo hi 0#u8 (by decide), h0, step, bind_ok, bind_ok]
  exact ⟨heq, by rw [heq]; exact isFailure_ok_ok _⟩

/-- When all eight attempts return `Err Rejected`, the driver returns `AttemptsExhausted`. -/
theorem all_eight_rejected_driver
    (hl : SharedLoPoints.new 1024#usize = .ok (.Ok lo))
    (hh : SharedLoPoints.new 256#usize = .ok (.Ok hi))
    (hall : ∀ i : Fin 8,
      (schedule p tr master lo hi 0#u8 8 rfl i).2 = .ok (.Err .Rejected)) :
    prove_f5w24_with_master_seed p tr .S2 master = .ok (.Err .AttemptsExhausted) ∧
    isFailure (prove_f5w24_with_master_seed p tr .S2 master) = true := by
  have hno_inner : ∀ i : Fin 8,
      (schedule p tr master lo hi 0#u8 8 rfl i).2 ≠ .ok (.Err .AttemptsExhausted) := by
    intro i hi
    have hm := congrArg Result.match ((hall i).symm.trans hi)
    simp [Result.match.ok] at hm
  have heq := (driver_attempts_exhausted_iff p tr master lo hi hl hh hno_inner).mpr hall
  exact ⟨heq, by rw [heq]; exact isFailure_ok_err _⟩

end LoopTheorems

/-- Connects the OS-entropy entrypoint `prove_f5w24_with_ranks` to
`prove_f5w24_with_master_seed` when `getrandom.fill` succeeds with `s1`. -/
theorem driver_with_ranks_of_fill_ok
    (p : PairForestTerminalStatement24) (tr : Trace24)
    (s : Slice U8) (back : Slice U8 → Block)
    (hs : Array.to_slice_mut (Array.repeat 32#usize 0#u8) = (s, back))
    (s1 : Slice U8) (hf : getrandom.fill s = .ok (.Ok (), s1)) :
    prove_f5w24_with_ranks p tr .S2 = prove_f5w24_with_master_seed p tr .S2 (back s1) := by
  unfold prove_f5w24_with_ranks
  simp [hs, lift, bind_ok, hf, core.result.Result.map_err,
    core.result.Result.Insts.CoreOpsTry.branch]

/-- Connects `prove_f5w24_with_ranks` to `Error::Entropy` when `getrandom.fill` fails. -/
theorem driver_with_ranks_of_fill_err
    (p : PairForestTerminalStatement24) (tr : Trace24)
    (s : Slice U8) (back : Slice U8 → Block)
    (hs : Array.to_slice_mut (Array.repeat 32#usize 0#u8) = (s, back))
    (e : getrandom.error.Error) (s1 : Slice U8)
    (hf : getrandom.fill s = .ok (.Err e, s1)) :
    prove_f5w24_with_ranks p tr .S2 = .ok (.Err .Entropy) := by
  unfold prove_f5w24_with_ranks
  simp [hs, lift, bind_ok, hf,
    core.result.Result.map_err,
    prove_f5w24_with_ranks.closure.Insts.CoreOpsFunctionFnOnceTupleErrorError,
    prove_f5w24_with_ranks.closure.Insts.CoreOpsFunctionFnOnceTupleErrorError.call_once,
    core.result.Result.Insts.CoreOpsTry.branch,
    core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
    core.convert.FromSame]

#print axioms max_attempts_eq_8
#print axioms subtree_leaves_eq_256
#print axioms body_eq
#print axioms loop_stop
#print axioms stop_map_isFailure
#print axioms driver_eq
#print axioms driver_stop
#print axioms driver_failure_eq_stop
#print axioms loop_attempts_exhausted_iff
#print axioms driver_attempts_exhausted_iff
#print axioms first_attempt_success_driver
#print axioms all_eight_rejected_driver
#print axioms driver_with_ranks_of_fill_ok
#print axioms driver_with_ranks_of_fill_err

end
end V2.Retry5.NK
