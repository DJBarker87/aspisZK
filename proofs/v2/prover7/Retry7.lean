import Withdrawal7
import Contracts7
import Priv3.Priv.P5.RawRows

namespace V2.Prover7
open Aeneas Aeneas.Std AspisV2Prover V2.ProverRefine2 V2.ProverRefine3 V2.ProverRefine4
open aspis_statement.pool_v1.f5w24_types aspis_statement.pool_v1.f5w24_trace f5w24_prover
open V2.ZK3.Hybrid.Lazy
noncomputable section
set_option maxRecDepth 4096
set_option maxHeartbeats 600000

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


abbrev Output := Result (R (alloc.vec.Vec U8 × Array Usize 4#usize × U8) verifier.Error)
abbrev Trial := Result (R (alloc.vec.Vec U8 × Array Usize 4#usize) verifier.Error)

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

/-- Evaluate the actual seed operation and preserve both kinds of Aeneas failure. -/
def attempt (p : PairForestTerminalStatement24) (tr : Trace24) (master : Block)
    (lo hi : SharedLoPoints) (a : U8) : Trial := do
  let seed ← seedAt master a
  prove_f5w24_attempt Host.Insts.Aspis_coreDigestDigest32 p tr lo hi () seed

def classify (u : U8 × Trial) : U8 ⊕ Option Output :=
  match u.2.match with
  | .ok (.Err .Rejected) => .inl u.1
  | .ok (.Err e) => .inr (some (.ok (.Err e)))
  | .ok (.Ok (proof,ranks)) => .inr (some (.ok (.Ok (proof,ranks,u.1))))
  | .vis (.fail e) _ => .inr (some (.fail e))
  | .div => .inr (some .div)

def finish (_ : List U8) (x : Option (Option Output)) : PMF Output :=
  PMF.pure (x.join.getD (.ok (.Err .AttemptsExhausted)))

def step (a next : U8) (r : Trial) :
    Result (ControlFlow (core.ops.range.Range U8)
      (R (alloc.vec.Vec U8 × Array Usize 4#usize × U8) verifier.Error)) :=
  Std.bind r fun x => match x with
  | .Ok (proof,ranks) => .ok (.done (.Ok (proof,ranks,a)))
  | .Err .Rejected => .ok (.cont ⟨next,MAX_ATTEMPTS⟩)
  | .Err e => .ok (.done (.Err e))

section
variable (p : PairForestTerminalStatement24) (tr : Trace24) (master : Block) (lo hi : SharedLoPoints)

theorem body_eq (a : U8) (h : a.val < 8) :
    prove_f5w24_with_master_seed_loop.body p tr master lo hi ⟨a,MAX_ATTEMPTS⟩ =
    step a (UScalar.ofNatCore (a.val+1) (by change a.val+1 < 256; omega))
      (attempt p tr master lo hi a) := by
  unfold prove_f5w24_with_master_seed_loop.body attempt step
  rw [step_u8_next_lt _ h, bind_ok, Std.bind_assoc]
  apply congrArg (Std.bind (seedAt master a))
  funext seed
  apply congrArg (Std.bind (prove_f5w24_attempt Host.Insts.Aspis_coreDigestDigest32 p tr lo hi () seed))
  funext x
  cases x with
  | Ok v => cases v; rfl
  | Err e => cases e <;> rfl

private theorem result_cases {α : Type} (r : Result α) :
    (∃ x, r = .ok x) ∨ (∃ e, r = .fail e) ∨ r = .div := by
  induction r using Result.cases with
  | ret x => exact .inl ⟨x,rfl⟩
  | div => exact .inr (.inr rfl)
  | vis i k =>
    cases i with
    | fail e =>
      have hk : k = PEmpty.elim := by funext x; exact x.elim
      subst k
      exact .inr (.inl ⟨e,rfl⟩)

def schedule (a : U8) (n : ℕ) (h : a.val + n = 8) (i : Fin n) : U8 × Trial :=
  let j : U8 := UScalar.ofNatCore (a.val+i.val) (by change a.val+i.val < 256; omega)
  (j, attempt p tr master lo hi j)

/-- The stopping rule of Priv3.P5.RawRows on the actual sequence of calls.
No totality or success premise is imposed on the unused suffix. -/
theorem loop_stop (n : ℕ) (a : U8) (h : a.val+n = 8) (past : List U8) :
    PMF.pure (prove_f5w24_with_master_seed_loop ⟨a,MAX_ATTEMPTS⟩ p tr master lo hi) =
    stop classify finish n (schedule p tr master lo hi a n h) past := by
  induction n generalizing a past with
  | zero =>
    have e : a = MAX_ATTEMPTS := UScalar.val_eq_imp _ _ (by rw [max_attempts_eq]; exact h)
    subst a
    unfold prove_f5w24_with_master_seed_loop
    have body0 : prove_f5w24_with_master_seed_loop.body p tr master lo hi ⟨MAX_ATTEMPTS,MAX_ATTEMPTS⟩ =
        Result.ok (ControlFlow.done (core.result.Result.Err verifier.Error.AttemptsExhausted)) := by
      unfold prove_f5w24_with_master_seed_loop.body
      rw [step_u8_next_eq,bind_ok]
      rfl
    rw [loop,body0,bind_ok,stop]
    rfl
  | succ n ih =>
    have lt : a.val < 8 := by omega
    let b : U8 := UScalar.ofNatCore (a.val+1) (by change a.val+1 < 256; omega)
    have hb : b.val + n = 8 := by change a.val+1+n = 8; omega
    have head : schedule p tr master lo hi a (n+1) h 0 = (a,attempt p tr master lo hi a) := by
      unfold schedule
      dsimp only
      have e : UScalar.ofNatCore (ty := .U8) (a.val+(0 : Fin (n+1)).val)
          (by change a.val+0 < 256; omega) = a := UScalar.val_eq_imp _ _ rfl
      rw [e]
    have tail : Fin.tail (schedule p tr master lo hi a (n+1) h) = schedule p tr master lo hi b n hb := by
      funext i
      unfold Fin.tail schedule
      dsimp only
      have e : (UScalar.ofNatCore (ty := .U8) (a.val+i.succ.val)
          (by change a.val+(i.val+1) < 256; omega)) =
          UScalar.ofNatCore (b.val+i.val) (by change a.val+1+i.val < 256; omega) := by
        apply UScalar.val_eq_imp
        change a.val+(i.val+1) = a.val+1+i.val
        omega
      rw [e]
    unfold prove_f5w24_with_master_seed_loop
    rw [loop, body_eq _ _ _ _ _ _ lt, stop, head, tail]
    rcases result_cases (attempt p tr master lo hi a) with ⟨x,hx⟩|⟨e,he⟩|hd
    · simp only [hx, step, classify, Result.match.ok, bind_ok]
      cases x with
      | Ok v => cases v; rw [bind_ok]; rfl
      | Err e =>
        cases e <;> rw [bind_ok] <;> first | rfl | exact ih b hb (past ++ [a])
    · simp only [he, step, classify, Result.match.fail, bind_fail]
      rfl
    · simp only [hd, step, classify, Result.match.div, bind_div]
      rfl

end
namespace Withdrawal

theorem driver_eq (tr : Trace24) (lo hi : SharedLoPoints)
    (hl : SharedLoPoints.new 1024#usize = .ok (.Ok lo))
    (hh : SharedLoPoints.new 256#usize = .ok (.Ok hi)) :
    prove_f5w24_with_master_seed stmt tr .S2 master =
      prove_f5w24_with_master_seed_loop ⟨0#u8,MAX_ATTEMPTS⟩ stmt tr master lo hi := by
  have heq : core.cmp.PartialEq.ne.trait_default
      transport.Variant.Insts.CoreCmpPartialEqVariant transport.Variant.S2 transport.Variant.S2 =
      Result.ok false := by
    unfold core.cmp.PartialEq.ne.trait_default core.cmp.PartialEq.ne.default
      transport.Variant.Insts.CoreCmpPartialEqVariant
      transport.Variant.Insts.CoreCmpPartialEqVariant.eq
    dsimp only
    rw [bind_tc_ok]
    simp [transport.Variant.read_discriminant]
  have br (x : SharedLoPoints) : core.result.Result.Insts.CoreOpsTry.branch
      (core.result.Result.Ok (E := verifier.Error) x) =
      Result.ok (core.ops.control_flow.ControlFlow.Continue x) := rfl
  unfold prove_f5w24_with_master_seed
  simp only [heq, bind_ok, Bool.false_eq_true, ite_false, STREAM_BLOCK, hl, hh, br, subtree_leaves_eq_256]

theorem driver_stop (rev : U32ReverseBitsExactSpec) :
    ∃ lo hi, SharedLoPointsInv 1024 lo ∧ SharedLoPointsInv 256 hi ∧
      PMF.pure (prove_f5w24_with_master_seed stmt (trace recovered) .S2 master) =
      stop classify finish 8 (schedule stmt (trace recovered) master lo hi 0#u8 8 rfl) [] := by
  obtain ⟨lo,hi,hl,hh,il,ih⟩ := tables rev
  refine ⟨lo,hi,il,ih,?_⟩
  rw [driver_eq _ lo hi hl hh]
  exact loop_stop _ _ _ _ _ _ _ _ _

#print axioms driver_eq
#print axioms driver_stop
end Withdrawal
#print axioms body_eq
#print axioms loop_stop
end
end V2.Prover7
