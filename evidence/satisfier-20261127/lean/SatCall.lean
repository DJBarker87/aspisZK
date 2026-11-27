import SatFourteen
import SatSemanticData

noncomputable section
namespace PTOP.Satisfier.Payment
open Aeneas Aeneas.Std ProverAspis
open AspisV8R19.DuplexFrames AspisV8R19.SourceDuplexStep
open PVSim.Causal PVSim.Prelude
open PTOP.ComposeArithmetic22P PTOP.ComposeArithmetic23P PTOP.ComposeFinal52P
set_option autoImplicit false
set_option maxRecDepth 4096
set_option maxHeartbeats 800000

def rep := canonicalRep22 base words tower

def nativeQ (q : Q4) : aspis_core.field.QM31 := I3.emittedRep42 (rep q)

def nativeE (q : E5) : aspis_core.field.wide_exact.WideExact :=
  ⟨nativeQ (fun i => q ⟨i.val, by omega⟩),
   nativeQ (fun i => q ⟨4+i.val, by omega⟩)⟩

def nativeAlpha (alpha : List Q4) : Array aspis_core.field.QM31 10#usize :=
  I3.emittedArray42 (fun i => rep (alpha.getD i.val PVSim.Semantic.zero)) 10#usize rfl

def nativeQueries (qs : List Nat) : Array U32 22#usize :=
  Array.make 22#usize (List.ofFn (fun i : Fin 22 =>
    U32.ofNatCore ((qs.getD i.val 0) % 2^32) (by
      change (qs.getD i.val 0) % 2^32 ≤ 4294967295
      have := Nat.mod_lt (qs.getD i.val 0) (by decide : 0 < 2^32)
      omega))) (by simp)

def nativePoints (c : PublicChallenges7) : Array aspis_core.circle.SecureCirclePoint 2#usize :=
  Array.make 2#usize [⟨nativeQ c.z0.1,nativeQ c.z0.2⟩,
    ⟨nativeQ c.z1.1,nativeQ c.z1.2⟩] (by decide)

/-- The three round-nine public tests in the selected source, in source order. -/
def earlyGuard (alpha : List Q4) : Bool :=
  if alpha.length = 10 then
    match prover.extra_mask_full_rank (nativeQ (alpha.getD 8 PVSim.Semantic.zero))
        (nativeQ (alpha.getD 9 PVSim.Semantic.zero)) with
    | .ok true => match prover.trace_guard_early16 (nativeAlpha alpha) with
      | .ok true => match prover.guard3.round_guard3 (nativeAlpha alpha) with
        | .ok b => b
        | _ => false
      | _ => false
    | _ => false
  else false

/-- Native trace coverage on the received public operands. -/
def traceGuard (c : PublicChallenges7) : Bool :=
  if c.alpha.length = 10 ∧ c.queries.length = 22 ∧ (∀ q ∈ c.queries, q < 2^18) then
    match weights.Weights.new .S2 (nativeAlpha c.alpha) (nativePoints c) with
    | .ok (.Ok w) => match prover.trace_guard w (nativeAlpha c.alpha) (nativeQueries c.queries) with
      | .ok (.Ok _) => true
      | _ => false
    | _ => false
  else false

/-- Native guard4, including its native public-weight materialization boundary. -/
def guard4 (c : PublicChallenges7) : Bool :=
  if c.alpha.length = 10 ∧ c.queries.length = 22 ∧ (∀ q ∈ c.queries, q < 2^18) then
    match weights.Weights.new .S2 (nativeAlpha c.alpha) (nativePoints c) with
    | .ok (.Ok w) => match weights.Weights.materialize w (nativeE c.kappa) with
      | .ok (.Ok ws) => match prover.guard4.check w (nativeAlpha c.alpha) ws.to_slice
          (nativeE c.gamma) (nativeE c.alpha0) (nativeE c.alpha1) (nativeQueries c.queries) with
        | .ok b => b
        | _ => false
      | _ => false
    | _ => false
  else false

/-- The opaque model witness carries the retained compiled trace, column-major,
with each base cell serialized little-endian. The typed encoder below reads pre.
It ignores this byte argument by its source-defined interface. -/
def witnessBytes : Bytes := columns.flatMap (fun col => col.flatMap (fun n => le n 4))

def initialStore : Store := []
def initialHistory : AspisRR.History := ⟨AspisRR.Repaired.emptyTable,[],[]⟩

/-- Fixed environment data; withCoins50 replaces the complete coins at each
of the eight possible attempts. The product wallet law is supplied separately. -/
def data (_ : Nat) : AttemptData where
  variant := 2
  witness := witnessBytes
  coins := (fun _ => 1, fun _ => (fun _ => 1, fun _ => 1))
  encoder := encoderC123 Native.pivot Native.g base paymentLayout words tower rep
    pre 0 .privateTransfer Native.domain
  available := fun _ => true
  store := initialStore

def call : CallInputs21 (ArithmeticColumns23 F) (PTOP.EarlyRows.Columns F 10) :=
  I52 Native.pivot Native.g base paymentLayout words tower ext pre 0 .privateTransfer
    terminal data publicInput initialHistory Native.domain Native.queryPoint Native.foldPoint
    earlyGuard traceGuard guard4 allocateWeights allocateEvaluation

theorem instance_binding : call =
    I52 Native.pivot Native.g base paymentLayout words tower ext pre 0 .privateTransfer
      terminal data publicInput initialHistory Native.domain Native.queryPoint Native.foldPoint
      earlyGuard traceGuard guard4 allocateWeights allocateEvaluation := rfl

theorem call_encoder (k : Nat) : (call.data k).encoder =
    encoderC123 Native.pivot Native.g base paymentLayout words tower rep
      pre 0 .privateTransfer Native.domain := rfl

theorem call_public : call.publicInput = publicInput := rfl
theorem call_precheck : publicPrecheck21 call = true :=
  precheck52 Native.pivot Native.g base paymentLayout words tower rep ext pre 0 .privateTransfer
    terminal data publicInput initialHistory Native.domain Native.queryPoint Native.foldPoint
    earlyGuard traceGuard guard4 allocateWeights allocateEvaluation guard

#print axioms instance_binding
#print axioms call_encoder
#print axioms call_public
#print axioms call_precheck
end PTOP.Satisfier.Payment
end
