import nkwallet.join.SessionsNK
import nkwallet.join.WorkerParityNK
import Invocation

noncomputable section
namespace V2.ClientProof.Driver.NK
open Lean Aeneas Aeneas.Std AspisV2Client f5w24_prover wallet_driver
open Coupling Coupling.Fourteen.Worker Sound.RO Sound.RO.Exchange
open V2.ClientProof.Interval (Seed Output)
open Coordinator (Next Response convert finish tag)
open Dispatch (Allocation Ready whole reached)
open Dispatch.NK (stagesNK preparedNK sequentialNK)
open Driver (Submit Delivers stage serialStage agrees contEq Published delivered)
open V2.NKWallet.WorkerParityNK
set_option autoImplicit false
set_option maxRecDepth 4096
set_option maxHeartbeats 650000

-- Abstract only the six calls in the parallel branch and its reservation on PIN-8.
run_cmd do
  Lean.Elab.Command.liftCoreM do
    let calls := [
      ``AspisV2Client.f5w24_prover.wallet_driver.reserve_seed,
      ``AspisV2Client.f5w24_prover.wallet_driver.invoke,
      ``AspisV2ClientPin8.f5w24_prover.ProverSessionC1.start_attempt,
      ``AspisV2ClientPin8.f5w24_prover.ProverSessionC1.finish_c1,
      ``AspisV2ClientPin8.f5w24_prover.ProverSessionC2.finish_c2,
      ``AspisV2ClientPin8.f5w24_prover.ProverSessionFolded.finish_folded
    ]
    let info ← getConstInfoDefn ``AspisV2ClientPin8.f5w24_prover.wallet_driver.prove_f5w24_attempt
    let mut val := info.value
    let mut ty := info.type
    for k in calls.reverse do
      let arg := (← getConstInfo k).type
      let a := mkFVar (← mkFreshFVarId)
      let val' := val.replace fun e => if e.isConstOf k then some a else none
      if val' == val then throwError "missing driver call {k}"
      val := mkLambda k.getString!.toName .default arg (val'.abstract #[a])
      ty := mkForall k.getString!.toName .default arg ty
    let n := `V2.ClientProof.Driver.NK.interpretNK
    addDecl (.defnDecl ⟨⟨n, [], ty⟩, val, info.hints, .safe, [n]⟩)

theorem originalNK : interpretNK
    AspisV2Client.f5w24_prover.wallet_driver.reserve_seed
    AspisV2Client.f5w24_prover.wallet_driver.invoke
    AspisV2ClientPin8.f5w24_prover.ProverSessionC1.start_attempt
    AspisV2ClientPin8.f5w24_prover.ProverSessionC1.finish_c1
    AspisV2ClientPin8.f5w24_prover.ProverSessionC2.finish_c2
    AspisV2ClientPin8.f5w24_prover.ProverSessionFolded.finish_folded =
    AspisV2ClientPin8.f5w24_prover.wallet_driver.prove_f5w24_attempt := by
  with_unfolding_all rfl

variable (H : MultiRho3.Hash) (alloc : Allocation) (commit : Selected) (submit : Submit)
variable (s : CPublic) (t : CTrace) (seed : Seed) (lo hi : SharedLoPoints) (hash : Host)

local notation "startNK" => ClientHashNK.AspisV2ClientPin8.f5w24_prover.ProverSessionC1.start_attempt (host H) (fast H)
local notation "oneNK" => ClientHashNK.AspisV2ClientPin8.f5w24_prover.ProverSessionC1.finish_c1 (host H) (fast H)
local notation "twoNK" => ClientHashNK.AspisV2ClientPin8.f5w24_prover.ProverSessionC2.finish_c2 (host H) (fast H)
local notation "lastStageNK" => ClientHashNK.AspisV2ClientPin8.f5w24_prover.ProverSessionFolded.finish_folded (host H) (fast H)

def attemptNK (reserve : Seed → Result Store.Reply) :=
  interpretNK reserve submit startNK oneNK twoNK lastStageNK s t lo hi hash seed

theorem acceptedNK (delivery : Delivers H alloc commit submit) (ready : preparedNK H alloc s t seed)
    (reserve : Seed → Result Store.Reply) (hr : reserve seed = .ok (.Ok (some commit))) :
    serial (finish (attemptNK H submit s t seed lo hi hash reserve)) =
      serial (stagesNK H alloc s t seed false) := by
  let c := fun z v => finish (lastStageNK z v)
  have e : attemptNK H submit s t seed lo hi hash reserve =
      stage commit submit (startNK s t seed) .c1 fun x va =>
      stage commit submit (oneNK x va) .c2 fun y vb =>
      stage commit submit (twoNK y vb) .folded lastStageNK := by
    unfold attemptNK
    delta interpretNK
    simp only [hr, stage, tag, bind_ok,
      core.result.Result.Insts.CoreOpsTry.branch,
      eq_aspis_statement_pool_v1_f5w24_types_PairForestTerminalStatement24_Insts_CoreCloneClone_clone,
      aspis_statement.pool_v1.f5w24_types.PairForestTerminalStatement24.Insts.CoreCloneClone.clone,
      uncurry, lift]
    repeat
      apply contEq
      intro r
      apply contEq
      intro branch
      cases branch <;> simp only; try rfl
  rw [e]
  unfold preparedNK reached at ready
  let g := fun y vb => serialStage H alloc (twoNK y vb) .folded c
  let m := fun x va => serialStage H alloc (oneNK x va) .c2 g
  apply agrees H alloc commit submit delivery _ .c1 _ m
  intro x a sa ha
  obtain ⟨u, h1⟩ := ready x a sa ha
  refine ⟨u, ?_⟩
  apply agrees H alloc commit submit delivery _ .c2 _ g
  intro y b sb hb
  obtain ⟨v, h2⟩ := h1 y b sb hb
  refine ⟨v, ?_⟩
  apply agrees H alloc commit submit delivery _ .folded _ c
  intro z d sd hd
  obtain ⟨w, _⟩ := h2 z d sd hd
  exact ⟨w, rfl⟩

end V2.ClientProof.Driver.NK

#print axioms V2.ClientProof.Driver.NK.acceptedNK
