import nkwallet.arith.AttemptProverNK
import nkwallet.arith.ReplayProverNK
import nkwallet.arith.ArithGateSplitNK
import ArithGeneralise

/-!
# V2-PIN-8 OpenHash Abstraction (`ArithGeneraliseNK`)

Abstracts `AspisV2Prover.aspis_prover.host_hashv` and
`AspisV2Prover.speed_kernels.sha256_fast.sha256` from the complete V2-PIN-8 prover and
verifier-replay refinement stack (`CommitHelpersProverNK`, `OpeningProverNK`,
`AttemptProverNK`, `ReplayProverNK`, `ArithGateSplitNK`), yielding `OpenHash.V2.NKWallet.Arith.*`
theorems parameterized by an arbitrary random oracle `H : V2.MultiRho3.Hash` via
`openOraclePairNK`.

Because `CommitHelpersProverNK`, `OpeningProverNK`, and `AttemptProverNK` are proved directly
under `V2.ProverRefine4.OraclePair` (`DigestSpec ∧ FastOracle`) without restricting
`O = sha256Real`, no `SingleOracle`-to-`Joint` recheck step is required.
-/

noncomputable section

open Lean in
partial def V2.NKWallet.Arith.abstractHashNK (n : Name) (a b : Expr) :
    StateT (NameMap Bool) CoreM Unit := do
  if (← get).contains n then return
  let pub := privateToUserName n
  unless [`AspisV2Prover, `AspisV2ProverPin8, `V2.Retry5, `V2.ProverRefine2, `V2.ProverRefine3,
      `V2.ProverRefine4, `V2.ProverRefine5, `V2.Prover7, `V2.Prover8, `V2.Prover9,
      `V2.Prover10, `V2.Prover11, `V2.Coupling.Fifteen.Arith, `V2.NKWallet.Arith].any (·.isPrefixOf pub) do return
  let rn := `OpenHash ++ n
  if (← getEnv).contains rn then
    modify (·.insert n true)
    return
  let info ← getConstInfo n
  let some val := info.value? (allowOpaque := true) | return
  modify (·.insert n false)
  for k in info.type.getUsedConstants ++ val.getUsedConstants do
    V2.NKWallet.Arith.abstractHashNK k a b
  let seen ← get
  let hostName := ``aspis_prover.host_hashv
  let fastName := ``speed_kernels.sha256_fast.sha256
  let rewrite (e : Expr) := e.replace fun
    | .const k us =>
      if k == hostName then some a else if k == fastName then some b
      else if seen.find? k == some true then some (mkApp2 (.const (`OpenHash ++ k) us) a b)
      else none
    | .proj k i v =>
      if k == `V2.Prover9.Joint then some (.proj (`OpenHash ++ k) i v) else none
    | _ => none
  let ty := rewrite info.type
  let body := rewrite val
  if ty == info.type && body == val then return
  let hostTy := (← getConstInfo hostName).type
  let fastTy := (← getConstInfo fastName).type
  let ty' := mkForall `host .default hostTy
    (mkForall `fast .default fastTy (ty.abstract #[a, b]))
  let body' := mkLambda `host .default hostTy
    (mkLambda `fast .default fastTy (body.abstract #[a, b]))
  let base : ConstantVal := ⟨rn, info.levelParams, ty'⟩
  match info with
  | .thmInfo _ => addDecl (.thmDecl ⟨base, body', [rn]⟩)
  | .defnInfo d => addDecl (.defnDecl ⟨base, body', d.hints, .safe, [rn]⟩)
  | _ => throwError "unexpected dependency {n}"
  modify (·.insert n true)

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 8192 in
open Lean in
run_cmd do
  Lean.Elab.Command.liftCoreM do
    let a := mkFVar (← mkFreshFVarId)
    let b := mkFVar (← mkFreshFVarId)
    let _ ← (do
      V2.NKWallet.Arith.abstractHashNK ``V2.NKWallet.Arith.commit_helpers_nk_refines_to_prove_opening a b
      V2.NKWallet.Arith.abstractHashNK ``V2.NKWallet.Arith.build_certificate_and_hints_f5_nk_refines a b
      V2.NKWallet.Arith.abstractHashNK ``V2.NKWallet.Arith.append_paths_nk_refines a b
      V2.NKWallet.Arith.abstractHashNK ``V2.NKWallet.Arith.prove_opening_nk_refines a b
      V2.NKWallet.Arith.abstractHashNK ``V2.NKWallet.Arith.prove_f5w24_attempt_nk_refines_to_commit_helpers a b
      V2.NKWallet.Arith.abstractHashNK ``V2.NKWallet.Arith.prove_f5w24_attempt_nk_refines_wire a b
      V2.NKWallet.Arith.abstractHashNK ``AspisV2ProverPin8.attemptNK_eq_bind_beforeHelpersNK a b
      V2.NKWallet.Arith.abstractHashNK ``AspisV2ProverPin8.commitHelpersNK_eq_bind_beforeOpeningNK a b
      V2.NKWallet.Arith.abstractHashNK ``V2.NKWallet.Arith.read_state_f5_with_slices_nk_refines a b
      V2.NKWallet.Arith.abstractHashNK ``V2.NKWallet.Arith.from_proof_nk_refines a b
    ).run {}

namespace V2.NKWallet.Arith

open V2.ProverRefine2 V2.ProverRefine4

/-- For any random oracle `H : MultiRho3.Hash`, the `OpenHash`-abstracted `OraclePair`
holds unconditionally for `pureDigest32 (block ∘ H)` with `(host H, fast H)`. -/
theorem openOraclePairNK (H : V2.MultiRho3.Hash) :
    _root_.OpenHash.V2.ProverRefine4.OraclePair (V2.Coupling.host H) (V2.Coupling.fast H)
      (pureDigest32 (V2.Coupling.block ∘ H)) ()
      (V2.Coupling.block ∘ H) :=
  ⟨pureDigest32_spec _, fun _ => rfl⟩

#print axioms openOraclePairNK
#print axioms _root_.OpenHash.V2.NKWallet.Arith.commit_helpers_nk_refines_to_prove_opening
#print axioms _root_.OpenHash.V2.NKWallet.Arith.prove_opening_nk_refines
#print axioms _root_.OpenHash.V2.NKWallet.Arith.prove_f5w24_attempt_nk_refines_wire
#print axioms _root_.OpenHash.AspisV2ProverPin8.attemptNK_eq_bind_beforeHelpersNK
#print axioms _root_.OpenHash.AspisV2ProverPin8.commitHelpersNK_eq_bind_beforeOpeningNK

end V2.NKWallet.Arith
