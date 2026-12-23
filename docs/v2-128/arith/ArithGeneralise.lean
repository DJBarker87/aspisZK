import Prover5End
import Seeded15
noncomputable section
namespace V2.Prover9
open Aeneas Aeneas.Std AspisV2Prover V2.Sound.RO.Exchange
open V2.ProverRefine2 V2.ProverRefine4

def Joint {H : Type} (inst : aspis_core.digest.Digest32 H) (hash : H)
    (O : Bytes → Block) : Prop :=
  DigestSpec inst hash O ∧ FastOracle O

theorem Joint.digest {H : Type} {inst : aspis_core.digest.Digest32 H} {hash : H}
    {O : Bytes → Block} (h : Joint inst hash O) : DigestSpec inst hash O := h.1

theorem Joint.fast {H : Type} {inst : aspis_core.digest.Digest32 H} {hash : H}
    {O : Bytes → Block} (h : Joint inst hash O) : FastOracle O := h.2

open Lean in
/-- Recheck a sequence of `SingleOracle` theorems under `V2.Prover9.Joint`
(removing the `O = sha256Real` field), automatically finding any private helper
`mp_loop1_refines` regardless of module root. -/
def recheckAll : CoreM Unit := do
  let old := ``V2.ProverRefine4.SingleOracle
  -- Locate the private helper `V2.ProverRefine4.mp_loop1_refines` inside `multiproof_recomputed_refines`.
  let mpInfo ← getConstInfo ``multiproof_recomputed_refines
  let some mpVal := mpInfo.value? (allowOpaque := true) | throwError "missing multiproof value"
  let mpHelpers := (mpInfo.type.getUsedConstants ++ mpVal.getUsedConstants).toList.filter fun n =>
    privateToUserName n == `V2.ProverRefine4.mp_loop1_refines
  let targets : List Name :=
    [``from_top_leaves_refines, ``commit_c1_f5_refines, ``commit_c2_f5_refines,
     ``local_subtree_new_refines] ++ mpHelpers ++
    [``multiproof_recomputed_refines, ``commit_folded_g_refines,
     ``commit_helpers_refines_to_prove_opening,
     ``append_paths_refines, ``prove_opening_refines, ``prove_f5w24_attempt_refines_wire,
     ``V2.ProverRefine5.End.prove_f5w24_attempt_refines_wire_of_valid]
  let rename (n : Name) :=
    if n == old then ``Joint
    else if n == ``V2.ProverRefine4.SingleOracle.digest then ``Joint.digest
    else if n == ``V2.ProverRefine4.SingleOracle.fast then ``Joint.fast
    else if targets.contains n then Name.str `V2.Prover9.Checked n.getString!
    else n
  let rewriteTerm (e : Expr) := e.replace fun
    | .const n us => if n == rename n then none else some (.const (rename n) us)
    | .proj n i v => if n == old then some (.proj ``And i v) else none
    | _ => none
  for declName in targets do
    let .thmInfo th ← getConstInfo declName | throwError "expected theorem {declName}"
    let ty := rewriteTerm th.type
    if ty == th.type then throwError "unchanged type {declName}"
    let val := rewriteTerm th.value
    let newTh : TheoremVal := ⟨⟨rename declName, th.levelParams, ty⟩, val, [rename declName]⟩
    addDecl (.thmDecl newTh)

set_option maxHeartbeats 4000000
set_option maxRecDepth 8192

run_cmd Lean.Elab.Command.liftCoreM recheckAll

-- Now abstract `host_hashv` and `sha256_fast.sha256` from the rechecked headline theorems
-- so they apply directly to `OpenHash` (`host H`, `fast H`) for ANY `H : MultiRho3.Hash`.
run_cmd do
  Lean.Elab.Command.liftCoreM do
    let a := Lean.mkFVar (← Lean.mkFreshFVarId)
    let b := Lean.mkFVar (← Lean.mkFreshFVarId)
    let _ ← (do
      V2.Coupling.abstractHash ``V2.Prover9.Checked.commit_helpers_refines_to_prove_opening a b
      V2.Coupling.abstractHash ``V2.Prover9.Checked.prove_opening_refines a b
      V2.Coupling.abstractHash ``V2.Prover9.Checked.prove_f5w24_attempt_refines_wire a b
      V2.Coupling.abstractHash ``V2.Prover9.Checked.prove_f5w24_attempt_refines_wire_of_valid a b
    ).run {}

/-- For any random oracle `H : MultiRho3.Hash`, the `OpenHash`-abstracted `Joint`
hypothesis holds unconditionally for `pureDigest32 (block ∘ H)` with `(host H, fast H)`. -/
theorem openJoint (H : V2.MultiRho3.Hash) :
    OpenHash.V2.Prover9.Joint (V2.Coupling.host H) (V2.Coupling.fast H)
      (pureDigest32 (V2.Coupling.block ∘ H)) ()
      (V2.Coupling.block ∘ H) :=
  ⟨pureDigest32_spec _, fun _ => rfl⟩

#print axioms V2.Prover9.Checked.prove_f5w24_attempt_refines_wire_of_valid
#print axioms OpenHash.V2.Prover9.Checked.prove_f5w24_attempt_refines_wire_of_valid
#print axioms openJoint
end V2.Prover9
