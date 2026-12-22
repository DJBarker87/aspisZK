import CommitC1C2Refine
import Contracts9

namespace V2.Prover9
open Aeneas Aeneas.Std AspisV2Prover V2.Sound.RO.Exchange
open V2.ProverRefine2 V2.ProverRefine4

structure Joint {H : Type} (inst : aspis_core.digest.Digest32 H) (hash : H)
    (O : Bytes → Block) : Prop where
  digest : DigestSpec inst hash O
  fast : FastOracle O

theorem joint {O} (lib : PinnedAt O) : Joint (pureDigest32 O) () O :=
  ⟨pureDigest32_spec _,lib.sha_eq⟩

open Lean

/-- Recheck a proof with the shared digest and fast kernel hypotheses alone.
Only listed theorems change names. The kernel checks each new proof term. -/
def recheck (earlier targets : List Name) : CoreM Unit := do
  let old := ``V2.ProverRefine4.SingleOracle
  let rename (n : Name) :=
    if n == old then ``Joint
    else if n == ``V2.ProverRefine4.SingleOracle.digest then ``Joint.digest
    else if n == ``V2.ProverRefine4.SingleOracle.fast then ``Joint.fast
    else if (earlier ++ targets).contains n then Name.str `V2.Prover9.Checked n.getString!
    else n
  let rewriteTerm (e : Expr) := e.replace fun
    | .const n us => if n == rename n then none else some (.const (rename n) us)
    | .proj n i v => if n == old then some (.proj ``Joint i v) else none
    | _ => none
  for declName in targets do
    let .thmInfo th ← getConstInfo declName | throwError "expected theorem {declName}"
    let ty := rewriteTerm th.type
    if ty == th.type then throwError "unchanged type {declName}"
    let val := rewriteTerm th.value
    let newTh : TheoremVal := ⟨⟨rename declName, th.levelParams, ty⟩,val,[rename declName]⟩
    addDecl (.thmDecl newTh)

#print axioms joint
end V2.Prover9
