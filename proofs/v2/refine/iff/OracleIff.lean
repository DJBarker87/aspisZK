import iff.ReverseContains
import DispatchVerifier

/-!
# Oracle Abstraction for the Verifier Equivalence (`iff.OracleIff`)

Abstracts the three host hash externals (`solana_hash.Hash`, `solana_hash.Hash.to_bytes`,
`solana_sha256_hasher.hashv`) across both directions of the verifier refinement
(`forward_exports_wireAcceptance_library4`, `reverse_ok_and_contains_library4`,
`recordedHandler_iff_sha_contains`, and `executes_iff_logsWith`), submitting every
transformed declaration to the Lean kernel (exact same kernel-checked abstraction as
`fwd8/Oracle8.lean`).

This eliminates the `SHA H` premise and all three host SHA-256 axioms for arbitrary
oracle maps `H : Bytes → Block` (in particular `H = completion z` for any consistent
trace `z`), while leaving `WireAcceptance`, `CleanTrace`, `StatementValid`,
`InputBytesMatch`, `VerifierAllocations`, and
`verify_unobserved_with_slices (dispatch (recordedHandler z))` completely untouched.
-/

open Lean
open V2.Refine V2.Refine.Fwd8 V2.Refine.Iff AspisV2
open V2.Sound.RO.Exchange

namespace IffReplay

set_option maxRecDepth 8000
set_option maxHeartbeats 4000000

abbrev Oracle := Bytes → Block
def toBytes (b : Block) : Aeneas.Std.Result Block := .ok b
def answer (H : Oracle) (p : Parts) : Aeneas.Std.Result Block := .ok (H (keyBytes p))

private def renamed (n : Name) := `IffParam ++ n

private structure Cache where
  seen : NameSet := {}
  changed : NameSet := {}

private partial def replaceHash (names : NameSet) (h e : Expr) : Expr :=
  e.replace fun
    | .const n us =>
      if n == ``solana_hash.Hash then some (mkConst ``Block)
      else if n == ``solana_hash.Hash.to_bytes then some (mkConst ``toBytes)
      else if n == ``solana_sha256_hasher.hashv then some (mkApp (mkConst ``answer) h)
      else if names.contains n then some (mkApp (mkConst (renamed n) us) h)
      else none
    | .proj n i b =>
      if names.contains n then some (.proj (renamed n) i (replaceHash names h b)) else none
    | _ => none

private partial def visit (n : Name) : StateT Cache CoreM Unit := do
  if (← get).seen.contains n then return
  modify fun s => { s with seen := s.seen.insert n }
  let axs ← collectAxioms n
  if !axs.contains ``solana_hash.Hash then return
  if [``solana_hash.Hash, ``solana_hash.Hash.to_bytes, ``solana_sha256_hasher.hashv].contains n then return
  let ci ← getConstInfo n
  modify fun s => { s with changed := s.changed.insert n }
  ci.type.getUsedConstants.forM visit
  if let some e := ci.value? true then e.getUsedConstants.forM visit
  match ci with
  | .inductInfo v =>
    for c in v.ctors do
      modify fun s => { s with changed := s.changed.insert c }
      (← getConstInfo c).type.getUsedConstants.forM visit
    modify fun s => { s with changed := s.changed.insert (n ++ `rec) }
  | .ctorInfo v => visit v.induct; return
  | .recInfo v => v.all.forM visit; return
  | _ => pure ()
  let ns := (← get).changed
  let h := mkFVar ⟨`oracleIff⟩
  let body := fun e => (replaceHash ns h e).abstract #[h]
  let ty := fun e => mkForall `oracle .default (mkConst ``Oracle) (body e)
  let val := fun e => mkLambda `oracle .default (mkConst ``Oracle) (body e)
  let newN := renamed n
  let newTy := ty ci.type
  let levelParams := ci.levelParams
  let d ← match ci with
  | .inductInfo v => do
    let ctors ← v.ctors.mapM fun c => do
      return Constructor.mk (renamed c) (ty (← getConstInfo c).type)
    pure <| Declaration.inductDecl levelParams (v.numParams + 1) [.mk newN newTy ctors] false
  | .defnInfo v => pure <| Declaration.defnDecl (.mk (.mk newN levelParams newTy) (val v.value) v.hints .safe [newN])
  | .thmInfo v => pure <| Declaration.thmDecl (.mk (.mk newN levelParams newTy) (val v.value) [newN])
  | _ => throwError "Unsupported declaration {n}"
  try addDecl d catch ex => throwError "At {n}: {ex.toMessageData}"

run_cmd do
  let (_, s) ← Lean.Elab.Command.liftCoreM <|
    (visit ``V2.Refine.Iff.forward_exports_wireAcceptance_library4 *>
     visit ``V2.Refine.Iff.reverse_ok_and_contains_library4 *>
     visit ``V2.Refine.Iff.recordedHandler_iff_sha_contains *>
     visit ``V2.Refine.Fwd8.executes_iff_logsWith).run {}
  logInfo m!"Abstracted the digest in {s.changed.toList.length} constants"

#print axioms IffParam.V2.Refine.Iff.forward_exports_wireAcceptance_library4
#print axioms IffParam.V2.Refine.Iff.reverse_ok_and_contains_library4
#print axioms IffParam.V2.Refine.Iff.recordedHandler_iff_sha_contains
#print axioms IffParam.V2.Refine.Fwd8.executes_iff_logsWith

end IffReplay
