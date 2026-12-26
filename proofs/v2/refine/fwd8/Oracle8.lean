import fwd8.Compose8
import DispatchVerifier

/-!
The host translation fixes the hash dictionary globally. For the experiment we need
a different dictionary for each sequence of answers. Abstract the three hash externals
in the dependency graph of the accepted execution, then submit each resulting declaration
to the kernel. Only declarations which depend on the hash type or operations change.
The consumer checks the conclusion against the original translated function applied
to an explicit dictionary.
-/

open Lean
open V2.Refine V2.Refine.Fwd8 AspisV2
open V2.Sound.RO.Exchange

namespace Fwd8Replay

set_option maxRecDepth 8000
set_option maxHeartbeats 4000000

abbrev Oracle := Bytes → Block
def toBytes (b : Block) : Aeneas.Std.Result Block := .ok b
def answer (H : Oracle) (p : Parts) : Aeneas.Std.Result Block := .ok (H (keyBytes p))

private def renamed (n : Name) := `Fwd8Param ++ n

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
  modify fun s => {s with seen := s.seen.insert n}
  let axs ← collectAxioms n
  if !axs.contains ``solana_hash.Hash then return
  if [``solana_hash.Hash, ``solana_hash.Hash.to_bytes, ``solana_sha256_hasher.hashv].contains n then return
  let ci ← getConstInfo n
  modify fun s => {s with changed := s.changed.insert n}
  ci.type.getUsedConstants.forM visit
  if let some e := ci.value? true then e.getUsedConstants.forM visit
  match ci with
  | .inductInfo v =>
    -- A constructor may mention the hash only through its inductive type.
    for c in v.ctors do
      modify fun s => {s with changed := s.changed.insert c}
      (← getConstInfo c).type.getUsedConstants.forM visit
    modify fun s => {s with changed := s.changed.insert (n ++ `rec)}
  | .ctorInfo v => visit v.induct; return
  | .recInfo v => v.all.forM visit; return
  | _ => pure ()
  let ns := (← get).changed
  let h := mkFVar ⟨`oracle8⟩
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
    (visit ``forward_extracts *> visit ``executes_iff_logsWith).run {}
  logInfo m!"Abstracted the digest in {s.changed.toList.length} constants"

#check Fwd8Param.V2.Refine.Fwd8.forward_extracts
#print axioms Fwd8Param.V2.Refine.Fwd8.forward_extracts
end Fwd8Replay
