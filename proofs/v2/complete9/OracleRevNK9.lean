import complete9.TopReverseNK9
import DispatchVerifier

/-!
# Oracle Abstraction for V2-PIN-8 Reverse Verifier Completeness (`OracleRevNK9`)

Abstracts the three host SHA-256 externals (`solana_hash.Hash`, `solana_hash.Hash.to_bytes`,
`solana_sha256_hasher.hashv`) out of `V2.Complete9.RevNK.verifier_ok_of_wire_nk` by
kernel-checked constant rewriting (mirroring `refine/iff/OracleIff.lean`).

Exports `verifier_ok_of_wire_nk_oracle`: for ANY oracle `H : Bytes → Block` (with no `SHA H`
premise and zero `solana_hash` axioms), any ordered uncontested trace `t` satisfying
`TraceSound (Pin8Wire.pin8H H) t` and `WireAcceptanceNK` causes
`AspisV2Pin8.aspis_r1_cost_probe.f5w24_one_tx.verify_unobserved_with_slices` backed by
`pureDispatchNK (V2.Refine.oracle H)` to return `Result.ok (.Ok ())`.
-/

open Lean
open Aeneas Aeneas.Std AspisV2
open AspisV2.aspis_r1_cost_probe.f5w24_verify aspis_statement.pool_v1.f5w24_types
open V2.Sound V2.Sound.IOP V2.Sound.RO V2.Sound.RO.Exchange
open V2.Sound.RO.Exchange.Strict V2.Sound.RO.Exchange.Strict.Sequential
open V2.Sound.RO.Exchange.Strict.Run V2.Sound.Geom
open V2.Refine V2.Refine.OnlineProof V2.Refine.Rev
open V2.NKRefine.Pin8Wire
open V2.Complete9.RevNK

namespace V2.Complete9.OracleRevNK

set_option maxRecDepth 8000
set_option maxHeartbeats 4000000

abbrev Oracle := Bytes → V2.Refine.Block
def toBytes (b : V2.Refine.Block) : Result V2.Refine.Block := .ok b
def answer (H : Oracle) (p : Parts) : Result V2.Refine.Block := .ok (H (keyBytes p))

private def renamed (n : Name) := `NKRevParam ++ n

private structure Cache where
  seen : NameSet := {}
  changed : NameSet := {}

private partial def replaceHash (names : NameSet) (h e : Expr) : Expr :=
  e.replace fun
    | .const n us =>
      if n == ``solana_hash.Hash then some (mkConst ``V2.Refine.Block)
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
  let h := mkFVar ⟨`oracleNK⟩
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
    (visit ``V2.Complete9.RevNK.verifier_ok_of_wire_nk).run {}
  logInfo m!"Abstracted the digest in {s.changed.toList.length} constants"

noncomputable section
set_option autoImplicit false

local notation "bF" => V2.Refine.OnlineProof.basisF
local notation "D₀" => v2Geometry
local notation "pack₀" => V2.Refine.OnlineProof.v2Packing v2Geometry

/-- Pure `Digest32 SolanaDigest` instance backed directly by an arbitrary handler `d`
(zero `solana_hash` axioms). -/
def pureDispatchNK (d : Handler) : aspis_core.digest.Digest32 SolanaDigest :=
  { coremarkerCopyInst := SolanaDigest.Insts.CoreMarkerCopy
    digest := fun _ p => d p
    digest_into := fun _ p _ => d p }

theorem param_sha_nk (H : Bytes → V2.Refine.Block) : NKRevParam.V2.Refine.SHA H H := by
  intro p
  change Aeneas.Std.bind (Result.ok (H (keyBytes p))) toBytes = _
  rw [bind_ok]; rfl

theorem param_dispatch_nk (H : Bytes → V2.Refine.Block) :
    NKRevParam.AspisV2Pin8.SolanaDigest.Insts.Aspis_coreDigestDigest32 H =
      pureDispatchNK (answer H) := by
  let f := fun p => Aeneas.Std.bind (answer H p) toBytes
  have e : f = answer H := funext (param_sha_nk H)
  rw [← e]
  rfl

/-- **Oracle-parameterised V2-PIN-8 reverse verifier completeness (`verifier_ok_of_wire_nk_oracle`)**:
for ANY oracle `H : Bytes → Block` (no `SHA H` premise, zero `solana_hash` axioms), any
ordered uncontested trace `t` satisfying `TraceSound (Pin8Wire.pin8H H) t` and
`WireAcceptanceNK` causes `AspisV2Pin8...verify_unobserved_with_slices` backed by
`pureDispatchNK (answer H)` to return `Result.ok (.Ok ())`. -/
theorem verifier_ok_of_wire_nk_oracle
    {H : Bytes → V2.Refine.Block} {pub : PairForestTerminalStatement24}
    {o : Option CanonicalPublicSlices} {pay : Payment.Public} {env : Envelope}
    {b : Slice U8} {s : SolanaDigest} {leaves : Leaves Bytes} {claims : Bytes} {stops : Stops}
    {Q : ℕ} {t : Exchange.Trace} {l : List (Fin Q)}
    {log : Run.Recorded t bF l}
    {success : ∀ i, (Online.readCoins bF D₀ pack₀ t log i).isSome}
    (ht : TraceSound (pin8H H) t)
    (inputs : InputBytesMatch pub o (publicBytes pay env))
    (valid : StatementValid pub) (stmt : StatementMatch pub pay.toStatement)
    (alloc : VerifierAllocations)
    (drop : DropScratchRawOk) (chunks : SliceAsChunks)
    (slices : SliceContents) (widen : ArrayMapWiden) (factor : ArrayMapFactor)
    (ord : OrderedStates t Q) (unique : Uncontested bF t Q)
    (accept : WireAcceptanceNK log success leaves pay env (bytes b.val) claims stops) :
    AspisV2Pin8.aspis_r1_cost_probe.f5w24_one_tx.verify_unobserved_with_slices
      (pureDispatchNK (answer H)) pub o b s = Result.ok (.Ok ()) := by
  rw [← param_dispatch_nk H]
  exact NKRevParam.V2.Complete9.RevNK.verifier_ok_of_wire_nk H (param_sha_nk H) ht
    inputs valid stmt alloc drop chunks slices widen factor ord unique accept

#print axioms verifier_ok_of_wire_nk_oracle
end
end V2.Complete9.OracleRevNK
