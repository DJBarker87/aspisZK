import AspisDig
import AspisX2.Funs
import AspisV8R19.OracleProgramOps
import E2EPoolCostFCore

set_option autoImplicit false
noncomputable section

namespace AspisE2E.PortH.Night.Sha

open Aeneas Aeneas.Std AspisX2 AspisRefine
open AspisV8R19.MemoizedProgramLaw
open AspisV8R19.DuplexFrames AspisV8R19.SourceDuplexStep

abbrev Trace (α : Type) := Program Parts (Result DigestBytes) (Result α)

def Trace.lift {α : Type} (r : Result α) : Trace α := .done r

def Trace.bind {α β : Type} (p : Trace α) (k : α → Trace β) : Trace β :=
  AspisV8R19.OracleProgramOps.bind p fun r =>
    match r.match with
    | .ok a => k a
    | .vis (.fail e) _ => .done (.fail e)
    | .div => .done .div

def query (parts : Parts) : Trace DigestBytes := .ask parts .done

def sdkDigest (parts : Parts) : Result DigestBytes := do
  let hash ← solana_sha256_hasher.hashv parts
  solana_hash.Hash.to_bytes hash

abbrev outcome {α : Type} (digest : Parts → Result DigestBytes) (p : Trace α) :=
  (eval digest p).2

theorem outcome_lift {α : Type} (digest : Parts → Result DigestBytes) (r : Result α) :
    outcome digest (Trace.lift r) = r := rfl

theorem outcome_query (digest : Parts → Result DigestBytes) (parts : Parts) :
    outcome digest (query parts) = digest parts := rfl

theorem outcome_bind {α β : Type} (digest : Parts → Result DigestBytes)
    (p : Trace α) (k : α → Trace β) :
    outcome digest (p.bind k) =
      (do let a ← outcome digest p
          outcome digest (k a)) := by
  change (eval digest (Trace.bind p k)).2 = _
  unfold Trace.bind
  rw [AspisV8R19.OracleProgramOps.eval_bind]
  change (eval digest (match (outcome digest p).match with
    | .ok a => k a
    | .vis (.fail e) _ => .done (.fail e)
    | .div => .done .div)).2 = _
  rcases AspisE2E.PoolCostF.result_trichotomy (outcome digest p) with
    ⟨a, h⟩ | ⟨e, h⟩ | h <;>
    simp [h, eval]

/-- Interpret the exact slice-list program in the same byte-string oracle
used by the verifier experiment. The digest continuation gets the usual
32-byte conversion of each answer. -/
def oracleProgram {α : Type} : Trace α → Program Bytes State (Result α)
  | .done r => .done r
  | .ask parts k => .ask (flatten parts) fun answer =>
      oracleProgram (k (.ok (bytesOf answer)))

theorem oracleProgram_eval {α : Type} (p : Trace α) (H : Oracle) :
    let view := eval (fun parts => .ok (bytesOf (H (flatten parts)))) p
    eval H (oracleProgram p) =
      (view.1.map (fun pair => (flatten pair.1, H (flatten pair.1))), view.2) := by
  induction p with
  | done r => rfl
  | ask parts k ih =>
      simp only [eval, oracleProgram, ih, List.map_cons]

#print axioms outcome_bind
#print axioms oracleProgram_eval

end AspisE2E.PortH.Night.Sha
