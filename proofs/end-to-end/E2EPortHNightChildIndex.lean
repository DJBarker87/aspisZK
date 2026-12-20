import E2EPortHNightVerifierObservation
import contracts.RuntimeCpi_children30

set_option autoImplicit false
noncomputable section

namespace AspisE2E.PortH.Night.Sha

open Aeneas Aeneas.Std AspisX2 AspisRefine
open AspisRefine.Stage2 AspisV8R19.MemoizedProgramLaw
open AspisRefine.Pool.Combined32.PortS
open AspisRefine.Payment AspisRefine.BorrowFix1
open AspisRefine.Pool.Logged28 AspisRefine.Pool.Combined30
open AspisRefine.Pool.Combined32

/-- A direct invocation's observable shape, independent of its physical frame.
Equal shapes at different indices remain different occurrences. -/
abbrev ChildShape := solana_instruction.Instruction × Slice solana_account_info.AccountInfo × Bool

def invocationShape {R : Type} : Entry32 R → Option ChildShape
  | .pool c => some (c.instruction, c.infos, c.succeeded)
  | .verifier (.invoke_for_return_data _ _ ix infos answer) =>
    some (ix, infos, match answer with | .Ok _ => true | .Err _ => false)
  | .WRITE .. => none
  | .TRANSFER_LAMPORTS .. => none

def childShape : Execution21 → Option ChildShape
  | .call ix infos _ _ _ success _ => some (ix, infos, success)
  | _ => none

/-- Count the actual filtered prefix, with no distinctness condition and no
restriction on success flags. -/
theorem filterMap_at_prefix {A B : Type} (f : A → Option B)
    (log : List A) (j : Nat) (e : A) (x : B)
    (atLog : log[j]? = some e) (keep : f e = some x) :
    (log.filterMap f)[((log.take j).filterMap f).length]? = some x := by
  induction log generalizing j with
  | nil => simp at atLog
  | cons hd tl ih =>
    cases j with
    | zero =>
      simp only [List.getElem?_cons_zero, Option.some.injEq] at atLog
      subst hd
      simp [keep]
    | succ j =>
      simp only [List.getElem?_cons_succ, List.take_succ_cons] at atLog ⊢
      cases h : f hd with
      | none => simpa [h] using ih j atLog
      | some y => simpa [h] using ih j atLog

/-- An ordered match of shapes suffices to identify the reached child. Frames
come from the child at that index, so repeated calls may have different states. -/
theorem reached_verifier_child {R : Type} (root : Execution21) (log : List (Entry32 R))
    (j : Nat) (ix : solana_instruction.Instruction)
    (infos : Slice solana_account_info.AccountInfo) (ret : InvocationReturnData)
    (atLog : log[j]? = some (.verifier (.invoke_for_return_data () () ix infos (.Ok ret))))
    (ordered : (rootChildren root).map childShape =
      (log.filterMap invocationShape).map some) :
    ∃ child, ReachedCall (rootChildren root)
      (((log.take j).filterMap invocationShape).length) ix infos child := by
  let k := ((log.take j).filterMap invocationShape).length
  have atShape : (log.filterMap invocationShape)[k]? = some (ix, infos, true) :=
    filterMap_at_prefix invocationShape log j _ _ atLog rfl
  have atChild : ((rootChildren root)[k]?).map childShape = some (some (ix, infos, true)) := by
    rw [← List.getElem?_map, ordered, List.getElem?_map, atShape]
    rfl
  cases hc : (rootChildren root)[k]? with
  | none => simp [hc] at atChild
  | some child =>
    refine ⟨child, hc, ?_⟩
    cases child <;> simp_all [childShape]

/-- A repeated shape after a direct log entry has child index one, even
when the two invocation records themselves are identical. -/
theorem repeated_shape_index {R : Type} (call : Entry32 R) (shape : ChildShape)
    (fromAcc toAcc : solana_account_info.AccountInfo) (amount : U64)
    (answer : core.result.Result Unit solana_program_error.ProgramError)
    (kept : invocationShape call = some shape) :
    (([call, .TRANSFER_LAMPORTS fromAcc toAcc amount answer, call].take 2).filterMap
      invocationShape).length = 1 := by
  have skipped : invocationShape (.TRANSFER_LAMPORTS fromAcc toAcc amount answer : Entry32 R) =
      none := rfl
  simp [List.take_succ_cons, kept, skipped]

/-- Select the child of a root's own terminal trace, starting from an
empty root log. Keep the exact source snapshot and attributed result. -/
theorem terminal_verifier_child {R : Type}
    (metas : AspisContracts.SdkInstructionBuilders.poolAccountMeta)
    (dc : DataCells) (lc : LamportCells) (H : Oracle)
    (inst : processor.PoolCpiRuntimeV1 R)
    (pool : solana_pubkey.Pubkey) (accounts : Slice solana_account_info.AccountInfo)
    (data : Slice U8) (slot : U64) (rent : solana_rent.Rent) (runtime after : R)
    (host hostOut : Unit) (out : List (Entry32 R)) (root : Execution21)
    (run : outcome sdkDigest (terminalTrace32Reads (oracleSpec dc lc H) inst
      pool accounts data slot rent runtime host []) = .ok ((.Ok (), after, hostOut), out))
    (ordered : (rootChildren root).map childShape = (out.filterMap invocationShape).map some) :
    ∃ (j : Nat), ∃ ix infos ret child owned clock, ∃ o : Observation,
      out[j]? = some (.verifier (.invoke_for_return_data () () ix infos
        (.Ok (some (ix.program_id, ret))))) ∧
      ReachedCall (rootChildren root) (((out.take j).filterMap invocationShape).length)
        ix infos child ∧
      paymentOwnedEntry (paymentCpiEntry dc lc infos) = .ok (owned, clock) ∧
      observed (dig H) ⟨ix.program_id, owned, ix.data.slice, clock⟩ = .ok (.Ok o) ∧
      entry (finish (dig H)) ix.program_id owned ix.data.slice clock = .ok (.Ok o.2.2.2) ∧
      alloc.slice.Slice.to_vec core.clone.CloneU8 (Array.to_slice o.2.2.2) = .ok ret := by
  obtain ⟨_, _, _, _, _, _, _, pre, ix, infos, ret, owned, clock, o,
      _, _, indexed, snapshot, obs, stage, copied⟩ :=
    terminalTrace32Reads_verifier_observed metas dc lc H inst pool accounts data slot rent
      runtime after host hostOut [] out run
  obtain ⟨child, reached⟩ := reached_verifier_child root out pre.length ix infos _ indexed ordered
  exact ⟨pre.length, ix, infos, ret, child, owned, clock, o, indexed, reached, snapshot,
    obs, stage, copied⟩

#print axioms filterMap_at_prefix
#print axioms reached_verifier_child
#print axioms repeated_shape_index
#print axioms terminal_verifier_child

end AspisE2E.PortH.Night.Sha
