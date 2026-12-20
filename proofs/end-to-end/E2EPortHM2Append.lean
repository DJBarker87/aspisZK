import E2EPortHM1Trace

/-!
# E2EPortHM2Append: the append lemma of `ZeroAssignCpiLog` and the infix form of the row consumer

Task M2 of `docs/end-to-end/F16-PORTH-RESULT.md` section 13.3, first part.  The consumers of the old premise
`zeroAssign : ForeignZeroAssignCpi pool u s v` apply `fold_preserves_unwritten_pool_key` to the sub-logs `pre`,
`[c]`, `post` of the log of a root's run, at the state `fold root.pre pre`.  The row `ZeroAssignCpiLog` is stated on
the whole log, so a consumer needs it on an infix `mid` of `pre ++ mid ++ post` at the state `fold root.pre pre`.
`zeroAssignCpiLog_append` and `zeroAssignCpiLog_infix` give that restriction, and
`fold_preserves_unwritten_pool_key_ofRow_infix` is the replacement of `fold_preserves_unwritten_pool_key` for such a
call site: same conclusion, the global premise replaced by the row on the whole log and the success fact of M1.
No `sorry`, no `native_decide`, no new axiom.
-/

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
noncomputable section

namespace AspisE2E.PortH.M1

open Aeneas Aeneas.Std AspisX2 Aeneas.Std.Result
open AspisRefine AspisRefine.Stage2 AspisRefine.Semantic AspisRefine.Payment AspisRefine.Adapter
open AspisRefine.Pool AspisRefine.Pool.Logged28 AspisRefine.Pool.Combined30 AspisRefine.Pool.Combined32
open AspisRefine.Pool.Faithful31 AspisRefine.Pool.Faithful32 AspisRefine.Pool.InvocationEnv7
open AspisRefine.NativeSol
open AspisRefine.Pool.VaultConfig AspisRefine.BorrowFix6Corrected
open AspisE2E.ForestBase AspisE2E.PortH.G3

theorem zeroAssignCpiLog_append {R : Type} (pool : solana_pubkey.Pubkey) (u : InvocationPostState)
    (s : SignedInvocationPostState) (v : InvocationPostState) (w : WriteDataPostState) :
    ∀ (st : PhysicalAccountState) (a b : List (Entry R)),
      ZeroAssignCpiLog pool u s v w st (a ++ b) ↔
        ZeroAssignCpiLog pool u s v w st a ∧ ZeroAssignCpiLog pool u s v w (fold u s v w st a) b := by
  intro st a
  induction a generalizing st with
  | nil =>
    intro b
    exact ⟨fun h => ⟨trivial, h⟩, fun h => h.2⟩
  | cons e rest ih =>
    intro b
    simp only [List.cons_append, ZeroAssignCpiLog]
    have hf : fold u s v w st (e :: rest) = fold u s v w (effect u s v w st e) rest := rfl
    rw [hf, ih (effect u s v w st e) b]
    exact ⟨fun ⟨h1, h2, h3⟩ => ⟨⟨h1, h2⟩, h3⟩, fun ⟨⟨h1, h2⟩, h3⟩ => ⟨h1, h2, h3⟩⟩

theorem zeroAssignCpiLog_infix {R : Type} {pool : solana_pubkey.Pubkey} {u : InvocationPostState}
    {s : SignedInvocationPostState} {v : InvocationPostState} {w : WriteDataPostState}
    {st : PhysicalAccountState} {pre mid post : List (Entry R)}
    (h : ZeroAssignCpiLog pool u s v w st (pre ++ mid ++ post)) :
    ZeroAssignCpiLog pool u s v w (fold u s v w st pre) mid := by
  rw [List.append_assoc] at h
  exact ((zeroAssignCpiLog_append pool u s v w _ _ _).mp
    (((zeroAssignCpiLog_append pool u s v w st pre (mid ++ post)).mp h).2)).1

theorem zeroAssignCpiLog_prefix {R : Type} {pool : solana_pubkey.Pubkey} {u : InvocationPostState}
    {s : SignedInvocationPostState} {v : InvocationPostState} {w : WriteDataPostState}
    {st : PhysicalAccountState} {a b : List (Entry R)}
    (h : ZeroAssignCpiLog pool u s v w st (a ++ b)) : ZeroAssignCpiLog pool u s v w st a :=
  ((zeroAssignCpiLog_append pool u s v w st a b).mp h).1

/-- The replacement of `fold_preserves_unwritten_pool_key` at a call site that works on an infix `mid` of the log
`pre ++ mid ++ post` of a root's run, started at the state `fold u s v w st0 pre`.  The row is the one on the whole
log; `hOk` is the M1 fact for the whole log. -/
theorem fold_preserves_unwritten_pool_key_ofRow_infix {R : Type}
    (pool : solana_pubkey.Pubkey)
    (u : InvocationPostState) (s : SignedInvocationPostState)
    (v : InvocationPostState) (w : WriteDataPostState)
    (ownerRow : PoolCpiOwnerWriteRow pool u s v)
    (writeFrame : AspisContracts.AccountWriteBoundary.poolFrame12 w)
    (st0 : PhysicalAccountState) (pre mid post : List (Entry R)) (k : solana_pubkey.Pubkey)
    (hZ : ZeroAssignCpiLog pool u s v w st0 (pre ++ mid ++ post))
    (hOk : ∀ e ∈ pre ++ mid ++ post, EntryCpiOk e)
    (hCpiNe : ∀ e ∈ mid, match e with
      | .pool c => (instruction c).program_id ≠ pool
      | .verifier (.invoke_for_return_data _ _ ix _ _) => ix.program_id ≠ pool
      | .WRITE a _ _ _ _ => a.key ≠ k) :
    (((fold u s v w st0 pre) k).copied_owner = pool →
      (fold u s v w (fold u s v w st0 pre) mid k).copied_owner = pool ∧
      (fold u s v w (fold u s v w st0 pre) mid k).copied_data = ((fold u s v w st0 pre) k).copied_data) ∧
    (((fold u s v w st0 pre) k).copied_owner ≠ pool →
      (fold u s v w (fold u s v w st0 pre) mid k).copied_owner = pool →
      ∀ x ∈ (fold u s v w (fold u s v w st0 pre) mid k).copied_data.deref.val, x = 0#u8) :=
  fold_preserves_unwritten_pool_key_ofRow pool u s v w ownerRow writeFrame _ mid k
    (zeroAssignCpiLog_infix hZ)
    (fun e he => hOk e (by simp only [List.mem_append]; exact Or.inl (Or.inr he)))
    hCpiNe

#print axioms fold_preserves_unwritten_pool_key_ofRow_infix

end AspisE2E.PortH.M1
