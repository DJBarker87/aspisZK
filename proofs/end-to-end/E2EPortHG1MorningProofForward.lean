import E2EPortHNightCanonicalIndex
import E2EPortHG1MorningProofLayout
import E2EPortHNightChildPhysical

set_option autoImplicit false
noncomputable section

namespace AspisE2E.PortH.G1.ProofLayout

open Aeneas Aeneas.Std AspisX2 AspisRefine
open AspisRefine.Payment
open AspisRefine.Pool.Logged28 AspisRefine.Pool.Combined30 AspisRefine.Pool.Combined30.PortS
open AspisRefine.Pool.Combined32 AspisRefine.Pool.Combined32.PortS
open AspisE2E.PortH.Night.Sha

/-- On a reached verifier call, the proof account occupies ABI slot zero.
Stopped verification has no such call. -/
def CarriesProof {A : Type} (proof : solana_account_info.AccountInfo) : VerifierCut A → Prop
  | .stop _ => True
  | .call _ infos _ => Slice.index_usize infos 0#usize = .ok proof

def HasProofCut {A : Type} (proof : solana_account_info.AccountInfo) (run : VerifierHost → Result A) : Prop :=
  ∃ cut, CarriesProof proof cut ∧ ∀ host, cut.run host = run host

private theorem proof_const {A : Type} (proof : solana_account_info.AccountInfo) (result : Result A) :
    HasProofCut proof (fun _ => result) :=
  ⟨.stop result, True.intro, fun _ => rfl⟩

private theorem proof_before {A B : Type} {proof : solana_account_info.AccountInfo}
    (r : Result A) {next : A → VerifierHost → Result B}
    (tail : ∀ a, r = .ok a → HasProofCut proof (next a)) :
    HasProofCut proof (fun host => do let a ← r; next a host) := by
  rcases AspisE2E.PoolCostF.result_trichotomy r with ⟨a, rfl⟩ | ⟨err, rfl⟩ | rfl
  · simpa only [bind_tc_eq, bind_ok] using tail a rfl
  · simpa only [bind_tc_eq, bind_fail] using proof_const proof (Result.fail err : Result B)
  · simpa only [bind_tc_eq, bind_div] using proof_const proof (Result.div : Result B)

private theorem proof_after {A B : Type} {proof : solana_account_info.AccountInfo}
    {run : VerifierHost → Result A} (next : A → Result B)
    (head : HasProofCut proof run) :
    HasProofCut proof (fun host => do let a ← run host; next a) := by
  obtain ⟨cut, carries, exactRun⟩ := head
  cases cut with
  | stop r =>
    exact ⟨.stop (Aeneas.Std.bind r next), True.intro, fun host =>
      congrArg (fun answer => Aeneas.Std.bind answer next) (exactRun host)⟩
  | call ix infos resume =>
    refine ⟨.call ix infos (fun r => Aeneas.Std.bind (resume r) next), carries, fun host => ?_⟩
    dsimp only
    rw [← exactRun host]
    simp only [VerifierCut.run, bind_tc_eq, Aeneas.Std.bind_assoc]

private theorem proof_plain {R A B : Type} {proof : solana_account_info.AccountInfo} (r : Result A)
    {next : A → VerifierHost → Trace R B} (log : List (Entry R))
    (tail : ∀ a, r = .ok a → HasProofCut proof (fun host => next a host log)) :
    HasProofCut proof (fun host => ((plain r : Trace R A) >>= fun a => next a host) log) := by
  simpa only [Bind.bind, StateT.bind, plain, Aeneas.Std.bind_assoc, Aeneas.Std.uncurry, bind_ok]
    using proof_before r tail

private theorem decoder_independent {V : Type}
    (v : pair_forest_dispatch.PairForestVerifierRuntimeV1 V) :
    pair_forest_dispatch.invoke_pair_forest_terminal_with_runtime_v1.closure.Insts.CoreOpsFunctionFnOnceTuplePoolV1PairForestTerminalFormatErrorV1PoolV1ProgramError v =
      ⟨fun _ _ => .ok error.PoolV1ProgramError.InvalidVerifierReturnData⟩ := rfl

private theorem logged_proof {proof : solana_account_info.AccountInfo}
    (st : Unit × List (VerifierRecord Unit)) (ix : solana_instruction.Instruction)
    (infos : Slice solana_account_info.AccountInfo) (read : Slice.index_usize infos 0#usize = .ok proof) :
    HasProofCut proof (fun host => (loggedVerifier host).invoke_for_return_data_v1 st ix infos) := by
  rcases st with ⟨⟨⟩, prior⟩
  exact ⟨.call ix infos (fun (answer, after) =>
    .ok (answer, after, prior ++ [.invoke_for_return_data () after ix infos answer])), read, fun _ => rfl⟩

/-- The ABI account slice is the actual emitted array of clones. The
adopted clone row identifies the first element with the input proof
account, including its shared data cell. -/
theorem verifier_dispatch_proof_cut
    (clone : AspisContracts.S2TrustedSdkBorrow.poolAccountInfoClone)
    (plan : pair_forest_dispatch.PlannedPairForestDispatchV1)
    (proof master checkpoint lane : solana_account_info.AccountInfo)
    (registry : Slice solana_account_info.AccountInfo) (program : solana_account_info.AccountInfo)
    (checkpoints : Slice solana_account_info.AccountInfo)
    (st : Unit × List (VerifierRecord Unit)) :
    HasProofCut proof (fun host =>
      pair_forest_dispatch.invoke_pair_forest_terminal_with_runtime_v1
        (loggedVerifier host) plan proof master checkpoint lane registry program checkpoints st) := by
  unfold pair_forest_dispatch.invoke_pair_forest_terminal_with_runtime_v1
  repeat' first
    | apply proof_const
    | (apply proof_before; intro value equation; try casesm* _ × _)
    | split
    | (fail_if_no_progress dsimp only [Aeneas.Std.uncurry])
  simp only [decoder_independent]
  apply proof_after
  apply logged_proof
  have first := clone proof _ _ (by assumption)
  have array := Result.ok_injective equation
  rw [← array, first]
  rfl

private theorem hostVerify_proof_cut {R : Type} (sp : TerminalSpec)
    (clone : AspisContracts.S2TrustedSdkBorrow.poolAccountInfoClone)
    (v : Unit) (pool : solana_pubkey.Pubkey) (master checkpoint lane : solana_account_info.AccountInfo)
    (policy : aspis_statement.pool_v1.format.VerifierPolicyV1)
    (registry : Slice solana_account_info.AccountInfo) (program proof : solana_account_info.AccountInfo)
    (checkpoints : Slice solana_account_info.AccountInfo)
    (request : aspis_statement.pool_v1.pair_forest_terminal.PoolV1PairForestTerminalRequestV1)
    (slot : U64) (log : List (Entry R)) :
    HasProofCut proof (fun host =>
      hostVerifyS { sp with vr := host } v pool master checkpoint lane policy registry program
        proof checkpoints request slot log) := by
  unfold hostVerifyS
  simp only [Bind.bind, StateT.bind]
  apply proof_after
  unfold dispatchTraceS
  apply proof_plain
  intro r _
  apply proof_plain
  intro cf _
  cases cf with
  | Break _ => apply proof_const
  | Continue plan =>
    simp only [Bind.bind, StateT.bind]
    apply proof_after
    unfold verifierStageS collect
    exact proof_after _ (verifier_dispatch_proof_cut clone plan proof master checkpoint lane
      registry program checkpoints (v, []))

/-- Preserve the proof-slot identity through both terminal checkpoint
branches and through the returned validation suffix. -/
theorem verifyTrace32_proof_cut {R : Type} (sp : TerminalSpec)
    (clone : AspisContracts.S2TrustedSdkBorrow.poolAccountInfoClone)
    (pool : solana_pubkey.Pubkey) (accounts : Slice solana_account_info.AccountInfo)
    (inputs : pair_forest.TerminalInputsV1) (layout : pair_forest.PairForestSpendLayoutV1)
    (slot : U64) (v : Unit) (log : List (Entry32 R))
    (proof : solana_account_info.AccountInfo)
    (indexed : Slice.index_usize accounts layout.proof_index = .ok proof) :
    HasProofCut proof (fun host =>
      verifyTrace32S { sp with vr := host } pool accounts inputs layout slot v log) := by
  unfold verifyTrace32S liftTrace30
  apply proof_after
  unfold verifyTraceS
  iterate 6 (apply proof_plain; intro value _)
  apply proof_plain
  intro supplied read
  have same := Result.ok_injective (read.symm.trans indexed)
  subst supplied
  cases layout.verifier_checkpoint_index
  all_goals
    repeat (apply proof_plain; intro value _)
    simp only [Bind.bind, StateT.bind]
    apply proof_after
    apply hostVerify_proof_cut
    exact clone

/-- A returned verifier record, when present in the actual source
verification suffix, forwards the very Pool account at proof_index. -/
theorem verifyTrace32_returns_proof {R : Type} (dc : DataCells) (lc : LamportCells)
    (H : Oracle) (clone : AspisContracts.S2TrustedSdkBorrow.poolAccountInfoClone)
    (pool : solana_pubkey.Pubkey) (accounts : Slice solana_account_info.AccountInfo)
    (inputs : pair_forest.TerminalInputsV1) (layout : pair_forest.PairForestSpendLayoutV1)
    (slot : U64) (v after : Unit) (before out : List (Entry32 R))
    (proof : solana_account_info.AccountInfo)
    (answer : core.result.Result pair_forest.TerminalVerifiedV1 solana_program_error.ProgramError)
    (indexed : Slice.index_usize accounts layout.proof_index = .ok proof)
    (returned : verifyTrace32S (oracleSpec dc lc H) pool accounts inputs layout slot v before =
      .ok ((answer, after), out)) :
    out = before ∨ ∃ ix infos ret,
      out = before ++ [.verifier (.invoke_for_return_data () () ix infos ret)] ∧
      Slice.index_usize infos 0#usize = .ok proof := by
  obtain ⟨cut, carries, exactRun⟩ :=
    verifyTrace32_proof_cut (oracleSpec dc lc H) clone pool accounts inputs layout slot v before proof indexed
  cases cut with
  | stop r =>
    apply Or.inl
    apply verifyTrace32_cut_stop_log (oracleSpec dc lc H) pool accounts inputs layout slot v after before out answer
    intro host
    exact (exactRun host).symm.trans ((exactRun (oracleSpec dc lc H).vr).trans returned)
  | call ix infos next =>
    obtain ⟨ret, _, _, logEq, _, _, _⟩ :=
      verifyTrace32_cut_call_indexed dc lc H pool accounts inputs layout slot v after before out
        answer ix infos next exactRun returned
    exact Or.inr ⟨ix, infos, ret, logEq, carries⟩

/-- The source ABI projection takes the forwarded proof through slot
zero into the verifier's owned snapshot. Success of the owned-entry
snapshot alone does not assert a successful byte read. -/
theorem forwardedProof_snapshot
    (dc : DataCells) (lc : LamportCells) (infos : Slice solana_account_info.AccountInfo)
    (proof : solana_account_info.AccountInfo)
    (owned : Slice AspisX1.r1_pool_adapter.owned.OwnedAccount) (slot : SlotResult)
    (forwarded : Slice.index_usize infos 0#usize = .ok proof)
    (snapshot : paymentOwnedEntry (paymentCpiEntry dc lc infos) = .ok (owned, slot)) :
    ∃ copy : AspisX1.r1_pool_adapter.owned.OwnedAccount, ∃ lo hi,
      Slice.index_usize owned 0#usize = .ok copy ∧ copy.key = proof.key ∧
      AspisX1.r1_pool_adapter.owned.snapshot
        { accountToVerifier dc lc proof with is_signer := false, is_writable := false } lo hi = .ok copy := by
  obtain ⟨raw, copy, lo, hi, indexed, read, snap⟩ :=
    (paymentOwnedEntry_indexed _ owned slot snapshot).2 (0 : Fin 7)
  change Slice.index_usize (paymentCpiEntry dc lc infos) 0#usize = .ok raw at indexed
  change Slice.index_usize owned 0#usize = .ok copy at read
  obtain ⟨actual, fromInfos, sameRaw⟩ := paymentCpiEntry_index dc lc infos 0#usize raw (by decide) indexed
  have same := Result.ok_injective (fromInfos.symm.trans forwarded)
  subst actual
  have key : raw.key = proof.key := by rw [sameRaw]; rfl
  exact ⟨copy, lo, hi, read, (AspisRefine.Adapter.snapshot_metadata raw lo hi copy snap).1.trans key,
    sameRaw ▸ snap⟩

theorem forwardedProof_bytes
    (dc : DataCells) (lc : LamportCells) (infos : Slice solana_account_info.AccountInfo)
    (proof : solana_account_info.AccountInfo)
    (owned : Slice AspisX1.r1_pool_adapter.owned.OwnedAccount) (slot : SlotResult)
    (cellBytes : AspisX1.alloc.rc.Rc (AspisX1.core.cell.RefCell (Slice U8)) → Slice U8)
    (refBytes : AspisX1.core.cell.Ref (Slice U8) → Slice U8)
    (borrow : AspisContracts.S2TrustedSdkBorrow.tryBorrowData
      AspisContracts.S2TrustedSdkBorrow.S2Entry.domain cellBytes refBytes)
    (deref : AspisContracts.S2TrustedSdkBorrow.refDeref refBytes)
    (forwarded : Slice.index_usize infos 0#usize = .ok proof)
    (snapshot : paymentOwnedEntry (paymentCpiEntry dc lc infos) = .ok (owned, slot)) :
    ∃ copy : AspisX1.r1_pool_adapter.owned.OwnedAccount,
      Slice.index_usize owned 0#usize = .ok copy ∧ copy.key = proof.key ∧
      ∀ bytes, AspisX1.r1_pool_adapter.owned.OwnedAccount.data copy = .ok (.Ok bytes) →
        bytes = cellBytes (dc proof.data) := by
  obtain ⟨copy, lo, hi, index, key, snap⟩ :=
    forwardedProof_snapshot dc lc infos proof owned slot forwarded snapshot
  refine ⟨copy, index, key, ?_⟩
  intro bytes read
  have domain := AspisE2E.PortH.G4.s2Entry_domain_of_snapshot_data _ lo hi copy bytes snap read
  exact AspisRefine.Adapter.snapshot_data _ cellBytes refBytes borrow deref _ domain lo hi copy bytes snap read

#print axioms verifier_dispatch_proof_cut
#print axioms verifyTrace32_proof_cut
#print axioms verifyTrace32_returns_proof
#print axioms forwardedProof_snapshot
#print axioms forwardedProof_bytes
end AspisE2E.PortH.G1.ProofLayout
