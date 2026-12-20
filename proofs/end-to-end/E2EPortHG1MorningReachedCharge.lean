import E2EPortHG1MorningNotePrefix
import E2EPortHG1MorningAttemptPrecharge
import E2EPortHG1MorningLoaderPrefix
import E2EPoseidonCompressBridge

/-! Distinguish entering an emitted permutation from reaching the
counted mirror's tick after a successful result. -/

set_option autoImplicit false
noncomputable section

namespace AspisE2E.PortH.G1.ReachedCharge

open Aeneas Aeneas.Std Aeneas.Std.Result AspisX2
open AspisE2E.PoolCostF AspisContracts.CoreSliceIteratorModel
open AspisE2E.PortH.G1.CheckpointPrefix.Retained
open AspisE2E.PortH.G1.CheckpointPlan (reportPermutation permutation_agrees)
open AspisE2E.PortH.G1.NotePrefix (reportNote reportNote_agrees reportNote_total)
open AspisE2E.PoolPoseidonBridge (decode_deposit_canon_and_lt)
open AspisE2E.PoolDecodeCanon (decode_terminal_master_box_asset_id_canon)
open AspisRefine.BorrowFix11 (CanonicalWords11)
open AspisRefine.PoolHash2 (note_commitment_success_weaker single_output_success)

private abbrev Sponge := Array aspis_core.field.M31 16#usize
private abbrev Digest := Array aspis_core.field.M31 8#usize

/-- One invocation has been reached as soon as the source permutation starts.
A counted tick is recorded only when that invocation returns a value. -/
def enteredPermutation (state : Sponge) (start : Nat) : Result Sponge × Nat :=
  (aspis_statement.poseidon2.permute_optimized_untraced state, start + 1)

theorem permutation_entered_completed (state : Sponge) (start : Nat) :
    (∀ out, aspis_statement.poseidon2.permute_optimized_untraced state = .ok out →
      reportPermutation state start = some (.ok out, (enteredPermutation state start).2)) ∧
    (∀ err, aspis_statement.poseidon2.permute_optimized_untraced state = .fail err →
      reportPermutation state start = some (.fail err, start)) ∧
    (aspis_statement.poseidon2.permute_optimized_untraced state = .div →
      reportPermutation state start = some (.div, start)) := by
  refine ⟨?_, ?_, ?_⟩
  · intro out source
    simp only [reportPermutation, enteredPermutation, source, Result.match.ok]
  · intro err source
    unfold reportPermutation
    rw [source]
    rfl
  · intro source
    simp only [reportPermutation, source, Result.match.div]

/-- Canonical permutation states rule out an entered but unfinished
invocation in the emitted model. -/
theorem canonical_permutation_completed (state : Sponge) (start : Nat)
    (canonical : CanonicalWords11 state) :
    ∃ out, reportPermutation state start = some (.ok out, (enteredPermutation state start).2) ∧
      C.aspis_statement.poseidon2.permute_optimized_untraced state start =
        outc (.ok out) (enteredPermutation state start).2 := by
  obtain ⟨out, run, _, _⟩ := AspisE2E.PoseidonBridge.absState_permute_optimized_untraced state canonical
  have reported := (permutation_entered_completed state start).1 out run
  exact ⟨out, reported, (permutation_agrees state start _ reported).2.1⟩

/-- The actual AS8D request and master decoders establish the hypotheses for
completion of the reached note sponge and its single-leaf compression. -/
theorem deposit_reached_note_and_leaf_complete
    (chunks : poolChunksM31_12) (pool : solana_pubkey.Pubkey)
    (data : Slice U8) (masterAccount : solana_account_info.AccountInfo)
    (request : deposit.DepositRequestV1)
    (master : aspis_statement.pool_v1.pair_forest_accounts.PoolV1PairForestMasterV1)
    (requestRead : pair_forest.decode_pair_forest_deposit_instruction_v1 data = .ok (.Ok request))
    (masterRead : pair_forest.decode_terminal_master_box_v1 pool masterAccount = .ok (.Ok master)) :
    ∃ commitment : Digest, CanonicalWords11 commitment ∧
      aspis_statement.pool_v1.format.pool_v1_note_commitment
        request.owner_key request.amount master.identity.asset_id request.salt = .ok commitment ∧
      ∃ witness : aspis_statement.pool_v1.pair_tree_profile.PoolV1PairLeafWitnessV1,
        aspis_statement.pool_v1.pair_tree_profile.PoolV1PairLeafWitnessV1.single_output commitment
          = .ok (.Ok witness) ∧
        ∃ leaf : Digest, CanonicalWords11 leaf ∧
          aspis_statement.pool_v1.pair_tree_profile.PoolV1PairLeafWitnessV1.leaf_digest witness
            = .ok (.Ok leaf) := by
  obtain ⟨owner, salt, amount, _⟩ := decode_deposit_canon_and_lt requestRead
  have asset := decode_terminal_master_box_asset_id_canon masterRead
  obtain ⟨commitment, note, canonical⟩ := note_commitment_success_weaker
    (full_implies_eight2 chunks) request.owner_key request.salt request.amount master.identity.asset_id
    owner salt (by omega) asset
  obtain ⟨witness, packed, leaf, compressed, canonicalLeaf⟩ := single_output_success commitment canonical
  exact ⟨commitment, canonical, note, witness, packed, leaf, canonicalLeaf, compressed⟩

open AspisE2E.OracleRow AspisE2E.PoolCostF.PortS
open AspisE2E.PortH.Night.Cost AspisE2E.PortH.G1.SourcePoolSteps
open AspisE2E.PortH.G1.AttemptPrecharge AspisE2E.PortH.G1.DepositOccurrences
open AspisRefine.Payment AspisRefine.Pool.VaultConfig.Sequence13 AspisRefine.Pool.InvocationEnv7

/-- If the source attempt stops before a program answer, the completed
counter cannot alone price a reached, unfinished permutation. Use the
per-attempt reservation for both outer failure and divergence. -/
def reserveReached (counted : Result (Except Error PoolAnswer × Nat)) : Nat :=
  match counted.match with
  | .ok (.ok _, completed) => completed
  | _ => 64

theorem reserveReached_stopped (outcome : Result PoolAnswer) (completed : Nat)
    (stopped : ∀ answer, outcome ≠ .ok answer) :
    reserveReached (outc outcome completed) = 64 := by
  rcases result_trichotomy outcome with ⟨answer, read⟩ | ⟨err, rfl⟩ | rfl
  · exact (stopped answer read).elim
  · simp only [reserveReached, outc_fail, Result.match.ok]
  · simp only [reserveReached, outc_div, Result.match.div]

private theorem reserveReached_le (outcome : Result PoolAnswer) (completed : Nat)
    (limit : completed ≤ 64) : reserveReached (outc outcome completed) ≤ 64 := by
  rcases result_trichotomy outcome with ⟨answer, rfl⟩ | ⟨err, rfl⟩ | rfl
  · simpa only [reserveReached, outc_ok, Result.match.ok] using limit
  · simp only [reserveReached, outc_fail, Result.match.ok, Nat.le_refl]
  · simp only [reserveReached, outc_div, Result.match.div, Nat.le_refl]

def callReachedCharge (sp : TerminalSpec) (env : InvocationSyscalls7) : Execution21 → Nat
  | .call ix infos _ _ _ _ _ =>
      reserveReached (processCountedAt sp env ix.program_id infos ix.data.slice 0)
  | _ => 0

theorem callReachedCharge_le (sp : TerminalSpec) (env : InvocationSyscalls7)
    (view : FieldView2) (proj : FieldProjection2 view) (occurrence : Execution21) :
    callReachedCharge sp env occurrence ≤ 64 := by
  cases occurrence with
  | atom => exact Nat.zero_le _
  | seq => exact Nat.zero_le _
  | call ix infos sg before after success body =>
      obtain ⟨charge, limit, matching⟩ :=
        processCountedAt_sim sp env view proj ix.program_id infos ix.data.slice 0
      change reserveReached (processCountedAt sp env ix.program_id infos ix.data.slice 0) ≤ 64
      rw [matching]
      exact reserveReached_le _ _ (by omega)

theorem returned_callReachedCharge (sp : TerminalSpec) (view : FieldView2) (proj : FieldProjection2 view)
    (row : ReturnedPool sp) (sg : List solana_pubkey.Pubkey)
    (before after : PhysicalAccountState) (success : Bool) (body : Execution21) :
    callReachedCharge sp row.env (.call row.instruction row.infos sg before after success body) =
      invocationCount sp row.env row.submission := by
  have run := (invocationCount_of_trace sp row.env view proj row.submission row.answer row.log row.run).1
  unfold ReturnedPool.submission at run
  change reserveReached (processCountedAt sp row.env row.instruction.program_id row.infos
    row.instruction.data.slice 0) = invocationCount sp row.env row.submission
  rw [run]
  rfl

/-- The (64) reservation also covers any supplied bound on actual entered
operations for the same stopped occurrence. The physical premise identifies
and bounds those operations independently of the retained completed count. -/
theorem stopped_callReachedCharge (sp : TerminalSpec) (env : InvocationSyscalls7)
    (ix : solana_instruction.Instruction) (infos : Slice solana_account_info.AccountInfo)
    (sg : List solana_pubkey.Pubkey) (before after : PhysicalAccountState)
    (success : Bool) (body : Execution21) (report : DispatchPrefixReport)
    (reached : Nat) (run : processCountedAt sp env ix.program_id infos ix.data.slice 0 =
      outc report.outcome report.charge)
    (stopped : ∀ answer, report.outcome ≠ .ok answer) (reachedBound : reached ≤ 64) :
    reached ≤ callReachedCharge sp env (.call ix infos sg before after success body) := by
  change reached ≤ reserveReached (processCountedAt sp env ix.program_id infos ix.data.slice 0)
  rw [run, reserveReached_stopped _ _ stopped]
  exact reachedBound

open AspisE2E.PortH.G1.LoaderPrefix (reportLoad divergentLoad_attempt)

theorem divergentDeposit_reserved (view : FieldView2) (proj : FieldProjection2 view)
    (sp : TerminalSpec) (env : InvocationSyscalls7) (ix : solana_instruction.Instruction)
    (infos : Slice solana_account_info.AccountInfo) (rent : solana_rent.Rent)
    (sg : List solana_pubkey.Pubkey) (before after : PhysicalAccountState)
    (success : Bool) (body : Execution21) (completed : Nat)
    (gates : DispatchReached env ix.data.slice)
    (magic : Slice U8)
    (magicRead : core.slice.index.Slice.index (core.slice.index.SliceIndexRangeToUsizeSlice U8)
        ix.data.slice { «end» := 4#usize } = .ok magic)
    (magicBytes : magic.val = [65#u8, 83#u8, 56#u8, 68#u8])
    (rentValue : env.rent = .ok (.Ok rent))
    (recorded : reportLoad view ix.program_id infos ix.data.slice 0 = some (.div, completed)) :
    completed ≤ 64 ∧ callReachedCharge sp env (.call ix infos sg before after success body) = 64 := by
  obtain ⟨_, counted, budget⟩ := divergentLoad_attempt view proj sp env ix.program_id infos
    ix.data.slice rent 0 completed gates magic magicRead magicBytes rentValue recorded
  refine ⟨by omega, ?_⟩
  change reserveReached (processCountedAt sp env ix.program_id infos ix.data.slice 0) = 64
  rw [counted]
  rfl

def reachedPrecharge (sp : TerminalSpec) (pool : solana_pubkey.Pubkey) (ts : List ObservedTransaction13)
    (env : Fin (observedPoolAttempts pool ts).length → InvocationSyscalls7) (own : Nat) : Nat :=
  own + ∑ i, callReachedCharge sp (env i) (observedPoolAttempts pool ts)[i.val]

theorem reachedPrecharge_le (sp : TerminalSpec) (pool : solana_pubkey.Pubkey)
    (ts : List ObservedTransaction13)
    (env : Fin (observedPoolAttempts pool ts).length → InvocationSyscalls7)
    (chunks : poolChunksM31_12) (own Q_P K : Nat) (ownBound : own ≤ Q_P)
    (attemptBound : (observedPoolAttempts pool ts).length ≤ K) :
    reachedPrecharge sp pool ts env own ≤ Q_P + 64 * K := by
  obtain ⟨view, proj, _⟩ := full_implies_eight2 chunks
  have each : (∑ i, callReachedCharge sp (env i) (observedPoolAttempts pool ts)[i.val]) ≤
      ∑ _i : Fin (observedPoolAttempts pool ts).length, 64 :=
    Finset.sum_le_sum fun i _ => callReachedCharge_le sp (env i) view proj _
  have slots : (∑ _i : Fin (observedPoolAttempts pool ts).length, 64) =
      64 * (observedPoolAttempts pool ts).length := by simp [Nat.mul_comm]
  rw [slots] at each
  exact Nat.add_le_add ownBound (each.trans (Nat.mul_le_mul_left 64 attemptBound))

#print axioms divergentDeposit_reserved
#print axioms reachedPrecharge_le
#print axioms stopped_callReachedCharge
#print axioms returned_callReachedCharge

#print axioms permutation_entered_completed
#print axioms canonical_permutation_completed
#print axioms deposit_reached_note_and_leaf_complete

end AspisE2E.PortH.G1.ReachedCharge
