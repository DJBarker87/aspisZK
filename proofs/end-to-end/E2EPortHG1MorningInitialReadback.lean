import E2EPortHL5Faith

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
noncomputable section

namespace AspisE2E.PortH.L5

open Aeneas Aeneas.Std Aeneas.Std.Result AspisX2
open AspisRefine.Pool AspisRefine.Payment AspisRefine.Pool.Logged28 AspisRefine.Pool.Combined30
open AspisRefine.Pool.Faithful31 AspisRefine.BorrowFix6Corrected AspisRefine.State.Fold8
open AspisE2E.ForestBase AspisE2E.LeafTreeCore AspisE2E.PortH.G3 AspisE2E.PortH.M1
open AspisE2E.Assembly.DS.PortS AspisE2E.PortH

/-- The successful created-account check reads the exact owner and length
from the returned account copy. -/
theorem checked_init_copy_shape (eqRow : AspisContracts.SdkTypeModels.poolPubkeyEq)
    (account : solana_account_info.AccountInfo) (copy : account_write.AccountCopyV1)
    (pool : solana_pubkey.Pubkey) (size : Usize) (rent : solana_rent.Rent)
    (checked : pair_forest.require_program_owned_zeroed_copy_v1 account copy pool size rent = .ok (.Ok ())) :
    copy.copied_owner = pool ∧ copy.copied_data.deref.val.length = size.val := by
  classical
  have owner : copy.copied_owner = pool := by
    unfold AspisContracts.SdkTypeModels.poolPubkeyEq at eqRow
    by_contra different
    simp [pair_forest.require_program_owned_zeroed_copy_v1, history.require_program_account_owner_v1,
      core.cmp.impls.PartialEqShared.ne, core.cmp.PartialEq.ne.trait_default,
      core.cmp.PartialEq.ne.default, solana_pubkey.Pubkey.Insts.CoreCmpPartialEqPubkey,
      eqRow, decide_eq_false different, Aeneas.Std.bind_tc_eq, bind_ok, Bool.not_false, ite_true,
      core.result.Result.Insts.CoreOpsTry.branch,
      core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
      core.convert.FromSame] at checked
  refine ⟨owner, ?_⟩
  unfold pair_forest.require_program_owned_zeroed_copy_v1 at checked
  obtain ⟨answer, _, checked⟩ := bind_ok_inv _ _ _ checked
  cases answer with
  | Err _ => simp [core.result.Result.Insts.CoreOpsTry.branch,
      core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual] at checked
  | Ok _ =>
    simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_ok] at checked
    split at checked
    · obtain ⟨_, _, checked⟩ := bind_ok_inv _ _ _ checked
      simp at checked
    · rename_i length
      simpa [alloc.vec.Vec.len, alloc.vec.Vec.deref, alloc.vec.Vec.val, Array.to_slice, Slice.from_val]
        using length

private theorem init_copy_shape_at {accounts : Slice solana_account_info.AccountInfo}
    {pool : solana_pubkey.Pubkey} {created : pair_forest.InitializeCreatedV1} {i size : Usize}
    {rent : solana_rent.Rent} (eqRow : AspisContracts.SdkTypeModels.poolPubkeyEq)
    (checked : pair_forest.require_initialize_account_zeroed_v1 pool accounts created i size rent = .ok (.Ok ()))
    (index : pair_forest.initialize_created_account_index_v1 i = .ok i)
    (cast : (UScalar.cast UScalarTy.U64 size).val = size.val)
    (copy : account_write.AccountCopyV1) (copied : created.created.val[i.val]? = some (some copy))
    (account : solana_account_info.AccountInfo) (atAccount : Slice.index_usize accounts i = .ok account) :
    copy.copied_owner = pool ∧ copy.copied_data.deref.val.length = (UScalar.cast UScalarTy.U64 size).val := by
  have atCopy : Array.index_usize created.created i = .ok (some copy) := by
    simp only [Array.index_usize, Array.getElem?_Usize_eq, copied]
  unfold pair_forest.require_initialize_account_zeroed_v1 at checked
  rw [index, bind_ok, atAccount, bind_ok, atCopy, bind_ok] at checked
  rw [cast]
  exact checked_init_copy_shape eqRow account copy pool size rent checked

/-- Every used created copy passed the source's exact owner and size checks
at its own initializer account position. -/
theorem init_created_copies_shape {ac : Slice solana_account_info.AccountInfo} {po : solana_pubkey.Pubkey}
    {cr : pair_forest.InitializeCreatedV1} {rent : solana_rent.Rent}
    (eqRow : AspisContracts.SdkTypeModels.poolPubkeyEq)
    (h : pair_forest.require_initialize_accounts_zeroed_v1 po ac cr rent = .ok (.Ok ())) :
    ∀ i nb, (i, nb) ∈ slots9 → ∀ copy, cr.created.val[i.val]? = some (some copy) →
      ∀ a, Slice.index_usize ac i = .ok a →
        copy.copied_owner = po ∧ copy.copied_data.deref.val.length = (UScalar.cast UScalarTy.U64 nb).val := by
  unfold pair_forest.require_initialize_accounts_zeroed_v1 at h
  obtain ⟨r0, h0, h⟩ := bind_ok_inv _ _ _ h
  cases r0 with
  | Err _ => simp [core.result.Result.Insts.CoreOpsTry.branch,
      core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual] at h
  | Ok _ =>
  simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_ok] at h
  rw [AspisE2E.LeafTreeCore.lane_bytes_const_768, bind_ok] at h
  obtain ⟨r1, h1, h⟩ := bind_ok_inv _ _ _ h
  cases r1 with
  | Err _ => simp [
      core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual] at h
  | Ok _ =>
  simp only [bind_ok] at h
  obtain ⟨r2, h2, h⟩ := bind_ok_inv _ _ _ h
  cases r2 with
  | Err _ => simp [
      core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual] at h
  | Ok _ =>
  simp only [bind_ok] at h
  obtain ⟨r3, h3, h⟩ := bind_ok_inv _ _ _ h
  cases r3 with
  | Err _ => simp [
      core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual] at h
  | Ok _ =>
  simp only [bind_ok] at h
  obtain ⟨r4, h4, h⟩ := bind_ok_inv _ _ _ h
  cases r4 with
  | Err _ => simp [
      core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual] at h
  | Ok _ =>
  simp only [bind_ok] at h
  obtain ⟨r5, h5, h⟩ := bind_ok_inv _ _ _ h
  cases r5 with
  | Err _ => simp [
      core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual] at h
  | Ok _ =>
  simp only [bind_ok] at h
  obtain ⟨r6, h6, h⟩ := bind_ok_inv _ _ _ h
  cases r6 with
  | Err _ => simp [
      core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual] at h
  | Ok _ =>
  simp only [bind_ok] at h
  obtain ⟨r7, h7, h⟩ := bind_ok_inv _ _ _ h
  cases r7 with
  | Err _ => simp [
      core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual] at h
  | Ok _ =>
  simp only [bind_ok] at h
  obtain ⟨r8, h8, h⟩ := bind_ok_inv _ _ _ h
  cases r8 with
  | Err _ => simp [
      core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual] at h
  | Ok _ =>
  clear h
  unfold aspis_statement.pool_v1.pair_forest_accounts.POOL_V1_PAIR_FOREST_MASTER_ACCOUNT_BYTES at h0
  intro i nb hm copy hn a hi
  simp only [slots9, List.mem_cons, List.not_mem_nil, or_false] at hm
  rcases hm with hij | hij | hij | hij | hij | hij | hij | hij | hij <;> cases hij
  · exact init_copy_shape_at eqRow h8 (index9 _ (by decide)) (by rw [UScalar.cast_val_eq]; rfl) copy hn a hi
  · exact init_copy_shape_at eqRow h7 (index9 _ (by decide)) (by rw [UScalar.cast_val_eq]; rfl) copy hn a hi
  · exact init_copy_shape_at eqRow h6 (index9 _ (by decide)) (by rw [UScalar.cast_val_eq]; rfl) copy hn a hi
  · exact init_copy_shape_at eqRow h5 (index9 _ (by decide)) (by rw [UScalar.cast_val_eq]; rfl) copy hn a hi
  · exact init_copy_shape_at eqRow h4 (index9 _ (by decide)) (by rw [UScalar.cast_val_eq]; rfl) copy hn a hi
  · exact init_copy_shape_at eqRow h3 (index9 _ (by decide)) (by rw [UScalar.cast_val_eq]; rfl) copy hn a hi
  · exact init_copy_shape_at eqRow h2 (index9 _ (by decide)) (by rw [UScalar.cast_val_eq]; rfl) copy hn a hi
  · exact init_copy_shape_at eqRow h1 (index9 _ (by decide)) (by rw [UScalar.cast_val_eq]; rfl) copy hn a hi
  · exact init_copy_shape_at eqRow h0 (index9 _ (by decide)) (by rw [UScalar.cast_val_eq]; rfl) copy hn a hi

/-- The missing physical read-back records only owner and byte length
for the created master/lane copies at the end of the initializer CPI phase. -/
def CreatedReadbackShape (accounts : Slice solana_account_info.AccountInfo)
    (created : pair_forest.InitializeCreatedV1) (state : PhysicalAccountState) : Prop :=
  ∀ i size, (i, size) ∈ slots9 → ∀ copy, created.created.val[i.val]? = some (some copy) →
    ∀ a, Slice.index_usize accounts i = .ok a →
      (state a.key).copied_owner = copy.copied_owner ∧
      (state a.key).copied_data.deref.val.length = copy.copied_data.deref.val.length

local notation "solana" =>
  processor.SolanaPoolCpiRuntimeV1.Insts.Aspis_poolProcessorPoolCpiRuntimeV1

/-- Use just one checked copy array recovered on the actual execution.
The same array supplies skipped-slot checks and created-slot observations. -/
theorem init_copy_from_checked_witness
    {sp : TerminalSpec} {pool token sys : solana_pubkey.Pubkey}
    {cells : PoolCellBytes} {lam : PoolCellLamports}
    (rows : DoubleSpendRowsE2ES sp pool token sys cells lam)
    {ac : Slice solana_account_info.AccountInfo} {data : Slice U8} {rent : solana_rent.Rent}
    {log : List (Entry Unit)} {root : Execution21}
    (ho : EntryOwner8 ac root.pre) (hd : AspisContracts.EntryData cells ac root)
    (hz : ZeroAssignCpiLog pool rows.unsigned rows.signed rows.verifier rows.writePost root.pre log)
    (hok : ∀ e ∈ log, EntryCpiOk e)
    (witness : ∀ cpi wr : List (Entry Unit), log = cpi ++ wr →
      (∀ e ∈ cpi, ∃ c, e = .pool c) →
      (∀ e ∈ wr, ∃ account start stop bytes answer, e = .WRITE account start stop bytes answer) →
      ∃ cr : pair_forest.InitializeCreatedV1,
        cr.created.val.length = slots9.length ∧
        pair_forest.require_initialize_accounts_zeroed_v1 pool ac cr rent = .ok (.Ok ()) ∧
        CreatedReadbackShape ac cr
          (fold rows.unsigned rows.signed rows.verifier rows.writePost root.pre cpi)) :
    InitializeCreatedCopyFaithful pool rows.unsigned rows.signed rows.verifier rows.writePost
      ac data rent () () log root.pre := by
  intro hsrc cpi wr hs hc hw
  obtain ⟨cr, lengthEq, hzero, read⟩ := witness cpi wr hs hc hw
  have allCopies := init_created_copies_shape rows.eqRow hzero
  have skipped := skip9 rows.eqRow rows.hBorrowCarried (st := root.pre) ho hd hzero
  have foreign := (initialize_cpis_foreign rows.builders pool token rows.hPoolNeSys rows.hPoolNeTok
    rows.tokenId solana ac data rent () () log hsrc).1
  rw [hs] at hz hok foreign
  have zeroCpis := ((zeroAssignCpiLog_append pool rows.unsigned rows.signed rows.verifier rows.writePost
    root.pre cpi wr).mp hz).1
  have sized : ∀ i nb, (i, nb) ∈ slots9 → ∀ a, Slice.index_usize ac i = .ok a →
      Sized pool (fold rows.unsigned rows.signed rows.verifier rows.writePost root.pre cpi)
        a.key (UScalar.cast UScalarTy.U64 nb).val := by
    intro i nb hm a hi
    have indexBound := (show Ordered slots9 by
      simp only [Ordered, List.length_cons, List.length_nil, UScalar.ofNatCore_val_eq, and_true]).lt hm
    have listBound : i.val < cr.created.val.length := by
      rw [lengthEq]
      exact indexBound
    cases atCopy : cr.created.val[i.val] with
    | none =>
      have empty := skipped i nb hm (List.getElem?_eq_some_iff.mpr ⟨listBound, atCopy⟩) a hi
      obtain ⟨owner, data⟩ := (fold_preserves_unwritten_pool_key_ofRow pool rows.unsigned rows.signed
        rows.verifier rows.writePost rows.ownerRow rows.writeFrame root.pre cpi a.key zeroCpis
        (fun e he => hok e (List.mem_append_left _ he)) (by
          intro e he
          obtain ⟨call, rfl⟩ := hc e he
          exact foreign call (List.mem_append_left _ he))).1 empty.1
      exact ⟨owner, by rw [data]; exact empty.2⟩
    | some copy =>
      have present := List.getElem?_eq_some_iff.mpr ⟨listBound, atCopy⟩
      have checked := allCopies i nb hm copy present a hi
      have matched := read i nb hm copy present a hi
      exact ⟨matched.1.trans checked.1, matched.2.trans checked.2⟩
  constructor
  · intro a ha
    have h := sized 0#usize 384#usize (by simp [slots9]) a ha
    rw [UScalar.cast_val_eq] at h
    exact h
  · intro i a ha
    have hm : (Usize.ofNatCore (1 + i.val) (by scalar_tac), 768#usize) ∈ slots9 := by
      rcases i with ⟨i, hi⟩
      interval_cases i <;> simp [slots9] <;> rfl
    have h := sized _ 768#usize hm a ha
    rw [UScalar.cast_val_eq] at h
    exact h

/-- Consume read-back evidence on the same initializer log and CPI fold.
Created slots use the accepted copy checks. Skipped slots use the
Pool-owned preservation already available across all foreign CPI records. -/
theorem init_copy_of_created_readback
    {sp : TerminalSpec} {pool token sys : solana_pubkey.Pubkey}
    {cells : PoolCellBytes} {lam : PoolCellLamports}
    (rows : DoubleSpendRowsE2ES sp pool token sys cells lam)
    {ac : Slice solana_account_info.AccountInfo} {data : Slice U8} {rent : solana_rent.Rent}
    {log : List (Entry Unit)} {root : Execution21}
    (ho : EntryOwner8 ac root.pre) (hd : AspisContracts.EntryData cells ac root)
    (hz : ZeroAssignCpiLog pool rows.unsigned rows.signed rows.verifier rows.writePost root.pre log)
    (hok : ∀ e ∈ log, EntryCpiOk e)
    (readback : ∀ (pay : Usize) (cr : pair_forest.InitializeCreatedV1) (A T : List (CallRecord RS))
      (wr : List (Entry Unit)),
      log = (A ++ T).map Entry.pool ++ wr →
      (∀ e ∈ wr, ∃ account start stop bytes answer, e = .WRITE account start stop bytes answer) →
      Done sys ac pool pay slots9 A cr.created.val →
      CreatedReadbackShape ac cr
        (fold rows.unsigned rows.signed rows.verifier rows.writePost root.pre ((A ++ T).map Entry.pool))) :
    InitializeCreatedCopyFaithful pool rows.unsigned rows.signed rows.verifier rows.writePost
      ac data rent () () log root.pre := by
  intro hsrc
  refine init_copy_from_checked_witness (data := data) (rent := rent) rows ho hd hz hok (fun cpi wr hs hc hw => ?_) hsrc
  obtain ⟨_, pay, cr, A, T, _, hcp, hdone, hzero⟩ :=
    initialize_slots pool rows.eqRow rows.builders rows.systemId ac data rent () () log hsrc hs hc hw
  have read := readback pay cr A T wr (hs.trans (congrArg (fun beforeWrites => beforeWrites ++ wr) hcp)) hw hdone
  rw [← hcp] at read
  exact ⟨cr, hdone.length_eq, hzero, read⟩

#print axioms init_copy_from_checked_witness
#print axioms init_copy_of_created_readback

#print axioms checked_init_copy_shape
#print axioms init_created_copies_shape
end AspisE2E.PortH.L5
