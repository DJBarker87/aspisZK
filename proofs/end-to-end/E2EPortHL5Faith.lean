import E2EPortHL5Trace

/-! Derive InitializeCreatedCopyFaithful for both initialization branches, including the vault CPI suffix. -/
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
noncomputable section


namespace AspisE2E.PortH.L5

open Aeneas Aeneas.Std AspisX2
open AspisRefine.Pool AspisRefine.Payment AspisRefine.Payment.Codecs
open AspisRefine.Pool.Logged28 AspisRefine.Pool.Combined30 AspisRefine.Pool.Faithful31
open AspisRefine.Pool.Combined32 AspisRefine.Pool.Faithful32
open AspisRefine.Pool.InvocationEnv7
open AspisSequenceInvariants.NativeBounds32
open AspisRefine.Pool.VaultConfig AspisRefine.Pool.VaultConfig.Write6
open AspisRefine.Pool.VaultConfig.Handlers12 AspisRefine.Pool.VaultConfig.Prefix8
open AspisRefine.Pool.VaultConfig.Sequence13
open AspisRefine.Pool.VaultCons.Trace6
open AspisRefine.BorrowFix6Corrected
open AspisRefine.State.Log5 AspisRefine.State.Runtime6 AspisRefine.State.Fold8
open AspisRefine.State.MarkerFold33 AspisRefine.State.RawMarker8
open AspisRefine.BorrowFix11 AspisRefine.BorrowFix12 AspisRefine.BorrowFix43 AspisRefine.BorrowFix44
open AspisRefine.PoolHash1 AspisRefine.PoolHash2 AspisRefine.PoolHash3 AspisRefine.PoolHash3.Cert AspisRefine.PoolHash4
open AspisE2E.MerkleForest AspisE2E.ForestBase AspisE2E.PoolDispatch32 AspisE2E.CheckpointRoots AspisE2E.LeafTreeCore
attribute [local instance] Classical.propDecidable
local notation "solana" =>
  processor.SolanaPoolCpiRuntimeV1.Insts.Aspis_poolProcessorPoolCpiRuntimeV1
open AspisRefine AspisRefine.Stage2 AspisRefine.Semantic AspisRefine.Adapter
open AspisE2E.LeafProvenance AspisE2E.LeafTreeCore AspisE2E.PortH.G3 AspisE2E.PortH.M1

open AspisE2E.Assembly.DS.PortS
open AspisE2E.PortH.G2

theorem init_copy_of_rows
    {sp : TerminalSpec} {pool token sys : solana_pubkey.Pubkey}
    {cells : PoolCellBytes} {lam : PoolCellLamports}
    (rows : DoubleSpendRowsE2ES sp pool token sys cells lam)
    {ac : Slice solana_account_info.AccountInfo} {data : Slice U8} {rent : solana_rent.Rent}
    {log : List (Entry Unit)} {root : Execution21}
    (ho : EntryOwner8 ac root.pre) (hd : AspisContracts.EntryData cells ac root)
    (hem : DataIsEmptyLink cells ac)
    (hframe : CopyOwnerAndAccountFrame rows.signed) (hun : UnseededWritableRow)
    (hz : ZeroAssignCpiLog pool rows.unsigned rows.signed rows.verifier rows.writePost root.pre log)
    (hok : ∀ e ∈ log, EntryCpiOk e)
    (hsys : SystemCreationLog sys rows.unsigned rows.signed rows.verifier rows.writePost root.pre log)
    (hassign : AssignSetsOwnerRow sys rows.unsigned rows.signed rows.verifier rows.writePost root.pre log)
    (htrans : TransferPreservesRow sys rows.unsigned rows.signed rows.verifier rows.writePost root.pre log)
    (halloc : AllocatePreservesOwnerRow sys rows.unsigned rows.signed rows.verifier rows.writePost root.pre log) :
    InitializeCreatedCopyFaithful pool rows.unsigned rows.signed rows.verifier rows.writePost
      ac data rent () () log root.pre := by
  intro hsrc cpi wr hs hc hw
  obtain ⟨huniq, pay, cr, A, T, hpay, hcp, hdone, hzero⟩ :=
    initialize_slots pool rows.eqRow rows.builders rows.systemId ac data rent () () log hsrc hs hc hw
  have hfor := (initialize_cpis_foreign rows.builders pool token rows.hPoolNeSys rows.hPoolNeTok
    rows.tokenId solana ac data rent () () log hsrc).1
  have hr : LogRows pool sys rows.unsigned rows.signed rows.verifier rows.writePost root.pre log :=
    ⟨hz, hsys, hassign, htrans, halloc, hok, hfor⟩
  have f : Frames rows.unsigned rows.signed :=
    ⟨rows.unsignedFrame, rows.signedFrame, hframe, hun, rows.transferMeta⟩
  have hs9 := skip9 rows.eqRow rows.hBorrowCarried (st := root.pre) ho hd hzero
  have hsep := separated9 rows.eqRow huniq hpay
  have hord : Ordered slots9 := by
    simp only [Ordered, List.length_cons, List.length_nil, UScalar.ofNatCore_val_eq, and_true]
  rw [hs] at hr
  have hrc := hr.split.1
  have hsized : ∀ i n, (i,n) ∈ slots9 → ∀ a, Slice.index_usize ac i = .ok a →
      Sized pool (fold rows.unsigned rows.signed rows.verifier rows.writePost root.pre cpi)
        a.key (UScalar.cast UScalarTy.U64 n).val := by
    intro i n hm a ha
    rw [hcp, List.map_append] at hrc ⊢
    rw [fold_cat]
    exact sized_preserved rows.ownerRow rows.writeFrame hrc.split.2
      (hdone.sized f rows.ownerRow rows.writeFrame hem ho hd hord hsep hs9 hrc.split.1 hm ha)
  constructor
  · intro a ha
    have h := hsized 0#usize 384#usize (by simp [slots9]) a ha
    rw [UScalar.cast_val_eq] at h
    exact h
  · intro i a ha
    have hm : (Usize.ofNatCore (1 + i.val) (by scalar_tac), 768#usize) ∈ slots9 := by
      rcases i with ⟨i, hi⟩
      interval_cases i <;> simp [slots9] <;> rfl
    have h := hsized _ 768#usize hm a ha
    rw [UScalar.cast_val_eq] at h
    exact h

#print axioms init_copy_of_rows
end AspisE2E.PortH.L5
