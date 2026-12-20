import E2EPortHL5Core
import E2EPortHM1Funs

/-!
# E2EPortHL5Seg: the creation primitive of the initialize accounts, as a log-shape lemma

Part of task L5 of `F16-PORTH-RESULT.md`.  Every slot of `initialize` (the master and the eight lanes, native and SPL) is created by
`processor.create_or_allocate_pda_copy_owner_and_account_v1`.  `prim_shape` says that a successful run of it with the logged runtime
extends the log by one of three segments (`create_account`; `transfer`, `allocate`, `assign`; `allocate`, `assign`), each record
carrying the builder equation of its instruction, the System program id and the raw success equation of the underlying call (needed for
the frames), and that the account was System-owned with `data_is_empty` before.  No `sorry`, no `native_decide`, no new axiom.
-/

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
noncomputable section

namespace AspisE2E.PortH.L5

open Aeneas Aeneas.Std AspisX2 Aeneas.Std.Result
open AspisRefine AspisRefine.Pool AspisRefine.Pool.Logged28 AspisRefine.Pool.Combined30
open AspisRefine.Pool.VaultConfig AspisRefine.BorrowFix6Corrected AspisRefine.Pool.VaultConfig.Handlers12
open AspisE2E.ForestBase AspisE2E.PortH.G3 AspisE2E.PortH.M1

attribute [local instance] Classical.propDecidable

local notation "solana" =>
  processor.SolanaPoolCpiRuntimeV1.Insts.Aspis_poolProcessorPoolCpiRuntimeV1

abbrev RS := processor.SolanaPoolCpiRuntimeV1
abbrev LS := RS × List (CallRecord RS)

/-! ## Records of the three paths -/

def TransferRec (sys pk k : solana_pubkey.Pubkey) (c : CallRecord RS) : Prop :=
  ∃ b a ix infos amt, c = .invoke b a ix infos (.Ok ()) ∧
    solana_system_interface.instruction.transfer pk k amt = .ok ix ∧ ix.program_id = sys ∧
    solana_program.program.invoke ix infos = .ok (.Ok ())

def AllocRec (sys k : solana_pubkey.Pubkey) (n : U64) (c : CallRecord RS) : Prop :=
  ∃ b a ix infos seeds, c = .invoke_signed b a ix infos seeds (.Ok ()) ∧
    solana_system_interface.instruction.allocate k n = .ok ix ∧ ix.program_id = sys ∧
    solana_program.program.invoke_signed ix infos seeds = .ok (.Ok ())

def CreateRec (sys pk k : solana_pubkey.Pubkey) (n : U64) (po : solana_pubkey.Pubkey) (c : CallRecord RS) : Prop :=
  ∃ b a ix infos seeds oi ai own cp lam, c = .invoke_signed_copy_owner_and_account_v1 b a ix infos seeds oi ai (.Ok (own, cp)) ∧
    solana_system_interface.instruction.create_account pk k lam n po = .ok ix ∧ ix.program_id = sys ∧
    account_write.invoke_signed_copy_owner_and_account_v1 ix infos seeds oi ai = .ok (.Ok (own, cp))

def AssignRec (sys k po : solana_pubkey.Pubkey) (c : CallRecord RS) : Prop :=
  ∃ b a ix infos seeds oi ai own cp, c = .invoke_signed_copy_owner_and_account_v1 b a ix infos seeds oi ai (.Ok (own, cp)) ∧
    solana_system_interface.instruction.assign k po = .ok ix ∧ ix.program_id = sys ∧
    account_write.invoke_signed_copy_owner_and_account_v1 ix infos seeds oi ai = .ok (.Ok (own, cp))

/-- The three complete creation segments. -/
def PrimSeg (sys pk k : solana_pubkey.Pubkey) (n : U64) (po : solana_pubkey.Pubkey) (S : List (CallRecord RS)) : Prop :=
  (∃ c, S = [c] ∧ CreateRec sys pk k n po c) ∨
  (∃ c1 c2 c3, S = [c1, c2, c3] ∧ TransferRec sys pk k c1 ∧ AllocRec sys k n c2 ∧ AssignRec sys k po c3) ∨
  (∃ c2 c3, S = [c2, c3] ∧ AllocRec sys k n c2 ∧ AssignRec sys k po c3)

/-! ## Walk invariants -/

def E0 (L0 : List (CallRecord RS)) (st : LS) : Prop := st.2 = L0
def ET (sys pk k : solana_pubkey.Pubkey) (L0 : List (CallRecord RS)) (st : LS) : Prop :=
  ∃ c, st.2 = L0 ++ [c] ∧ TransferRec sys pk k c
def EA (sys k : solana_pubkey.Pubkey) (n : U64) (L0 : List (CallRecord RS)) (st : LS) : Prop :=
  ∃ c, st.2 = L0 ++ [c] ∧ AllocRec sys k n c
def ETA (sys pk k : solana_pubkey.Pubkey) (n : U64) (L0 : List (CallRecord RS)) (st : LS) : Prop :=
  ∃ c1 c2, st.2 = L0 ++ [c1, c2] ∧ TransferRec sys pk k c1 ∧ AllocRec sys k n c2
def ED (sys pk k : solana_pubkey.Pubkey) (n : U64) (po : solana_pubkey.Pubkey) (L0 : List (CallRecord RS)) (st : LS) : Prop :=
  ∃ S, st.2 = L0 ++ S ∧ PrimSeg sys pk k n po S

/-! ## The logged Solana runtime: record and raw equation -/

theorem logged_invoke_inv {st : LS} {i : solana_instruction.Instruction}
    {infos : Slice solana_account_info.AccountInfo} {r st'}
    (h : (logged solana).invoke st i infos = .ok (r, st')) :
    solana_program.program.invoke i infos = .ok r ∧ st'.2 = st.2 ++ [CallRecord.invoke st.1 st'.1 i infos r] := by
  have h' : appendCall st.1 st.2 (processor.SolanaPoolCpiRuntimeV1.Insts.Aspis_poolProcessorPoolCpiRuntimeV1.invoke st.1 i infos) (fun b a x => CallRecord.invoke b a i infos x) = Result.ok (r, st') := h
  unfold appendCall at h'
  obtain ⟨⟨a', after⟩, h1, h2⟩ := bindInv h'
  have h3 := Result.ok_injective h2
  simp only [Prod.mk.injEq] at h3
  obtain ⟨rfl, rfl⟩ := h3
  have h4 : (do let r ← solana_program.program.invoke i infos; ok (r, st.1)) = Result.ok (a', after) := h1
  obtain ⟨r0, hr0, h5⟩ := bindInv h4
  have h6 := Result.ok_injective h5
  have h7 : r0 = a' := congrArg Prod.fst h6
  subst h7
  exact ⟨hr0, rfl⟩

theorem logged_invoke_signed_inv {st : LS} {i : solana_instruction.Instruction}
    {infos : Slice solana_account_info.AccountInfo} {seeds : Slice (Slice (Slice U8))} {r st'}
    (h : (logged solana).invoke_signed st i infos seeds = .ok (r, st')) :
    solana_program.program.invoke_signed i infos seeds = .ok r ∧
      st'.2 = st.2 ++ [CallRecord.invoke_signed st.1 st'.1 i infos seeds r] := by
  have h' : appendCall st.1 st.2 (processor.SolanaPoolCpiRuntimeV1.Insts.Aspis_poolProcessorPoolCpiRuntimeV1.invoke_signed st.1 i infos seeds)
      (fun b a x => CallRecord.invoke_signed b a i infos seeds x) = Result.ok (r, st') := h
  unfold appendCall at h'
  obtain ⟨⟨a', after⟩, h1, h2⟩ := bindInv h'
  have h3 := Result.ok_injective h2
  simp only [Prod.mk.injEq] at h3
  obtain ⟨rfl, rfl⟩ := h3
  have h4 : (do let r ← solana_program.program.invoke_signed i infos seeds; ok (r, st.1)) = Result.ok (a', after) := h1
  obtain ⟨r0, hr0, h5⟩ := bindInv h4
  have h6 := Result.ok_injective h5
  have h7 : r0 = a' := congrArg Prod.fst h6
  subst h7
  exact ⟨hr0, rfl⟩

theorem logged_copyOA_inv {st : LS} {i : solana_instruction.Instruction}
    {infos : Slice solana_account_info.AccountInfo} {seeds : Slice (Slice (Slice U8))} {oi ai : Usize} {r st'}
    (h : (logged solana).invoke_signed_copy_owner_and_account_v1 st i infos seeds oi ai = .ok (r, st')) :
    account_write.invoke_signed_copy_owner_and_account_v1 i infos seeds oi ai = .ok r ∧
      st'.2 = st.2 ++ [CallRecord.invoke_signed_copy_owner_and_account_v1 st.1 st'.1 i infos seeds oi ai r] := by
  have h' : appendCall st.1 st.2 (processor.SolanaPoolCpiRuntimeV1.Insts.Aspis_poolProcessorPoolCpiRuntimeV1.invoke_signed_copy_owner_and_account_v1 st.1 i infos seeds oi ai)
      (fun b a x => CallRecord.invoke_signed_copy_owner_and_account_v1 b a i infos seeds oi ai x) = Result.ok (r, st') := h
  unfold appendCall at h'
  obtain ⟨⟨a', after⟩, h1, h2⟩ := bindInv h'
  have h3 := Result.ok_injective h2
  simp only [Prod.mk.injEq] at h3
  obtain ⟨rfl, rfl⟩ := h3
  have h4 : (do let r ← account_write.invoke_signed_copy_owner_and_account_v1 i infos seeds oi ai; ok (r, st.1)) = Result.ok (a', after) := h1
  obtain ⟨r0, hr0, h5⟩ := bindInv h4
  have h6 := Result.ok_injective h5
  have h7 : r0 = a' := congrArg Prod.fst h6
  subst h7
  exact ⟨hr0, rfl⟩


/-! ## Builder facts -/

theorem prog_of {system : solana_pubkey.Pubkey} (hSys : solana_sdk_ids.system_program.id = .ok system)
    {ix : solana_instruction.Instruction}
    (h : ∃ s, solana_sdk_ids.system_program.id = .ok s ∧ ix.program_id = s) : ix.program_id = system := by
  obtain ⟨s, hs, hp⟩ := h
  have : s = system := Result.ok_injective (hs.symm.trans hSys)
  rw [hp, this]

theorem fresh_facts (eqRow : AspisContracts.SdkTypeModels.poolPubkeyEq) {system : solana_pubkey.Pubkey}
    (hSys : solana_sdk_ids.system_program.id = .ok system)
    {payer : solana_account_info.AccountInfo} {po : solana_pubkey.Pubkey} {account sysacct : solana_account_info.AccountInfo}
    {nb : Usize} {rent : solana_rent.Rent} {r}
    (h : processor.fresh_account_creation_amounts_v1 payer po account sysacct nb rent = .ok r) :
    ∀ v, r = .Ok v → account.owner = system ∧ solana_account_info.AccountInfo.data_is_empty account = .ok true := by
  intro v hv
  subst hv
  unfold processor.fresh_account_creation_amounts_v1 at h
  obtain ⟨r0, _, h⟩ := bindInv h
  obtain ⟨cf, hcf, h⟩ := bindInv h
  rcases branchInv _ _ hcf with ⟨u, rfl, rfl⟩ | ⟨e, rfl, rfl⟩
  · dsimp only at h
    obtain ⟨p, hp, h⟩ := bindInv h
    obtain ⟨b, hb, h⟩ := bindInv h
    have hpe : p = system := Result.ok_injective (hp.symm.trans hSys)
    subst hpe
    cases b with
    | true =>
      simp only [↓reduceIte] at h
      obtain ⟨pe, _, h⟩ := bindInv h
      cases Result.ok_injective h
    | false =>
      simp only [Bool.false_eq_true, ↓reduceIte] at h
      obtain ⟨b1, hb1, h⟩ := bindInv h
      cases b1 with
      | true =>
        refine ⟨?_, hb1⟩
        unfold core.cmp.PartialEq.ne.trait_default at hb
        change (do let x ← solana_pubkey.Pubkey.Insts.CoreCmpPartialEqPubkey.eq account.owner p; Result.ok (!x)) = Result.ok false at hb
        simp only [eqRow account.owner p, bind_ok] at hb
        have hDec : decide (account.owner = p) = true := by
          have := Result.ok_injective hb
          cases hd : decide (account.owner = p) <;> simp_all
        exact of_decide_eq_true hDec
      | false =>
        simp only [Bool.false_eq_true, ↓reduceIte] at h
        obtain ⟨pe, _, h⟩ := bindInv h
        cases Result.ok_injective h
  · exact absurd trivial (fromResidualNotOk _ _ _ h)


/-! ## Transitions -/

theorem n_of {nb : Usize} {n' : U64} (hn : lift (UScalar.cast UScalarTy.U64 nb) = .ok n') : n' = UScalar.cast UScalarTy.U64 nb :=
  (Result.ok_injective hn).symm

section trans
variable {system : solana_pubkey.Pubkey} (hB : SystemBuilders12) (hSys : solana_sdk_ids.system_program.id = .ok system)
  {L0 : List (CallRecord RS)} {nb : Usize}
include hB hSys

theorem shT {st st' : LS} {i : solana_instruction.Instruction} {infos : Slice solana_account_info.AccountInfo}
    {r : core.result.Result Unit solana_program_error.ProgramError} {pk k : solana_pubkey.Pubkey} {amt : U64}
    (hm : (logged solana).invoke st i infos = .ok (r, st'))
    (hi : solana_system_interface.instruction.transfer pk k amt = .ok i) (hcur : E0 L0 st) :
    resOk r → ET system pk k L0 st' := by
  intro hr
  obtain ⟨hraw, hlog⟩ := logged_invoke_inv hm
  cases r with
  | Err e => exact hr.elim
  | Ok u =>
    cases u
    exact ⟨CallRecord.invoke st.1 st'.1 i infos (.Ok ()), by rw [hlog, hcur],
      st.1, st'.1, i, infos, amt, rfl, hi, prog_of hSys (hB.2.1 _ _ _ i hi), hraw⟩

theorem shA0 {st st' : LS} {i : solana_instruction.Instruction} {infos : Slice solana_account_info.AccountInfo}
    {seeds : Slice (Slice (Slice U8))}
    {r : core.result.Result Unit solana_program_error.ProgramError} {k : solana_pubkey.Pubkey} {n' : U64}
    (hm : (logged solana).invoke_signed st i infos seeds = .ok (r, st'))
    (hi : solana_system_interface.instruction.allocate k n' = .ok i)
    (hn : lift (UScalar.cast UScalarTy.U64 nb) = .ok n') (hcur : E0 L0 st) :
    resOk r → EA system k (UScalar.cast UScalarTy.U64 nb) L0 st' := by
  intro hr
  obtain ⟨hraw, hlog⟩ := logged_invoke_signed_inv hm
  have hn' := n_of hn
  subst hn'
  cases r with
  | Err e => exact hr.elim
  | Ok u =>
    cases u
    exact ⟨CallRecord.invoke_signed st.1 st'.1 i infos seeds (.Ok ()), by rw [hlog, hcur],
      st.1, st'.1, i, infos, seeds, rfl, hi, prog_of hSys (hB.2.2.1 _ _ i hi), hraw⟩

theorem shA1 {pk : solana_pubkey.Pubkey} {st st' : LS} {i : solana_instruction.Instruction}
    {infos : Slice solana_account_info.AccountInfo} {seeds : Slice (Slice (Slice U8))}
    {r : core.result.Result Unit solana_program_error.ProgramError} {k : solana_pubkey.Pubkey} {n' : U64}
    (hm : (logged solana).invoke_signed st i infos seeds = .ok (r, st'))
    (hi : solana_system_interface.instruction.allocate k n' = .ok i)
    (hn : lift (UScalar.cast UScalarTy.U64 nb) = .ok n') (hcur : ET system pk k L0 st) :
    resOk r → ETA system pk k (UScalar.cast UScalarTy.U64 nb) L0 st' := by
  intro hr
  obtain ⟨hraw, hlog⟩ := logged_invoke_signed_inv hm
  have hn' := n_of hn
  subst hn'
  obtain ⟨c1, hc1, hT⟩ := hcur
  cases r with
  | Err e => exact hr.elim
  | Ok u =>
    cases u
    exact ⟨c1, CallRecord.invoke_signed st.1 st'.1 i infos seeds (.Ok ()), by rw [hlog, hc1]; simp, hT,
      st.1, st'.1, i, infos, seeds, rfl, hi, prog_of hSys (hB.2.2.1 _ _ i hi), hraw⟩

theorem leafCreate {st st' : LS} {i : solana_instruction.Instruction} {infos : Slice solana_account_info.AccountInfo}
    {seeds : Slice (Slice (Slice U8))} {oi ai : Usize}
    {r : core.result.Result (solana_pubkey.Pubkey × account_write.AccountCopyV1) solana_program_error.ProgramError}
    {pk k po : solana_pubkey.Pubkey} {lam n' : U64}
    (hm : (logged solana).invoke_signed_copy_owner_and_account_v1 st i infos seeds oi ai = .ok (r, st'))
    (hi : solana_system_interface.instruction.create_account pk k lam n' po = .ok i)
    (hn : lift (UScalar.cast UScalarTy.U64 nb) = .ok n') (hcur : E0 L0 st) :
    resOk r → ED system pk k (UScalar.cast UScalarTy.U64 nb) po L0 st' := by
  intro hr
  obtain ⟨hraw, hlog⟩ := logged_copyOA_inv hm
  have hn' := n_of hn
  subst hn'
  cases r with
  | Err e => exact hr.elim
  | Ok oc =>
    obtain ⟨own, cp⟩ := oc
    exact ⟨[CallRecord.invoke_signed_copy_owner_and_account_v1 st.1 st'.1 i infos seeds oi ai (.Ok (own, cp))],
      by rw [hlog, hcur],
      Or.inl ⟨_, rfl, st.1, st'.1, i, infos, seeds, oi, ai, own, cp, lam, rfl, hi,
      prog_of hSys (hB.1 _ _ _ _ _ i hi), hraw⟩⟩

theorem leafAssign0 {st st' : LS} {i : solana_instruction.Instruction} {infos : Slice solana_account_info.AccountInfo}
    {seeds : Slice (Slice (Slice U8))} {oi ai : Usize}
    {r : core.result.Result (solana_pubkey.Pubkey × account_write.AccountCopyV1) solana_program_error.ProgramError}
    {pk k po : solana_pubkey.Pubkey} {n : U64}
    (hm : (logged solana).invoke_signed_copy_owner_and_account_v1 st i infos seeds oi ai = .ok (r, st'))
    (hi : solana_system_interface.instruction.assign k po = .ok i) (hcur : EA system k n L0 st) :
    resOk r → ED system pk k n po L0 st' := by
  intro hr
  obtain ⟨hraw, hlog⟩ := logged_copyOA_inv hm
  obtain ⟨c2, hc2, hA⟩ := hcur
  cases r with
  | Err e => exact hr.elim
  | Ok oc =>
    obtain ⟨own, cp⟩ := oc
    exact ⟨[c2, CallRecord.invoke_signed_copy_owner_and_account_v1 st.1 st'.1 i infos seeds oi ai (.Ok (own, cp))],
      by rw [hlog, hc2]; simp,
      Or.inr (Or.inr ⟨c2, _, rfl, hA, st.1, st'.1, i, infos, seeds, oi, ai, own, cp, rfl, hi,
      prog_of hSys (hB.2.2.2.1 _ _ i hi), hraw⟩)⟩

theorem leafAssign1 {st st' : LS} {i : solana_instruction.Instruction} {infos : Slice solana_account_info.AccountInfo}
    {seeds : Slice (Slice (Slice U8))} {oi ai : Usize}
    {r : core.result.Result (solana_pubkey.Pubkey × account_write.AccountCopyV1) solana_program_error.ProgramError}
    {pk k po : solana_pubkey.Pubkey} {n : U64}
    (hm : (logged solana).invoke_signed_copy_owner_and_account_v1 st i infos seeds oi ai = .ok (r, st'))
    (hi : solana_system_interface.instruction.assign k po = .ok i) (hcur : ETA system pk k n L0 st) :
    resOk r → ED system pk k n po L0 st' := by
  intro hr
  obtain ⟨hraw, hlog⟩ := logged_copyOA_inv hm
  obtain ⟨c1, c2, hc, hT, hA⟩ := hcur
  cases r with
  | Err e => exact hr.elim
  | Ok oc =>
    obtain ⟨own, cp⟩ := oc
    exact ⟨[c1, c2, CallRecord.invoke_signed_copy_owner_and_account_v1 st.1 st'.1 i infos seeds oi ai (.Ok (own, cp))],
      by rw [hlog, hc]; simp,
      Or.inr (Or.inl ⟨c1, c2, _, rfl, hT, hA, st.1, st'.1, i, infos, seeds, oi, ai, own, cp, rfl, hi,
      prog_of hSys (hB.2.2.2.1 _ _ i hi), hraw⟩)⟩

end trans

end AspisE2E.PortH.L5
