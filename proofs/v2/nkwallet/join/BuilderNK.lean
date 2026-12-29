import nkwallet.join.ClientParityNK
import Builder
import Link

namespace V2.ClientProof.NK
open Aeneas Aeneas.Std AspisV2Client AspisV2ClientPin8
open AspisV2Client.aspis_statement.pool_v1.f5w24_types
open AspisV2Client.aspis_statement.pool_v1.f5w24_trace
open V2.ClientProof
open V2.ClientProof.Interval (returned)
open V2.NKWallet.ClientParityNK
set_option autoImplicit false
set_option maxRecDepth 4096
set_option maxHeartbeats 850000

abbrev InputNK := AspisV2ClientPin8.aspis_statement.pool_v1.f5w24_types.PairInputNoteWitness24

inductive ArgsNK where
  | send (p : PrivateTransferPublic24) (input : InputNK)
      (recipient change : OutputNoteWitness24) (live : PairLiveSnapshot24) (lane : U8) (seq : U64)
  | withdraw (p : WithdrawalPublic24) (input : InputNK)
      (change : OutputNoteWitness24) (live : PairLiveSnapshot24) (lane : U8) (seq : U64)

noncomputable def callNK : ArgsNK → Result Built
  | .send p x r c t l n =>
      AspisV2ClientPin8.f5w24_prover.client_wallet.transfer p x r c t l n
  | .withdraw p x c t l n =>
      AspisV2ClientPin8.f5w24_prover.client_wallet.withdrawal p x c t l n

def OriginNK (a : ArgsNK) (t : CTrace) (s : CPublic) :=
  match a with
  | .send p _ _ _ live lane n => publishes (.PrivateTransfer p) live lane n t s
  | .withdraw p _ _ live lane n => publishes (.Withdrawal p) live lane n t s

private theorem passNK {α : Type} {p : Prop} [Decidable p]
    {k : Result (core.result.Result α Unit)} {a : α}
    (h : (if p then Result.ok (core.result.Result.Err ()) else k) = .ok (.Ok a)) :
    k = .ok (.Ok a) := by
  split at h
  · simp at h
  exact h

theorem transfer_statement_nk (p : PrivateTransferPublic24) (input : InputNK)
    (recipient change : OutputNoteWitness24) (live : PairLiveSnapshot24) (lane : U8)
    (seq : U64) (tr : CTrace) (s : CPublic)
    (h : AspisV2ClientPin8.f5w24_prover.client_wallet.transfer p input recipient change live lane seq =
      .ok (.Ok (tr, s))) :
    publishes (.PrivateTransfer p) live lane seq tr s := by
  unfold AspisV2ClientPin8.f5w24_prover.client_wallet.transfer
    AspisV2ClientPin8.aspis_statement.pool_v1.f5w24_trace.build_transfer_trace_24 at h
  simp only [lift, bind_ok, uncurry, core.result.Result.Insts.CoreOpsTry.branch,
    core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
    core.convert.FromSame.from] at h
  obtain ⟨r, _, h⟩ := returned h
  cases r with
  | Err => simp at h
  | Ok =>
    simp only [bind_ok] at h
    have h := passNK h
    obtain ⟨_, _, h⟩ := returned h
    iterate 4
      have h := passNK h
    iterate 2
      obtain ⟨_, _, h⟩ := returned h
    have h := passNK h
    obtain ⟨_, _, h⟩ := returned h
    obtain ⟨⟨r1, _⟩, _, h⟩ := returned h
    cases r1 with
    | Err => simp at h
    | Ok =>
      simp only [uncurry, bind_ok] at h
      iterate 2
        obtain ⟨_, _, h⟩ := returned h
        have h := passNK h
      iterate 11
        obtain ⟨_, _, h⟩ := returned h
      have h := passNK h
      obtain ⟨_, _, h⟩ := returned h
      have h := passNK h
      obtain ⟨r2, _, h⟩ := returned h
      cases r2 with
      | Err => simp at h
      | Ok =>
        simp only [bind_ok] at h
        iterate 3
          obtain ⟨_, _, h⟩ := returned h
        obtain ⟨⟨r3, _⟩, late, h⟩ := returned h
        cases r3 with
        | Err => simp at h
        | Ok after =>
          simp only [uncurry, bind_ok, Result.ok.injEq, core.result.Result.Ok.injEq,
            Prod.mk.injEq] at h
          obtain ⟨rfl, rfl⟩ := h
          rw [eq_aspis_statement_pool_v1_f5w24_trace_build_late_append_24] at late
          exact ⟨_, _, after, late, rfl⟩

theorem withdrawal_statement_nk (p : WithdrawalPublic24) (input : InputNK)
    (change : OutputNoteWitness24) (live : PairLiveSnapshot24) (lane : U8)
    (seq : U64) (tr : CTrace) (s : CPublic)
    (h : AspisV2ClientPin8.f5w24_prover.client_wallet.withdrawal p input change live lane seq =
      .ok (.Ok (tr, s))) :
    publishes (.Withdrawal p) live lane seq tr s := by
  unfold AspisV2ClientPin8.f5w24_prover.client_wallet.withdrawal
    AspisV2ClientPin8.aspis_statement.pool_v1.f5w24_trace.build_withdrawal_trace_24 at h
  simp only [lift, bind_ok, uncurry, core.result.Result.Insts.CoreOpsTry.branch,
    core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
    core.convert.FromSame.from] at h
  obtain ⟨r, _, h⟩ := returned h
  cases r with
  | Err => simp at h
  | Ok =>
    simp only [bind_ok] at h
    have h := passNK h
    obtain ⟨_, _, h⟩ := returned h
    iterate 2
      have h := passNK h
    iterate 2
      obtain ⟨_, _, h⟩ := returned h
    have h := passNK h
    obtain ⟨_, _, h⟩ := returned h
    obtain ⟨⟨r1, _⟩, _, h⟩ := returned h
    cases r1 with
    | Err => simp at h
    | Ok =>
      simp only [uncurry, bind_ok] at h
      iterate 2
        obtain ⟨_, _, h⟩ := returned h
        have h := passNK h
      iterate 9
        obtain ⟨_, _, h⟩ := returned h
      have h := passNK h
      obtain ⟨r2, _, h⟩ := returned h
      cases r2 with
      | Err => simp at h
      | Ok =>
        simp only [bind_ok] at h
        iterate 3
          obtain ⟨_, _, h⟩ := returned h
        obtain ⟨⟨r3, _⟩, late, h⟩ := returned h
        cases r3 with
        | Err => simp at h
        | Ok after =>
          simp only [uncurry, bind_ok, Result.ok.injEq, core.result.Result.Ok.injEq,
            Prod.mk.injEq] at h
          obtain ⟨rfl, rfl⟩ := h
          rw [eq_aspis_statement_pool_v1_f5w24_trace_build_late_append_24] at late
          exact ⟨_, _, after, late, rfl⟩

theorem originNK (a : ArgsNK) (t : CTrace) (s : CPublic)
    (ok : callNK a = .ok (.Ok (t, s))) : OriginNK a t s := by
  cases a with
  | send => exact transfer_statement_nk _ _ _ _ _ _ _ _ _ ok
  | withdraw => exact withdrawal_statement_nk _ _ _ _ _ _ _ _ ok

#print axioms transfer_statement_nk
#print axioms withdrawal_statement_nk
#print axioms originNK
end V2.ClientProof.NK
