import Encoding
import Output
namespace V2.ClientProof
open Aeneas Aeneas.Std AspisV2Client f5w24_prover.client_wallet
open aspis_statement.pool_v1.f5w24_types aspis_statement.pool_v1.f5w24_trace
open V2.ClientProof.Interval (returned)
set_option autoImplicit false
set_option maxRecDepth 4096
set_option maxHeartbeats 850000

private theorem widen (a : U32) : (core.convert.num.FromU64U32.from a).val = a.val := by
  change (UScalar.cast .U64 a).val = a.val
  apply UScalar.cast_val_mod_pow_of_inBounds_eq
  scalar_tac

theorem conserved (a b fee input : U32) :
    conserves a b fee input = .ok (decide (a.val + b.val + fee.val = input.val)) := by
  have small (x : U32) : x.val < 4294967296 := by scalar_tac
  have ha := small a
  have hb := small b
  have hf := small fee
  have size : UScalar.size .U64 = 18446744073709551616 := by rw [UScalar.size_def]; rfl
  have eq (x y : U64) : x = y ↔ x.val = y.val :=
    ⟨fun h => congrArg UScalar.val h, UScalar.val_eq_imp x y⟩
  simp only [conserves,lift,bind_ok,eq,U64.wrapping_add_val_eq,widen,size,
    Nat.mod_eq_of_lt (show a.val+b.val < 18446744073709551616 by omega),
    Nat.mod_eq_of_lt (show a.val+b.val+fee.val < 18446744073709551616 by omega)]

private theorem pass {α : Type} {p : Prop} [Decidable p]
    {k : Result (core.result.Result α Unit)} {a : α}
    (h : (if p then Result.ok (core.result.Result.Err ()) else k) = .ok (.Ok a)) :
    k = .ok (.Ok a) := by
  split at h
  · simp at h
  exact h

def publishes (p : PaymentPublic24) (live : PairLiveSnapshot24) (lane : U8) (seq : U64)
    (tr : CTrace) (s : CPublic) :=
  ∃ pre leaf after, build_late_append_24 pre live leaf = .ok (.Ok after,tr) ∧
    s = ⟨p,⟨live,after,lane,seq⟩⟩

theorem transfer_statement (p : PrivateTransferPublic24) (input : PairInputNoteWitness24)
    (recipient change : OutputNoteWitness24) (live : PairLiveSnapshot24) (lane : U8)
    (seq : U64) (tr : CTrace) (s : CPublic)
    (h : transfer p input recipient change live lane seq = .ok (.Ok (tr,s))) :
    publishes (.PrivateTransfer p) live lane seq tr s := by
  unfold transfer build_transfer_trace_24 at h
  simp only [lift,bind_ok,uncurry,core.result.Result.Insts.CoreOpsTry.branch,
    core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
    core.convert.FromSame.from] at h
  obtain ⟨r,validate,h⟩ := returned h
  cases r with
  | Err => simp at h
  | Ok =>
    simp only [bind_ok] at h
    have h := pass h
    obtain ⟨limit,hl,h⟩ := returned h
    iterate 4
      have h := pass h
    iterate 2
      obtain ⟨_,_,h⟩ := returned h
    have h := pass h
    obtain ⟨initial,start,h⟩ := returned h
    obtain ⟨⟨r1,t⟩,common,h⟩ := returned h
    cases r1 with
    | Err => simp at h
    | Ok =>
      simp only [uncurry,bind_ok] at h
      iterate 2
        obtain ⟨_,_,h⟩ := returned h
        have h := pass h
      iterate 11
        obtain ⟨_,_,h⟩ := returned h
      have h := pass h
      obtain ⟨_,_,h⟩ := returned h
      have h := pass h
      obtain ⟨r2,leaf,h⟩ := returned h
      cases r2 with
      | Err => simp at h
      | Ok =>
        simp only [bind_ok] at h
        iterate 3
          obtain ⟨_,_,h⟩ := returned h
        obtain ⟨⟨r3,t'⟩,late,h⟩ := returned h
        cases r3 with
        | Err => simp at h
        | Ok after =>
          simp only [uncurry,bind_ok,Result.ok.injEq,core.result.Result.Ok.injEq,Prod.mk.injEq] at h
          obtain ⟨rfl,rfl⟩ := h
          exact ⟨_,_,after,late,rfl⟩

theorem withdrawal_statement (p : WithdrawalPublic24) (input : PairInputNoteWitness24)
    (change : OutputNoteWitness24) (live : PairLiveSnapshot24) (lane : U8)
    (seq : U64) (tr : CTrace) (s : CPublic)
    (h : withdrawal p input change live lane seq = .ok (.Ok (tr,s))) :
    publishes (.Withdrawal p) live lane seq tr s := by
  unfold withdrawal build_withdrawal_trace_24 at h
  simp only [lift,bind_ok,uncurry,core.result.Result.Insts.CoreOpsTry.branch,
    core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
    core.convert.FromSame.from] at h
  obtain ⟨r,validate,h⟩ := returned h
  cases r with
  | Err => simp at h
  | Ok =>
    simp only [bind_ok] at h
    have h := pass h
    obtain ⟨limit,hl,h⟩ := returned h
    iterate 2
      have h := pass h
    iterate 2
      obtain ⟨_,_,h⟩ := returned h
    have h := pass h
    obtain ⟨initial,start,h⟩ := returned h
    obtain ⟨⟨r1,t⟩,common,h⟩ := returned h
    cases r1 with
    | Err => simp at h
    | Ok =>
      simp only [uncurry,bind_ok] at h
      iterate 2
        obtain ⟨_,_,h⟩ := returned h
        have h := pass h
      iterate 9
        obtain ⟨_,_,h⟩ := returned h
      have h := pass h
      obtain ⟨r2,leaf,h⟩ := returned h
      cases r2 with
      | Err => simp at h
      | Ok =>
        simp only [bind_ok] at h
        iterate 3
          obtain ⟨_,_,h⟩ := returned h
        obtain ⟨⟨r3,t'⟩,late,h⟩ := returned h
        cases r3 with
        | Err => simp at h
        | Ok after =>
          simp only [uncurry,bind_ok,Result.ok.injEq,core.result.Result.Ok.injEq,Prod.mk.injEq] at h
          obtain ⟨rfl,rfl⟩ := h
          exact ⟨_,_,after,late,rfl⟩

#print axioms conserved
#print axioms transfer_statement
#print axioms withdrawal_statement
end V2.ClientProof
