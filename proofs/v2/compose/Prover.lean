import End7
import Retry7

namespace V2.Compose
open Lean Elab Term

/- Reuse the kernel type, including every implicit argument and execution premise. -/
elab "attemptType%" : term => do
  return (← Lean.getConstInfo ``V2.ProverRefine5.End.prove_f5w24_attempt_refines_wire_of_valid).type

elab "withdrawalType%" : term => do
  return (← Lean.getConstInfo ``V2.Prover7.Withdrawal.attempt_layout).type

elab "driverType%" : term => do
  return (← Lean.getConstInfo ``V2.Prover7.Withdrawal.driver_stop).type

def AttemptRefinement : Prop :=
  attemptType%

namespace Fixture
open V2.Prover7 V2.Prover7.Withdrawal

open Aeneas Aeneas.Std AspisV2Prover V2.Sound V2.Sound.RO V2.Sound.RO.Exchange V2.Sound.IOP
open V2.ProverRefine2 V2.ProverRefine3 V2.ProverRefine4 V2.ProverRefine5 V2.ProverRefine5.End
open aspis_core.field aspis_core.field.quintic aspis_core.field.decic
open f5w24_prover aspis_prover.state_only_hiding aspis_prover.state_only_entropy
open scoped Classical V2.Sound.Concrete
noncomputable section
set_option maxRecDepth 4096
set_option maxHeartbeats 900000


def WithdrawalRefinement : Prop :=
  withdrawalType%

def DriverRefinement : Prop :=
  driverType%

def Issued (proof : alloc.vec.Vec U8) : Prop :=
  ∃ (lib : Contracts pinned)
    (hterm : TerminalF5W24Spec stmt (terminal statement))
    (hn : nonce ≠ zeroBlk) (hl : V2.Prover7.Withdrawal.leaf ≠ zeroBlk)
    (mat : StateOnlyMaskMaterial) (pr : PreReservedNonce)
    (run : build_pool_v1_pair_forest_mask_material_v1_from_entropy_ref alg
      PreReservedNonce.Insts.Aspis_proverState_only_hidingStateOnlyMaskNonceStore
      () binding (attemptContext digest0 nonce) entropy
      { statement_digest := digest0, mask_nonce := nonce, consumed := false } =
      Result.ok (.Ok mat,pr))
    (ms : List M) (cnt : ℕ) (seq : rustRunningSeq sha256Real (salt 126#u8) 8246 0 = some (ms,cnt))
    (d : drawn maskDDomain) (h1 : drawn h1PadDom) (h2 : drawn h2PadDom)
    (a : SumIn) (reached : sumCall lib = .ok (.Ok a))
    (permD : ∀ j : Fin 1024, a.dc.val[j.val]'(by rw [a.dc.property]; exact j.isLt) =
      a.cols.d.val[(Payment.swapDigits j).val]'(by rw [a.cols.d.property]; exact (Payment.swapDigits j).isLt))
    (rows : ∀ r j, Payment.Pin3.rows statement (copyCoins (wideOf a)) (fromCols a.cols) r j = 0)
    (sums : ∀ j, Payment.Pin3.sums (fromCols a.cols) j = 0)
    (rep : ReplayAt alg stmt () (replayCall lib)),
    ∃ ranks, prove_f5w24_attempt alg stmt (trace recovered) (lo lib) (hi lib) () master =
      .ok (.Ok (proof,ranks))

theorem issued_layout (hp : WithdrawalRefinement) {proof} (h : Issued proof) :
    layout proof := by
  obtain ⟨lib,hterm,hn,hl,mat,pr,run,ms,cnt,seq,d,h1,h2,a,reached,permD,rows,sums,rep,r,ok⟩ := h
  unfold WithdrawalRefinement at hp
  obtain ⟨res,call,ans⟩ := hp lib hterm hn hl mat pr run ms cnt seq d h1 h2 a reached permD rows sums rep
  rw [ok] at call
  have he := Result.ok_injective call
  subst res
  rcases ans with hr | ht | ⟨p,b,eq,wire⟩
  · cases hr
  · cases ht
  · have he := (Prod.mk.inj (core.result.Result.Ok.inj eq)).1
    exact he.symm ▸ wire
end
end Fixture

structure ProverRefinesModel5 : Prop where
  attempt : AttemptRefinement
  withdrawal : Fixture.WithdrawalRefinement
  driver : Fixture.DriverRefinement

theorem prover_checked : ProverRefinesModel5 :=
  ⟨@V2.ProverRefine5.End.prove_f5w24_attempt_refines_wire_of_valid,V2.Prover7.Withdrawal.attempt_layout,V2.Prover7.Withdrawal.driver_stop⟩

#print axioms prover_checked
#print axioms Fixture.issued_layout
end V2.Compose
