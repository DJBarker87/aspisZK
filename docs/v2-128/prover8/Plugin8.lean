import compose.Prover
import Draw8

namespace V2.Prover8
open Aeneas Aeneas.Std AspisV2Prover V2.Sound V2.Sound.IOP
open V2.Prover7 V2.Prover7.Withdrawal
open V2.ProverRefine2 V2.ProverRefine3 V2.ProverRefine4 V2.ProverRefine5 V2.ProverRefine5.End
open f5w24_prover aspis_prover.state_only_hiding aspis_prover.state_only_entropy
open scoped Classical V2.Sound.Concrete
noncomputable section
set_option maxRecDepth 4096
set_option maxHeartbeats 900000

/-- Both secret inequalities follow from the recorded public bytes. -/
theorem withdrawal (lib : Contracts pinned)
    (hterm : TerminalF5W24Spec stmt (terminal statement))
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
    (rep : ReplayAt alg stmt () (replayCall lib)) :
    ∃ res, prove_f5w24_attempt alg stmt (trace recovered) (lo lib) (hi lib) () master = .ok res ∧
      (res = .Err .Rejected ∨ res = .Err .Transcript ∨
       ∃ proof ranks, res = .Ok (proof,ranks) ∧ layout proof) := by
  exact attempt_layout lib hterm nonce_ne leaf_ne mat pr run ms cnt seq d h1 h2 a reached permD rows sums rep

/-- The concrete compose/Prover.lean interface quantifies over the original
withdrawal premises, so the two superfluous proofs are discarded here. -/
theorem ProverRefinesModel5 : V2.Compose.ProverRefinesModel5 := by
  refine ⟨@prove_f5w24_attempt_refines_wire_of_valid,?_,driver_stop⟩
  unfold V2.Compose.Fixture.WithdrawalRefinement
  intro lib ht _ _
  exact withdrawal lib ht

theorem first_attempt (lib : Pinned) :
    attempt stmt (trace recovered) master (lo lib.toContracts) (hi lib.toContracts) 0#u8 =
      prove_f5w24_attempt alg stmt (trace recovered) (lo lib.toContracts) (hi lib.toContracts) () master := by
  unfold attempt
  rw [show seedAt master 0#u8 = Result.ok master by simp [seedAt],bind_ok,host_eq lib]
  rfl

/-- Return the actual proof, ranks and attempt number from the host driver
when the first attempt succeeds. Later attempts need no termination premise. -/
theorem driver_success (lib : Pinned) {proof ranks}
    (success : prove_f5w24_attempt alg stmt (trace recovered)
        (lo lib.toContracts) (hi lib.toContracts) () master = .ok (.Ok (proof,ranks))) :
    prove_f5w24_with_master_seed stmt (trace recovered) .S2 master =
      .ok (.Ok (proof,ranks,0#u8)) := by
  have tbl := (tables lib.rev32_eq).choose_spec.choose_spec
  rw [driver_eq _ (lo lib.toContracts) (hi lib.toContracts) tbl.1 tbl.2.1]
  unfold prove_f5w24_with_master_seed_loop
  rw [loop,body_eq _ _ _ _ _ _ (by decide),first_attempt lib,success,step,bind_ok,bind_ok]

#print axioms withdrawal
#print axioms ProverRefinesModel5
#print axioms first_attempt
#print axioms driver_success
end
end V2.Prover8
