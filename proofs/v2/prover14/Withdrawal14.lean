import Interior14
import Exact14

namespace V2.Prover14
open Aeneas Aeneas.Std AspisV2Prover V2.Sound V2.Sound.IOP
open V2.Prover9 hiding recorded
open V2.Prover10 V2.Prover11 V2.Prover7 V2.Prover8.Witness V2.Compose
open V2.Prover7.Withdrawal (stmt recovered statement master)
open V2.ProverRefine2 V2.ProverRefine3 V2.ProverRefine4
open V2.ZK3.Campaign.Seeded.Online hiding body
open V2.Prover12 aspis_core.field.decic f5w24_prover f5w24_one_tx alloc.vec
open scoped Classical V2.Sound.Concrete
noncomputable section
set_option maxRecDepth 4096
set_option maxHeartbeats 1400000
attribute [local irreducible] log proofVec body cert sha256Real Prover9.replayCall Prover9.sumCall
  AtSum V2.Prover12.recorded Opening.batch

abbrev actual := real interior

theorem agreed : Agrees Inputs Events.combined sha256Real :=
  Seeds.needed_domain.mpr interior

theorem narrow_eq : Seeds.narrow = sha256Real :=
  Seeds.exact_draws.mpr interior

open V2.ProverRefine5 aspis_core.field.quintic in
theorem to_sampling (libs : Pinned11) :
    ∃ out : CommitHelpersOut,
      out.sem_bytes9.val.length = 5619 ∧ out.r27_rec.val.length = 2405 ∧
      ((f5w24_verify.sample_ood_f_simul Opening.realHash out.state8 (alloc.vec.Vec.deref out.r27_rec) () =
        Result.ok none ∧ @trial actual (old libs) = .ok (.Err .Rejected)) ∨
      ∃ v : OpeningIn,
        f5w24_verify.sample_ood_f_simul Opening.realHash out.state8 (alloc.vec.Vec.deref out.r27_rec) () =
          Result.ok (some (Array.make 3#usize [v.z0,v.z1,v.z2],v.state)) ∧
        @openingCall actual (old libs) = .ok (.Ok v) ∧ v.sem.val.length = 8024 ∧
        bytes v.sem.val = bytes out.sem_bytes9.val ++ bytes out.r27_rec.val ∧
        (∀ i : Fin 10, CanonF (v.alpha.val[i.val]'(by rw [v.alpha.property]; exact i.isLt))) ∧
        (∃ a b c : F, OnCircleF a v.z0 ∧ OnCircleF b v.z1 ∧ OnCircleF c v.z2)) :=
  @V2.Prover12.sumcheck actual libs

theorem execution (lib : Pinned11) :
    (∃ a ms, @Prover9.sumCall actual (old lib) = .ok (.Ok a) ∧ AtSum a ms ∧
      (∀ i j, Payment.Pin3.rows statement (copyCoins (wideOf a)) (fromCols a.cols) i j = 0) ∧
      (∀ j, Payment.Pin3.sums (fromCols a.cols) j = 0)) ∧
    ((∃ r, @Prover9.replayCall actual (old lib) = .ok (.Ok r)) ∨
      ∃ e, (e = .Rejected ∨ e = .Transcript) ∧
        @Prover9.replayCall actual (old lib) = .ok (.Err e) ∧
        @trial actual (old lib) = .ok (.Err e)) := by
  obtain ⟨a,ms,run,_,h⟩ := @through_helpers actual lib
  exact ⟨⟨a,ms,run,h,(rows_iff h).mpr all_lanes,helper_sums h⟩,@outcomes actual lib⟩

theorem prepared (lib : Pinned11) : @Poly.Prepared actual Opening.batch :=
  prefix_checked lib interior

theorem verifier_replay (lib : Pinned11) :
    ∃ rel query, VerifierReplaySpec Opening.realHash stmt () (Vec.deref recorded.buf)
        recorded.alpha recorded.z recorded.kappa recorded.rho recorded.pair recorded.queries
        recorded.state rel query ∧
      @Prover9.rounds actual recorded rel query = cert := by
  obtain ⟨r,q,h,six⟩ := numbers lib interior
  exact ⟨r,q,@Prover9.replay actual (old lib) recorded pre ord r q h,six⟩

theorem certificate (lib : Pinned11) :
    build_certificate_and_hints_f5 Opening.realHash stmt (Vec.deref recorded.buf) () =
      Result.ok (.Ok proofVec) ∧ bytes proofVec.val = Wire.encode log 0 :=
  ⟨finish_recorded lib interior,zero_tail.1⟩

theorem issuance_of_replay (lib : Pinned11)
    (reached : @Prover9.replayCall actual (old lib) = .ok (.Ok recorded)) :
    ProverRefinesModel5 ∧ Fixture.Issued proofVec ∧ V2.Prover7.Withdrawal.layout proofVec ∧
      bytes proofVec.val = Wire.encode log 0 ∧
      ∃ ranks, @trial actual (old lib) = .ok (.Ok (proofVec,ranks)) ∧
        prove_f5w24_with_master_seed stmt (trace recovered) .S2 master =
          .ok (.Ok (proofVec,ranks,0#u8)) := by
  obtain ⟨ref,issued,wire,run⟩ := real_issuance lib interior reached Opening.batch
    (prepared lib) coefficients.1 coefficients.2
  exact ⟨ref,issued,Fixture.issued_layout ref.withdrawal issued,wire,run⟩

theorem attempt_iff (lib : Pinned11) :
    (∃ ranks, @trial actual (old lib) = .ok (.Ok (proofVec,ranks))) ↔
    ∃ r, @Prover9.replayCall actual (old lib) = .ok (.Ok r) ∧ bytes r.buf.val = body :=
  Back.prefix_iff lib interior

theorem issuance_iff (lib : Pinned11) :
    Fixture.Issued proofVec ↔ @Prover9.replayCall actual (old lib) = .ok (.Ok recorded) :=
  Back.iff_recorded lib interior

#print axioms agreed
#print axioms narrow_eq
#print axioms to_sampling
#print axioms attempt_iff
#print axioms issuance_iff
#print axioms execution
#print axioms prepared
#print axioms verifier_replay
#print axioms certificate
#print axioms issuance_of_replay
#print axioms V2.Compose.prover_checked
end
end V2.Prover14
