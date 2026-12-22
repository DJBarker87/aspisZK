import Domain12
import Opening12
import Padded12

namespace V2.Prover12
open Aeneas Aeneas.Std AspisV2Prover V2.Sound V2.Sound.IOP
open V2.Prover9 V2.Prover10 V2.Prover11 V2.Prover7 V2.Prover8.Witness V2.Compose
open V2.Prover7.Withdrawal (stmt recovered statement master)
open V2.ProverRefine2 V2.ProverRefine3 V2.ProverRefine4
open V2.ZK3.Campaign.Seeded.Online hiding body
open aspis_core.field.decic f5w24_prover f5w24_one_tx
open scoped Classical V2.Sound.Concrete
noncomputable section
set_option maxRecDepth 4096
set_option maxHeartbeats 900000
attribute [local irreducible] log proofVec body cert Events.combined sha256Real
  Prover9.replayCall Prover9.sumCall AtSum recorded

theorem refinement : ProverRefinesModel5 ∧ bytes proofVec.val = Wire.encode log 0 :=
  ⟨prover_checked,zero_tail.1⟩

theorem corrected_execution (lib : PinnedAt11 corrected) :
    (∃ a ms, @Prover9.sumCall tape (old lib) = .ok (.Ok a) ∧ AtSum a ms ∧
      (∀ i j, Payment.Pin3.rows statement (copyCoins (wideOf a)) (fromCols a.cols) i j = 0) ∧
      (∀ j, Payment.Pin3.sums (fromCols a.cols) j = 0)) ∧
    ((∃ r, @Prover9.replayCall tape (old lib) = .ok (.Ok r)) ∨
      ∃ e, (e = .Rejected ∨ e = .Transcript) ∧
        @Prover9.replayCall tape (old lib) = .ok (.Err e) ∧
        @trial tape (old lib) = .ok (.Err e)) := by
  obtain ⟨a,ms,run,_,h⟩ := corrected_sum lib
  exact ⟨⟨a,ms,run,h,(rows_iff h).mpr all_lanes,helper_sums h⟩,@outcomes tape lib⟩

abbrev real (h : Seeds.Interior) : Tape :=
  ⟨sha256Real,Seeds.initial_iff_interior.mpr h⟩

theorem real_certificate (h : Seeds.Interior) (g : Array Decic 30#usize)
    (hp : @Poly.Prepared (real h) g)
    (joint : joint_base_g openings9 g Poly.proj.circle = .ok (.Ok Poly.merged))
    (halves : Poly.Halves) :
    ∃ rel query, @Arithmetic (real h) recorded rel query ∧
      @Prover9.rounds (real h) recorded rel query = cert := by
  obtain ⟨rel,q,ar,hc⟩ := @padded_rounds (real h) recorded can (@Poly.through (real h) g hp joint halves)
  have st : recorded.state = Frames.fixture.state 0 := by unfold recorded; rfl
  exact ⟨rel,q,ar,six (t := real h) real_reads st hc weights_ok⟩

theorem real_issuance (lib : Pinned11) (h : Seeds.Interior)
    (reached : @Prover9.replayCall (real h) (old lib) = .ok (.Ok recorded))
    (g : Array Decic 30#usize) (hp : @Poly.Prepared (real h) g)
    (joint : joint_base_g openings9 g Poly.proj.circle = .ok (.Ok Poly.merged))
    (halves : Poly.Halves) :
    ProverRefinesModel5 ∧ Fixture.Issued proofVec ∧ bytes proofVec.val = Wire.encode log 0 ∧
      ∃ ranks, @trial (real h) (old lib) = .ok (.Ok (proofVec,ranks)) ∧
        prove_f5w24_with_master_seed stmt (trace recovered) .S2 master =
          .ok (.Ok (proofVec,ranks,0#u8)) := by
  obtain ⟨rel,q,ar,hs⟩ := real_certificate h g hp joint halves
  obtain ⟨ref,enc,run⟩ := @Prover9.withdrawal (real h) (old lib) (counts lib) recorded
    reached pre ord can rel q ar hs
  refine ⟨ref,?_,enc,run⟩
  refine @Prover9.issued (real h) (old lib) (counts lib) recorded reached pre ord can rel q ar hs ?_ ?_ rfl
  · intro a run
    obtain ⟨ms,hx⟩ := at_sum (t := real h) lib run
    exact (rows_iff hx).mpr all_lanes
  · intro a run
    obtain ⟨ms,hx⟩ := at_sum (t := real h) lib run
    exact helper_sums hx

theorem corrected_issuance (lib : Pinned11) (h : Seeds.Interior)
    (events : Events.Contains sha256Real)
    (reached : @Prover9.replayCall tape (old (corrected_contracts lib
      ((selected_exact _).mp ⟨Seeds.initial_iff_interior.mpr h,events⟩))) = .ok (.Ok recorded))
    (g : Array Decic 30#usize) (hp : @Poly.Prepared tape g)
    (joint : joint_base_g openings9 g Poly.proj.circle = .ok (.Ok Poly.merged))
    (halves : Poly.Halves) :
    ProverRefinesModel5 ∧ Fixture.Issued proofVec ∧ bytes proofVec.val = Wire.encode log 0 ∧
      ∃ ranks, prove_f5w24_with_master_seed stmt (trace recovered) .S2 master =
        .ok (.Ok (proofVec,ranks,0#u8)) := by
  have agree := (selected_exact _).mp ⟨Seeds.initial_iff_interior.mpr h,events⟩
  obtain ⟨ref,iss,enc,r,_,ok⟩ := recorded_issuance lib agree all_lanes reached pre ord can
    (@Poly.through tape g hp joint halves) (by unfold recorded; rfl) weights_ok
  exact ⟨ref,iss,enc,r,ok⟩

abbrev minimal : Tape := ⟨Seeds.narrow,Seeds.answers⟩

theorem minimal_execution (lib : PinnedAt11 Seeds.narrow) :
    (∃ r, @Prover9.replayCall minimal (old lib) = .ok (.Ok r)) ∨
    ∃ e, (e = .Rejected ∨ e = .Transcript) ∧
      @Prover9.replayCall minimal (old lib) = .ok (.Err e) ∧
      @trial minimal (old lib) = .ok (.Err e) :=
  @outcomes minimal lib

theorem minimal_certificate (g : Array Decic 30#usize) (hp : @Poly.Prepared minimal g)
    (joint : joint_base_g openings9 g Poly.proj.circle = .ok (.Ok Poly.merged))
    (halves : Poly.Halves) :
    ∃ rel query, @Arithmetic minimal recorded rel query ∧
      @Prover9.rounds minimal recorded rel query = cert := by
  obtain ⟨rel,q,ar,hc⟩ := @padded_rounds minimal recorded can (@Poly.through minimal g hp joint halves)
  have st : recorded.state = Frames.fixture.state 0 := by unfold recorded; rfl
  exact ⟨rel,q,ar,six (t := minimal) Seeds.frames st hc weights_ok⟩

theorem minimal_contracts (lib : Pinned11) (h : Seeds.Interior) : PinnedAt11 Seeds.narrow := by
  rw [Seeds.exact_draws.mpr h]
  exact lib

theorem minimal_issuance (lib : Pinned11) (h : Seeds.Interior)
    (reached : @Prover9.replayCall minimal (old (minimal_contracts lib h)) = .ok (.Ok recorded))
    (g : Array Decic 30#usize) (hp : @Poly.Prepared minimal g)
    (joint : joint_base_g openings9 g Poly.proj.circle = .ok (.Ok Poly.merged))
    (halves : Poly.Halves) :
    ProverRefinesModel5 ∧ Fixture.Issued proofVec ∧ bytes proofVec.val = Wire.encode log 0 ∧
      ∃ ranks, @trial minimal (old (minimal_contracts lib h)) = .ok (.Ok (proofVec,ranks)) ∧
        prove_f5w24_with_master_seed stmt (trace recovered) .S2 master =
          .ok (.Ok (proofVec,ranks,0#u8)) := by
  let c := minimal_contracts lib h
  obtain ⟨rel,q,ar,hs⟩ := minimal_certificate g hp joint halves
  obtain ⟨ref,enc,run⟩ := @Prover9.withdrawal minimal (old c) (counts c) recorded
    reached pre ord can rel q ar hs
  refine ⟨ref,?_,enc,run⟩
  refine @Prover9.issued minimal (old c) (counts c) recorded reached pre ord can rel q ar hs
    ?_ ?_ (Seeds.exact_draws.mpr h)
  · intro a run
    obtain ⟨ms,hx⟩ := at_sum (t := minimal) c run
    exact (rows_iff hx).mpr all_lanes
  · intro a run
    obtain ⟨ms,hx⟩ := at_sum (t := minimal) c run
    exact helper_sums hx

#print axioms minimal_execution
#print axioms minimal_certificate
#print axioms minimal_issuance
#print axioms refinement
#print axioms corrected_execution
#print axioms real_certificate
#print axioms real_issuance
#print axioms corrected_issuance
end
end V2.Prover12
