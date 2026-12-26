import Sums11
import Six11

namespace V2.Prover11
open Aeneas Aeneas.Std AspisV2Prover V2.Sound V2.Sound.IOP
open V2.Prover9 V2.Prover10 V2.Prover7 V2.Prover8.Witness V2.Compose
open V2.Prover7.Withdrawal (stmt recovered statement master)
open V2.ProverRefine2 V2.ProverRefine3 V2.ProverRefine4
open V2.ZK3.Campaign.Seeded.Online hiding body
open aspis_core.field.decic f5w24_prover
open scoped Classical V2.Sound.Concrete
noncomputable section
set_option maxRecDepth 4096
set_option maxHeartbeats 900000
attribute [local irreducible] log proofVec body cert Events.combined sha256Real
  Prover9.replayCall Prover9.sumCall Lanes AtSum

theorem simultaneous :
    Answers corrected ∧ Events.Contains corrected ∧ Frames.Reads Frames.fixture corrected ∧
    AllAt11 corrected (referenceAt corrected) (fun p => .ok (corrected (keyBytes p)))
      (@V2.Prover8.runAny) (@sort) (@dedup) :=
  ⟨repaired.1,repaired.2,corrected_reads,reference_ok corrected⟩

theorem prefix_result (lib : PinnedAt11 corrected) :
    ProverRefinesModel5 ∧ bytes proofVec.val = Wire.encode log 0 ∧
    ∃ a ms, @Prover9.sumCall tape (old lib) = .ok (.Ok a) ∧ AtSum a ms ∧
      (∀ j, Payment.Pin3.sums (fromCols a.cols) j = 0) ∧
      ((∀ i j, Payment.Pin3.rows statement (copyCoins (wideOf a)) (fromCols a.cols) i j = 0) ↔
        Lanes) := by
  obtain ⟨a,ms,run,_,h⟩ := corrected_sum lib
  exact ⟨prover_checked,zero_tail.1,a,ms,run,h,helper_sums h,rows_iff h⟩

variable {t : Tape}

theorem at_sum (lib : PinnedAt11 t.O) {a : SumIn}
    (run : @Prover9.sumCall t (old lib) = .ok (.Ok a)) : ∃ ms, AtSum a ms := by
  obtain ⟨b,ms,step,_,h⟩ := @through_helpers t lib
  rw [run,Result.ok.injEq] at step
  cases step
  exact ⟨ms,h⟩

theorem six (h : Frames.Reads Frames.fixture t.O) {r : ReplayIn} {rel query : Decic}
    (hs : r.state = Frames.fixture.state 0)
    (hc : decicBytes rel ++ decicBytes query = Frames.fixture.claims)
    (hw : Arith.Matches r) : @rounds t r rel query = cert :=
  (Frames.six_iff h r rel query hs hc).mpr (Arith.coefficients_ok hw)

theorem withdrawal (lib : PinnedAt11 corrected) {r : ReplayIn}
    (reached : @Prover9.replayCall tape (old lib) = .ok (.Ok r))
    (pre : bytes r.buf.val = body) (ord : Ordered r.queries) (can : Canonical r)
    {rel query : Decic} (arith : @Arithmetic tape r rel query)
    (hs : r.state = Frames.fixture.state 0)
    (hc : decicBytes rel ++ decicBytes query = Frames.fixture.claims)
    (hw : Arith.Matches r) :
    ProverRefinesModel5 ∧ bytes proofVec.val = Wire.encode log 0 ∧
      ∃ ranks, @trial tape (old lib) = .ok (.Ok (proofVec,ranks)) ∧
        prove_f5w24_with_master_seed stmt (trace recovered) .S2 master =
          .ok (.Ok (proofVec,ranks,0#u8)) :=
  @Prover9.withdrawal tape (old lib) (counts lib) r reached pre ord can rel query arith
    (six (t := tape) corrected_reads hs hc hw)

/-- The Compose issuance predicate fixes SHA-256. This version needs the
initial answer equations only. All execution premises refer to the real host. -/
theorem compose (lib : Pinned11) (initial : Answers sha256Real) (lanes : Lanes)
    {r : ReplayIn} (reached : @Prover9.replayCall ⟨sha256Real,initial⟩ (old lib) = .ok (.Ok r))
    (pre : bytes r.buf.val = body) (ord : Ordered r.queries) (can : Canonical r)
    {rel query : Decic} (arith : @Arithmetic ⟨sha256Real,initial⟩ r rel query)
    (hs : r.state = Frames.fixture.state 0)
    (hc : decicBytes rel ++ decicBytes query = Frames.fixture.claims)
    (hw : Arith.Matches r) :
    ProverRefinesModel5 ∧ Fixture.Issued proofVec ∧ bytes proofVec.val = Wire.encode log 0 ∧
      ∃ ranks, prove_f5w24_with_master_seed stmt (trace recovered) .S2 master =
        .ok (.Ok (proofVec,ranks,0#u8)) := by
  let real : Tape := ⟨sha256Real,initial⟩
  have endEq := six (t := real) real_reads hs hc hw
  obtain ⟨hp,enc,k,_,ok⟩ := @Prover9.withdrawal real (old lib) (counts lib) r
    reached pre ord can rel query arith endEq
  refine ⟨hp,?_,enc,k,ok⟩
  refine @Prover9.issued real (old lib) (counts lib) r reached pre ord can rel query
    arith endEq ?_ ?_ rfl
  · intro a run
    obtain ⟨ms,h⟩ := at_sum (t := real) lib run
    exact (rows_iff h).mpr lanes
  · intro a run
    obtain ⟨ms,h⟩ := at_sum (t := real) lib run
    exact helper_sums h

#print axioms simultaneous
#print axioms prefix_result
#print axioms at_sum
#print axioms six
#print axioms withdrawal
#print axioms compose
end
end V2.Prover11
