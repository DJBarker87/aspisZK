import Events9
import Reached9

namespace V2.Prover9
open Aeneas Aeneas.Std AspisV2Prover V2.Sound V2.Sound.IOP
open V2.Prover7 V2.Prover7.Withdrawal V2.Prover8.Witness
open V2.ProverRefine2 V2.ProverRefine3 V2.ProverRefine4 V2.ProverRefine5
open V2.ZK3.Campaign.Seeded.Online hiding body
open aspis_core.field.decic f5w24_prover
open scoped Classical V2.Sound.Concrete
noncomputable section
set_option maxRecDepth 4096
set_option maxHeartbeats 1200000

theorem consistent_log :
    ∃ O, Answers O ∧ Events.Contains O ∧
      AllAt O (referenceAt O) (fun p => .ok (O (keyBytes p))) (@V2.Prover8.runAny) :=
  ⟨Events.combined,Events.initial,Events.contains,reference_ok _⟩

/-- All remaining execution premises on one explicitly specified oracle. -/
theorem recorded (lib : PinnedAt Events.combined) (counts : Fill.Counts) {r : ReplayIn}
    (reached : @replayCall Events.tape lib = Result.ok (.Ok r))
    (pre : bytes r.buf.val = body) (ord : Ordered r.queries) (can : Canonical r)
    {rel query : Decic} (arith : @Arithmetic Events.tape r rel query)
    (six : @rounds Events.tape r rel query = cert) :
    V2.Compose.ProverRefinesModel5 ∧ bytes proofVec.val = Wire.encode log 0 ∧
      ∃ ranks, @trial Events.tape lib = .ok (.Ok (proofVec,ranks)) ∧
        prove_f5w24_with_master_seed stmt (trace recovered) .S2 master =
          .ok (.Ok (proofVec,ranks,0#u8)) :=
  @withdrawal Events.tape lib counts r reached pre ord can rel query arith six

variable [t : Tape]

/-- The Compose issuance predicate fixes the mathematical hash to sha256Real. -/
theorem issued (lib : PinnedAt Tape.O) (counts : Fill.Counts)
    {r : ReplayIn} (reached : replayCall lib = Result.ok (.Ok r))
    (pre : bytes r.buf.val = body) (ord : Ordered r.queries) (can : Canonical r)
    {rel query : Decic} (arith : Arithmetic r rel query)
    (six : rounds r rel query = cert)
    (rows : ∀ a, sumCall lib = .ok (.Ok a) → ∀ i j,
      Payment.Pin3.rows statement (copyCoins (wideOf a)) (fromCols a.cols) i j = 0)
    (sums : ∀ a, sumCall lib = .ok (.Ok a) → ∀ j, Payment.Pin3.sums (fromCols a.cols) j = 0)
    (real : Tape.O = sha256Real) :
    V2.Compose.Fixture.Issued proofVec := by
  obtain ⟨_,_,ranks,ok,_⟩ := withdrawal lib counts reached pre ord can arith six
  obtain ⟨a,atSum⟩ := sum_reached lib reached
  have permD : permuted a.dc a.cols.d := by
    obtain ⟨u,_,eq,_,_,hp,_,_⟩ := first_tree lib counts
    rw [sumCall,eq,continueAt_ok] at atSum
    obtain ⟨ed,ec,_⟩ := preserved _ _ u a _ _ atSum
    rw [ed,ec]; exact hp
  have rep : ReplayAt alg stmt () (replayCall lib) := by
    rw [reached]
    exact ⟨rel,query,replay lib pre ord arith⟩
  obtain ⟨mat,run⟩ := Fill.material (Fill.geometry_of_counts counts)
  obtain ⟨ms,seq⟩ := noise_draws
  obtain ⟨d,h1,h2⟩ := column_draws
  have hn := nonce_ne
  have hl := leaf_ne
  let pr := Fill.reserve true
  have erows := rows a atSum
  have esums := sums a atSum
  cases t with
  | mk O answers =>
    change O = sha256Real at real
    subst O
    exact ⟨(pinned_iff.mp lib).toContracts,V2.Prover8.Term.withdrawal_terminal,hn,hl,
      mat,pr,run,ms,8246,seq,d,h1,h2,a,atSum,permD,erows,esums,rep,ranks,ok⟩

#print axioms consistent_log
#print axioms recorded
#print axioms issued
end
end V2.Prover9
