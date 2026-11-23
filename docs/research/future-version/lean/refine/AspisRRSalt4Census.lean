import AspisRRSalt4Code
import AspisRR196_191Run

/-! RR-SALT round 4, item 3 (a counterexample to the transport as worded).

The brief asks to transport the remaining events from `genR2` to the model's `genN` "by oracle
relabelling". A relabelling of oracle addresses (a bijection of the address space applied to the
oracle) carries a run to a run with the same log length and the same origin list. The two games
do not have the same origin list: for every campaign, `genN`'s game has exactly `n * 262145`
sampler-origin entries (round 191, `sampler_count_game`), while the game of `genR2` has at least
`n * 786433` (`sampler_count_R2`: every call reads three families of one attempt at least, and
`262144` leaves per family, plus the tail read). So for `n >= 1` NO relabelling of the oracle maps
the real run to the model's `genN`; the two experiments are different programs, not two
presentations of one program.

`census_gap` is the exact inequality. The corrected form of the transport (carried out in rounds
193 to 196 for `genN`, not yet for `genR2`) is the first-danger argument on `genR2` itself: the
events are bounded on `genR2`'s own log, with the lazy oracle pre-sampled at the real addresses of
the `8 n` seeds, and the multipliers are read off the real address structure (attempts per call
`8`, families `3`, leaves `262144`). -/
set_option autoImplicit false
noncomputable section
namespace AspisRR.RoundSalt4
open FS FS2 AspisV8PairedCommitment AspisR1
open AspisV8R19.DuplexFrames AspisV8R19.SourceDuplexStep
open AspisV8R19.MemoizedProgramLaw AspisV8R19.OracleProgramOps
open AspisV8R19.OracleResampling AspisRR.Repaired AspisRR.Operational AspisRR.VisitTrace
open PVSim.Round23 PVSim.Round23.Provenance
open OraclePortStoredExperimentC4
open AspisRR.Round196
open AspisRR.RoundSalt3
attribute [local instance] Classical.propDecidable

theorem census_gap {n : Nat} (hn : 1 ≤ n) (P : PubData) (acc : AccFn) (tape : RTape)
    (tapeN : Nat → State) (C : CampN n) (H : Bytes → State) :
    ((run H (VisitTrace.game (sampleN tapeN) (callCodeN tapeN) Round155.tape Round155.tape
        (C.toAdv 0) 0 [] [] 0 Round168.Fixed.initial)).2.2.1.filter
          (fun o => o = VisitTrace.Origin.sampler)).length <
      ((run H (VisitTrace.game (sampleR P acc tape) (callCodeR2 P acc tape)
        Round155.tape Round155.tape (C.toAdv 0) 0 [] [] 0 Round168.Fixed.initial)).2.2.1.filter
          (fun o => o = VisitTrace.Origin.sampler)).length := by
  rw [sampler_count_game tapeN H C 0 0 [] [] 0 Round168.Fixed.initial]
  have := (sampler_count_R2 P acc tape H C).1
  omega

#print axioms census_gap
end AspisRR.RoundSalt4
end
