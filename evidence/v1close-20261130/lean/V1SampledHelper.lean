import V1FieldCard
import ComposeCheckZeroSampler
import ComposeCheckZeroSparse

noncomputable section
open Classical
open scoped BigOperators
namespace V1Close
open PTOP PTOP.ProtocolRecords PTOP.EarlyRows PTOP.LinkModel
open PTOP.ComposeArithmetic18P PTOP.ComposeArithmetic22P PTOP.ComposeArithmetic23P
open PTOP.ComposeCheckZero
open PVSim PVSim.Causal
open AspisV8R19.SourceDuplexStep
set_option autoImplicit false
set_option maxHeartbeats 200000
set_option maxRecDepth 2048

#check PTOP.ComposeCheckZero.sample_challengeState
#eval (IO.getStdout >>= fun out => out.flush)
attribute [local irreducible] helperClear23 canonicalRep22 challengeState

/-- A clear helper input is reachable by actual 32-byte squeeze answers.
This discharges existence, rather than assuming a successful helper test. -/
theorem helper_clear_answers {F : Type} [Field F] [Fintype F]
    (base : Subfield F) (words : CanonicalWords18 base) (tower : TowerBasis base)
    (pre : Columns F 10) (index : Nat) (variant : R0P.Variant) :
    ∃ lambda chi : State,
      helperClear23 pre index variant
        (canonicalRep22 base words tower (Semantic.sample lambda))
        (canonicalRep22 base words tower (Semantic.sample chi)) := by
  obtain ⟨chi,hchi,_⟩ := helper_common_clear pre pre index variant 0
    (canonical_field_large base words tower)
  let rep := canonicalRep22 base words tower
  refine ⟨challengeState (rep.symm 0) 0, challengeState (rep.symm chi) 0, ?_⟩
  change helperClear23 pre index variant
    (rep (Semantic.sample (challengeState (rep.symm 0) 0)))
    (rep (Semantic.sample (challengeState (rep.symm chi) 0)))
  rw [sample_challengeState,sample_challengeState,rep.apply_symm_apply,rep.apply_symm_apply]
  exact hchi

#print axioms helper_clear_answers
end V1Close
