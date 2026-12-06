import I3InitialVariant
import I3HighRangesModel
import I3InitialLaneModel
import I3AbsorptionModel
import I3ArrayPolynomialUpdate
noncomputable section
namespace I3
open Aeneas Aeneas.Std Result ProverAspis PVQM31 Polynomial
open AspisV8R15.ExactTowerBase
set_option backward.isDefEq.respectTransparency false

def semanticSchedulePolynomial (variant : SemanticVariant) (high low opening : Nat → Polynomial QM31Exact) :
    (Nat → Polynomial QM31Exact) × (Nat → Polynomial QM31Exact) :=
  let p_nodes := highRangePolynomial high 4 21+highRangePolynomial high 33 24
  let p_q := high 0
  let p_q1 := high 1
  let p_q2 := p_q+p_q1
  let p_q3 := high 25
  let p_q4 := p_q2+p_q3
  let p_q5 := high 30
  let p_first_common := p_q4+p_q5
  let p_q6 := high 27
  let p_q7 := high 28
  let p_q8 := high 29
  let p_transfer_first := initialVariantPolynomial variant p_q6 p_q7 p_q8 0
  let p_fixed := initialVariantPolynomial variant p_q6 p_q7 p_q8 1
  let p_private_chunk_eight := initialVariantPolynomial variant p_q6 p_q7 p_q8 2
  let p_private_chunk_two := initialVariantPolynomial variant p_q6 p_q7 p_q8 3
  let p_q9 := low 0
  let p_q10 := p_first_common+p_transfer_first
  let p_q11 := p_q10+p_fixed
  let p_full_initial_selector := p_q9*p_q11
  let p_rate_initial_selector := p_q9*p_nodes
  let p_q12 := p_full_initial_selector+p_rate_initial_selector
  let p_initial := initialLanePolynomial p_q12 p_full_initial_selector opening
  let p_q13 := p_q1+p_q5
  let p_note_first := p_q13+p_transfer_first
  let p_q14 := p_q*C (baseToQ (absM31 aspis_statement.spend.DOMAIN_OWNER_KEY))
  let p_q15 := p_note_first*C (baseToQ (absM31 aspis_statement.spend.DOMAIN_NOTE))
  let p_q16 := p_q14+p_q15
  let p_q17 := p_q3*C (baseToQ (absM31 aspis_statement.spend.DOMAIN_NULLIFIER))
  let p_domain := p_q16+p_q17
  let p_q18 := p_q*C (baseToQ (absM31 8#u32))
  let p_q19 := p_note_first*C (baseToQ (absM31 18#u32))
  let p_q20 := p_q18+p_q19
  let p_q21 := p_q3*C (baseToQ (absM31 16#u32))
  let p_length := p_q20+p_q21
  let p_q22 := p_initial 8
  let p_q23 := p_q9*p_domain
  let p_q24 := p_q22-p_q23
  let p_initial1 := updatePolynomial p_initial 8 p_q24
  let p_q25 := p_initial1 9
  let p_q26 := p_q9*p_length
  let p_q27 := p_q25-p_q26
  let p_initial2 := updatePolynomial p_initial1 9 p_q27
  let p_q28 := p_q+p_q1
  let p_q29 := high 2
  let p_q30 := p_q28+p_q29
  let p_q31 := p_q30+p_q3
  let p_q32 := high 26
  let p_q33 := p_q31+p_q32
  let p_q34 := p_q33+p_q5
  let p_q35 := high 31
  let p_chunk_eight := p_q34+p_q35
  let p_q36 := high 3
  let p_q37 := high 32
  let p_chunk_two := p_q36+p_q37
  let p_chunk_eight1 := p_chunk_eight+p_private_chunk_eight
  let p_chunk_two1 := p_chunk_two+p_private_chunk_two
  let p_q38 := low 12
  let p_absorption := absorptionLanePolynomial p_q38 p_fixed p_chunk_two1 p_chunk_eight1 p_nodes opening
  (p_initial2,p_absorption)

end I3
