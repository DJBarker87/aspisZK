import I3CopyLinkTable
import I3ResultValue
noncomputable section
namespace I3
open Aeneas Aeneas.Std Result ProverAspis PVQM31 Polynomial
open AspisV8R15.ExactTowerBase

structure CopyPolyState where
  pv : Nat → Polynomial QM31Exact
  pw : Nat → Polynomial QM31Exact
  cv : Nat → Polynomial QM31Exact
  cw : Nat → Polynomial QM31Exact

def zeroCopyPolyState : CopyPolyState := ⟨fun _ => 0,fun _ => 0,fun _ => 0,fun _ => 0⟩

def copyStepPolynomial (high low pattern : Nat → Polynomial QM31Exact) (link : CopyLink)
    (weight : QM31Exact) (state : CopyPolyState) : CopyPolyState :=
  let producer := rowSelectorPolynomial high low (core.convert.num.FromUsizeU16.from link.producer.row)
  let consumer := rowSelectorPolynomial high low (core.convert.num.FromUsizeU16.from link.consumer.row)
  let ppattern := pattern (core.convert.num.FromUsizeU8.from link.producer.pattern).val
  let cpattern := pattern (core.convert.num.FromUsizeU8.from link.consumer.pattern).val
  let pslot := (core.convert.num.FromUsizeU8.from link.producer.slot).val
  let cslot := (core.convert.num.FromUsizeU8.from link.consumer.slot).val
  { pv := fun j => if j<2 then endpointValuePolynomial state.pv producer ppattern (baseToQ (absM31 link.tag)) pslot j else 0
    pw := fun j => if j<2 then endpointWeightPolynomial state.pw producer weight pslot j else 0
    cv := fun j => if j<2 then endpointValuePolynomial state.cv consumer cpattern (baseToQ (absM31 link.tag)) cslot j else 0
    cw := fun j => if j<2 then endpointWeightPolynomial state.cw consumer weight cslot j else 0 }

def CopyPolyDegree (state : CopyPolyState) : Prop :=
  (∀ j, (state.pv j).natDegree≤2) ∧ (∀ j, (state.pw j).natDegree≤1) ∧
  (∀ j, (state.cv j).natDegree≤2) ∧ (∀ j, (state.cw j).natDegree≤1)

theorem copyStepPolynomial_degree (high low pattern : Nat → Polynomial QM31Exact) (link : CopyLink)
    (weight : QM31Exact) (state : CopyPolyState) (hs : CopyPolyDegree state)
    (hrows : ∀ row, (rowSelectorPolynomial high low row).natDegree≤1)
    (hp : ∀ i, (pattern i).natDegree≤1) : CopyPolyDegree (copyStepPolynomial high low pattern link weight state) := by
  obtain ⟨hpv,hpw,hcv,hcw⟩ := hs
  dsimp only [CopyPolyDegree,copyStepPolynomial]
  refine ⟨?_,?_,?_,?_⟩
  · intro j
    split_ifs
    · exact endpointValuePolynomial_degree state.pv _ _ _ _ j hpv (hrows _) (hp _)
    · simp
  · intro j
    split_ifs
    · exact endpointWeightPolynomial_degree state.pw _ _ _ j hpw (hrows _)
    · simp
  · intro j
    split_ifs
    · exact endpointValuePolynomial_degree state.cv _ _ _ _ j hcv (hrows _) (hp _)
    · simp
  · intro j
    split_ifs
    · exact endpointWeightPolynomial_degree state.cw _ _ _ j hcw (hrows _)
    · simp

#print axioms copyStepPolynomial_degree
end I3
