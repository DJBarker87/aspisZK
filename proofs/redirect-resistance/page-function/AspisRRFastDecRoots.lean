import AspisRRFastDecInterp
import RRFixedTapeRecovery
import GSRootCandidateContract

set_option autoImplicit false
namespace AspisRRFastDec.Roots

open CompPoly CompPoly.GuruswamiSudan Polynomial RRDenseCoeffVector
open AspisR1.RRConcreteState AspisR1.RRProgramRecoveryContracts
open AspisR1.CompPolyFactorMeanTools
open AspisV8R19.OracleResampling AspisV8PairedCommitment
open AspisR1
open AspisRRFastDec

variable {K : Type} [Field K] [BEq K] [LawfulBEq K] [DecidableEq K]

abbrev Candidates (Q : CBivariate K) (d : Nat) (cs : List (List K)) : Prop :=
  AspisWide.GSRootCandidateContract.Candidates (CBivariate.toPoly Q) d cs

def initial
    (interp : Array (K × K) → Option (CBivariate K)) (hok : InterpOK interp)
    (q t : Nat) (points : Array (K × K))
    (hs : points.size = 1048576) (hdist : DistinctXCoordinates points)
    (H : {i : Nat // i ∈ Finset.range (1025 * 112)} → Fin t → K × K) :
    Option (List (List K)) :=
  (interp points).pbind fun Q hr =>
    let hc := interp_state_contract interp hok points hs hdist Q hr
    (RRFixedTapeRecovery.recover 112 q t 1025 (GSConcreteInterpolation.initialState Q)
      hc.2.1 hc.2.2 H).1

theorem initial_eq_recovery
    (interp : Array (K × K) → Option (CBivariate K)) (hok : InterpOK interp)
    (q t : Nat) (points : Array (K × K))
    (hs : points.size = 1048576) (hdist : DistinctXCoordinates points)
    (Q : CBivariate K) (hr : interp points = some Q)
    (H : {i : Nat // i ∈ Finset.range (1025 * 112)} → Fin t → K × K) :
    initial interp hok q t points hs hdist H =
      (RRFixedTapeRecovery.recover 112 q t 1025 (GSConcreteInterpolation.initialState Q)
        (interp_state_contract interp hok points hs hdist Q hr).2.1
        (interp_state_contract interp hok points hs hdist Q hr).2.2 H).1 := by
  exact Option.pbind_some' (f := fun R hR =>
    (RRFixedTapeRecovery.recover 112 q t 1025 (GSConcreteInterpolation.initialState R)
      (interp_state_contract interp hok points hs hdist R hR).2.1
      (interp_state_contract interp hok points hs hdist R hR).2.2 H).1) hr

theorem initial_correct [Fintype K]
    (interp : Array (K × K) → Option (CBivariate K)) (hok : InterpOK interp)
    (q t : Nat) (points : Array (K × K))
    (hs : points.size = 1048576) (hdist : DistinctXCoordinates points)
    (hq : q = Fintype.card K)
    (H : {i : Nat // i ∈ Finset.range (1025 * 112)} → Fin t → K × K)
    (cs : List (List K)) (hout : initial interp hok q t points hs hdist H = some cs) :
    ∃ Q, interp points = some Q ∧ Candidates Q 1025 cs := by
  obtain ⟨Q, hr, hw⟩ := hok points hs hdist
  have hc := interp_state_contract interp hok points hs hdist Q hr
  have hres : (RRFixedTapeRecovery.recover 112 q t 1025
      (GSConcreteInterpolation.initialState Q) hc.2.1 hc.2.2 H).1 = some cs := by
    rw [← initial_eq_recovery interp hok q t points hs hdist Q hr H]
    exact hout
  have hcan := RRFixedTapeRecovery.recover_correct 112 q t 1025
    (GSConcreteInterpolation.initialState Q) hc.2.1 hc.2.2 hq H cs hres
  refine ⟨Q, hr, ?_⟩
  constructor
  · intro candidate hmem
    have he := congrArg (fun R : (K[X])[X] => R.eval (toPolynomial candidate)) hc.1
    exact he.symm.trans (hcan.1 candidate hmem)
  · intro f hf hbound
    have he := congrArg (fun R : (K[X])[X] => R.eval f) hc.1
    exact hcan.2 f (he.trans hf) hbound

noncomputable section
variable [Fintype K]

theorem initial_abort_le
    (interp : Array (K × K) → Option (CBivariate K)) (hok : InterpOK interp)
    (q t : Nat) (points : Array (K × K))
    (hs : points.size = 1048576) (hdist : DistinctXCoordinates points)
    (hq : q = Fintype.card K) (hodd : ringChar K ≠ 2) :
    mean (fun H : {i : Nat // i ∈ Finset.range (1025 * 112)} → Fin t → K × K =>
      abortIndicator (initial interp hok q t points hs hdist H)) ≤ (1025 : ℚ) * 112 * (1/2)^t := by
  obtain ⟨Q, hr, hw⟩ := hok points hs hdist
  have hc := interp_state_contract interp hok points hs hdist Q hr
  have hm := RRFixedTapeRecovery.recover_abort_le 112 q t 1025
    (GSConcreteInterpolation.initialState Q) hc.2.1 hc.2.2 hq hodd
  have he : (fun H : {i : Nat // i ∈ Finset.range (1025 * 112)} → Fin t → K × K =>
      abortIndicator (initial interp hok q t points hs hdist H)) =
      (fun H => abortIndicator (RRFixedTapeRecovery.recover 112 q t 1025
        (GSConcreteInterpolation.initialState Q) hc.2.1 hc.2.2 H).1) := by
    funext H
    exact congrArg abortIndicator (initial_eq_recovery interp hok q t points hs hdist Q hr H)
  rw [he]
  exact hm

#check @initial
#check @initial_eq_recovery
#check @initial_correct
#check @initial_abort_le

#print axioms initial
#print axioms initial_eq_recovery
#print axioms initial_correct
#print axioms initial_abort_le

end
end AspisRRFastDec.Roots
