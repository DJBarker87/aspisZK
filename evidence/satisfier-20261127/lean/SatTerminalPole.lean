import SatNativePole
import SatCubeCore
import SatSemanticData
import ValidJoin44h

noncomputable section
open scoped BigOperators
namespace PTOP.Satisfier.NativePole
open I3 Aeneas Aeneas.Std ProverAspis PVQM31 Polynomial
open AspisV8R15.ExactTowerBase
open PTOP.Satisfier PTOP.Satisfier.Payment PTOP.ComposeArithmetic22P
set_option autoImplicit false
set_option maxHeartbeats 600000
set_option maxRecDepth 4096
attribute [local irreducible] semanticPublic R0P.copyLinks

/-- The complete native composition as a polynomial in its late theta operand. -/
def thetaAt (sp : DigestPublic) (lambda : aspis_core.field.QM31) (chi : F)
    (claims point : Nat → Polynomial F) (x : F) : Polynomial F :=
  CubeCore.thetaPolynomial
    ((copyOraclePolynomial lambda chi (pointHighPolynomial point) (pointLowPolynomial point)
      (selectedOpeningPolynomial claims 0) (claims 26)
      sp.transition.live_snapshot.next_pair_index (copyVariantModel sp.variant)).eval x)
    (fun i => (semanticPackedPolynomial sp (pointHighPolynomial point) (pointLowPolynomial point)
      (selectedOpeningPolynomial claims 0) (selectedOpeningPolynomial claims 1)
      (selectedOpeningPolynomial claims 2)
      (publicDigestPolynomial sp (pointHighPolynomial point) (pointLowPolynomial point)
        (selectedOpeningPolynomial claims 0)) i).eval x)
    (fun i => (projectedPoseidonPolynomial (selectedOpeningPolynomial claims 0)
      (selectedOpeningPolynomial claims 1) (selectedOpeningPolynomial claims 2)
      (pointLowPolynomial point) (highRangePolynomial (pointHighPolynomial point) 0 57) i).eval x)

theorem thetaAt_eval (sp : DigestPublic) (lambda : aspis_core.field.QM31) (chi : F)
    (claims point : Nat → Polynomial F) (x t : F) :
    (thetaAt sp lambda chi claims point x).eval t =
      (completeCompositionPolynomial sp lambda chi t claims point).eval x := by
  unfold thetaAt
  rw [CubeCore.theta_eval]
  simp only [completeCompositionPolynomial,assembledCompositionPolynomial,compositionPolynomial,
    weightedFoldPolynomial_eval]

/-- Exact leading coefficient, with the actual native active selector retained. -/
theorem native_coefficient44 (claims point : Nat → Polynomial F) (x : F)
    (hp : ∀ i, i < 10 → (point i).eval x =
      if ((44 : Nat) / 2^(9-i)) % 2 = 0 then 0 else 1) :
    (thetaAt semanticPublic (emittedRep42 0) ((1124073481 : Nat) : F) claims point x).coeff 28 =
      (activePrefixPolynomial (pointHighPolynomial point) (pointLowPolynomial point) 64).eval x *
        (2*((1124073481 : Nat) : F)^2) := by
  have hi : semanticPublic.transition.live_snapshot.next_pair_index = 0#u64 :=
    UScalar.eq_of_val_eq semantic_index
  unfold thetaAt
  rw [CubeCore.theta_leading,hi,semantic_variant]
  change (copyOraclePolynomial _ _ _ _ _ _ 0#u64 .PrivateTransfer).eval x = _
  rw [copyOraclePolynomial,Polynomial.eval_mul,native_residual44 _ _ _ _ hp]

def point44 : List F := PTOP.MaskValidity2.point (rowBits42 (44 : Fin 1024))
def coord44 (i : Nat) : Polynomial F := C (point44.getD i 0)
def active44 : F := (activePrefixPolynomial (pointHighPolynomial coord44)
  (pointLowPolynomial coord44) 64).eval 0

def challenge44 (t : F) : SemanticChallenges22 F :=
  ⟨0,((1124073481 : Nat) : F),t,(fun i => point44.getD i.val 0),0⟩

theorem point44_coordinates : ∀ i, i < 10 → (coord44 i).eval 0 =
    if ((44 : Nat) / 2^(9-i)) % 2 = 0 then 0 else 1 :=
  boolean_constant_coords44 (F := F) (44 : Fin 1024)

theorem equality44 :
    (equalityPolynomial (fun i => point44.getD i.val 0) (fun i => coord44 i.val)).eval 0 = 1 := by
  unfold equalityPolynomial
  rw [Polynomial.eval_prod]
  apply Finset.prod_eq_one
  intro i _
  have h := point44_coordinates i.val i.isLt
  simp only [coord44,Polynomial.eval_C] at h
  simp only [equalityCell,coord44,Polynomial.eval_add,Polynomial.eval_sub,
    Polynomial.eval_mul,Polynomial.eval_one,Polynomial.eval_ofNat,Polynomial.eval_C]
  rw [h]
  split_ifs <;> simp

/-- The unchanged payment terminal at this point is the exact theta polynomial. -/
theorem terminal44_eval (q : Fin 3 → Fin 17 → F) (t : F) :
    terminal q point44 (challenge44 t) =
      (thetaAt semanticPublic (emittedRep42 0) ((1124073481 : Nat) : F)
        (claims40 (terminalTransport42 base (canonicalEmbedding42 base)) q) coord44 0).eval t := by
  rw [thetaAt_eval]
  change (completeTerminalPolynomial semanticPublic (emittedRep42 0)
    ((1124073481 : Nat) : F) t 0 (fun i => point44.getD i.val 0)
    (claims40 (terminalTransport42 base (canonicalEmbedding42 base)) q) coord44).eval 0 = _
  simp only [completeTerminalPolynomial,terminalPartsPolynomial,Polynomial.eval_add,
    Polynomial.eval_mul,Polynomial.eval_C,equality44,one_mul,zero_mul,add_zero]

#print axioms thetaAt_eval
#print axioms native_coefficient44
#print axioms equality44
#print axioms terminal44_eval
end PTOP.Satisfier.NativePole
end
