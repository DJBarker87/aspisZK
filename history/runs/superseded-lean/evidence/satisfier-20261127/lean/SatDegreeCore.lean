import ConcreteEncoding42
import DegreeIssued42

noncomputable section
namespace PTOP.Satisfier
open Aeneas Aeneas.Std ProverAspis PVQM31
open AspisV8R15.ExactTowerBase
open PTOP.EarlyRows PTOP.LateRowsPivot PTOP.ComposeArithmetic22P
set_option autoImplicit false
set_option maxRecDepth 4096
set_option maxHeartbeats 500000
attribute [local instance] m31PrimeFact cm31Rootless qm31Rootless

/-- A polynomial representation of the model's 56 extra coefficients.
This is an auxiliary algebraic representation, not a claim about a native array return. -/
def extraRepresentation (dc : Column QM31Exact 10 →ₗ[QM31Exact] PTOP.ProtocolRecords.Vec QM31Exact 56)
    (column : Column QM31Exact 10) : Array aspis_core.field.QM31 1024#usize :=
  I3.emittedArray42 (fun i : Fin 1024 => if h : i.val < 56 then dc column ⟨i.val,h⟩ else 0) 1024#usize rfl

theorem extraRepresentation_cell
    (dc : Column QM31Exact 10 →ₗ[QM31Exact] PTOP.ProtocolRecords.Vec QM31Exact 56)
    (column : Column QM31Exact 10) : I3.ExtraCoefficients41 dc column (extraRepresentation dc column) := by
  intro i
  have hi : i.val < 1024 := by omega
  have he := I3.emittedArray42_cell
    (fun j : Fin 1024 => if h : j.val < 56 then dc column ⟨j.val,h⟩ else 0)
    1024#usize rfl ⟨i.val,hi⟩
  simpa only [extraRepresentation, Array.getElem!_Nat_eq, dite_eq_left i.isLt] using he

/-- The degree interface needs a coefficient representation; it does not need
an equality with a particular native coefficient constructor. -/
def algebraicEncoding {L : Type} [Field L] (base : Subfield QM31Exact) (sp : I3.DigestPublic)
    (pub : PTOP.SpecAttempt.Public QM31Exact L (SemanticChallenges22 QM31Exact) 10 64 22)
    (platform : I1.PlatformWord64)
    (hw : I3.PublicWeightsOnPoints42 pub.w) (hs : I3.PublicShiftCoordinates42 pub.shift) :
    I3.OracleEncoding42 base (I3.terminalTransport42 base (I3.canonicalEmbedding42 base)) sp pub where
  challenge := I3.emittedChallenge42 pub.challenge pub.eta
  eta := I3.emittedRep42 pub.eta
  coefficients columns := extraRepresentation (extraCoefficients pub.order pub.first) (columns 28)
  encode := I3.encodeColumns42
  point := I3.sampledPoint42 pub.alpha
  added_cells := I3.encodeColumns42_cells
  added_eta := I3.eta_encoding42 pub.eta
  added_challenge := I3.terminalChallenge42_canonical base (I3.canonicalEmbedding42 base) pub
  added_terminal_claims := I3.terminalClaims42_of_shift pub hs
  added_coefficients columns := extraRepresentation_cell (extraCoefficients pub.order pub.first) (columns 28)
  added_coordinates round _ a _ x i := I3.sampledPoint42_coordinates pub.alpha round a x i
  added_weights round _ a _ x := I3.maskWeights42_on_points pub.w hw (I3.sampledPoint42 pub.alpha round a x)
    (by unfold I3.sampledPoint42; exact List.length_ofFn)
    (I3.oracleCoord41 pub.alpha round a) x (I3.sampledPoint42_coordinates pub.alpha round a x)
  added_claims columns round _ a _ x := I3.maskClaims42_canonical columns (I3.sampledPoint42 pub.alpha round a x)
    (I3.oracleCoord41 pub.alpha round a) x (I3.sampledPoint42_coordinates pub.alpha round a x)
  added_suffix := I3.suffix_enumeration42 platform pub.alpha

theorem degree_algebraic {L : Type} [Field L] (base : Subfield QM31Exact) (sp : I3.DigestPublic)
    (pub : PTOP.SpecAttempt.Public QM31Exact L (SemanticChallenges22 QM31Exact) 10 64 22)
    (platform : I1.PlatformWord64)
    (hw : I3.PublicWeightsOnPoints42 pub.w) (hs : I3.PublicShiftCoordinates42 pub.shift) :
    PTOP.SpecAttemptPivot.terminalDegree
      (I3.terminal40 (I3.terminalTransport42 base (I3.canonicalEmbedding42 base)) sp) pub :=
  I3.terminalDegree_join42 base _ sp pub (algebraicEncoding base sp pub platform hw hs)

#print axioms degree_algebraic
end PTOP.Satisfier
end
