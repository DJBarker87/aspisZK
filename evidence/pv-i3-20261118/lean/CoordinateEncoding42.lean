import OracleRoundEncoding41
import FieldTransport42
noncomputable section
namespace I3
open Aeneas Aeneas.Std ProverAspis PVQM31 Polynomial
open AspisV8R15.ExactTowerBase
set_option maxHeartbeats 500000
set_option maxRecDepth 4096

def sampledPoint42 (alpha : Fin 10 → QM31Exact) (round : U32) (assignment : Nat) (x : QM31Exact) : List QM31Exact :=
  List.ofFn (fun i : Fin 10 => (oracleCoord41 alpha round assignment i.val).eval x)

theorem sampledPoint42_coordinates (alpha : Fin 10 → QM31Exact) (round : U32)
    (assignment : Nat) (x : QM31Exact) (i : Fin 10) :
    (oracleCoord41 alpha round assignment i.val).eval x = (sampledPoint42 alpha round assignment x).getD i.val 0 := by
  simp only [sampledPoint42, List.getD_eq_getElem?_getD, List.getElem?_ofFn, dif_pos i.isLt, Option.getD_some]

theorem eta_encoding42 (eta : QM31Exact) : eta = absQM31 (emittedRep42 eta) := (abs_emittedRep42 eta).symm

#print axioms sampledPoint42_coordinates
#print axioms eta_encoding42
end I3
