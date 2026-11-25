import OracleAssembly42a
import DegreeWord42
import OracleEncoding42
noncomputable section
namespace I3
open Aeneas Aeneas.Std ProverAspis PVQM31 Polynomial
open AspisV8R15.ExactTowerBase
open PTOP.EarlyRows PTOP.LateRowsPivot PTOP.ComposeArithmetic22P
open PTOP.SpecAttempt (Public)
set_option maxRecDepth 10000
set_option maxHeartbeats 500000

/-- Proof-valued definition: restrict the per-round theorem to Fin 10. -/
def ModelOracleMatch42 {E : Type} [Field E] (base : Subfield QM31Exact)
    {embedding : Embedding39 QM31Exact base}
    (tr : TerminalTransport40 QM31Exact base embedding) (sp : DigestPublic)
    (pub : Public QM31Exact E (SemanticChallenges22 QM31Exact) 10 64 22)
    (added_encoding42 : OracleEncoding42 base tr sp pub)
    := fun (r : Fin 10) (columns : Columns QM31Exact 10) (x : QM31Exact) =>
      oracle_round_match42 base tr sp pub added_encoding42 columns (roundWord42 r.val r.isLt) r.isLt x

#print axioms ModelOracleMatch42
end I3
