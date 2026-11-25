import ComposeFinalWr
import FieldInstanceV

/- Degenerate zero-terminal finite-field satisfier, re-keyed to compose_finalW. -/
noncomputable section
open Classical
namespace FieldInstanceW
open PTOP PTOP.ComposeReplayX PTOP.ComposeFinal52P PTOP.ComposeFinal53 PTOP.ComposeArithmetic22P PTOP.ComposeArithmetic24P
open PTOP.EarlyRows PTOP.ProtocolRecords PTOP.LateRowsPivot PTOP.FoldCoset PTOP.TypedSpecPivot PTOP.SpecAttemptPivot PTOP.LinkModelPivot
open FieldInstance54 FieldInstanceVb FieldInstanceV
attribute [local instance] Classical.propDecidable Classical.decEq
set_option autoImplicit false
set_option maxHeartbeats 800000
set_option maxRecDepth 4096
set_option synthInstance.maxSize 4096
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

def instW (pivot : Fin 10 → Bool) (hpi : pivot ∈ R0P.copyInactiveRows.image TraceModelP.physicalRow) :=
  compose_finalW pivot (F := QM31) (E := WideE) (g54V pivot) baseF words54 ext54 tower54 0 0 R0P.Variant.privateTransfer
    (fun _ _ _ => 0) (fun _ _ => true) (fun _ => true) (fun _ => ad54) pub54 hist54 dom54V qp54 (fun _ => (0, 0))
    (fun _ => true) (fun _ => true) (fun _ => true)
    (terminalShapeGP pivot emb54 ch0 hpi)
    (insert pivot (g54V pivot).inactive) (familyGP pivot emb54 ch0) (codeCardGP pivot emb54 ch0 hpi)
    ([] : PVSim.Prelude.Store) (fun _ _ => 0)
    (Pi := Unit) (fun _ => ())
    guard54 (w26GP pivot emb54 ch0) hpre54 (geo54V pivot) chart54V
    (fun c _ C => FieldInstance54e.terminalDegree_zero 10 _ _ (fun _ _ => rfl) _ _ _ _ C)
    (fun i _ _ _ a b => FieldInstance54e.cube_zero 10)
    1 (fun j => FieldInstance54e.mass_uniform_le_one _) (fun _ => True)

def instW_false := instW (TraceModelP.physicalRow 0) TraceLayoutFixtureP.zero_image
def instW_last := instW TraceModelP.lastRow TraceLayoutFixtureP.last_image

#print axioms instW
#print axioms instW_false
#print axioms instW_last
end FieldInstanceW
end
