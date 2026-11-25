import RecordJoin42
import ModelJoin40e
noncomputable section
namespace I3
open Aeneas Aeneas.Std ProverAspis PVQM31
open AspisV8R15.ExactTowerBase
open PTOP.EarlyRows PTOP.TypedSpecPivot PTOP.SpecAttemptPivot
open PTOP.ComposeArithmetic22P PTOP.ComposeArithmetic27P PTOP.ComposeInstance42P
open PTOP.ComposeChallenge40P PTOP.ComposeFactor33P
open PTOP.SpecAttempt (Public)
open PVSim.Causal PVSim.Prelude
set_option maxHeartbeats 500000
set_option maxRecDepth 4096
attribute [local irreducible] terminalDegree
attribute [local irreducible] PVSim.Causal.preludeCode PVSim.Causal.treeCode PVSim.Causal.semanticCode

/-- The literal compose_finalV degree premise at the real field, retaining
specPassT and all actual issued42/source-map expressions from the target.
Only the three ADDED public-record contracts and PlatformWord64 remain. -/
theorem composeFinalV_degree42 {E C D : Type} [Field E]
    (pivot : Fin 10 → Bool) (g : Public QM31Exact E (SemanticChallenges22 QM31Exact) 10 64 22)
    (base : Subfield QM31Exact) (rep : _root_.Equiv Q4 QM31Exact) (ext : _root_.Equiv E5 E)
    (queryPoint : Nat → QM31Exact × QM31Exact) (foldPoint : Nat → E × E)
    (s : CallInputs21 C D) (store : Store) (sp : DigestPublic)
    (platform : I1.PlatformWord64) (variant : transport.Variant)
    (added_record : OraclePublicRecord42 g variant) :
    ComposeFinalVDegree40 pivot g base rep ext queryPoint foldPoint s store
      (terminal40 (terminalTransport42 base (canonicalEmbedding42 base)) sp) := by
  intro c _hpass
  exact degree_challenge42_of_record base sp g rep ext queryPoint foldPoint
    (unpack_public27 (decodeTC40 (guarded33 s store) c).1) platform variant added_record

#print axioms composeFinalV_degree42
end I3
