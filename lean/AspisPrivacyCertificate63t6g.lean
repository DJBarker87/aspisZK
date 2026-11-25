import AspisPrivacyCertificate63t6f

noncomputable section
open Classical
namespace PTOP.AspisPrivacyCertificate62
open PTOP.AspisPrivacyCertificate57cP PTOP.ComposeTerminal31P
open PVSim PVSim.Causal PVSim.Prelude
open PrivacyGame PrivacyGame.Chain
open AspisV8R19.DuplexFrames AspisV8R19.SourceDuplexStep
open AspisV8R19.MemoizedProgramLaw
attribute [local instance] Classical.propDecidable Classical.decEq
set_option autoImplicit false
set_option maxRecDepth 4096
open PTOP.AspisPrivacyCertificate58dP
open AspisV8PairedCommitment
open PTOP.ComposeFactor33P
open PTOP.AspisPrivacyCertificate50P PTOP.AspisPrivacyCertificate57fP
open PTOP.ComposeFactor38P
open PTOP.ComposeMemo29P PTOP.AspisPrivacyCertificate58dP PTOP.ComposeWidths35P
attribute [local irreducible] guarded33 gameTree62 extendedCode62 emit62 Finset.univ toCode58 AspisRR.Round146.fresh sim62
set_option maxHeartbeats 800000
set_option maxErrors 1
/-- Pure extension join with a symbolic position budget. ADDED `run_added`
is the original position execution. Concrete-budget conversion is avoided. -/
theorem pos_extended63 {Addr C D Pi : Type} [Fintype Addr] (S : Finset Addr)
    (ad : Bytes → Addr) (sigma : ↥S → State) (s : CallInputs21 C D) (store : Store)
    (publish0 : Publication → Pi) (n : Nat) (u : Fin n → State) (r : Res38 Addr CallResult21)
    (run_added : posRun38 S ad sigma n (guarded33 s store) (fun _ => none) u = some r) :
    posRun38 S ad sigma n (extendedCode62 s store publish0) (fun _ => none) u =
      some ⟨emit62 s publish0 (r.evs.map (fun e => (e.ra,e.val)),r.out),r.cache,r.evs⟩ := by
  unfold extendedCode62
  exact pos_outputProgram62 S ad sigma n (guarded33 s store) (fun _ => none) u r (emit62 s publish0) run_added

#print axioms pos_extended63
end PTOP.AspisPrivacyCertificate62
