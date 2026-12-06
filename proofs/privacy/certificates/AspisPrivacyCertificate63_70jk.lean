import AspisPrivacyCertificate63_70hf

noncomputable section
namespace PTOP.AspisPrivacyCertificate62
open PTOP.ComposeReplayX PTOP.ComposeFactor33P
open PVSim PVSim.Causal PVSim.Prelude
open AspisV8R19.DuplexFrames AspisV8R19.SourceDuplexStep
attribute [local instance] Classical.propDecidable Classical.decEq
set_option autoImplicit false

/-- Original chronological reconstructed read, retaining its segment index. -/
def transcriptChainRead70 (x : AspisRR.Public) (g : GamePublication) (t : Fin 115) : Option (Bytes × State) :=
  if t.val = 0 then some (AspisRR.Repaired.frameAddress x (.start g.pub.roots.1),g.answer10 0)
  else if t.val ≤ 81 then ((semanticRow10 g ((t.val-1)/3)).reads x)[(t.val-1)%3]?
  else if t.val = 82 then some ((OpeningFrame5.start 2 (g.answer10 81)).address,g.answer10 82)
  else if t.val ≤ 94 then ((openingRow10 g ((t.val-83)/3+27)).reads)[(t.val-83)%3]?
  else if t.val ≤ 111 then ((scanner10 g).reads)[t.val-95]?
  else ((rhoRow10 g).reads)[t.val-112]?

/-- Pure current-read normal form for every position of the same chain.
No oracle or native induction, callback or resource limit increase is used. -/
theorem transcript_chain_read_form70 (x : AspisRR.Public) (g : GamePublication) (t : Fin 115) :
    transcriptChainRead70 x g t = some (transcriptChainAddress70 x g t,g.answer10 t.val) := by
  fin_cases t <;> rfl

#print axioms transcript_chain_read_form70
end PTOP.AspisPrivacyCertificate62
