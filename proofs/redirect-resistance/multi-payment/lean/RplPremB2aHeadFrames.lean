import RplPremStructural

/-! Verbatim head_frames from archive wip/privacy/pv-ms-rr at
b2f9f9deae619bdd4a3e45b9449066d6b75d722b,
evidence/ms-embed-20261130/lean/RrTreeReplay.lean. Only the namespace changes.
Canonical payloads are already supplied by RplCanonicalPayloads and
RplCanonicalBinding in this commit; no duplicate module is vendored. -/
noncomputable section
namespace ManySpend.RplPrem.B2a
open PVSim.Causal PTOP.ComposeReplayX PTOP.ComposeFactor33P
open AspisV8R19.DuplexFrames AspisV8R19.SourceDuplexStep
theorem head_frames (x : AspisRR.Public) (variant : PVSim.Prelude.Byte) (pv nonce : State)
    (tr tr' : Block33 → Nat → State) (pre : tr .precommit 0 = tr' .precommit 0) :
    (headReadsX x variant pv nonce tr).map Prod.fst =
      (headReadsX x variant pv nonce tr').map Prod.fst := by
  simp only [headReadsX, List.map_cons, List.map_nil, pre]

end ManySpend.RplPrem.B2a
end
#print axioms ManySpend.RplPrem.B2a.head_frames
