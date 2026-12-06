import AspisPrivacyCertificate62u1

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
/-- Pure observer transport: skips consume no query, and every actual byte address is retained. -/
theorem observer_touched63 {A R : Type} (byteOf : A → Bytes) (bad : Bytes → Prop) (H : Hash) :
    ∀ {q : Nat} (t : Tree A State R q),
      AspisRR.Round139.touched bad H (observerProgram62 byteOf t) ↔
        touchedTree (fun a => bad (byteOf a)) t (fun a => H (byteOf a)) := by
  intro q t
  induction t with
  | done r => rfl
  | skip t ih => exact ih
  | ask m a next ih =>
    simp only [observerProgram62,AspisRR.Round139.touched,touchedTree]
    exact or_congr Iff.rfl (ih (H (byteOf a)))

#print axioms observer_touched63
end PTOP.AspisPrivacyCertificate62
