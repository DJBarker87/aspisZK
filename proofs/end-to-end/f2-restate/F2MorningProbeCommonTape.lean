import F2MorningProbeView
import F2MorningWalletView

/-! A common random tape can carry a potential simulator input for each
finite roster. The chronological replay still needs the roster selector
from its permitted inputs. -/
set_option autoImplicit false
noncomputable section
namespace AspisE2E.F2Morning.Probe

open HonestCall ManySpend.FiniteLaw
open AspisE2E.F2Keyed
open AspisE2E.WitnessHardnessN1 (Key KeyUniformIndep)

variable {m : Nat} {D T : Fin m → Type}

/-- Replacing a roster's independent inner draw by its coordinate in
one common product preserves every test of that roster and coordinate. -/
theorem rosterTape_mass (Phi : Law (Fin m)) (L : ∀ i, Law (D i)) (M : ∀ i, Law (T i))
    (project : ∀ i, D i → T i)
    (hProject : ∀ i (test : T i → ℚ), expectation (L i) (fun d => test (project i d)) =
      expectation (M i) test)
    (P : ∀ i, T i → Prop) :
    (Law.sigmaD Phi L).mass (fun w => P w.1 (project w.1 w.2)) =
      (Law.sigmaD Phi (fun _ => ManySpend.Multi.piLaw m T M)).mass (fun w => P w.1 (w.2 w.1)) := by
  rw [sigmaD_mass Phi L (fun i d => P i (project i d)),
    sigmaD_mass Phi (fun _ : Fin m => ManySpend.Multi.piLaw m T M)
      (fun i (d : ∀ j, T j) => P i (d i))]
  apply congrArg (ManySpend.RrFinalM2.tableLawExp Phi)
  funext i
  rw [mass_expectation, mass_expectation,
    hProject i (fun t => PTOP.T1AssemblyPivot.indicator (P i t))]
  exact (ManySpend.Multi.piLaw_coordinate m T M i
    (fun t => PTOP.T1AssemblyPivot.indicator (P i t))).symm

/-- The whole common product can be exposed without adding dependence
to an already independent outer view. Selecting the right coordinate
for replay is a separate deterministic correspondence. -/
theorem rosterTape_unif_iff {A : Type} (Phi : Law (Fin m)) (M : ∀ i, Law (T i))
    (key : Fin m → Key) (view : Fin m → A) :
    KeyUniformIndep (Law.sigmaD Phi (fun _ => ManySpend.Multi.piLaw m T M))
      (fun w => key w.1) (fun w => (view w.1, w.2)) ↔ KeyUniformIndep Phi key view :=
  sigmaD_commonProjection_unif_iff Phi _ (ManySpend.Multi.piLaw m T M)
    (fun _ => id) (fun _ _ => rfl) key view

#print axioms rosterTape_mass
#print axioms rosterTape_unif_iff
end AspisE2E.F2Morning.Probe
