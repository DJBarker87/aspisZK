import F2MorningWalletMarginal
import F2MorningTraceMarginal

/-! Attach common wallet randomness to an outer tape view without changing
the exact keyed independence obligation on that outer view. -/
set_option autoImplicit false
noncomputable section
namespace AspisE2E.F2Morning

open HonestCall ManySpend ManySpend.FiniteLaw ManySpend.RrFinalM2
open ManySpend.Multi (CompiledPayment compiledRows)
open AspisE2E.F2Keyed
open AspisE2E.F2Law (TapeDraw drawLaw)
open AspisE2E.WitnessHardnessN1
open AspisV8R19.DuplexFrames (Bytes)
open AspisV8R19.SourceDuplexStep (State)
open AspisRRFastDec
open PTOP.Satisfier (walletNu)
open AspisRRIdxLaw (wallet_keysTag muTag nuTag)
open PTOP.T1AssemblyPivot (indicator)

private theorem expectation_divide {X : Type} (law : Law X) (f : X → ℚ) (q : ℚ) :
    expectation law (fun x => f x / q) = expectation law f / q := by
  unfold expectation
  induction law.weights with
  | nil => simp [listExpect]
  | cons e tail ih =>
    simp only [listExpect, List.map_cons, List.sum_cons] at ih ⊢
    rw [ih]
    ring

theorem sigmaD_commonProjection_unif_iff {I A Z : Type} {D : I → Type}
    (Phi : Law I) (L : ∀ i, Law (D i)) (common : Law Z)
    (project : ∀ i, D i → Z)
    (hp : ∀ i (test : Z → Prop), (L i).mass (fun d => test (project i d)) = common.mass test)
    (key : I → Key) (view : I → A) :
    KeyUniformIndep (Law.sigmaD Phi L) (fun ω => key ω.1)
      (fun ω => (view ω.1, project ω.1 ω.2)) ↔ KeyUniformIndep Phi key view := by
  constructor
  · intro h k test
    have h' := h k (fun p => test p.1)
    rw [sigmaD_tape_mass Phi L (fun i => key i = k ∧ test (view i)),
      sigmaD_tape_mass Phi L (fun i => test (view i))] at h'
    exact h'
  · intro h k test
    have evaluate (P : I → Z → Prop) :
        (Law.sigmaD Phi L).mass (fun ω => P ω.1 (project ω.1 ω.2)) =
          expectation common (fun z => Phi.mass (fun i => P i z)) := by
      rw [sigmaD_mass Phi L (fun i d => P i (project i d))]
      change expectation Phi (fun i => (L i).mass (fun d => P i (project i d))) = _
      simp only [hp, mass_expectation]
      exact expectation_comm Phi common (fun i z => indicator (P i z))
    rw [evaluate (fun i z => key i = k ∧ test (view i, z)),
      evaluate (fun i z => test (view i, z))]
    calc
      _ = expectation common (fun z => Phi.mass (fun i => test (view i, z)) / p8) :=
        congrArg (expectation common) (funext fun z => h k (fun a => test (a, z)))
      _ = _ := expectation_divide _ _ _

theorem drawLaw_walletView_unif_iff {I A : Type}
    (Phi : Law I) (sched : I → List CompiledPayment)
    (rest : ∀ i, MultiCampaign.Rest (MultiTable.protocols (compiledRows (sched i))))
    (b : Budget) (dom : Finset Bytes) (pi : Equiv.Perm State) (coins : Bank.Coins)
    (key : I → Key) (view : I → A) :
    KeyUniformIndep (Law.sigmaD Phi (drawLaw sched rest b dom pi coins)) (fun ω => key ω.1)
      (fun ω => (view ω.1,
        walletDrawView (MultiTable.protocols (compiledRows (sched ω.1))) dom b.calls ω.2)) ↔
      KeyUniformIndep Phi key view := by
  let wallet := PublicCampaign.walletLaw (muTag pi walletNu) (nuTag pi walletNu) (wallet_keysTag pi)
  exact sigmaD_commonProjection_unif_iff Phi (drawLaw sched rest b dom pi coins)
    (walletViewLaw dom b.calls wallet)
    (fun i => walletDrawView (MultiTable.protocols (compiledRows (sched i))) dom b.calls)
    (fun i test => lawInd_walletDrawView (MultiTable.protocols (compiledRows (sched i)))
      dom b.calls (rest i) wallet test) key view

#print axioms sigmaD_commonProjection_unif_iff
#print axioms drawLaw_walletView_unif_iff
end AspisE2E.F2Morning
