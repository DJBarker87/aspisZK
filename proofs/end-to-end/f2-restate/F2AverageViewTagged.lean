import F2AverageViewBackground

set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace AspisE2E.F2Average.Sim
open F2Morning HonestCall
open ManySpend ManySpend.FiniteLaw ManySpend.PublicSampler
open PTOP.AspisPrivacyCertificate50P (PC50)
open AspisV8R19.DuplexFrames (Bytes)
open AspisV8R19.SourceDuplexStep (State)
open V1Close (PublicProtocol)
open AspisRR.RealWitnessGame
open Classical

open F2Keyed WitnessHardnessN1
open PTOP.T1AssemblyPivot (indicator)
variable {K E : Type} [Field K] [Field E] [Fintype K] [Fintype E]
variable {pivot : Fin 10 → Bool} {C I A : Type} {len : C → Nat}
variable (P : ∀ c : C, Fin (len c) → PublicProtocol pivot K E)
    (dom : Finset Bytes) (n : Nat) (wallet : Law PC50)

abbrev Tagged := Σ c, WView Bytes State (Multi.TableSeed (P c))
abbrev Info := Σ c, Background (P c) dom

def recover (z : Tagged P) : Info P dom := ⟨z.1,readFixed (P z.1) dom n z.2⟩

def conditional (a : A × Info P dom) (test : A × Tagged P → Prop) : ℚ :=
  expectation (walletViewLaw dom n wallet) (fun v =>
    expectation (tapeLaw (padLaw (P a.2.1) wallet) n) (fun pad =>
      indicator (test (a.1, ⟨a.2.1,extend (P a.2.1) dom n a.2.2 v pad⟩))))

variable (Phi : Law I) (tag : I → C) (rest : ∀ i, MultiCampaign.Rest (P (tag i)))
    (outer : I → A)

def info (i : I) : A × Info P dom :=
  (outer i, ⟨tag i,fixed (P (tag i)) dom (rest i)⟩)

def tagged (i : I) (d : Draw Unit Bytes State (Multi.TableSeed (P (tag i)))) : A × Tagged P :=
  (outer i, ⟨tag i,wview d⟩)

def inner (i : I) := MultiRpl.lawInd (P (tag i)) dom n (rest i) wallet

theorem profile (i : I) (test : A × Tagged P → Prop) :
    (inner P dom n wallet tag rest i).mass (fun d => test (tagged P tag outer i d)) =
      conditional P dom n wallet (info P dom tag rest outer i) test := by
  rw [mass_expectation]
  exact split_view (P (tag i)) dom n (rest i) wallet
    (fun _ w => indicator (test (outer i,⟨tag i,w⟩)))

theorem recover_mass (test : I → A × Info P dom → Prop) :
    (Law.sigmaD Phi (inner P dom n wallet tag rest)).mass (fun w =>
      test w.1 ((tagged P tag outer w.1 w.2).1, recover P dom n (tagged P tag outer w.1 w.2).2)) =
      Phi.mass (fun i => test i (info P dom tag rest outer i)) := by
  rw [← sigmaD_tape_mass Phi (inner P dom n wallet tag rest)
    (fun i => test i (info P dom tag rest outer i))]
  apply HonestCall.Rev2.mass_congr_support
  intro w hw
  have hd := (F2Law.joint_support Phi _ w hw).2
  unfold tagged recover info
  simp only [read_supported (P (tag w.1)) dom n (rest w.1) wallet w.2 hd]

theorem tagged_uniform_iff (key : I → Key) :
    KeyUniformIndep (Law.sigmaD Phi (inner P dom n wallet tag rest)) (fun w => key w.1)
      (fun w => tagged P tag outer w.1 w.2) ↔
    KeyUniformIndep Phi key (info P dom tag rest outer) := by
  constructor
  · intro h k test
    have e := h k (fun z => test (z.1,recover P dom n z.2))
    rw [recover_mass P dom n wallet Phi tag rest outer (fun i z => key i = k ∧ test z),
      recover_mass P dom n wallet Phi tag rest outer (fun _ z => test z)] at e
    exact e
  · exact conditional_uniform Phi _ _ _ _ (profile P dom n wallet tag rest outer) key

#print axioms profile
#print axioms recover_mass
#print axioms tagged_uniform_iff

end AspisE2E.F2Average.Sim
