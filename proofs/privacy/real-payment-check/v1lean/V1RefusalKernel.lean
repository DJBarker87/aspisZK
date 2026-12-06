import V1AttemptExpectation
import V1FieldNormalization

noncomputable section
open Classical
namespace V1Close
open PTOP PTOP.ProtocolRecords PTOP.EarlyRows PTOP.LateRowsPivot PTOP.SpecAttemptPivot
open PTOP.TypedSpecPivot PTOP.TypedAssemblyPivot PTOP.T1AssemblyPivot
open PTOP.PrivacyGame PTOP.PrivacyGame.Chain PTOP.ComposeStaged32P PTOP.ComposeTerminal31P
open PTOP.SpecAttempt (Public)
open PVSim.Causal
set_option autoImplicit false
set_option maxHeartbeats 600000
set_option synthInstance.maxSize 4096

/-- Only the public prelude terminal survives an always-refusing early guard. -/
def declineOutcome {Pi : Type} (prelude : Option Terminal21) : Outcome31 Pi :=
  prelude.elim (.inr none) Sum.inl

theorem render32_declines {PC C Y R Pi : Type} (e : Environment32 PC) (g : Gates32 C)
    (publish : Y → R → Pi) (pc : PC) (c : C) (r : R)
    (sampled : Option (Option Y)) (hfalse : g.extraMask9 c = false) :
    render32 e g publish pc c r sampled = declineOutcome (e.prelude pc) := by
  cases he : e.prelude pc <;> cases sampled <;>
    simp [render32,lateControl32,he,hfalse,declineOutcome]

/-- No TC/TR coverage is needed in this branch. The COMPLETE expectation
collapses, including sampler-failure and final-public-refusal mass. -/
theorem expect_attemptLaw_declines {F E A B Ch C PC TC J TR Pi : Type}
    [Field F] [Field E] [AddCommGroup A] [AddCommGroup B]
    [Fintype F] [Fintype E] [Fintype A] [Fintype B] [Fintype C]
    [Fintype TC] [Fintype J] [Fintype TR] [Fintype Pi]
    [Nonempty TC] [Nonempty J] [Nonempty TR] {n m nq : Nat}
    (pivot : Fin n → Bool) (base : Subfield F)
    (aSource : A →+ Columns F n) (bSource : B →+ Columns F n)
    (terminal : (Fin 3 → Fin 17 → F) → List F → Ch → F)
    (bTyped : ∀ b, bSource b ∈ typedColumns base)
    (issued : C → Public F E Ch n m nq) (cOf : TC → C) (joint : J → Option (A × B))
    (publish : C × (URecord F nq × V F E n m nq) → TR → Pi)
    (e : Environment32 PC) (g : Gates32 C) (pc : PC) (test : Outcome31 Pi → ℚ)
    (hfalse : ∀ c, g.extraMask9 c = false) :
    expect (attemptLaw32 pivot base aSource bSource terminal bTyped issued cOf joint publish e g pc) test =
      test (declineOutcome (e.prelude pc)) := by
  rw [expect_attemptLaw]
  have hr : ∀ tc r sampled,
      render32 e (gatesAt g (cOf tc)) (fun z => publish (cOf tc,z)) pc () r sampled =
        declineOutcome (e.prelude pc) := by
    intro tc r sampled
    exact render32_declines _ _ _ _ _ _ _ (hfalse (cOf tc))
  simp_rw [hr,publicFieldExpect_const]
  have mix (a b : ℚ) : a*b+(1-a)*b = b := by ring
  simp only [mix,average_const]

#print axioms render32_declines
#print axioms expect_attemptLaw_declines
end V1Close
