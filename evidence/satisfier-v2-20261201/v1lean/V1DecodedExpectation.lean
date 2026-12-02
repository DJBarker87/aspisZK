import V1RenderMap

noncomputable section
open Classical
open scoped BigOperators
namespace V1Close
open PTOP PTOP.ProtocolRecords PTOP.EarlyRows PTOP.LateRowsPivot PTOP.SpecAttemptPivot
open PTOP.TypedSpecPivot PTOP.TypedAssemblyPivot PTOP.T1AssemblyPivot
open PTOP.PrivacyGame PTOP.PrivacyGame.Chain PTOP.ComposeStaged32P PTOP.ComposeTerminal31P
open PTOP.SpecAttempt (Public)
open PTOP.ComposeReplayX
set_option autoImplicit false
set_option maxHeartbeats 800000
set_option synthInstance.maxSize 4096

section Attempt
variable {F E A B Ch C : Type} [Field F] [Field E]
  [AddCommGroup A] [AddCommGroup B] [Fintype F] [Fintype E]
  [Fintype A] [Fintype B] [Fintype C] {n m nq : Nat}
  (pivot : Fin n → Bool) (base : Subfield F)
  (aSource : A →+ Columns F n) (bSource : B →+ Columns F n)
  (terminal : (Fin 3 → Fin 17 → F) → List F → Ch → F)
  (bTyped : ∀ b, bSource b ∈ typedColumns base)

/-- Decode a finite output image before testing. The inverse is required only
on actual publisher outputs, never on arbitrary raw publications. -/
theorem expect_attemptLaw_decoded {PC TC J TR Pi Pi' : Type}
    [Fintype TC] [Fintype J] [Fintype TR] [Fintype Pi']
    [Nonempty TC] [Nonempty J] [Nonempty TR]
    (issued : C → Public F E Ch n m nq) (cOf : TC → C) (joint : J → Option (A × B))
    (publish : C × (URecord F nq × V F E n m nq) → TR → Pi)
    (encode : Pi → Pi') (decode : Pi' → Pi)
    (hdecode : ∀ c y r, decode (encode (publish (c,y) r)) = publish (c,y) r)
    (e : Environment32 PC) (g : Gates32 C) (pc : PC) (test : Outcome31 Pi → ℚ) :
    expect (attemptLaw32 pivot base aSource bSource terminal bTyped issued cOf joint
      (fun z r => encode (publish z r)) e g pc) (test ∘ mapOutcomeX decode) =
    average (fun tc => average (fun r =>
      push uniform joint none * test (render32 e (gatesAt g (cOf tc))
        (fun z => publish (cOf tc,z)) pc () r none) +
      (1-push uniform joint none) * publicFieldExpect pivot base aSource bSource terminal bTyped (issued (cOf tc))
        (fun y => test (render32 e (gatesAt g (cOf tc)) (fun z => publish (cOf tc,z)) pc () r (some y))))) := by
  rw [expect_attemptLaw]
  simp only [Function.comp_apply,render32_map,hdecode]

end Attempt
#print axioms expect_attemptLaw_decoded
end V1Close
