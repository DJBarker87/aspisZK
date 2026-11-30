import V1AttemptKernel

noncomputable section
open Classical
open scoped BigOperators
namespace V1Close
open PTOP PTOP.ProtocolRecords PTOP.EarlyRows PTOP.LateRowsPivot PTOP.SpecAttemptPivot
open PTOP.TypedSpecPivot PTOP.TypedAssemblyPivot PTOP.T1AssemblyPivot
open PTOP.PrivacyGame PTOP.PrivacyGame.Chain PTOP.ComposeStaged32P PTOP.ComposeTerminal31P
open PTOP.SpecAttempt (Public)
set_option autoImplicit false
set_option maxHeartbeats 800000
set_option synthInstance.maxSize 4096

/-- Finite expectations commute with an average without any normalization
hypothesis on its weights. -/
theorem expect_average {X O : Type} [Fintype X] [Fintype O]
    (law : X → O → ℚ) (test : O → ℚ) :
    expect (fun o => average (fun x => law x o)) test =
      average (fun x => expect (law x) test) := by
  unfold expect average
  simp_rw [div_mul_eq_mul_div, Finset.sum_mul]
  rw [← Finset.sum_div, Finset.sum_comm]

/-- Extend a mixture of output atoms to any rational test. -/
theorem expect_render_mixture {Y O : Type} [Fintype Y] [Fintype O]
    (failure : ℚ) (failed : O) (w : Y → ℚ) (render : Y → O) (test : O → ℚ) :
    expect (fun o => failure * indicator (failed = o) +
      (1-failure) * expect w (fun y => indicator (render y = o))) test =
      failure * test failed + (1-failure) * expect w (test ∘ render) := by
  unfold expect
  simp only [add_mul, Finset.sum_add_distrib, mul_assoc, ← Finset.mul_sum]
  congr 1
  · simp [indicator]
  · simp_rw [Finset.sum_mul]
    rw [← Finset.mul_sum]
    congr 1
    rw [Finset.sum_comm]
    simp [indicator, Function.comp_def, mul_assoc]

section Attempt
variable {F E A B Ch C : Type} [Field F] [Field E]
  [AddCommGroup A] [AddCommGroup B] [Fintype F] [Fintype E]
  [Fintype A] [Fintype B] [Fintype C] {n m nq : Nat}
  (pivot : Fin n → Bool) (base : Subfield F)
  (aSource : A →+ Columns F n) (bSource : B →+ Columns F n)
  (terminal : (Fin 3 → Fin 17 → F) → List F → Ch → F)
  (bTyped : ∀ b, bSource b ∈ typedColumns base)

local instance outputFiniteAttemptExpect : Fintype
    (SpecAttemptPivot.Output (F:=F) (E:=E) (n:=n) (m:=m) (nq:=nq) (C:=C)) := by
  unfold SpecAttemptPivot.Output SpecAttemptPivot.V LateRowsPivot.URecord LateRowsPivot.Full LateRowsPivot.Late LateRowsPivot.Tail
    LateRowsPivot.Endpoints LateRowsPivot.Originals EarlyRows.Chart EarlyRows.Early EarlyRows.Rounds
    EarlyRows.Wire EarlyRows.Free EarlyRows.Claims EarlyRows.UClaims FoldCoset.Opening ProtocolRecords.Vec
  infer_instance

/-- Exact bridge from the installed finite attempt law to arbitrary tests,
including tests that first decode to an infinite raw publication type. -/
theorem expect_attemptLaw {PC TC J TR Pi : Type}
    [Fintype TC] [Fintype J] [Fintype TR] [Fintype Pi]
    [Nonempty TC] [Nonempty J] [Nonempty TR]
    (issued : C → Public F E Ch n m nq) (cOf : TC → C) (joint : J → Option (A × B))
    (publish : C × (URecord F nq × V F E n m nq) → TR → Pi)
    (e : Environment32 PC) (g : Gates32 C) (pc : PC) (test : Outcome31 Pi → ℚ) :
    expect (attemptLaw32 pivot base aSource bSource terminal bTyped issued cOf joint publish e g pc) test =
    average (fun tc => average (fun r =>
      push uniform joint none * test (render32 e (gatesAt g (cOf tc))
        (fun z => publish (cOf tc,z)) pc () r none) +
      (1-push uniform joint none) * publicFieldExpect pivot base aSource bSource terminal bTyped (issued (cOf tc))
        (fun y => test (render32 e (gatesAt g (cOf tc)) (fun z => publish (cOf tc,z)) pc () r (some y))))) := by
  unfold attemptLaw32
  rw [expect_average]
  congr 1
  funext tc
  rw [expect_average]
  congr 1
  funext r
  rw [expect_render_mixture, field_expect_delta]
  simp only [Function.comp_apply,render32_no_sample,render32_label]

end Attempt
#print axioms expect_average
#print axioms expect_render_mixture
#print axioms expect_attemptLaw
end V1Close
