import F2AverageBrowserPool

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

/-- Separate one coordinate of each independent draw, preserving every ordinal. -/
theorem tape_zip {A B C : Type} (a : Law A) (b : Law B) (c : Law C)
    (join : A → B → C)
    (h : ∀ f, expectation c f = expectation a (fun x => expectation b (fun y => f (join x y))))
    (n : Nat) (test : (Fin n → C) → ℚ) :
    expectation (tapeLaw c n) test =
      expectation (tapeLaw a n) (fun xs => expectation (tapeLaw b n)
        (fun ys => test (fun i => join (xs i) (ys i)))) := by
  induction n with
  | zero =>
    simp only [tapeLaw, expectation_point]
    congr 1
    funext i
    exact Fin.elim0 i
  | succ n ih =>
    simp only [tapeLaw, expectation_bind, expectation_push]
    rw [h]
    apply congrArg (expectation a)
    funext x
    simp_rw [ih]
    rw [ManySpend.FiniteLaw.expectation_comm b (tapeLaw a n)]
    apply congrArg (expectation (tapeLaw a n))
    funext xs
    apply congrArg (expectation b)
    funext y
    apply congrArg (expectation (tapeLaw b n))
    funext ys
    congr 1
    funext i
    exact Fin.cases rfl (fun _ => rfl) i

#print axioms tape_zip

end AspisE2E.F2Average.Sim
