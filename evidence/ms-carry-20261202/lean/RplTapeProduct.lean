import RplProductCore
import PublicTapeSelected

noncomputable section
open Classical
namespace ManySpend.RplProduct
open HonestCall ManySpend.FiniteLaw ManySpend.PublicSampler
set_option autoImplicit false

def selectTape {S : Type} {n : Nat} (choose : Fin n → Bool) (a b : Fin n → S) : Fin n → S :=
  fun i => if choose i then a i else b i

theorem selectTape_cons {S : Type} {n : Nat} (choose : Fin (n+1) → Bool)
    (a b : S) (atape bs : Fin n → S) :
    selectTape choose (Fin.cons a atape) (Fin.cons b bs) =
      Fin.cons (if choose 0 then a else b) (selectTape (fun i => choose i.succ) atape bs) := by
  funext i
  refine Fin.cases ?_ (fun j => ?_) i <;> simp [selectTape]

/-- Independent record tapes, selected one ordinal at a time by a fixed
schedule, have exactly the original tape law for every test. -/
theorem tape_select {S : Type} (L : Law S) : ∀ (n : Nat) (choose : Fin n → Bool)
    (test : (Fin n → S) → ℚ),
    expectation (tapeLaw L n) (fun a => expectation (tapeLaw L n)
      (fun b => test (selectTape choose a b))) = expectation (tapeLaw L n) test := by
  intro n
  induction n with
  | zero =>
    intro choose test
    simp only [tapeLaw, expectation_point]
    congr 1
    funext i
    exact Fin.elim0 i
  | succ n ih =>
    intro choose test
    simp only [tapeLaw, expectation_bind, expectation_push, selectTape_cons]
    calc
      _ = expectation L (fun a => expectation L (fun b =>
        expectation (tapeLaw L n) (fun atape => expectation (tapeLaw L n) (fun bs =>
          test (Fin.cons (if choose 0 then a else b) (selectTape (fun i => choose i.succ) atape bs)))))) := by
        apply congrArg (expectation L)
        funext a
        exact expectation_comm (tapeLaw L n) L _
      _ = expectation L (fun a => expectation L (fun b =>
        expectation (tapeLaw L n) (fun tail => test (Fin.cons (if choose 0 then a else b) tail)))) := by
        apply congrArg (expectation L)
        funext a
        apply congrArg (expectation L)
        funext b
        exact ih (fun i => choose i.succ) (fun tail => test (Fin.cons (if choose 0 then a else b) tail))
      _ = _ := select_marginal (expectation L) (expectation_const L) (choose 0)
        (fun head => expectation (tapeLaw L n) (fun tail => test (Fin.cons head tail)))

end ManySpend.RplProduct
end
#print axioms ManySpend.RplProduct.selectTape_cons
#print axioms ManySpend.RplProduct.tape_select
