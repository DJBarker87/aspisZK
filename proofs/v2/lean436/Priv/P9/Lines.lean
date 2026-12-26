import Priv.P9.Next

noncomputable section
namespace V2.ZK.Honest.Trial.Lines
open PMF V2.Sound V2.Sound.RO Finset
open scoped Classical V2.Sound.Concrete
set_option autoImplicit false

def nodes (x : Pool) (j : Fin 21) := Domain.node (sequence x j)

set_option linter.constructorNameAsVariable false in
theorem predict21 : Predict (uniformOfFintype Pool) nodes (1/(2097152-20)) := by
  intro j g blind
  let lift : ScanWords → Pool := fun x => ((default,x),default)
  let f := fun x => Function.invFun Domain.node (g (lift x))
  have eq (x : Pool) : g x = g (lift x.1.2) := blind _ _ (fun _ _ => rfl)
  have cardProd (a b : ℕ) : Fintype.card (Fin a × Fin b) = a * b := by
    rw [Fintype.card_prod, Fintype.card_fin, Fintype.card_fin]
  have sz : Fintype.card Line₁ = 2097152 := (cardProd 524288 4).trans (by decide)
  have bg : 20 < (Fintype.card Line₁ : ℚ) := by
    rw [sz]; norm_num
  have h := next bg 64 21 ∅ (by simp) (by decide) j f (by
    intro u v e
    exact congrArg (Function.invFun Domain.node) (blind (lift u) (lift v) (fun i hi => congrArg Domain.node (e i hi))))
  rw [sz] at h
  let P := fun x : ScanWords => f x = pick 64 21 ∅ x j
  have bound : prob (event fun x : Pool => g x = nodes x j) ≤ 1/((2097152:ℕ)-20:ℚ) := by
    have ht := fst (Y := Draws 22) (fun z : Triple × ScanWords => P z.2)
    have hs : prob (event fun z : Triple × ScanWords => P z.2) = prob (event P) := by
      simpa only [true_and,certain,one_mul] using independent (fun _ : Triple => True) P
    apply le_trans _ ((ht.trans hs).trans_le h)
    apply prob_mono
    intro x hx
    rw [occurs] at hx ⊢
    unfold P f
    rw [← eq x,hx]
    exact Function.leftInverse_invFun Domain.injective _
  have r := Sampling.toReal bound
  push_cast at r
  exact r

theorem screen21 (f : MvPolynomial (Fin 21) M)
    (hf : f ≠ 0) (hd : f.totalDegree ≤ 128520) :
    ∃ s : Screen (uniformOfFintype Pool) M (Pool → Prop) 21 128520 (1/(2097152-20)),
      ∃ c : Chain s, ∀ i, c.state (Fin.last 21) i = MvPolynomial.eval (nodes i) f :=
  construct predict21 f hf hd

#print axioms predict21
#print axioms screen21
end V2.ZK.Honest.Trial.Lines
