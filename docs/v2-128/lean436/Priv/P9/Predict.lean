import Priv.P9.Circles

noncomputable section
namespace V2.ZK.Honest.Trial.Sampling
open PMF V2.Sound V2.Sound.RO
open scoped Classical V2.Sound.Concrete
local instance : NeZero orderF := ⟨Fintype.card_ne_zero⟩
set_option autoImplicit false

def draw (e : Fin orderF ≃ F) (x : Pool) (j : Fin 18) : F :=
  if h : j.val < 3 then fill e (x.1.1 ⟨j.val,h⟩)
  else value e ⟨j.val-3,by omega⟩ x.2

theorem slice {U X Y : Type} [Fintype U] [Fintype X] [Fintype Y] [Nonempty X] [Nonempty Y] [Nonempty U]
    (s : U ≃ X × Y) (f : X → F) (b : ∀ v, prob (event fun x => f x = v) ≤ accepted)
    (g : U → F) (blind : ∀ u v, (s u).2 = (s v).2 → g u = g v) :
    prob (event fun u => g u = f (s u).1) ≤ accepted := by
  let guess := fun y => g (s.symm (Classical.arbitrary X,y))
  apply le_trans _ (V2.Sound.sections s (fun y => event fun x => f x = guess y) (fun _ => b _))
  apply prob_mono
  intro u hu
  rw [occurs,occurs]
  rw [occurs] at hu
  exact hu.symm.trans (blind _ _ (by rw [Equiv.apply_symm_apply]))

variable (e : Fin orderF ≃ F)

theorem whole (j : Fin 18) (g : Pool → F)
    (blind : ∀ u v, (∀ i, i ≠ j → draw e u i = draw e v i) → g u = g v) :
    prob (event fun x => g x = draw e x j) ≤ accepted := by
  by_cases h : j.val < 3
  · let k : Fin 3 := ⟨j.val,h⟩
    let s := ((Equiv.prodCongr (Equiv.piSplitAt k (fun _ => Block))
      (Equiv.refl ScanWords)).trans (Equiv.prodAssoc _ _ _))
    let t := (Equiv.prodCongr s (Equiv.refl (Draws 22))).trans (Equiv.prodAssoc _ _ _)
    simp only [draw,dif_pos h]
    apply slice t _ (fillMass e) g
    intro u v eq
    have ev := congrArg Prod.snd eq
    change u.2 = v.2 at ev
    apply blind
    intro i ne
    unfold draw
    split
    · rename_i hi
      exact congrArg (fill e) (congrFun (congrArg (fun z => z.1.1) eq)
        ⟨⟨i.val,hi⟩,fun a => ne (Fin.ext (congrArg (fun j : Fin 3 => j.val) a))⟩)
    · rw [ev]
  · let k : Fin 22 := ⟨j.val-3,by omega⟩
    let t := (Equiv.prodComm Side (Draws 22)).trans
      ((Equiv.prodCongr (Equiv.piSplitAt k (fun _ => Digest))
        (Equiv.refl Side)).trans (Equiv.prodAssoc _ _ _))
    simp only [draw,dif_neg h,value]
    apply slice t (reduce e) (fun y => (reduction e f_size y).trans atomCost) g
    intro u v eq
    have ev : u.1 = v.1 := congrArg Prod.snd eq
    apply blind
    intro i ne
    unfold draw
    split
    · rw [ev]
    · rename_i hi
      apply congrArg (reduce e)
      exact congrFun (congrArg Prod.fst eq) ⟨⟨i.val-3,by omega⟩,fun a => ne
        (Fin.ext (by have ha : i.val-3 = j.val-3 := congrArg Fin.val a; omega))⟩

theorem toReal {A : Type} [Fintype A] [Nonempty A] {P : A → Prop} {c : ℚ}
    (h : prob (event P) ≤ c) : chance (uniformOfFintype A) P ≤ (c : ℝ) :=
  marginal P id h rfl

theorem predict18 : Predict (uniformOfFintype Pool) (draw e) (accepted : ℝ) := by
  intro j f hf
  exact toReal (whole e j f fun u v hu => hf u v (fun i hi => hu i hi.ne'))

theorem screens18 (f : MvPolynomial (Fin 18) F) {d : ℕ} (hf : f ≠ 0) (hd : f.totalDegree ≤ d) :
    ∃ s : Screen (uniformOfFintype Pool) F (Pool → Prop) 18 d (accepted : ℝ), ∃ c : Chain s,
      ∀ i, c.state (Fin.last 18) i = MvPolynomial.eval (draw e i) f :=
  construct (predict18 e) f hf hd

#print axioms whole
#print axioms predict18
#print axioms screens18
end V2.ZK.Honest.Trial.Sampling
