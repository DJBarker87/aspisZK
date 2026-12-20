import Priv.P12.Nodes
import Priv.P10.Trace

noncomputable section
namespace V2.ZK.Honest.Trial.Four
open PMF Sound Sound.RO MvPolynomial Concrete.Fibre Concrete.Fibre.Four
open scoped Classical V2.Sound.Concrete
set_option autoImplicit false
set_option maxRecDepth 2048
local notation "μ" => uniformOfFintype Pool

set_option linter.constructorNameAsVariable false in
/-- Condition on all draws except the scan. The polynomial can change
with the conditioning value. -/
theorem varying (bad : Pool → Prop) (d : ℕ)
    (cert : ∀ y : Lines.Other, ∃ f : Poly, f ≠ 0 ∧ f.totalDegree ≤ d ∧
      ∀ v, bad (Lines.apart.symm (v,y)) → eval (Lines.values v) f = 0) :
    chance μ bad ≤ ((d : ℚ) / (2097152-20) : ℚ) := by
  apply Sampling.toReal
  let D := fun y => event fun v => bad (Lines.apart.symm (v,y))
  have h (y) : prob (D y) ≤ (d : ℚ) / (2097152-20) := by
    obtain ⟨f,hf,hd,c⟩ := cert y
    let P := fun v : ScanWords => eval (Lines.values v) f = 0
    apply le_trans (b := prob (event P))
    · apply prob_mono
      intro v hv
      unfold D at hv
      rw [occurs] at hv ⊢
      exact c v hv
    rw [← fst (Y := Lines.Other) P,← transport Lines.apart (fun x => P x.1)]
    apply Lines.rational
    change chance μ (fun i => eval (Lines.nodes i) f = 0) ≤ _
    have t := Lines.rootCost Lines.predict21 (by norm_num) f hf hd
    push_cast
    exact t.trans_eq (by ring)
  apply le_trans _ (V2.Sound.sections Lines.apart D h)
  apply prob_mono
  intro x hx
  unfold D
  rw [occurs,occurs,Prod.mk.eta,Equiv.symm_apply_apply]
  rwa [occurs] at hx

variable (e : Fin orderF ≃ F)
local notation "pt" => (fun i => pointsOf e Domain.node (remaining i))
local notation "a" => model e Domain.node

def miss (i : Pool) := (a i).scan ≠ none ∧ allFour (fixedPoints e i) ∧ ¬allFour (pt i)

theorem scanCost : chance μ (miss e) ≤ (188190/(2097152-20) : ℚ) := by
  apply varying _ 188190
  intro y
  by_cases ex : ∃ v, miss e (Lines.apart.symm (v,y))
  · obtain ⟨v,hv⟩ := ex
    obtain ⟨f,nz,deg,test⟩ := testNodes _ fixedNodes hv.2.1
    refine ⟨f,nz,deg,?_⟩
    intro w hw
    by_contra ne
    let i := Lines.apart.symm (w,y)
    have someSet : chooseSet i.1.2 ≠ none := hw.1
    obtain ⟨q,hq⟩ := Option.ne_none_iff_exists'.mp someSet
    obtain ⟨π,hπ⟩ := Lines.reorder e i q hq
    have alive := test (Lines.values w) ne
    rw [replaceScan e y v w] at alive
    have eq : Lines.values w = (pt i).node ∘ π := funext hπ
    rw [eq] at alive
    exact hw.2.2 (Concrete.Fibre.Four.reorder (pt i) π alive)
  · exact ⟨1,one_ne_zero,by rw [totalDegree_one]; decide,
      fun w hw => (ex ⟨w,hw⟩).elim⟩

def cost : ℚ := 188190/(2097152-20) + Rate.trace + (8192+54176+99566)*accepted +
  2*Sound.atom + Rate.circle + Rate.scan

theorem upper : cost < 897443/10000000 := by
  have ha : Sound.atom ≤ 1/2^70 := (le_div_iff₀ (by positivity)).mpr small_atom
  have hb : 0 < base := lt_of_lt_of_le (by norm_num) base_lower
  have h : base * Sound.atom ≤ 1/2^39 := by
    apply (mul_le_mul_of_nonneg_left ha hb.le).trans
    unfold base
    norm_num
  have hp : (base * Sound.atom)^16 ≤ 1/2^39 :=
    (pow_le_of_le_one (mul_nonneg hb.le atom_nonneg) (h.trans (by norm_num))
      (by decide : (16:ℕ) ≠ 0)).trans h
  have ht : Rate.trace ≤ (15870/(2^31-1))*(1+1/2^95) :=
    mul_le_mul_of_nonneg_left Rate.density_bound (div_nonneg (by norm_num) hb.le)
  have hs : Rate.scan ≤ 1/2^70 :=
    one_div_le_one_div_of_le (by positivity) (pow_le_pow_right₀ (by norm_num) (by decide))
  unfold cost Rate.circle
  linarith only [ht,ha,hp,hs,accepted_bound.2]

#print axioms varying
#print axioms scanCost
#print axioms upper
end V2.ZK.Honest.Trial.Four
