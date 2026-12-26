import extract10.Machine

noncomputable section
namespace V2Model.Extract10
open V2.Redirect2
open scoped Classical V2.Sound.Concrete
set_option autoImplicit false
set_option maxRecDepth 4096
set_option synthInstance.maxSize 4096

def bit (p : Prop) : ℝ := if p then 1 else 0

/-- Either return any register or run the bounded search instruction. -/
def result (a : Machine) (loc : Option Reg) (u : Port) : Key :=
  match loc with
  | some r => (run (Function.update (family ∘ a.publicKeys) a.slot u)
      a.code.body (fun _ => 0)).val r
  | none => a.output u

inductive Test
  | zero (r : Reg)
  | equal (r : Reg) (x : Key)
  | verify (loc : Option Reg)

def accept (a : Machine) (d : Test) (u : Port) : Prop :=
  match d with
  | .zero r => result a (some r) u = 0
  | .equal r x => result a (some r) u = x
  | .verify loc => owner (result a loc u) = u.1

/-- Ordinary single-key PRF advantage. A uniform port assigns a uniform
word to each input of Unit ⊕ Side independently. -/
def PRF (F : Key → Port) (v : ℕ) (δ : ℝ) :=
  ∀ (a : Machine) (d : Test), a.work ≤ v →
    |avg (fun x => bit (accept a d (F x))) - avg (fun u => bit (accept a d u))| ≤ δ

/-- Random-input Pre for a fixed function. The independent private
random tape supplies a consistent random word at each side address. -/
def Pre (H : Key → Key) (v : ℕ) (ε : ℝ) :=
  ∀ (a : Machine) (loc : Option Reg), a.work ≤ v →
    avg (fun u : Port => bit (H (result a loc (H u.1, u.2)) = H u.1)) ≤ ε

/-- Successful uniform targets inject into successful random inputs
by retaining the private tape and taking the returned preimage. -/
theorem uniform_le {A₀ B₀ : Type} [Fintype A₀] [Fintype B₀]
    (H : A₀ → A₀) (f : A₀ × B₀ → A₀) :
    avg (fun u => bit (H (f u) = u.1)) ≤
      avg (fun u : A₀ × B₀ => bit (H (f (H u.1,u.2)) = H u.1)) := by
  let A := Finset.univ.filter (fun u : A₀ × B₀ => H (f u) = u.1)
  let B := Finset.univ.filter (fun u : A₀ × B₀ => H (f (H u.1,u.2)) = H u.1)
  have good (u : A₀ × B₀) (hu : u ∈ A) : H (f u) = u.1 := (Finset.mem_filter.mp hu).2
  have le : A.card ≤ B.card := by
    apply Finset.card_le_card_of_injOn (fun u => (f u,u.2))
    · intro u hu
      change (f u,u.2) ∈ B
      simp only [B,Finset.mem_filter,Finset.mem_univ,true_and,good u hu,Prod.mk.eta]
    · intro u hu v hv e
      exact Prod.ext ((good u hu).symm.trans ((congrArg H (congrArg Prod.fst e)).trans
        (good v hv))) (Prod.mk.inj e).2
  unfold avg bit
  apply div_le_div_of_nonneg_right _ (Nat.cast_nonneg _)
  simp only [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_one]
  exact Nat.cast_le.mpr le

theorem single {v : ℕ} {ε δ : ℝ}
    (pre : Pre owner v ε) (prf : PRF family v δ) (a : Machine) (cost : a.work ≤ v) :
    avg (fun x => bit (owner (a.output (family x)) = owner x)) ≤ ε + δ := by
  have gap := (abs_le.mp (prf a (.verify none) cost)).2
  have sim := (uniform_le owner a.output).trans (pre a none cost)
  exact (sub_le_iff_le_add'.mp gap).trans (add_le_add_left sim _)

variable {h k v t : ℕ} {ε δ : ℝ}

/-- Swapping an independent key into slot j preserves the joint law.
The old slot becomes the spare independent draw. -/
def swap (j : Fin h) : Keys h × Key ≃ Keys h × Key :=
  let f := fun u : Keys h × Key => (Function.update u.1 j u.2,u.1 j)
  have inv : Function.Involutive f := by
    rintro ⟨x,y⟩
    simp [f]
  ⟨f,f,inv,inv⟩

theorem resample (j : Fin h) (f : Keys h → ℝ) :
    avg f = avg (fun x => avg (fun y => f (Function.update x j y))) := by
  have eq : (∑ u : Keys h × Key, f u.1) =
      ∑ u : Keys h × Key, f (Function.update u.1 j u.2) :=
    Fintype.sum_equiv (swap j) _ _ (fun u => by simp [swap])
  rw [Fintype.sum_prod_type,Fintype.sum_prod_type] at eq
  unfold avg
  rw [← Finset.sum_div, ← eq]
  simp only [Finset.sum_const,Finset.card_univ,nsmul_eq_mul,← Finset.mul_sum]
  rw [mul_div_cancel_left₀ _ (Nat.cast_ne_zero.mpr Fintype.card_ne_zero)]

def hit (c : Code k) (x : Keys h) (j : Fin h) :=
  ∃ i, owner (read c (family ∘ x) i) = owner (x j)

theorem perSlot (pre : Pre owner (t + overhead h k) ε)
    (prf : PRF family (t + overhead h k) δ)
    (c : Code k) (cost : bill c.body ≤ t) (j : Fin h) :
    avg (fun x => bit (hit c x j)) ≤ ε + δ := by
  rw [resample j]
  refine (avg_mono (g := fun _ => ε + δ) ?_).trans_eq (avg_const _)
  intro x
  refine le_trans ?_ (single pre prf (embed c x j) (Nat.add_le_add_right cost _))
  apply avg_mono
  intro y
  rw [simulate]
  by_cases e : hit c (Function.update x j y) j
  · rw [bit, ite_eq_left e]
    obtain ⟨i,hi⟩ := e
    rw [Function.update_self] at hi
    exact le_of_eq (ite_eq_left (pick_hit _ _ _ (List.mem_map.mpr
      ⟨i,List.mem_finRange _,rfl⟩) hi)).symm
  · simp only [bit,ite_eq_right e]
    split <;> norm_num

theorem many (pre : Pre owner (t + overhead h k) ε)
    (prf : PRF family (t + overhead h k) δ) (c : Code k) (cost : bill c.body ≤ t) :
    avg (fun x : Keys h => bit (∃ j, hit c x j)) ≤ h * (ε + δ) := by
  have sub (x : Keys h) : bit (∃ j, hit c x j) ≤ ∑ j, bit (hit c x j) := by
    have nn (j) (_ : j ∈ Finset.univ) : 0 ≤ bit (hit c x j) := by
      unfold bit
      split <;> norm_num
    by_cases e : ∃ j, hit c x j
    · rw [bit,ite_eq_left e]
      obtain ⟨j,hj⟩ := e
      exact (show (1 : ℝ) ≤ bit (hit c x j) by simp [bit,hj]).trans
        (Finset.single_le_sum nn (Finset.mem_univ j))
    · rw [bit,ite_eq_right e]
      exact Finset.sum_nonneg nn
  refine (avg_mono sub).trans ?_
  have le := Finset.sum_le_sum (s := Finset.univ) (fun j _ => perSlot pre prf c cost j)
  simp only [avg,← Finset.sum_div,Finset.sum_const,Finset.card_univ,Fintype.card_fin,
    nsmul_eq_mul] at le
  unfold avg
  rw [Finset.sum_comm]
  exact le

#print axioms uniform_le
#print axioms single
#print axioms resample
#print axioms perSlot
#print axioms many
end V2Model.Extract10
