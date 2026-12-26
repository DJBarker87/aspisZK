import extract7.Adaptive

noncomputable section
namespace V2Model.Extract8
open V2Model.FG V2Model.FG.Routed V2Model.FG.Chain V2Model.Redirect3 V2Model.B3
open V2.Redirect V2.Redirect2 V2.Campaign V2.SimSound3 V2.ZK3 V2Model.Extract7
open scoped Classical V2.Sound.Concrete
set_option autoImplicit false
set_option maxRecDepth 4096
set_option synthInstance.maxSize 4096

variable {h k : ℕ}

/-- Insert the six coordinates only in account j. -/
def pad (j : Fin h) : Tail →ₗ[V2.Sound.M] Keys h where
  toFun a i l := if i = j then (if e : l.val < 6 then a ⟨l.val,e⟩ else 0) else 0
  map_add' a b := by
    funext i l
    by_cases hi : i = j <;> by_cases hl : l.val < 6 <;> simp [hi,hl]
  map_smul' s a := by
    funext i l
    by_cases hi : i = j <;> by_cases hl : l.val < 6 <;> simp [hi,hl]

theorem part_pad (j : Fin h) (a : Tail) : projKeys (pad j a) j = a := by
  funext l
  change (if j = j then (if e : l.val < 6 then a ⟨l.val,e⟩ else 0) else 0) = a l
  simp

/-- E records an unlisted candidate. On E subtract the candidate from the
account prefix and keep all other coordinates. Require injectivity for all
differences, without testing for a key match. -/
def Separates (E : Keys h → Fin k → Tail → Prop) : Prop :=
  ∀ i j x y a b, E x i a → E y i b →
    x - pad j a = y - pad j b → x = y

def hits (E : Keys h → Fin k → Tail → Prop) (ij : Fin k × Fin h) :=
  V2.Sound.event fun x => E x ij.1 (projKeys x ij.2)

theorem perPair (E : Keys h → Fin k → Tail → Prop) (sep : Separates E)
    (i : Fin k) (j : Fin h) :
    (hits E (i,j)).card * Fintype.card Tail ≤ Fintype.card (Keys h) := by
  let f : (hits E (i,j)) × Tail → Keys h := fun z => z.1.val + pad j z.2
  have inj : Function.Injective f := by
    rintro ⟨⟨x,hx⟩,a⟩ ⟨⟨y,hy⟩,b⟩ eq
    change x + pad j a = y + pad j b at eq
    have e := congrFun (congrArg (fun z => projKeys z) eq) j
    simp only [map_add,Pi.add_apply,part_pad] at e
    have diff := congrArg (fun z => pad j z) e
    rw [map_add,map_add] at diff
    have same : x = y := sep i j x y _ _ (Finset.mem_filter.mp hx).2
      (Finset.mem_filter.mp hy).2 (by
        calc
          _ = (x + pad j a) - (pad j (projKeys x j) + pad j a) := by abel
          _ = _ := by rw [eq,diff]; abel)
    subst y
    have ab := add_left_cancel e
    subst b
    rfl
  simpa only [Fintype.card_prod,Fintype.card_coe] using Fintype.card_le_of_injective f inj

theorem perSubmission (E : Keys h → Fin k → Tail → Prop) (sep : Separates E) :
    mass (keys h) (fun x => ∃ i j, E x i (projKeys x j)) ≤
      (k*h : ℕ) / (Fintype.card Tail : ℝ) := by
  let H := fun x => ∃ i j, E x i (projKeys x j)
  have sub : V2.Sound.event H ⊆ Finset.univ.biUnion (hits E) := by
    intro x hx
    simp only [V2.Sound.event, Finset.mem_filter] at hx
    obtain ⟨i,j,he⟩ := hx.2
    exact Finset.mem_biUnion.mpr ⟨(i,j),Finset.mem_univ _,Finset.mem_filter.mpr ⟨Finset.mem_univ _,he⟩⟩
  have bound : (V2.Sound.event H).card * Fintype.card Tail ≤ k*h*Fintype.card (Keys h) := by
    refine (Nat.mul_le_mul_right _ ((Finset.card_le_card sub).trans Finset.card_biUnion_le)).trans ?_
    rw [Finset.sum_mul]
    calc
      _ ≤ ∑ _ij : Fin k × Fin h, Fintype.card (Keys h) := by
        apply Finset.sum_le_sum
        exact fun ij _ => perPair E sep ij.1 ij.2
      _ = _ := by simp
  have law := (yes_map_bool_eq_chance H).trans (prob_eq_chance H).symm
  rw [V2.Sound.prob,Rat.cast_div,Rat.cast_natCast,Rat.cast_natCast] at law
  refine law.trans_le ((div_le_div_iff₀ (by positivity) (by positivity)).mpr ?_)
  exact_mod_cast bound

#print axioms part_pad
#print axioms perPair
#print axioms perSubmission
end V2Model.Extract8
