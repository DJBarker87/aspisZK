import Priv.P8.Publication
import P6.Payload

noncomputable section
namespace V2.ZK.Honest.Trial.Sampling
open PMF V2.Sound V2.Sound.RO
open scoped Classical V2.Sound.Concrete
local instance : NeZero orderF := ⟨Fintype.card_ne_zero⟩
set_option autoImplicit false
set_option maxRecDepth 2048
local notation "a" => V2.Sound.atom
local notation "r" => Record.excluded

theorem atomCost : a ≤ accepted := by
  have hb : 0 ≤ base := (by norm_num : (0:ℚ) ≤ 200).trans base_lower
  have hm : base ≤ (2:ℚ)^69 :=
    (sub_le_self _ zero_le_one).trans (pow_le_pow_right₀ (by norm_num) (by decide : 31 ≤ 69))
  have pos := mul_le_mul_of_nonneg_left hm atom_nonneg
  have sm := small_atom
  rw [show 70 = 69+1 by decide,pow_succ,← mul_assoc] at sm
  have h : 0 < 1-base*a := by linarith only [pos,sm,mul_comm a base]
  apply (le_div_iff₀ h).mpr
  exact mul_le_of_le_one_right atom_nonneg (sub_le_self _ (mul_nonneg hb atom_nonneg))

variable (e : Fin orderF ≃ F)
abbrev Block := Fin 16 → Digest
/-- On exhaustion keep the first, excluded value. This completion
does not change any accepted triple. -/
def fill (x : Block) : F :=
  ((outsideDraw r (reduce e) 16 x).map Subtype.val).getD (reduce e (x 0))

theorem agreed (x : Triple) (t : Fin 3 ↪ Outside r)
    (h : circles e x = some t) (j : Fin 3) : fill e (x j) = (t j).val := by
  unfold circles triple at h
  split at h
  · rename_i ht
    obtain rfl := Option.some.inj h
    rw [fill,ht.choose_spec j]
    rfl
  contradiction

theorem noneFirst (x : Block) (h : outsideDraw r (reduce e) 16 x = none) :
    reduce e (x 0) ∈ r := by
  rw [outsideDraw] at h
  split at h <;> first | assumption | contradiction

set_option linter.constructorNameAsVariable false in
attribute [-instance] Fintype.decidablePiFintype in
theorem fillMass (y : F) : prob (event fun x => fill e x = y) ≤ accepted := by
  by_cases hy : y ∈ r
  · let u := Equiv.piSplitAt (0 : Fin 16) (fun _ => Digest)
    refine le_trans ?_ ((V2.Sound.sections u (fun _ => event (fun v => reduce e v = y))
      (fun _ => reduction e f_size y)).trans atomCost)
    apply prob_mono
    intro x hx
    rw [occurs,fill] at hx
    rw [occurs,occurs]
    cases h : outsideDraw r (reduce e) 16 x with
    | none => rw [h] at hx; exact hx
    | some t =>
      rw [h] at hx
      exact False.elim (t.property (by rw [show t.val = y from hx]; exact hy))
  have size : (Record.excluded.card : ℚ) = base := by
    rw [Record.excluded_size,p,Nat.cast_sub (by decide),Nat.cast_pow,Nat.cast_ofNat,Nat.cast_one]
    rfl
  refine le_trans ?_ (outside_mass r (reduce e) (reduction e f_size) size 16 ⟨y,hy⟩)
  apply prob_mono
  intro x hx
  rw [occurs,fill] at hx
  rw [occurs]
  cases h : outsideDraw r (reduce e) 16 x with
  | none =>
    rw [h] at hx
    have he : reduce e (x 0) = y := hx
    exact False.elim (hy (he ▸ noneFirst e x h))
  | some t =>
    rw [h] at hx
    exact congrArg some (Subtype.ext hx)

#print axioms atomCost
#print axioms agreed
#print axioms fillMass
end V2.ZK.Honest.Trial.Sampling
