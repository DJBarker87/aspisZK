import Sound.OOD
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Data.Set.Finite.Basic

open Finset Polynomial
open scoped Classical
noncomputable section
namespace V2.Sound

variable {I U : Type} [Fintype I] {d T : ℕ}

/-- Count ordered pairs of incidences at each point. A diagonal pair
contributes T, while each off-diagonal pair contributes at most d. -/
theorem incidence (L : Finset U) (S : U → Finset I) (hd : d ≤ T)
    (size : ∀ u ∈ L, (S u).card = T)
    (overlap : ∀ u ∈ L, ∀ v ∈ L, u ≠ v → (S u ∩ S v).card ≤ d) :
    (L.card*T)^2 ≤ Fintype.card I * (L.card * (L.card*d + (T-d))) := by
  let a := fun (u : U) (i : I) => if i ∈ S u then (1:ℕ) else 0
  let count := fun i => ∑ u ∈ L, a u i
  have total : ∑ i, count i = L.card*T := by
    unfold count
    rw [sum_comm]
    have each (u) (hu : u ∈ L) : ∑ i, a u i = T := by
      simp [a, size u hu]
    rw [sum_congr rfl each, sum_const, smul_eq_mul]
  have pair (u v : U) : ∑ i, a u i * a v i = (S u ∩ S v).card := by
    have eq (i : I) : a u i * a v i = if i ∈ S u ∩ S v then 1 else 0 := by
      by_cases h : i ∈ S u <;> simp [a,h]
    simp [eq, -mem_inter]
  have second : ∑ i, count i ^ 2 ≤ L.card * (L.card*d + (T-d)) := by
    have expand (i) : count i ^ 2 = ∑ u ∈ L, ∑ v ∈ L, a u i * a v i := by
      unfold count
      rw [sq, sum_mul]
      simp only [mul_sum]
    simp_rw [expand]
    rw [sum_comm]
    conv_rhs => rw [← smul_eq_mul, ← sum_const]
    apply sum_le_sum
    intro u hu
    rw [sum_comm]
    apply le_trans (b := ∑ v ∈ L, (d + if u = v then T-d else 0))
    · apply sum_le_sum
      intro v hv
      rw [pair]
      by_cases eq : u = v
      · subst v
        rw [inter_self, size u hu, if_pos rfl, Nat.add_sub_of_le hd]
      · rw [if_neg eq, add_zero]
        exact overlap u hu v hv eq
    · rw [sum_add_distrib, sum_const, smul_eq_mul, sum_ite_eq, if_pos hu]
  have cs := sum_mul_sq_le_sq_mul_sq (univ : Finset I) (fun _ => (1:ℕ)) count
  simp only [one_mul, total, one_pow, sum_const, card_univ, smul_eq_mul, mul_one] at cs
  exact cs.trans (Nat.mul_le_mul_left _ second)

theorem johnson_arithmetic {s n : ℕ} (strict : n*d < T^2)
    (h : (s*T)^2 ≤ n*(s*(s*d+(T-d)))) :
    s ≤ n*(T-d)/(T^2-n*d) := by
  by_cases he : s = 0
  · exact he ▸ Nat.zero_le _
  have h' : s*T^2 ≤ n*(s*d+(T-d)) := by
    apply Nat.le_of_mul_le_mul_left _ (Nat.pos_of_ne_zero he)
    rw [← mul_assoc, ← sq, ← mul_pow, mul_left_comm s n]
    exact h
  apply (Nat.le_div_iff_mul_le (Nat.sub_pos_of_lt strict)).mpr
  rw [Nat.mul_sub, Nat.sub_le_iff_le_add, mul_left_comm s n, add_comm, ← mul_add]
  exact h'

variable {J K : Type} [Field K]

/-- A tuple matches only at positions where all its coordinates agree. -/
def matching (x : I → K) (W : I → J → K) (d T : ℕ) : Set (J → K[X]) :=
  {u | (∀ j, (u j).natDegree ≤ d) ∧
    T ≤ (matchesAt x W u).card}
where
  matchesAt (x : I → K) (W : I → J → K) (u : J → K[X]) :=
    (univ : Finset I).filter fun i => ∀ j, (u j).eval (x i) = W i j

theorem johnson (x : I → K) (inj : Function.Injective x) (W : I → J → K)
    (hd : d ≤ T) (strict : Fintype.card I*d < T^2)
    (L : Finset (J → K[X])) (sub : ↑L ⊆ matching x W d T) :
    L.card ≤ Fintype.card I * (T-d) / (T^2 - Fintype.card I*d) := by
  have select (u : J → K[X]) : ∃ s : Finset I,
      u ∈ L → s ⊆ matching.matchesAt x W u ∧ s.card = T := by
    by_cases h : u ∈ L
    · obtain ⟨s,hs,hc⟩ := exists_subset_card_eq (sub h).2
      exact ⟨s,fun _ => ⟨hs,hc⟩⟩
    · exact ⟨∅,fun hu => (h hu).elim⟩
  choose S hs using select
  apply johnson_arithmetic strict
  apply incidence L S hd (fun u hu => (hs u hu).2)
  intro u hu v hv ne
  obtain ⟨s,sz,hit⟩ := agreement_roots ne (sub hu).1 (sub hv).1
  rw [← card_image_of_injective _ inj]
  refine (card_le_card ?_).trans sz
  intro y hy
  obtain ⟨i,hi,rfl⟩ := mem_image.mp hy
  obtain ⟨iu,iv⟩ := mem_inter.mp hi
  exact hit _ fun j => ((mem_filter.mp ((hs u hu).1 iu)).2 j).trans
    ((mem_filter.mp ((hs v hv).1 iv)).2 j).symm

theorem full_list (x : I → K) (inj : Function.Injective x) (W : I → J → K)
    (hd : d ≤ T) (strict : Fintype.card I*d < T^2) :
    ∃ L : Finset (J → K[X]), ↑L = matching x W d T ∧
      L.card ≤ Fintype.card I * (T-d) / (T^2 - Fintype.card I*d) := by
  have fin : (matching x W d T).Finite := by
    by_contra h
    obtain ⟨s,sub,card⟩ := Set.Infinite.exists_subset_card_eq h
      (Fintype.card I * (T-d) / (T^2 - Fintype.card I*d) + 1)
    exact Nat.not_succ_le_self _ (card ▸ johnson x inj W hd strict s sub)
  exact ⟨fin.toFinset, fin.coe_toFinset,
    johnson x inj W hd strict _ (by rw [fin.coe_toFinset])⟩

#print axioms full_list
#print axioms incidence
#print axioms johnson
end V2.Sound
