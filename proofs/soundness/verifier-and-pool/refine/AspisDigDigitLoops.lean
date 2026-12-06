import AspisDigWords

/-! The four/eight-pass loops, symbolically composed from the proved division
pass. All u32 input arrays are covered; canonicality is obtained for digits. -/
set_option autoImplicit false
namespace AspisRefine.SamplerDigits
open Aeneas Aeneas.Std AspisX1
open SamplerDivision

def quotient (a : Words) : Words := (pass 8 (by omega) a 0#u64).1
def residue (a : Words) : U32 := UScalar.cast .U32 (pass 8 (by omega) a 0#u64).2

theorem pass_eq (a : Words) : aspis_r1_cost_probe.sampler.qm31_div_pass a =
    .ok (quotient a, residue a) := (div_pass_total a).1

theorem quotient_rank (a : Words) : prefixValue (quotient a) 8 = prefixValue a 8 / P :=
  (div_pass_rank a).1

theorem residue_value (a : Words) : (residue a).val = prefixValue a 8 % P :=
  (div_pass_total a).2.1.trans (div_pass_rank a).2

theorem residue_bound (a : Words) : (residue a).val < P := by
  rw [residue_value]; exact Nat.mod_lt _ (by decide)

def iterate {m : Usize} : Nat → Nat → Words → Array U32 m → Words × Array U32 m
  | 0, _, a, ds => (a, ds)
  | n+1, i, a, ds => iterate n (i+1) (quotient a)
      (Array.from (ds.val.set i (residue a)) (by simp))

theorem four_body (a : Words) (ds : Array U32 4#usize) (i : Usize) (hi : i.val < 4) :
    aspis_r1_cost_probe.sampler.qm31_digits_loop1.body a ds i =
      .ok (.cont (quotient a, Array.from (ds.val.set i.val (residue a)) (by simp),
        Usize.wrapping_add i 1#usize)) := by
  have hg : i < 4#usize := hi
  have hl : i.val < ds.val.length := by simpa using hi
  simp only [aspis_r1_cost_probe.sampler.qm31_digits_loop1.body, if_pos hg,
    pass_eq, bind_ok, Array.update, Array.getElem?_Usize_eq,
    List.getElem?_eq_getElem hl, lift]
  rfl

theorem eight_body (a ds : Words) (i : Usize) (hi : i.val < 8) :
    aspis_r1_cost_probe.sampler.low_base_p_digits_loop1.body a ds i =
      .ok (.cont (quotient a, Array.from (ds.val.set i.val (residue a)) (by simp),
        Usize.wrapping_add i 1#usize)) := by
  have hg : i < 8#usize := hi
  have hl : i.val < ds.val.length := by simpa using hi
  simp only [aspis_r1_cost_probe.sampler.low_base_p_digits_loop1.body, if_pos hg,
    pass_eq, bind_ok, Array.update, Array.getElem?_Usize_eq,
    List.getElem?_eq_getElem hl, lift]
  rfl

theorem four_loop (n : Nat) (a : Words) (ds : Array U32 4#usize) (i : Usize)
    (h : i.val+n=4) : aspis_r1_cost_probe.sampler.qm31_digits_loop1 a ds i =
      .ok (iterate n i.val a ds).2 := by
  induction n generalizing a ds i with
  | zero =>
    have hn : ¬i < 4#usize := by change ¬i.val < 4; omega
    rw [aspis_r1_cost_probe.sampler.qm31_digits_loop1, loop]
    simp only [aspis_r1_cost_probe.sampler.qm31_digits_loop1.body, if_neg hn,
      bind_ok, iterate]
  | succ n ih =>
    have hi : i.val < 4 := by omega
    have hs := SamplerBounds.small_increment i (by omega)
    rw [aspis_r1_cost_probe.sampler.qm31_digits_loop1, loop]
    dsimp only
    rw [four_body a ds i hi]
    simp only [bind_ok]
    have hh := ih (quotient a) (Array.from (ds.val.set i.val (residue a)) (by simp))
      (Usize.wrapping_add i 1#usize) (by rw [hs]; omega)
    simpa only [aspis_r1_cost_probe.sampler.qm31_digits_loop1, iterate, hs] using hh

theorem eight_loop (n : Nat) (a ds : Words) (i : Usize)
    (h : i.val+n=8) : aspis_r1_cost_probe.sampler.low_base_p_digits_loop1 a ds i =
      .ok (iterate n i.val a ds) := by
  induction n generalizing a ds i with
  | zero =>
    have hn : ¬i < 8#usize := by change ¬i.val < 8; omega
    rw [aspis_r1_cost_probe.sampler.low_base_p_digits_loop1, loop]
    simp only [aspis_r1_cost_probe.sampler.low_base_p_digits_loop1.body, if_neg hn,
      bind_ok, iterate]
  | succ n ih =>
    have hi : i.val < 8 := by omega
    have hs := SamplerBounds.small_increment i (by omega)
    rw [aspis_r1_cost_probe.sampler.low_base_p_digits_loop1, loop]
    dsimp only
    rw [eight_body a ds i hi]
    simp only [bind_ok]
    have hh := ih (quotient a) (Array.from (ds.val.set i.val (residue a)) (by simp))
      (Usize.wrapping_add i 1#usize) (by rw [hs]; omega)
    simpa only [aspis_r1_cost_probe.sampler.low_base_p_digits_loop1, iterate, hs] using hh

theorem iterate_rank {m : Usize} (n i : Nat) (a : Words) (ds : Array U32 m) :
    prefixValue (iterate n i a ds).1 8 = prefixValue a 8 / P^n := by
  induction n generalizing i a ds with
  | zero => simp [iterate]
  | succ n ih =>
    simp only [iterate, ih, quotient_rank, Nat.div_div_eq_div_mul]
    rw [pow_succ, Nat.mul_comm]

/-- Digits already written below the current index are preserved. -/
theorem iterate_low {m : Usize} (n i j : Nat) (a : Words) (ds : Array U32 m)
    (hj : j < i) (hm : j < m.val) :
    (iterate n i a ds).2.val[j]'(by simpa using hm) = ds.val[j]'(by simpa using hm) := by
  induction n generalizing i a ds with
  | zero => rfl
  | succ n ih =>
    simp only [iterate]
    rw [ih (i+1) (quotient a) _ (by omega)]
    simp only [Array.from_val]
    rw [List.getElem_set_ne (by omega)]

theorem iterate_digit {m : Usize} (n i j : Nat) (a : Words) (ds : Array U32 m)
    (hij : i ≤ j) (hjn : j < i+n) (hm : j < m.val) :
    ((iterate n i a ds).2.val[j]'(by simpa using hm)).val =
      (prefixValue a 8 / P^(j-i)) % P := by
  induction n generalizing i a ds with
  | zero => omega
  | succ n ih =>
    by_cases he : j=i
    · subst j
      simp only [iterate]
      rw [iterate_low n (i+1) i _ _ (by omega) hm]
      have hl : i < ds.val.length := by simpa using hm
      simp only [Array.from_val, List.getElem_set_self (by simpa using hl : i < (ds.val.set i (residue a)).length)]
      rw [residue_value]
      simp
    · have hj : i+1 ≤ j := by omega
      simp only [iterate]
      rw [ih (i+1) (quotient a) _ hj (by omega), quotient_rank,
        Nat.div_div_eq_div_mul]
      have he : P * P^(j-(i+1)) = P^(j-i) := by
        rw [← pow_succ']; congr 1; omega
      rw [he]

#print axioms pass_eq
#print axioms quotient_rank
#print axioms residue_value
#print axioms residue_bound
#print axioms four_body
#print axioms eight_body
#print axioms four_loop
#print axioms eight_loop
#print axioms iterate_rank
#print axioms iterate_low
#print axioms iterate_digit
end AspisRefine.SamplerDigits
