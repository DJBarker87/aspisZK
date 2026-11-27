import AspisDigDivisionLoop

set_option autoImplicit false
namespace AspisRefine.SamplerDivision
open Aeneas Aeneas.Std AspisX1

def value : List U32 → Nat
  | [] => 0
  | w :: ws => w.val + B*value ws

theorem value_append (xs ys : List U32) :
    value (xs++ys) = value xs + B^xs.length*value ys := by
  induction xs with
  | nil => simp [value]
  | cons w ws ih => simp only [List.cons_append, value, ih, List.length_cons, pow_succ]; ring

def prefixValue (a : Words) (n : Nat) : Nat := value (a.val.take n)

theorem prefix_succ (a : Words) (n : Nat) (hn : n < 8) :
    prefixValue a (n+1) = prefixValue a n + B^n*(SamplerDecode.limb a ⟨n,hn⟩).val := by
  have hl : n < a.val.length := by simpa using hn
  simp only [prefixValue, List.take_succ_eq_append_getElem hl, value_append,
    List.length_take, Array.property]
  rw [Nat.min_eq_left (by simpa using Nat.le_of_lt hn : n ≤ (8#usize).val)]
  simp only [value, Nat.mul_zero, Nat.add_zero, SamplerDecode.limb]

theorem pass_high (n : Nat) (h : n ≤ 8) (a : Words) (r : U64) (i : Fin 8)
    (hi : n ≤ i.val) :
    SamplerDecode.limb (pass n h a r).1 i = SamplerDecode.limb a i := by
  induction n generalizing a r with
  | zero => rfl
  | succ n ih =>
    dsimp only [pass]
    rw [ih (by omega) _ _ (by omega)]
    simp only [SamplerDecode.limb, Array.from_val]
    rw [List.getElem_set_ne (by omega)]

theorem prefix_set (a : Words) (n : Nat) (w : U32) :
    prefixValue (Array.from (a.val.set n w) (by simp)) n = prefixValue a n := by
  simp only [prefixValue, Array.from_val, List.take_set]
  rw [List.set_eq_of_length_le (by simp)]

/-- The complete long-division invariant on the actual array recursion.
The high remainder prefix plus the unprocessed low words equals P times
all produced quotient words plus the final remainder. -/
theorem pass_rank (n : Nat) (h : n ≤ 8) (a : Words) (r : U64) (hr : r.val < P) :
    r.val*B^n + prefixValue a n =
      P*prefixValue (pass n h a r).1 n + (pass n h a r).2.val := by
  induction n generalizing a r with
  | zero => simp [pass, prefixValue, value]
  | succ n ih =>
    let w := SamplerDecode.limb a ⟨n, by omega⟩
    let a' : Words := Array.from (a.val.set n (wordQuot r w)) (by simp)
    have hi := ih (by omega) a' (wordRem r w) (wordRem_bound r w hr)
    have hs : prefixValue a' n = prefixValue a n := prefix_set a n _
    have hh := pass_high n (by omega) a' (wordRem r w) ⟨n, by omega⟩ (Nat.le_refl n)
    have hw : SamplerDecode.limb a' ⟨n, by omega⟩ = wordQuot r w := by
      simp [a', SamplerDecode.limb, List.getElem_set_self]
    have he := Nat.mod_add_div (dividend r.val w.val) P
    rw [wordRem_val r w hr, hs] at hi
    have ht := prefix_succ (pass n (by omega) a' (wordRem r w)).1 n (by omega)
    rw [hh, hw, wordQuot_val r w hr] at ht
    change r.val * B^(n+1) + prefixValue a (n+1) =
      P*prefixValue (pass n (by omega) a' (wordRem r w)).1 (n+1) +
        (pass n (by omega) a' (wordRem r w)).2.val
    rw [prefix_succ a n (by omega), ht, pow_succ]
    change r.val * (B^n*B) + (prefixValue a n + B^n*w.val) = _
    unfold dividend at he hi ⊢
    have he' := congrArg (fun x => x*B^n) he
    nlinarith [he']

/-- Positional rank quotient/remainder equation for the actual emitted pass. -/
theorem div_pass_rank (a : Words) :
    let out := pass 8 (by omega) a 0#u64
    prefixValue out.1 8 = prefixValue a 8 / P ∧
    out.2.val = prefixValue a 8 % P := by
  have he := pass_rank 8 (by omega) a 0#u64 (by decide)
  have hb := pass_remainder_bound 8 (by omega) a 0#u64 (by decide)
  dsimp only
  simp only [show (0#u64).val = 0 by rfl, Nat.zero_mul, Nat.zero_add] at he
  dsimp only [P] at he hb ⊢
  constructor <;> omega

/-- Whole emitted-domain division refinement, including its Result outcome.
No input canonicality or platform-width hypothesis is required. -/
theorem qm31_div_pass_refines (a : Words) :
    ∃ (out : Words) (rem : U32),
      aspis_r1_cost_probe.sampler.qm31_div_pass a = .ok (out, rem) ∧
      prefixValue out 8 = prefixValue a 8 / P ∧
      rem.val = prefixValue a 8 % P ∧ rem.val < P := by
  obtain ⟨he, hc, hb⟩ := div_pass_total a
  obtain ⟨hq, hr⟩ := div_pass_rank a
  exact ⟨_, _, he, hq, hc.trans hr, by rw [hc]; exact hb⟩

#print axioms qm31_div_pass_refines
#print axioms value_append
#print axioms prefix_succ
#print axioms pass_high
#print axioms prefix_set
#print axioms pass_rank
#print axioms div_pass_rank
end AspisRefine.SamplerDivision
