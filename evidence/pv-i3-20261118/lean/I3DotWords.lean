import I3InternalRoundReadback
noncomputable section
namespace I3
open Aeneas Aeneas.Std Result ProverAspis PVQM31
open AspisV8R15.ExactTowerBase

theorem dot_word_accumulate (raw : U64) (q m : U32) (n : Nat)
    (hq : CanonM31 q) (hm : CanonM31 m) (hn : n≤3)
    (hr : raw.val≤n*(P-1)^2) :
    (U64.wrapping_add raw (U64.wrapping_mul (core.convert.num.FromU64U32.from q)
      (core.convert.num.FromU64U32.from m))).val=raw.val+q.val*m.val ∧
    raw.val+q.val*m.val≤(n+1)*(P-1)^2 := by
  have hq' : q.val≤P-1 := by have h : q.val<P := hq; omega
  have hm' : m.val≤P-1 := by have h : m.val<P := hm; omega
  have hprod : q.val*m.val≤(P-1)^2 := by nlinarith
  have hsum : raw.val+q.val*m.val≤(n+1)*(P-1)^2 := by nlinarith
  have hsum64 : raw.val+q.val*m.val<2^64 := by unfold P at *; nlinarith
  have hprod64 : q.val*m.val<2^64 := by omega
  have em : (U64.wrapping_mul (core.convert.num.FromU64U32.from q)
      (core.convert.num.FromU64U32.from m)).val=q.val*m.val := by
    rw [u64_wrap_mul_small _ _ (by simpa only [wide_word] using hprod64),wide_word,wide_word]
  exact ⟨by rw [u64_wrap_add_small _ _ (by rw [em]; exact hsum64),em],hsum⟩

#print axioms dot_word_accumulate
end I3
