import BinaryEnumeration42a
noncomputable section
open scoped BigOperators
namespace I3
open PTOP.EarlyRows
set_option maxHeartbeats 500000
set_option maxRecDepth 4096

theorem sum_bitList42 {F : Type*} [Field F] (n : Nat) (f : List F → F) :
    (∑ a ∈ Finset.range (2^n), f (bitList42 n a)) = cube n f := by
  induction n generalizing f with
  | zero => simp [bitList42, cube]
  | succ n ih =>
    have hp : (2:Nat)^(n+1)=2^n+2^n := by rw [pow_succ]; omega
    rw [hp, Finset.sum_range_add]
    have hl : (∑ a ∈ Finset.range (2^n), f (bitList42 (n+1) a)) =
        ∑ a ∈ Finset.range (2^n), f (0 :: bitList42 n a) := by
      apply Finset.sum_congr rfl
      intro a ha
      rw [bitList42_low n a (Finset.mem_range.mp ha)]
    have hh : (∑ a ∈ Finset.range (2^n), f (bitList42 (n+1) (2^n+a))) =
        ∑ a ∈ Finset.range (2^n), f (1 :: bitList42 n a) := by
      apply Finset.sum_congr rfl
      intro a ha
      rw [Nat.add_comm (2^n) a, bitList42_high n a (Finset.mem_range.mp ha)]
    rw [hl, hh, ih (fun s => f (0::s)), ih (fun s => f (1::s))]
    rfl

#print axioms sum_bitList42
end I3
