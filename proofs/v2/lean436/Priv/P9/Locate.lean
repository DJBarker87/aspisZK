import Priv.P9.Locator

noncomputable section
namespace V2.ZK.Hybrid.Lazy.Forest.Derivation.Extended.Schedule
open Sound.RO Sound.RO.Exchange Strict.Sequential
open scoped Classical
set_option autoImplicit false
variable (s : Stops)

theorem affine (n : ℕ) (lo : 134 ≤ n) (hi : n < 192) :
    locates n (parentAt s n) (operation s n) := by
  have eq : parentAt s n = 133 := by unfold parentAt beginAt; split_ifs <;> omega
  rw [eq,operation,if_neg (by omega),if_neg (by omega),if_neg (by omega),
    dif_neg (by omega),if_neg (by omega),if_neg (by omega),if_neg (by omega),if_pos hi]
  simp only [locates,locateRead,show (133:ℕ) ≠ 82 by decide,if_false,List.length_cons,List.length_nil]
  rw [UInt8.toNat_ofNat_of_lt' (show (n-134)/2+1 < 256 by omega),
    UInt8.toNat_ofNat_of_lt' (show (n-134)%2 < 256 by omega)]
  omega

theorem scan (n : ℕ) (lo : 205 ≤ n) (hi : n < 221) :
    locates n (parentAt s n) (operation s n) := by
  have eq : parentAt s n = 204+2*((n-205)/2) := by
    rw [parentAt,if_neg (by omega),if_neg (by omega),endAt,if_neg (by omega),if_pos hi]
  rw [eq]
  simp (disch := omega) only [operation,if_neg,dif_neg,if_pos]
  split
  · split
    · exact ⟨by change n = 204+2*((n-205)/2)+1; omega,by decide,by decide⟩
    · simp (disch := omega) only [locates,locateRead,if_neg,List.length_cons,List.length_nil]
      omega
  · trivial

attribute [local irreducible] locates in
theorem last (n : ℕ) (lo : 224 ≤ n) (hi : n < 245) :
    locates n (parentAt s n) (operation s n) := by
  simp (disch := omega) only [operation,if_neg,dif_neg,parentAt,endAt]
  have row : locateRow (49+(n-224)/3) = 224+3*((n-224)/3) := by
    unfold locateRow
    split_ifs <;> omega
  refine triple ((n-224)%3) (49+(n-224)/3) n (n-1-(if (n-224)%3 = 2 then 1 else 0)) ?_ ?_ ?_ ?_ ?_
  · omega
  · omega
  · omega
  · intro j; rw [row]; split <;> omega
  · split <;> omega

theorem valid (i : Fin 245) : locates i.val (parentAt s i.val) (operation s i.val) := by
  obtain ⟨n,h⟩ := i
  change locates n (parentAt s n) (operation s n)
  by_cases a : n < 83
  · exact early s n a
  by_cases b : n < 132
  · exact outside s n (by omega) (by omega)
  by_cases c : n ≥ 224
  · exact last s n c h
  by_cases d : n ≥ 221
  · have upper : n ≤ 223 := by omega
    have lower : 221 ≤ n := by omega
    interval_cases n <;> exact ⟨rfl,by decide⟩
  by_cases e : n ≥ 205
  · exact scan s n e (by omega)
  by_cases f : n ≥ 192
  · have upper : n ≤ 204 := by omega
    have lower : 192 ≤ n := by omega
    interval_cases n <;> exact ⟨rfl,by decide⟩
  by_cases g : n ≥ 134
  · exact affine s n g (by omega)
  have lower : 132 ≤ n := by omega
  have upper : n ≤ 133 := by omega
  interval_cases n
  · rfl
  · exact ⟨rfl,by decide⟩

#print axioms valid
end V2.ZK.Hybrid.Lazy.Forest.Derivation.Extended.Schedule
