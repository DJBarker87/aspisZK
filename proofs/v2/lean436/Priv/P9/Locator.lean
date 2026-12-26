import Priv.P9.Program

noncomputable section
namespace V2.ZK.Hybrid.Lazy.Forest.Derivation.Extended.Schedule
open Sound.RO Sound.RO.Exchange Strict.Sequential
open scoped Classical
set_option autoImplicit false

def locateRow (r : ℕ) :=
  if r ≤ 27 then 1+3*r else if r = 30 then 133 else if r = 31 then 193
  else if r = 32 then 196 else if r = 33 then 200 else if r = 34 then 204
  else if r = 35 then 221 else 224+3*(r-49)

def locateRead (u : ℕ) (z : Bytes) : ℕ :=
  match z with
  | [1] => u+1
  | [2] => if u = 133 then 192 else if u = 196 ∨ u = 200 then u+3 else u+2
  | [1,j] => u+1+j.toNat
  | [1,i,j] => if u = 82 then 83+16*i.toNat+j.toNat else 134+2*(i.toNat-1)+j.toNat
  | [2,_,_,_] => 131
  | _ => 0

def locates (n u : ℕ) : Op → Prop
  | .start => n = 0
  | .reseedAt => n = 132
  | .absorb r => n = locateRow r ∧ r ≤ 55
  | .readAt z => n = locateRead u z ∧ 1 ≤ z.length ∧ z.length ≤ 4
  | .skip => True

theorem triple (j r n u : ℕ) (hj : j < 3) (hr : r ≤ 55) (pos : n = locateRow r+j)
    (prev : j ≠ 0 → u = locateRow r) (hu : u ≠ 133 ∧ u ≠ 196 ∧ u ≠ 200) :
    locates n u (tripleAt j r) := by
  rcases (show j = 0 ∨ j = 1 ∨ j = 2 by omega) with rfl|rfl|rfl
  · exact ⟨by omega,hr⟩
  · exact ⟨show n = u+1 by rw [prev (by decide),pos],by decide,by decide⟩
  · have eq : n = u+2 := by rw [prev (by decide),pos]
    change n = locateRead u [2] ∧ _
    exact ⟨by simp [locateRead,hu,eq],by decide,by decide⟩

variable (s : Stops)
theorem early (n : ℕ) (h : n < 83) :
    locates n (parentAt s n) (operation s n) := by
  rw [parentAt,if_pos (by omega),operation]
  by_cases nz : n = 0
  · rw [if_pos nz]; exact nz
  rw [if_neg nz]
  by_cases lt : n < 82
  · rw [if_pos lt]
    have row : locateRow ((n-1)/3) = 1+3*((n-1)/3) := if_pos (by omega)
    apply triple
    · omega
    · omega
    · omega
    · intro j; rw [row]; unfold beginAt; split_ifs <;> omega
    · unfold beginAt; split_ifs <;> omega
  · rw [if_neg lt,if_pos (by omega)]
    exact ⟨by change n = 82; omega,by decide⟩

theorem outside (n : ℕ) (lo : 83 ≤ n) (hi : n ≤ 131) :
    locates n (parentAt s n) (operation s n) := by
  have eq : parentAt s n = 82 := by
    rw [parentAt,if_pos (by omega),beginAt,if_neg (by omega),if_neg (by omega),if_pos hi]
  rw [eq,operation,if_neg (by omega),if_neg (by omega),if_neg (by omega)]
  by_cases lt : n < 131
  · rw [dif_pos lt]
    dsimp only
    split
    · simp only [locates,locateRead,if_true,List.length_cons,List.length_nil]
      rw [UInt8.toNat_ofNat_of_lt' (show (n-83)/16 < 256 by omega),
        UInt8.toNat_ofNat_of_lt' (show (n-83)%16 < 256 by omega)]
      omega
    · trivial
  · rw [dif_neg lt,if_pos (by omega)]
    exact ⟨by change n = 131; omega,by simp,by simp⟩

#print axioms early
#print axioms outside
end V2.ZK.Hybrid.Lazy.Forest.Derivation.Extended.Schedule
