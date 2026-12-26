import model4.Checks

noncomputable section
namespace V2Model.Withdrawal
open V2.Sound V2.Sound.IOP V2.Sound.IOP.Payment
open scoped Classical V2.Sound.Concrete
set_option maxRecDepth 4096
set_option maxHeartbeats 1000000

local instance (b : ℕ) : Decidable (node b) := by unfold node; infer_instance
local instance (b : ℕ) : Decidable (note stmt b) := by unfold note; infer_instance
local instance (b : ℕ) : Decidable (fixed stmt b) := by unfold fixed; infer_instance

def width (b : ℕ) : ℕ :=
  if fixed stmt b then 0 else if b = 26 then 6 else if b = 2 ∨ b = 31 ∨ b = 28 then 8
  else if b = 0 ∨ node b then 10 else 14

theorem width_eq (b : ℕ) : width b = chunk stmt b := by
  unfold width chunk
  split_ifs <;> rfl

def initCheck (b : ℕ) : Prop :=
  ∀ j : Fin 24, let i := j.val;
    if node b then (¬ (10 ≤ i ∧ i < 20)) → value (16*b) i = (if i = 23 then 0x41531005 else 0)
    else if fixed stmt b ∨ note stmt b ∨ b = 0 ∨ b = 25 then
      value (16*b) i =
        (if i = 14 then
          if b = 0 then 0x41530001 else if b = 25 then 0x41530002 else
          if note stmt b then 0x41530003 else 0
        else if i = 15 then
          if b = 0 then 10 else if b = 25 then 20 else if note stmt b then 22 else 0
        else 0)
    else True

def padCheck (b : ℕ) : Prop :=
  ∀ j : Fin 24, width b ≤ j.val → value (16*b+12) j.val = 0

def pathCheck (l : ℕ) : Prop :=
  let r := 913+4*l
  let bit := value r 0
  (bit = 0 ∨ bit = 1) ∧ ∀ j : Fin 10, value (r+1) (10*bit+j.val) = value r (j.val+1)

instance (b : ℕ) : Decidable (initCheck b) := by unfold initCheck; infer_instance
instance (b : ℕ) : Decidable (padCheck b) := by unfold padCheck; infer_instance
instance (l : ℕ) : Decidable (pathCheck l) := by unfold pathCheck; infer_instance

variable {w : Witness M} (ok : ∀ b < 57, certified table b) (h : covers w)
local notation "A" => ordered V2.Sound.Geom.v2Geometry w
include ok h

theorem initialOf (checked : ∀ b : Fin 64, initCheck b.val)
    (r i : ℕ) (hr : r < 1024) (hl : r%16 = 0) (hi : i < 24) :
    initial stmt (r/16) (cell A r) i = 0 := by
  have e := checked ⟨r/16, by omega⟩ ⟨i,hi⟩
  dsimp only at e
  rw [show 16*(r/16) = r by omega] at e
  unfold initial
  rw [readCell ok h (by omega) (Or.inr (.inl hl)) hi]
  split
  · rename_i hn
    rw [ite_eq_left hn] at e
    split
    · rfl
    · rw [e (by assumption)]
      split <;> rw [map_natCast] <;> norm_num
  · rename_i hn
    rw [ite_eq_right hn] at e
    split
    · rename_i hf
      rw [ite_eq_left hf] at e
      rw [e]
      dsimp only
      simp only [apply_ite (algebraMap M F), Nat.cast_ite, map_natCast]
      split_ifs <;> norm_num
    · rfl

theorem paddingOf (checked : ∀ b : Fin 57, padCheck b.val)
    (r i : ℕ) (hb : r/16 < 57) (hl : r%16 = 12) (hi : i < 24)
    (hc : chunk stmt (r/16) ≤ i) : cell A r i = 0 := by
  rw [← width_eq] at hc
  have e := checked ⟨r/16,hb⟩ ⟨i,hi⟩ hc
  dsimp only at e
  rw [show 16*(r/16)+12 = r by omega] at e
  rw [readCell ok h (by omega) (by unfold boundary; omega) hi,e,Nat.cast_zero,map_zero]

theorem pathOf (checked : ∀ l : Fin 24, pathCheck l.val)
    (r i : ℕ) (hb : 57 ≤ r/16 ∧ r/16 < 63 ∧ r%4 = 1) :
    path (cell A r) (cell A (r+1)) i = 0 := by
  have e := checked ⟨(r-913)/4,by omega⟩
  unfold pathCheck at e
  dsimp only at e
  rw [show 913+4*((r-913)/4) = r by omega] at e
  have hz (c : ℕ) (hc : c < 24) := readCell ok h (r:=r) (by omega) (Or.inl (by omega)) hc
  have hy (c : ℕ) (hc : c < 24) := readCell ok h (r:=r+1) (by omega) (Or.inl (by omega)) hc
  unfold path
  rw [hz 0 (by decide)]
  rcases e with ⟨bit|bit, eq⟩
  · rw [bit,Nat.cast_zero,map_zero]
    split
    · exact zero_mul _
    split
    · have u := eq ⟨i-1,by omega⟩
      dsimp only at u
      rw [bit, mul_zero, zero_add, show i-1+1 = i by omega] at u
      rw [hy _ (by omega), hz _ (by omega),u,sub_self,mul_zero]
    split <;> simp
  · rw [bit,Nat.cast_one,map_one,sub_self]
    split
    · exact mul_zero _
    split
    · exact zero_mul _
    split
    · have u := eq ⟨i-11,by omega⟩
      dsimp only at u
      rw [bit, mul_one, show 10+(i-11) = i-1 by omega,show i-11+1 = i-10 by omega] at u
      rw [hy _ (by omega),hz _ (by omega),u,sub_self,mul_zero]
    rfl

#print axioms initialOf
#print axioms pathOf
end V2Model.Withdrawal
