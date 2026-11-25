import I3DigestReadback
import I3SelectorRow
noncomputable section
namespace I3
open Aeneas Aeneas.Std Result ProverAspis PVQM31 Polynomial
open AspisV8R15.ExactTowerBase
set_option backward.isDefEq.respectTransparency false

def digestLevelWord : Nat → Usize
  | 0 => 0#usize
  | n+1 => Usize.wrapping_add (digestLevelWord n) 1#usize

def digestShiftWord : Nat → U32
  | 0 => 0#u32
  | n+1 => U32.wrapping_add (digestShiftWord n) 1#u32

theorem digest_level_word (platform : I1.PlatformWord64) (n : Nat) (hn : n ≤ 20) :
    (digestLevelWord n).val=n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    have he := ih (by omega)
    simp only [digestLevelWord]
    rw [I2.wrap_add_small platform _ _ (by simp only [he]; change n+1 < 65536; omega),he]
    rfl

theorem digest_shift_word (n : Nat) (hn : n ≤ 20) : (digestShiftWord n).val=n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    have he := ih (by omega)
    simp only [digestShiftWord,U32.wrapping_add_val_eq,he,UScalar.size_def]
    change (n+1)%4294967296=n+1
    omega

#print axioms digest_level_word
#print axioms digest_shift_word
end I3
