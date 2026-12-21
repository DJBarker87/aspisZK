import model4.AllBlocks
import model4.Checks

noncomputable section
namespace V2Model.Withdrawal
open V2.Sound V2.Sound.IOP V2.Sound.IOP.Payment
open scoped Classical V2.Sound.Concrete
set_option maxRecDepth 4096
set_option maxHeartbeats 1500000

def levelCheck (j : Fin 20) : Prop :=
  ∀ k : Fin 10, if (5 : ℕ).testBit j.val then
    (value (16*(34+j.val)+12) k.val : M) = stmt.frontier j.val k
  else value (16*(34+j.val)) (10+k.val) =
    ((emptyRoots[j.val]?.getD [])[k.val]?.getD 0 : ℕ)

instance (j : Fin 20) : Decidable (levelCheck j) := by unfold levelCheck; infer_instance

theorem levelChecked (j : Fin 20) : levelCheck j := by
  fin_cases j <;> decide +kernel

variable {w : Witness M} (h : covers w)
local notation "A" => ordered V2.Sound.Geom.v2Geometry w
include h

theorem digestOfRow (r : ℕ) (k : Fin 10) :
    digests stmt r (cell A r) k = 0 := by
  have c : carry stmt = 1 := by decide
  unfold digests
  dsimp only
  rw [c]
  split
  · rename_i hl
    have eq (b : ℕ) (hb : b < 57) (d : Digest)
        (hv : ∀ i : Fin 10, (value (16*b+11) i.val : M) = d i) :
        (if r/16 = b then cell A r k.val - algebraMap M F (d k) else 0) = 0 := by
      split
      · rw [readCell allCertified h (by omega) (by unfold boundary; omega) (by omega),
          show r = 16*b+11 by omega,hv,sub_self]
      rfl
    rw [eq 56 (by decide) stmt.anchor (by decide),eq 26 (by decide) stmt.nullifier (by decide),
        ite_eq_right (by simp [stmt,pay] : ¬ (r/16 = 28 ∧ stmt.transfer = true)),
        eq 31 (by decide) stmt.change (by decide),eq 53 (by decide) stmt.nextRoot (by decide)]
    simp only [and_iff_right (by decide : 1 < 20)]
    rw [
        eq (33+1) (by decide) (stmt.after 1) (by decide)]
    simp only [add_zero]
  split
  · rename_i hb
    have e := levelChecked ⟨r/16-34,by omega⟩ k
    dsimp only at e
    rw [show 34+(r/16-34) = r/16 by omega] at e
    change (if (5 : ℕ).testBit (r/16-34) then _ else _) = 0
    split
    · rename_i bit
      rw [ite_eq_left bit] at e
      split
      · rw [show 16*(r/16)+12 = r by omega] at e
        rw [readCell allCertified h (by omega) (by unfold boundary; omega) (by omega), e,sub_self]
      rfl
    · rename_i bit
      rw [ite_eq_right bit] at e
      split
      · rw [show 16*(r/16) = r by omega] at e
        rw [readCell allCertified h (by omega) (by unfold boundary; omega) (by omega),e,map_natCast,sub_self]
      rfl
  rfl

theorem scalarOf (r i : ℕ) : scalar stmt r (cell A r) i = 0 := by
  unfold scalar
  simp only [show stmt.transfer = false from rfl, Bool.false_eq_true, false_and, or_false, true_and]
  split_ifs <;> try rfl
  all_goals subst r; rw [readCell allCertified h (by decide) (by decide) (by decide)]
  all_goals apply sub_eq_zero.mpr; apply congrArg (algebraMap M F); decide

#print axioms digestOfRow
#print axioms scalarOf
end V2Model.Withdrawal
