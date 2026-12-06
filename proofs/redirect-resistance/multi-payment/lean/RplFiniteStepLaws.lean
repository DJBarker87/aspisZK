import RplFiniteTaskSwap
import ProgramFiniteSelection

/-! Pointwise laws for the actual finite coupling, with the full reader and
full oracle as observations. No infinite uniform table is used. -/
noncomputable section
open Classical
namespace ManySpend.Rpl
open PVSim.Prelude
open V1Close ManySpend.RplCoupling ManySpend.FiniteTree
open AspisV8R19.SourceDuplexStep AspisV8R19.DuplexFrames
set_option autoImplicit false
set_option maxHeartbeats 800000

variable (D : Finset Bytes) (C : Finset Slot) (blocked : Finset ↥D)
    (a : Task) (target : a.target ∈ C)
    (cover : ∀ tr : ↥C → State, taskAddress a (finiteSeed C tr) ∈ D)

def finiteTaskStep (t : FiniteTable D C) : FiniteTable D C :=
  guardedMove blocked (fun x => finiteTaskAddress D C a cover (seedPart x)) ⟨a.target,target⟩ t

theorem finiteTaskStep_seed_other (t : FiniteTable D C) (c : Slot) (hc : c ≠ a.target) :
    finiteSeed C (seedPart (finiteTaskStep D C blocked a target cover t)) c =
      finiteSeed C (seedPart t) c := by
  unfold finiteTaskStep guardedMove
  split
  · rfl
  · dsimp only [finiteSeed, flatReader, finiteReader]
    split
    · rename_i hm
      exact moveLabel_seed_other _ (⟨a.target,target⟩ : ↥C) ⟨c,hm⟩ t
        (fun heq => hc (congrArg Subtype.val heq))
    · rfl

theorem finiteTaskStep_oracle_other (outside : Bytes → State)
    (t : FiniteTable D C) (q : Bytes) (hq : q ≠ taskAddress a (finiteSeed C (seedPart t))) :
    extendTable D outside (oraclePart (finiteTaskStep D C blocked a target cover t)) q =
      extendTable D outside (oraclePart t) q := by
  by_cases hm : q ∈ D
  · simp only [extendTable, dif_pos hm]
    unfold finiteTaskStep guardedMove
    split
    · rfl
    · exact moveLabel_other _ (⟨a.target,target⟩ : ↥C) t ⟨q,hm⟩
        (fun heq => hq (congrArg Subtype.val heq))
  · simp only [extendTable, dif_neg hm]

theorem finiteTaskStep_install (outside : Bytes → State)
    (t : FiniteTable D C)
    (fresh : taskAddress a (finiteSeed C (seedPart t)) ∉ blocked.image Subtype.val) :
    extendTable D outside (oraclePart (finiteTaskStep D C blocked a target cover t))
      (taskAddress a (finiteSeed C (seedPart t))) = finiteSeed C (seedPart t) a.target := by
  have hf : finiteTaskAddress D C a cover (seedPart t) ∉ blocked := by
    intro h
    exact fresh (Finset.mem_image.mpr ⟨_,h,rfl⟩)
  change extendTable D outside (oraclePart (finiteTaskStep D C blocked a target cover t))
    (finiteTaskAddress D C a cover (seedPart t)).val = _
  rw [extendTable_inside]
  simp only [finiteTaskStep, guardedMove, if_neg hf]
  rw [show oraclePart (moveLabel (fun x : FiniteTable D C =>
      finiteTaskAddress D C a cover (seedPart x)) ⟨a.target,target⟩ t)
      (finiteTaskAddress D C a cover (seedPart t)) = seedPart t ⟨a.target,target⟩ from
    moveLabel_oracle _ _ _]
  simp only [finiteSeed, flatReader, finiteReader, dif_pos target]

end ManySpend.Rpl
end
#print axioms ManySpend.Rpl.finiteTaskStep_seed_other
#print axioms ManySpend.Rpl.finiteTaskStep_oracle_other
#print axioms ManySpend.Rpl.finiteTaskStep_install
