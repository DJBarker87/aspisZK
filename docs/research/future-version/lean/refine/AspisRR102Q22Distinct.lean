import AspisRR102ReservedSampling
import AspisRR84SourceWidths

/-! Derive distinct squeeze inputs from logged chain linkage outside the
existing collision event. No distinctness premise is added to the protocol. -/
set_option autoImplicit false
noncomputable section
namespace AspisRR.Round102
open FS FS2 FS2.Duplex AspisV8PairedCommitment AspisR1
open AspisV8R19.DuplexFrames AspisV8R19.SourceDuplexStep
open AspisV8R19.MemoizedProgramLaw
attribute [local instance] Classical.propDecidable

def chainState (H : Bytes → State) (absorb : Bytes) : Nat → State
  | 0 => H absorb
  | n+1 => H (Fixed.advanceInput (chainState H absorb n))

theorem squeeze_eq_iff (s t : State) :
    Fixed.challengeInput s = Fixed.challengeInput t ↔ s = t := by
  constructor
  · intro eq; exact List.ofFn_injective (squeeze_injective eq)
  · exact congrArg Fixed.challengeInput

private theorem advance_eq_iff (s t : State) :
    Fixed.advanceInput s = Fixed.advanceInput t ↔ s = t := by
  constructor
  · intro eq
    have h := congrArg (fun xs : Bytes => xs.take 32) eq
    have byteEq : bytes s = bytes t := by simpa [Fixed.advanceInput,bytes_length] using h
    exact List.ofFn_injective byteEq
  · exact congrArg Fixed.advanceInput

/-- Equal states descend through equal advance inputs. At state zero the
absorb/advance frame separation forces the existing Coll alternative. -/
theorem chain_states_distinct {O : Type} (H : Bytes → State)
    (iv : State) (Q : Nat) (v : View Bytes State O)
    (consistent : ∀ av ∈ v.1, av.2 = H av.1)
    (budget : firstReads emptyTable v.1 ≤ Q)
    (noColl : ¬ BinCombinedMerkleCollision.Coll iv Q v)
    (x : AspisRR.Public) (absorb : Bytes) (kind : Round84.Kind)
    (frame : Round84.Frame x kind absorb) (notAdvance : kind ≠ .advance)
    (absorbRead : Read v.1 absorb)
    (advanceRead : ∀ n, n < 7 → Read v.1 (Fixed.advanceInput (chainState H absorb n))) :
    ∀ i j, i < j → j < 8 → chainState H absorb i ≠ chainState H absorb j := by
  have injective := AllAddressCollisionTrace.outputs_injective iv
    BinRawByteCollisionTargets.pred H v.1 Q consistent budget noColl
  intro i
  induction i with
  | zero =>
    intro j lt bound eq
    obtain ⟨k,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : j ≠ 0)
    have ne := Round84.frames_separate frame (Round84.Frame.advance (chainState H absorb k)) notAdvance
    exact injective absorb _ absorbRead (advanceRead k (by omega)) ne eq
  | succ i ih =>
    intro j lt bound eq
    obtain ⟨k,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : j ≠ 0)
    have inputs : Fixed.advanceInput (chainState H absorb i) =
        Fixed.advanceInput (chainState H absorb k) := by
      by_contra ne
      exact injective _ _ (advanceRead i (by omega)) (advanceRead k (by omega)) ne eq
    exact ih k (by omega) (by omega) ((advance_eq_iff _ _).mp inputs)

theorem q22_distinct_off_Coll {O : Type} (H : Bytes → State)
    (iv : State) (Q : Nat) (v : View Bytes State O)
    (consistent : ∀ av ∈ v.1, av.2 = H av.1)
    (budget : firstReads emptyTable v.1 ≤ Q)
    (noColl : ¬ BinCombinedMerkleCollision.Coll iv Q v)
    (x : AspisRR.Public) (absorb : Bytes) (kind : Round84.Kind)
    (frame : Round84.Frame x kind absorb) (notAdvance : kind ≠ .advance)
    (absorbRead : Read v.1 absorb)
    (advanceRead : ∀ n, n < 7 → Read v.1 (Fixed.advanceInput (chainState H absorb n))) :
    Round101.DistinctReservedCoordinates
      (fun b : Fin 8 => Fixed.challengeInput (chainState H absorb b.val)) := by
  intro i j eq
  have states := (squeeze_eq_iff _ _).mp eq
  apply Fin.ext
  by_contra ne
  rcases lt_or_gt_of_ne ne with lt | gt
  · exact chain_states_distinct H iv Q v consistent budget noColl x absorb kind frame
      notAdvance absorbRead advanceRead i j lt j.isLt states
  · exact chain_states_distinct H iv Q v consistent budget noColl x absorb kind frame
      notAdvance absorbRead advanceRead j i gt i.isLt states.symm

#print axioms squeeze_eq_iff
#print axioms chain_states_distinct
#print axioms q22_distinct_off_Coll
end AspisRR.Round102
end
