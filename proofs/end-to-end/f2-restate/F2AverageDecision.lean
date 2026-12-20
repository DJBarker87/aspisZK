import F2AverageInstantiation

/-! Counted decision on the input of a single salt loop. A short
observation tape and an entropy error are different nontrigger exits. -/
set_option autoImplicit false
noncomputable section
namespace AspisE2E.F2Average
open Classical WitnessHardnessN1 F2Morning
open F2CountExt ExtractorCost IdealKeyRecovery
open F2WitnessIdeal (run_bind run_map qs_bind qs_map)
open AspisV8R15.ExactTowerBase (M31Exact)
open R0P (poseidonPermutation noteCommitment)
open M31RetryOutputFiber (Value)

def saltOf (xs : Fin 8 → Value) : Key := fun i => ZMod.finEquiv AspisV8R15.ExactTowerBase.P (xs i)

theorem saltOf_limbs (s : Key) : saltOf (limbs s) = s := by
  funext i
  exact (ZMod.finEquiv AspisV8R15.ExactTowerBase.P).apply_symm_apply _

theorem limbs_saltOf (xs : Fin 8 → Value) : limbs (saltOf xs) = xs := by
  funext i
  exact (ZMod.finEquiv AspisV8R15.ExactTowerBase.P).symm_apply_apply _

inductive Exit where
  | triggered
  | exhausted
  | failed
  | selected (s cm : Key)

def slot (a : Tuple) : Nat → Raw → PermQ M31Exact (Exit × Raw)
  | 0, t => .ret (.triggered,t)
  | k+1, t =>
    let y := readWords t 8
    match y.1 with
    | .entropyError => .ret (.failed,y.2)
    | .exhausted => .ret (.exhausted,y.2)
    | .returned xs =>
      (noteCommitmentQ a.owner a.value.val a.asset (saltOf xs)).bind fun cm =>
        if cm 7 = 0 then slot a k y.2 else .ret (.selected (saltOf xs) cm,y.2)

theorem slot_iff (a : Tuple) (k : Nat) (t r : Raw) :
    run poseidonPermutation (slot a k t) = (.triggered,r) ↔ saltPrefix a.commit k t r := by
  induction k generalizing t with
  | zero => simp [slot,run,saltPrefix]
  | succ k ih =>
    rw [slot,saltPrefix]
    cases hy : readWords t 8 with
    | mk out u =>
      cases out with
      | entropyError | exhausted => simp [run]
      | returned xs =>
        have h : run poseidonPermutation (noteCommitmentQ a.owner a.value.val a.asset (saltOf xs)) =
            a.commit (saltOf xs) :=
          (congrArg Prod.fst (eval_noteCommitment poseidonPermutation a.owner a.value.val a.asset
            (saltOf xs))).trans (noteCommitmentP_fst _ _ _ _)
        dsimp only
        rw [run_bind,h]
        constructor
        · split
          · next hz => exact fun ht => ⟨saltOf xs,u,by rw [limbs_saltOf],hz,(ih u).mp ht⟩
          · intro ht; cases ht
        · rintro ⟨s,v,e,hs,hv⟩
          cases e
          unfold rejects at hs
          rw [saltOf_limbs,ite_eq_left hs]
          exact (ih _).mpr hv

theorem slot_cost (F : PState → PState) (a : Tuple) (k : Nat) (t : Raw) :
    (qs F (slot a k t)).length ≤ 3*k ∧
    ((run F (slot a k t)).1 = .triggered → (qs F (slot a k t)).length = 3*k) := by
  induction k generalizing t with
  | zero => exact ⟨le_rfl,fun _ => rfl⟩
  | succ k ih =>
    rw [slot]
    cases hy : readWords t 8 with
    | mk out u =>
      cases out with
      | entropyError | exhausted => simp [run,qs]
      | returned xs =>
        have h : (qs F (noteCommitmentQ a.owner a.value.val a.asset (saltOf xs))).length = 3 :=
          (congrArg Prod.snd (eval_noteCommitment F a.owner a.value.val a.asset _)).trans
            (noteCommitmentP_snd _ _ _ _ _)
        dsimp only
        rw [qs_bind,run_bind,List.length_append,h]
        split
        · obtain ⟨h1,h2⟩ := ih u
          exact ⟨by omega,fun ht => by rw [h2 ht]; omega⟩
        · simp [qs,run]

#print axioms slot_iff
#print axioms slot_cost
end AspisE2E.F2Average
