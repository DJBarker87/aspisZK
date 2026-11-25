import AspisRRSalt150Slot

set_option autoImplicit false
noncomputable section
namespace AspisRR.RoundSalt150
open FS FS2 AspisV8PairedCommitment AspisR1
open AspisV8R19.DuplexFrames AspisV8R19.SourceDuplexStep
open AspisV8R19.MemoizedProgramLaw AspisV8R19.OracleProgramOps
open AspisV8R19.OracleResampling
open OraclePortStoredExperimentC4 AspisRR.Round196
open AspisRR.RoundSalt2 AspisRR.RoundSalt3 AspisRR.RoundSalt17
open AspisRR.RoundSalt145 AspisRR.RoundSalt146 AspisRR.RoundSalt147
open AspisRR.RoundSalt148 AspisRR.RoundSalt149
attribute [local instance] Classical.propDecidable
attribute [local irreducible] mean
attribute [local irreducible] observationProgram leafStep

theorem lazy_finite_union {O J : Type} [Fintype J]
    (p : Program Bytes State O) (t : Table Bytes State) (E : J → View Bytes State O → Prop) :
    lazyMean p t (fun z => if ∃ j, E j z then (1:ℚ) else 0) ≤
      ∑ j, lazyMean p t (fun z => if E j z then (1:ℚ) else 0) := by
  have sums (S : Finset J) (f : J → View Bytes State O → ℚ) :
      lazyMean p t (fun z => ∑ j ∈ S, f j z) = ∑ j ∈ S, lazyMean p t (f j) := by
    classical
    induction S using Finset.induction_on with
    | empty => simp only [Finset.sum_empty, FS.lazyMean_const]
    | @insert j S hj ih => simp only [Finset.sum_insert hj, FS.lazyMean_add, ih]
  rw [← sums]
  apply FS.lazyMean_mono
  intro z
  by_cases hit : ∃ j, E j z
  · obtain ⟨j,hj⟩ := hit
    have h := Finset.single_le_sum (f := fun j => if E j z then (1:ℚ) else 0)
      (fun _ _ => by split <;> norm_num) (Finset.mem_univ j)
    simpa only [ite_eq_left (show ∃ j, E j z from ⟨j,hj⟩), ite_eq_left hj] using h
  · rw [ite_eq_right hit]
    exact Finset.sum_nonneg (fun _ _ => by split <;> norm_num)

def leafBefore {Private : Type} {n : Nat} (D : OrderedData Private) (shown : ShowPlan)
    (s : Fin (8*n) → NZ) (v : Values n) (m : Fin n) (k : Fin 8)
    (f : Fin 3) (i : Fin 262144) (r : State) (base : Input) (Z : Nat)
    (d : Observation) : Prop :=
  ∃ q : Fin Z, leafStep D shown s v m k f i r (cutObservation base q.val d)

def leafBeforeMass {Private : Type} {n : Nat} (D : OrderedData Private) (shown : ShowPlan)
    (s : Fin (8*n) → NZ) (v : Values n) (m : Fin n) (k : Fin 8)
    (f : Fin 3) (i : Fin 262144) (r : State)
    (post : Reply → Program Bytes State Input) (base : Input) (Z : Nat) : ℚ :=
  lazyMean (observationProgram D s m k post) (reserved D s v)
    (fun z => if leafBefore D shown s v m k f i r base Z z.2 then 1 else 0)

/-- Sum over adversary read slots only. The first leaf hit is covered while
the derivation input and both leaf inputs are absent from its preceding log. -/
theorem leaf_before_bound {Private : Type} {n : Nat} (D : OrderedData Private)
    (shown : ShowPlan) (factors : PublishFactors D shown)
    (s : Fin (8*n) → NZ) (distinct : Function.Injective s)
    (m : Fin n) (k : Fin 8) (f : Fin 3) (i : Fin 262144)
    (post : Reply → Program Bytes State Input) (base : Input) (Z : Nat) :
    mean (fun v : Values n => mean (fun r : State =>
      if saltPairGood v (coordinate m k f i) r then
        leafBeforeMass D shown s v m k f i r post base Z else 0)) ≤
      2 * Z / (2:ℚ)^256 := by
  have point (v : Values n) (r : State) :
      (if saltPairGood v (coordinate m k f i) r then
        leafBeforeMass D shown s v m k f i r post base Z else 0) ≤
      ∑ q : Fin Z, if saltPairGood v (coordinate m k f i) r then
        slotMass D shown s v m k f i r post base q.val else 0 := by
    by_cases good : saltPairGood v (coordinate m k f i) r
    · simp only [ite_eq_left good, leafBeforeMass, leafBefore, slotMass]
      convert lazy_finite_union (observationProgram D s m k post) (reserved D s v)
        (fun q : Fin Z => fun z => leafStep D shown s v m k f i r
          (cutObservation base q.val z.2)) using 1
      apply FS.lazyMean_congr
      intro z
      by_cases hit : ∃ q : Fin Z, leafStep D shown s v m k f i r
          (cutObservation base q.val z.2)
      · split
        · rfl
        · rename_i no
          exact (no hit).elim
      · split
        · rename_i yes
          exact (hit yes).elim
        · rfl
    · simp only [ite_eq_right good, Finset.sum_const_zero, le_refl]
  calc
    _ ≤ mean (fun v : Values n => mean (fun r : State =>
        ∑ q : Fin Z, if saltPairGood v (coordinate m k f i) r then
          slotMass D shown s v m k f i r post base q.val else 0)) :=
      mean_mono (fun v => mean_mono (point v))
    _ = ∑ q : Fin Z, mean (fun v : Values n => mean (fun r : State =>
        if saltPairGood v (coordinate m k f i) r then
          slotMass D shown s v m k f i r post base q.val else 0)) := by
      simp only [RoundSalt9.mean_sum_fin]
    _ ≤ ∑ _q : Fin Z, 2/(2:ℚ)^256 :=
      Finset.sum_le_sum (fun q _ => leaf_slot_bound D shown factors s distinct m k f i post base q.val)
    _ = _ := by simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]; ring

#print axioms lazy_finite_union
#print axioms leaf_before_bound
end AspisRR.RoundSalt150
end
