import AspisRRSalt150Derivation
import AspisRRSalt150Union

set_option autoImplicit false
noncomputable section
namespace AspisRR.RoundSalt150
open FS FS2 AspisV8PairedCommitment AspisR1
open AspisV8R19.DuplexFrames AspisV8R19.SourceDuplexStep
open AspisV8R19.MemoizedProgramLaw AspisV8R19.OracleProgramOps
open AspisV8R19.OracleResampling
open OraclePortStoredExperimentC4 AspisRR.Round196
open AspisRR.RoundSalt2 AspisRR.RoundSalt3 AspisRR.RoundSalt17
open AspisRR.RoundSalt143 AspisRR.RoundSalt144 AspisRR.RoundSalt145
open AspisRR.RoundSalt146 AspisRR.RoundSalt147 AspisRR.RoundSalt148 AspisRR.RoundSalt149
attribute [local instance] Classical.propDecidable

def hasThree (d a b : Bytes) (log : List (Bytes × State)) : Prop :=
  d ∈ log.map Prod.fst ∨ a ∈ log.map Prod.fst ∨ b ∈ log.map Prod.fst

/-- A list-level first-hit split. Neither query inputs nor their answers are
restricted. The next input is tested before its answer is obtained. -/
theorem first_three (d a b : Bytes) (log : List (Bytes × State))
    (hit : hasThree d a b log) :
    (∃ q, q < log.length ∧ ¬ hasThree d a b (log.take q) ∧
      ((log[q]?).map Prod.fst |>.getD []) = d) ∨
    (∃ q, q < log.length ∧ ¬ hasThree d a b (log.take q) ∧
      (((log[q]?).map Prod.fst |>.getD []) = a ∨
       ((log[q]?).map Prod.fst |>.getD []) = b)) := by
  induction log with
  | nil => simp [hasThree] at hit
  | cons av log ih =>
    by_cases hd : av.1 = d
    · left; exact ⟨0,by simp,by simp [hasThree],by simp [hd]⟩
    · by_cases ha : av.1 = a
      · right; exact ⟨0,by simp,by simp [hasThree],Or.inl (by simp [ha])⟩
      · by_cases hb : av.1 = b
        · right; exact ⟨0,by simp,by simp [hasThree],Or.inr (by simp [hb])⟩
        · have tail : hasThree d a b log := by
            simpa only [hasThree, List.map_cons, List.mem_cons, Ne.symm hd, Ne.symm ha,
              Ne.symm hb, false_or] using hit
          have absent (q : Nat) (no : ¬ hasThree d a b (log.take q)) :
              ¬ hasThree d a b ((av :: log).take (q+1)) := by
            simpa only [List.take_succ_cons, hasThree, List.map_cons, List.mem_cons,
              Ne.symm hd, Ne.symm ha, Ne.symm hb, false_or] using no
          rcases ih tail with ⟨q,hq,no,next⟩ | ⟨q,hq,no,next⟩
          · left
            exact ⟨q+1,by simpa using Nat.succ_lt_succ hq,absent q no,by simpa using next⟩
          · right
            exact ⟨q+1,by simpa using Nat.succ_lt_succ hq,absent q no,by simpa using next⟩

def openingData (shown : ShowPlan) {n : Nat} (m : Fin n) (k : Fin 8)
    (f : Fin 3) (i : Fin 262144) (d : Observation) : Prop :=
  d.2.1 = .accepted k.val → ∀ j ∈ shown m.val k.val (rootsOf d.1) f, j ≠ i

def queriedData {Private : Type} {n : Nat} (D : OrderedData Private) (shown : ShowPlan)
    (s : Fin (8*n) → NZ) (v : Values n) (m : Fin n) (k : Fin 8)
    (f : Fin 3) (i : Fin 262144) (r : State) (d : Observation) : Prop :=
  openingData shown m k f i d ∧
  hasThree (derivAddress (inventoryData D) s (coordinate m k f i))
    (familyLeaf f (familyAt d.1 f).payload (saltsAt v m k f) i.val).address
    (familyLeaf f (familyAt d.1 f).payload (Function.update (saltsAt v m k f) i r) i.val).address
    d.2.2.1

/-- The actual queried event splits into an installed seed-address read or a
first leaf read with exactly the round-149 opening and three-input no-read mask. -/
theorem queried_first_split {Private : Type} {n : Nat} (D : OrderedData Private)
    (shown : ShowPlan) (s : Fin (8*n) → NZ) (v : Values n) (m : Fin n) (k : Fin 8)
    (f : Fin 3) (i : Fin 262144) (r : State) (base : Input) (Z : Nat)
    (d : Observation) (budget : d.2.2.1.length ≤ Z)
    (hit : queriedData D shown s v m k f i r d) :
    touches (derivDanger D s) d.2.2.1 ∨ leafBefore D shown s v m k f i r base Z d := by
  rcases first_three _ _ _ d.2.2.1 hit.2 with ⟨q,hq,no,next⟩ | ⟨q,hq,no,next⟩
  · left
    have someRead := List.getElem?_eq_getElem (Nat.lt_of_lt_of_le hq (le_refl _))
    refine ⟨d.2.2.1[q],List.getElem_mem hq,coordinate m k f i,?_⟩
    simpa only [someRead, Option.map_some, Option.getD_some] using next.symm
  · right
    refine ⟨⟨q,Nat.lt_of_lt_of_le hq budget⟩,?_,next⟩
    exact ⟨hit.1,no⟩

#print axioms first_three
#print axioms queried_first_split
end AspisRR.RoundSalt150
end
