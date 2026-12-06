import ComposeCheckZeroCore

noncomputable section
open Classical
namespace PTOP.ComposeCheckZero
open ComposeStop45P
open PVSim PVSim.Causal
open AspisV8R19.SourceDuplexStep AspisV8R19.DuplexFrames
set_option autoImplicit false
set_option maxHeartbeats 300000
set_option maxRecDepth 4096
attribute [local instance] Classical.propDecidable Classical.decEq
attribute [local irreducible] Semantic.rank

def rankCode (s : AspisV8R19.SourceDuplexStep.State) : Fin (256^32) := ⟨Semantic.rank s,rank_lt45 s⟩

theorem rankCode_surjective : Function.Surjective rankCode := by
  let e : _root_.Equiv AspisV8R19.SourceDuplexStep.State (Fin (256^32)) := Fintype.equivFinOfCardEq (by simpa only [State45] using card_state45)
  have hinj : Function.Injective (fun i : Fin (256^32) => rankCode (e.symm i)) := by
    intro i j h
    apply e.symm.injective
    exact rank_inj45 (congrArg Fin.val h)
  have hsurj := Finite.surjective_of_injective hinj
  intro n
  obtain ⟨i,hi⟩ := hsurj n
  exact ⟨e.symm i,hi⟩

def stateOfRank (n : Fin (256^32)) : AspisV8R19.SourceDuplexStep.State := Classical.choose (rankCode_surjective n)

theorem rank_stateOfRank (n : Fin (256^32)) : Semantic.rank (stateOfRank n) = n.val :=
  by
  have h : rankCode (stateOfRank n) = n := Classical.choose_spec (rankCode_surjective n)
  exact congrArg (fun z : Fin (256^32) => z.val) h

def challengeRank (q : Q4) : Nat :=
  (q 0).val + 2147483647 * ((q 1).val + 2147483647 * ((q 2).val + 2147483647 * (q 3).val))

theorem challengeRank_lt (q : Q4) : challengeRank q < 2147483647^4 := by
  have h0 := (q 0).isLt
  have h1 := (q 1).isLt
  have h2 := (q 2).isLt
  have h3 := (q 3).isLt
  unfold challengeRank
  norm_num only [Nat.reducePow]
  omega

/-- Every challenge has at least 2^128 distinct 32-byte preimages. This gives
room to avoid finitely many earlier oracle answers without changing a draw. -/
def challengeState (q : Q4) (k : Fin (2^128)) : AspisV8R19.SourceDuplexStep.State :=
  stateOfRank ⟨challengeRank q + 2147483647^4*k.val,by
    have hq := challengeRank_lt q
    have hk := k.isLt
    norm_num only [Nat.reducePow] at *
    omega⟩

theorem rank_challengeState (q : Q4) (k : Fin (2^128)) :
    Semantic.rank (challengeState q k) = challengeRank q + 2147483647^4*k.val :=
  rank_stateOfRank _

theorem sample_challengeState (q : Q4) (k : Fin (2^128)) :
    Semantic.sample (challengeState q k) = q := by
  funext i
  apply Fin.ext
  have hr := rank_challengeState q k
  have h0 := (q 0).isLt
  have h1 := (q 1).isLt
  have h2 := (q 2).isLt
  have h3 := (q 3).isLt
  fin_cases i <;>
    simp only [Semantic.sample,hr,challengeRank,Fin.reduceFinMk,Fin.reduceOfNat,
      Nat.reducePow, Nat.div_one] <;> omega

theorem challengeState_injective (q : Q4) : Function.Injective (challengeState q) := by
  intro i j he
  have hr := congrArg Semantic.rank he
  rw [rank_challengeState,rank_challengeState] at hr
  apply Fin.ext
  have hp : 0 < 2147483647^4 := by decide
  omega

#print axioms rankCode_surjective
#print axioms rank_stateOfRank
#print axioms challengeRank_lt
#print axioms rank_challengeState
#print axioms sample_challengeState
#print axioms challengeState_injective
end PTOP.ComposeCheckZero
end
