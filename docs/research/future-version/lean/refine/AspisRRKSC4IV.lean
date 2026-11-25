import InitialPublicWalkTrace
import R1PrefixNextTrace

/-! The ordinary decoder's structural walks and answer restoration ignore the event IV. -/
set_option autoImplicit false
noncomputable section
namespace AspisRR.RoundKSC4
open FS FS2 FS2.Duplex AspisV8PairedCommitment
open AspisV8R19.DuplexFrames AspisV8R19.SourceDuplexStep
open AspisR1

 theorem initial_public_walk_iv {M Cv : Type} {L : Nat} (p : Params M Cv L) (iv : State)
    (T : Table (Addr L) State) (fuel : Nat) (s : State) :
    InitialPublicWalk.walk {p with iv := iv} T fuel s = InitialPublicWalk.walk p T fuel s := by
  induction fuel generalizing s with
  | zero => rfl
  | succ fuel ih =>
    simp only [InitialPublicWalk.walk]
    have pre : advPre {p with iv := iv} T s = advPre p T s := rfl
    rw [pre]
    split <;> try rfl
    split <;> try rfl
    split <;> try rfl
    split <;> try rfl
    rw [ih]

 theorem initial_walk_iv {M Cv : Type} {L : Nat} (p : Params M Cv L) (iv : State)
    (pub : Bytes) (T : Table (Addr L) State) (fuel : Nat) (s : State) :
    InitialWalk.walk {p with iv := iv} pub T fuel s = InitialWalk.walk p pub T fuel s := by
  induction fuel generalizing s with
  | zero => rfl
  | succ fuel ih =>
    simp only [InitialWalk.walk]
    have pre : advPre {p with iv := iv} T s = advPre p T s := rfl
    rw [pre]
    split <;> try rfl
    split <;> try rfl
    split <;> try rfl
    split <;> try rfl
    rw [ih]

 theorem complete_rounds_iv {M Cv : Type} {L : Nat} (p : Params M Cv L) (iv : State)
    (T : Table (Addr L) State) (H : Addr L → State) (offset : Nat) (rs : List (Rec M)) :
    completeRounds {p with iv := iv} T H offset rs = completeRounds p T H offset rs := by
  induction rs generalizing offset with
  | nil => rfl
  | cons r rs ih =>
    simp only [completeRounds]
    rw [ih]
    rfl

 theorem prefix_output_iv {M Cv : Type} {L : Nat} (p : Params M Cv L) (iv : State)
    (T : Table (Addr L) State) (rs : List (Rec M)) :
    PrefixNextLaw.output {p with iv := iv} T rs = PrefixNextLaw.output p T rs := by
  funext x bs
  dsimp only [PrefixNextLaw.output, PrefixAnswers.fromAnswers]
  rw [complete_rounds_iv p iv T _ 0 rs]
  rfl

#print axioms initial_public_walk_iv
#print axioms initial_walk_iv
#print axioms complete_rounds_iv
#print axioms prefix_output_iv
end AspisRR.RoundKSC4
end
