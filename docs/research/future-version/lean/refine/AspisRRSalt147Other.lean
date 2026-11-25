import AspisRRSalt147Built

set_option autoImplicit false
noncomputable section
namespace AspisRR.RoundSalt147
open FS FS2 AspisV8PairedCommitment AspisR1
open AspisV8R19.DuplexFrames AspisV8R19.SourceDuplexStep
open AspisV8R19.MemoizedProgramLaw AspisV8R19.OracleProgramOps
open PVSim.Round23 PVSim.Round23.Provenance
open AspisRR.RoundSalt2 AspisRR.RoundSalt3 AspisRR.RoundSalt8 AspisRR.RoundSalt11
open AspisRR.RoundSalt13 AspisRR.RoundSalt15 AspisRR.RoundSalt17 AspisRR.RoundSalt46
open AspisRR.RoundSalt143 AspisRR.RoundSalt144 AspisRR.RoundSalt145 AspisRR.RoundSalt146

/-- Every other actual attempt retains exactly its original three trees and
transcript, even when its payload formation is root dependent. -/
theorem other_built {Private : Type} {n : Nat} (D : OrderedData Private)
    (v : Values n) (m m' : Fin n) (k k' : Fin 8) (f : Fin 3) (i : Fin 262144)
    (r : State) (H : Bytes → State) (old : Function.Injective v)
    (fresh : Function.Injective (Function.update v (coordinate m k f i) r))
    (ne : (m',k') ≠ (m,k)) :
    builtAt D (Function.update v (coordinate m k f i) r) m' k'
      (H ∘ leafSwap D v m k f i r H) = builtAt D v m' k' H := by
  have other (g : Fin 3) (p : Nat → Bytes) :
      installedTrace g p (saltsAt (Function.update v (coordinate m k f i) r) m' k' g)
        (H ∘ leafSwap D v m k f i r H) = installedTrace g p (saltsAt v m' k' g) H := by
    have hn : (m',k',g) ≠ (m,k,f) := fun eq => ne
      (congrArg (fun x => (x.1,x.2.1)) eq)
    rw [salts_update_other v m m' k k' f g i r hn]
    exact other_trace_fixed v m m' k k' f g i r old fresh hn p
      (selectedPayload D v m k f H) H
  have trans (p : Program State State Unit) :
      eval (H ∘ leafSwap D v m k f i r H) (receivedTranscript p) =
        eval H (receivedTranscript p) := receivedTranscript_swap H
          (familyLeaf f (selectedPayload D v m k f H) (saltsAt v m k f) i.val)
          (familyLeaf f (selectedPayload D v m k f H)
            (Function.update (saltsAt v m k f) i r) i.val) p
  simp only [builtAt, other, trans]

theorem other_attempt {Private : Type} {n : Nat} (D : OrderedData Private)
    (v : Values n) (m m' : Fin n) (k k' : Fin 8) (f : Fin 3) (i : Fin 262144)
    (r : State) (H : Bytes → State) (old : Function.Injective v)
    (fresh : Function.Injective (Function.update v (coordinate m k f i) r))
    (ne : (m',k') ≠ (m,k)) :
    attemptAt D (Function.update v (coordinate m k f i) r) m' k'
      (H ∘ leafSwap D v m k f i r H) = attemptAt D v m' k' H := by
  simp only [attemptAt, other_built D v m m' k k' f i r H old fresh ne]

#print axioms other_built
#print axioms other_attempt
end AspisRR.RoundSalt147
end
