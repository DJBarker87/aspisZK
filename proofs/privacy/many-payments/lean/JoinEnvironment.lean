import CampEnvironment
import AttProvider

/-! The model verifier consumes the original publication; the observer keeps
its paired successful attempt index. No successful-count resampling occurs. -/
set_option autoImplicit false
noncomputable section
namespace ManySpend.Join
open AspisV8R19.DuplexFrames AspisV8R19.SourceDuplexStep

def environment {Witness Seed : Type} (D : AspisR1.LiteralByteProtocol.Decoder) :
    HonestCall.Environment AspisRR.Public Witness ManySpend.AttSampler.Wire Bytes State Unit Seed where
  verify := fun pub => (ManySpend.Camp.environment (Witness := Witness) (Seed := Seed) D).verify pub.1
  ownProve := fun _ _ _ _ => .done none
  contextStep := fun _ _ => ()

theorem verifyReads {Witness Seed : Type} (D : AspisR1.LiteralByteProtocol.Decoder)
    (pub : ManySpend.AttSampler.Wire) (H : Bytes → State) :
    ManySpend.FiniteTree.queries H ((environment (Witness := Witness) (Seed := Seed) D).verify pub) ≤ 1111 :=
  @ManySpend.Camp.verifyReads Witness Seed D pub.1 H

theorem ownReads {Witness Seed : Type} (D : AspisR1.LiteralByteProtocol.Decoder)
    (ctx : Unit) (pub : AspisRR.Public) (w : Witness) (seed : Seed) (H : Bytes → State) :
    ManySpend.FiniteTree.queries H ((environment D).ownProve ctx pub w seed) ≤ 0 := le_rfl

end ManySpend.Join
end
#print axioms ManySpend.Join.verifyReads
#print axioms ManySpend.Join.ownReads
