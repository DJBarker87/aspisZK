import AspisPublicationLiteralParser
import ManySpendInstance
import ProgramFiniteCampaign

/-! A full 40-row publication-model verifier, with the existing concrete
packed proof parser. Own proving is absent. The decoder D is the model's
decoder data, not an assumed read bound or verifier acceptance property. -/
set_option autoImplicit false
noncomputable section
namespace ManySpend.Camp
open AspisV8R19.DuplexFrames AspisV8R19.SourceDuplexStep
open ManySpend2.AspisPublication

theorem convert_queries {R : Type} (H : Bytes → State)
    (p : AspisV8R19.MemoizedProgramLaw.Program Bytes State R) :
    ManySpend.FiniteTree.queries H (ManySpend.convert p) =
      (AspisV8R19.MemoizedProgramLaw.eval H p).1.length := by
  induction p with
  | done r => rfl
  | ask q next ih =>
    simp only [ManySpend.convert, ManySpend.FiniteTree.queries,
      AspisV8R19.MemoizedProgramLaw.eval, List.length_cons, ih, Nat.add_comm]

def environment {Witness Seed : Type} (D : AspisR1.LiteralByteProtocol.Decoder) :
    HonestCall.Environment AspisRR.Public Witness ManySpend2.AspisPublication.Publication Bytes State Unit Seed where
  verify := fun pub => ManySpend.convert (verifier D fullParser pub)
  ownProve := fun _ _ _ _ => .done none
  contextStep := fun _ _ => ()

theorem verifyReads {Witness Seed : Type} (D : AspisR1.LiteralByteProtocol.Decoder)
    (pub : ManySpend2.AspisPublication.Publication) (H : Bytes → State) :
    ManySpend.FiniteTree.queries H ((environment (Witness := Witness) (Seed := Seed) D).verify pub) ≤ 1111 := by
  change ManySpend.FiniteTree.queries H (ManySpend.convert (verifier D fullParser pub)) ≤ 1111
  rw [convert_queries]
  exact verifier_budget D fullParser H pub

theorem ownReads {Witness Seed : Type} (D : AspisR1.LiteralByteProtocol.Decoder)
    (ctx : Unit) (pub : AspisRR.Public) (w : Witness) (seed : Seed) (H : Bytes → State) :
    ManySpend.FiniteTree.queries H ((environment D).ownProve ctx pub w seed) ≤ 0 := le_rfl

end ManySpend.Camp
end
#print axioms ManySpend.Camp.convert_queries
#print axioms ManySpend.Camp.verifyReads
#print axioms ManySpend.Camp.ownReads
