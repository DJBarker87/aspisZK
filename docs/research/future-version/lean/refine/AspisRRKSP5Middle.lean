import AspisRRKSP5Follow

set_option autoImplicit false
noncomputable section
namespace AspisRR.RoundKSP5
open AspisR1 AspisRR.RoundKSW4

theorem decodes_rows21_25_protocol_iv :
    DecodesRowsDecAt NodeDec SelectedTranscriptParams.params.iv 21 26 := by
  intro D P H Q
  dsimp only
  intro ha budget bad coll n a lo hi first
  exact decodes_r1_NodeDec_protocol_iv D P H Q ha budget bad coll n a (by omega) (by omega) first

#print axioms decodes_rows21_25_protocol_iv
end AspisRR.RoundKSP5
end
