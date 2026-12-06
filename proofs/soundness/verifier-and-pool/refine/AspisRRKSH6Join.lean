import AspisRRKSH6Low
import AspisRRKSW4Zero
import AspisRRKSH5Final
import AspisRRKS118Join

/-! All forty rows at the shared node decoder and protocol IV. -/
set_option autoImplicit false
noncomputable section
namespace AspisRR.RoundKSH6
open AspisR1 AspisRR.RoundKSW4

 theorem decodes_rows_early_iv0 :
    DecodesRowsDecAt NodeDec SelectedTranscriptParams.params.iv 0 31 := by
  intro D P H Q
  dsimp only
  intro ha budget clean collision n a lo hi first
  by_cases zero : n < 1
  · exact decodes_row_zero _ D P H Q ha budget clean collision n a lo zero first
  · exact decodes_rows_low_iv0 D P H Q ha budget clean collision n a (by omega) hi first

 theorem decodes_rows_all_iv0 :
    DecodesRowsDecAt NodeDec SelectedTranscriptParams.params.iv 0 40 :=
  AspisRR.RoundKS118.decodes_rows_split_join NodeDec _ decodes_rows_early_iv0
    AspisRR.RoundKSP4.decodes_query_NodeDec_protocol_iv
    AspisRR.RoundKSH5.decodes_rows_final_iv0

#print axioms decodes_rows_early_iv0
#print axioms decodes_rows_all_iv0
end AspisRR.RoundKSH6
end
