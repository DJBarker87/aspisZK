import FundAxiomsV14
import AspisTxExisting42
import AspisTxGenesisOwned42
import AspisTxGenesisSystem42
import AspisTxRolloverSystem42

/-! Complete v2-notes Pool custody & carrier audit module.

Imports `FundAxiomsV14` (all Round 14 SPL-token, relayer-fee, and native-SOL custody headlines)
and the 4 remaining maximal leaves of the `AspisX2` cone (`AspisTxExisting42`,
`AspisTxGenesisOwned42`, `AspisTxGenesisSystem42`, `AspisTxRolloverSystem42`), and prints
axioms for every new/restated v2 carrier theorem and every Tx witness headline. -/

-- New & restated v2 carrier acceptance, refusal, and real stage-2 witness theorems
#print axioms AspisRefine.Carrier26.version26
#print axioms AspisRefine.Carrier26.scheme_offset26
#print axioms AspisRefine.Carrier26.min_bytes26
#print axioms AspisRefine.Carrier26.max_bytes26
#print axioms AspisRefine.Carrier26.range_start26
#print axioms AspisRefine.Carrier26.check_model26
#print axioms AspisRefine.Carrier26.legacy_v1_carrier_refused26
#print axioms AspisRefine.Carrier26.carrier_too_short_refused26
#print axioms AspisRefine.Carrier26.carrier_too_long_refused26
#print axioms AspisRefine.Carrier26.carrier_zero_scheme_refused26
#print axioms AspisRefine.Carrier26.carrier_v2_reduces_to_digest26
#print axioms AspisRefine.Carrier26.image_model26
#print axioms AspisRefine.Carrier26.image_model_transfer26
#print axioms AspisRefine.Carrier26.legacy_v1_image_refused26
#print axioms AspisRefine.Carrier26.stage2_withdrawal0_model26
#print axioms AspisRefine.Carrier26.stage2_transfer0_model26
#print axioms AspisRefine.Carrier26.stage2_legacy_v1_withdrawal0_refused26
#print axioms AspisRefine.Carrier26.carrier_accepts26
#print axioms AspisRefine.Carrier26.carrier_accepts_transfer26
#print axioms AspisRefine.Carrier26.require_carrier26
#print axioms AspisRefine.Carrier26.stage2_withdrawal0_accepts26
#print axioms AspisRefine.Carrier26.stage2_transfer0_accepts26
#print axioms AspisRefine.Carrier26.stage2_legacy_v1_withdrawal0_refused_check26
#print axioms AspisRefine.Carrier26.carrier_of_obs26
#print axioms AspisRefine.Carrier26.carrier_input_ne_marker26
#print axioms AspisRefine.Carrier26.carrier_consistent26
#print axioms AspisRefine.Carrier31.metas_len31
#print axioms AspisRefine.Carrier31.image_model31
#print axioms AspisRefine.Carrier31.stage2_withdrawal37_model31
#print axioms AspisRefine.Carrier31.carrier_accepts31
#print axioms AspisRefine.Carrier31.require_carrier31
#print axioms AspisRefine.Carrier31.carrier_of_obs31
#print axioms AspisRefine.Carrier31.stage2_withdrawal37_accepts31
#print axioms AspisRefine.Fee32.carrier_background_image32
#print axioms AspisRefine.Fee32.fee_satisfier32

-- Remaining 4 maximal cone-leaf Tx witness headlines
#print axioms AspisRefine.BorrowFix42.tx_witness42_existing
#print axioms AspisRefine.BorrowFix42.tx_witness42_genesisOwned
#print axioms AspisRefine.BorrowFix42.tx_witness42_genesisSystem
#print axioms AspisRefine.BorrowFix42.tx_witness42_rolloverSystem
