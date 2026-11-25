import AspisRRKS117Assembly

/-! Join the three decoding lanes at the corrected decoder interface. -/
set_option autoImplicit false
noncomputable section
namespace AspisRR.RoundKS118
open FS FS2 FS2.Duplex
open AspisV8R19.DuplexFrames AspisV8R19.SourceDuplexStep
open AspisRR.RoundKSW4

theorem decodes_rows_split_join (dec : AspisRows40.Starts.BDec) (iv : State)
    (early : DecodesRowsDecAt dec iv 0 31)
    (middle : DecodesRowsDecAt dec iv 31 33)
    (late : DecodesRowsDecAt dec iv 33 40) : DecodesRowsDecAt dec iv 0 40 := by
  apply AspisRR.RoundKS117.decodes_rows_join dec iv ?_ late
  intro D P H Q
  dsimp only
  intro ha budget hc hb n a hlo hhi hf
  by_cases hn : n < 31
  · exact early D P H Q ha budget hc hb n a hlo hn hf
  · exact middle D P H Q ha budget hc hb n a (by omega) hhi hf

theorem single_pass_of_ranges (iv : State)
    (early : DecodesRowsDecAt NodeDec iv 0 31)
    (middle : DecodesRowsDecAt NodeDec iv 31 33)
    (late : DecodesRowsDecAt NodeDec iv 33 40) : SinglePassDecAt NodeDec iv :=
  AspisRR.RoundKS117.single_pass_NodeDec iv
    (decodes_rows_split_join NodeDec iv early middle late)

#print axioms decodes_rows_split_join
#print axioms single_pass_of_ranges
end AspisRR.RoundKS118
end
