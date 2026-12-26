import Hash11_0
import Hash11_1
import Hash11_2
import Hash11_3
import Hash11_4
import Hash11_5
import Extension10

namespace V2.Prover11
open V2.Sound.RO.Exchange V2.ProverRefine2 V2.Prover9 V2.Prover10 V2.Prover10.Frames
noncomputable section
set_option maxRecDepth 4096
attribute [local irreducible] Events.combined sha256Real fixture

abbrev corrected := extendSHA Selected Events.combined
abbrev tape : Tape := ⟨corrected,repaired.1⟩

theorem real_reads : Reads fixture sha256Real := by
  intro j hj
  interval_cases j
  · exact read0
  · exact read1
  · exact read2
  · exact read3
  · exact read4
  · exact read5

theorem corrected_reads : Reads fixture corrected := by
  apply (reads_iff fixture answered).mpr
  intro k hk
  unfold corrected extendSHA
  split
  · rfl
  · exact (reads_iff fixture answered).mp real_reads k hk

theorem remaining : Agrees Inputs Events.combined sha256Real ↔ Answers sha256Real :=
  selected_iff.symm.trans ⟨And.left,fun h => ⟨h,real_reads⟩⟩

#print axioms real_reads
#print axioms corrected_reads
#print axioms remaining
end
end V2.Prover11
