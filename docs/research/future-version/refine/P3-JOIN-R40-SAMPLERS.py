from pathlib import Path
import json,re,sys
check="--check" in sys.argv
root=Path('docs/research/future-version');out=root/'lean/refine';rec=root/'refine'
fd=json.loads((rec/'P3-JOIN-R37-FINAL-DATA.json').read_text())
head='''set_option autoImplicit false
noncomputable section
namespace AspisRefine.PinnedArithmetic
open AspisWideTower AspisV8R15.ExactTowerBase
open AspisR1 OraclePortCompactDraft
open AspisV8R19.SourceDuplexStep AspisV8R19.DuplexFrames
open AspisV8R19.MemoizedProgramLaw AspisV8R19.OracleProgramOps
open AspisRefine.Pinned AspisRefine.PinnedCertificates
attribute [local irreducible] proofBytes AspisR33.transcriptR33
'''
params='''(D : LiteralByteProtocol.Decoder) (E : LiteralByteProtocol.Extractor)
    (H : Bytes → State) (h : RecordedAgreement H)'''
prev='AspisPinnedRecordedDerivedRow'
for row in range(33,40):
 n=115+3*(row-33);s=f'import {prev}\nimport AspisPinnedSpecialChallenges\nimport AspisPinnedChallengeDigits\n'
 if row>33:s+=f'import AspisPinnedFinalRead{row-34:02}\n'
 s+=head
 a='FinalClaimS' if row==33 else f'Final{row-34:02}Constant';b='FinalRhs2' if row==33 else f'Final{row-34:02}Quadratic'
 point='FinalLambda' if row==33 else f'Final{row-34:02}Point'
 digits=fd['lam'] if row==33 else fd['rounds'][row-34]['point']
 digits=digits[:4]
 s+=f'def FinalDigits{row} : Fin 4 → Fin AspisCircleGroupOrder.P := !['+','.join(f'⟨{d},by norm_num [AspisCircleGroupOrder.P]⟩' for d in digits)+']\n'
 s+=f'''theorem FinalDigits{row}Rank : (R0C.ModuloField.blockRank reply{n+1:04}).val % AspisCircleGroupOrder.P^4 =
    (finFunctionFinEquiv FinalDigits{row}).val := by
  rw [R0C.ModuloField.blockRank_value,finFunctionFinEquiv_apply]
  norm_num [Fin.sum_univ_succ,FinalDigits{row},reply{n+1:04},byteState,octets,
    AspisCircleGroupOrder.P,Matrix.cons_val_zero,Matrix.cons_val_succ]

theorem FinalDigits{row}Value : SelectedChallengeMap.sigma {row} reply{n+1:04} = LiteralOpeningView.eK {point} := by
  rw [SelectedChallengeMap.sigma,ite_eq_right (by omega : ({row}:Nat) ≠ 27),
    ite_eq_right (by omega : ¬ ({row}=28 ∨ {row}=29 ∨ {row}=30)),
    R0P.SemSource.semChal,qm31_of_digits _ FinalDigits{row} FinalDigits{row}Rank]
  rfl

def finalCarrier{row} : SelectedTranscriptParams.Message :=
  (AspisR33.claimsMessage {a} {b}).payload
'''.replace(f'def finalCarrier{row} : SelectedTranscriptParams.Message :=\n  (AspisR33.claimsMessage {a} {b}).payload',f'def finalCarrier{row} : SelectedTranscriptParams.Message :=\n  ⟨framed (AspisR33.claimsPayload {a} {b}),by change 68 ≤ 3717; omega⟩')
 s+=f'''theorem finalErased{row} : LiteralTranscript.erase (AspisR33.claimsMessage {a} {b}) = .payload finalCarrier{row} := by rfl

theorem finalFrame{row} : RawTranscriptFrameBytes.absorb reply{n-1:04} {row} finalCarrier{row}.val = request{n:04} := by rfl

theorem finalMessage{row}_of_recorded {params} :
    (AspisR33.protocolR33 D E).msg pinnedInput.stored pinnedInput.proof {row}
      (pinnedTranscript D E H {row}) = AspisR33.claimsMessage {a} {b} := by
'''
 if row==33:s+='''  rw [AspisR33.message_33]
  exact AspisR33.derived33_success _ _ _ _ (pinned_recorded_derived_row_of_recorded D E H h).1
'''
 else:s+=f'''  rw [AspisR33.message_off33 D E _ _ _ _ (by omega)]
  exact Final{row-34:02}Supplier
'''
 state='transcript_state33_of_recorded' if row==33 else f'finalState{row}_of_recorded'
 s+=f'''theorem finalSampler{row}_of_recorded {params} :
    (eval H (LiteralByteSampler.samp {row} (pinnedTranscript D E H {row})
      (AspisR33.claimsMessage {a} {b})).toProgram).2 =
      (.ordinary (LiteralOpeningView.eK {point}),reply{n+2:04}) := by
  have ha : H (RawTranscriptFrameBytes.absorb (UnifiedSampler.stateOf SelectedTranscriptParams.params
      (LiteralTranscript.erasePrefix (pinnedTranscript D E H {row}))) {row} finalCarrier{row}.val) = reply{n:04} := by
    rw [{state} D E H h,finalFrame{row}]
    exact recorded_answer{n:04} H h
  have hb : H (bytes reply{n:04} ++ [1]) = reply{n+1:04} := recorded_answer{n+1:04} H h
  have hx : H (bytes reply{n:04} ++ [2]) = reply{n+2:04} := recorded_answer{n+2:04} H h
  rw [← FinalDigits{row}Value]
  exact payload_value H {row} _ _ finalCarrier{row} (by omega) (by omega) (by omega)
    finalErased{row} _ _ _ ha hb hx

theorem finalState{row+1}_of_recorded {params} :
    UnifiedSampler.stateOf SelectedTranscriptParams.params
      (LiteralTranscript.erasePrefix (pinnedTranscript D E H {row+1})) = reply{n+2:04} := by
  rw [transcript_state_next]
  change (eval H (LiteralByteSampler.samp {row} (pinnedTranscript D E H {row})
    ((AspisR33.protocolR33 D E).msg pinnedInput.stored pinnedInput.proof {row}
      (pinnedTranscript D E H {row}))).toProgram).2.2 = _
  rw [finalMessage{row}_of_recorded D E H h,finalSampler{row}_of_recorded D E H h]

theorem finalEntry{row}_of_recorded {params} :
    (pinnedTranscript D E H 40).rounds[{row}]? =
      some (AspisR33.claimsMessage {a} {b},(.ordinary (LiteralOpeningView.eK {point}),reply{n+2:04})) := by
  have he := AspisRefine.HonestCausalTranscript.transcript_entry (AspisR33.protocolR33 D E)
    pinnedInput.stored H pinnedInput.statement pinnedInput.proof 40 {row} (by omega)
  dsimp only at he
  rw [finalMessage{row}_of_recorded D E H h] at he
  rw [he]
  change some (_, (eval H (LiteralByteSampler.samp {row} (pinnedTranscript D E H {row})
    (AspisR33.claimsMessage {a} {b})).toProgram).2) = _
  rw [finalSampler{row}_of_recorded D E H h]
'''
 for name in [f'FinalDigits{row}Rank',f'FinalDigits{row}Value',f'finalErased{row}',f'finalFrame{row}',f'finalMessage{row}_of_recorded',f'finalSampler{row}_of_recorded',f'finalState{row+1}_of_recorded',f'finalEntry{row}_of_recorded']:s+=f'#print axioms {name}\n'
 s+='end AspisRefine.PinnedArithmetic\n'
 m=f'AspisPinnedFinalSampler{row}';target=out/(m+'.lean')
 if check:assert target.read_text()==s,str(target)
 else:target.write_text(s)
 prev=m
