"""Attach recorded squeeze values to the actual unchanged first-33 transcript."""
from pathlib import Path
import re,sys,json
out=Path('docs/research/future-version/lean/refine');rec=Path('docs/research/future-version/refine');check='--check' in sys.argv
head='''set_option autoImplicit false
noncomputable section
namespace AspisRefine.Pinned
open AspisV8R19.SourceDuplexStep AspisV8R19.DuplexFrames
open AspisV8R19.MemoizedProgramLaw AspisV8R19.OracleProgramOps
open AspisR1 OraclePortCompactDraft
open PinnedCertificates
attribute [local irreducible] semanticRows AspisR33.transcriptR33
'''
mods=[]
for i in list(range(1,26))+list(range(27,31)):
 old=(out/f'AspisPinnedTranscriptState{i:02}.lean').read_text()
 a=int(re.search(r'row'+f'{i:02}'+r'Carrier.val\) = reply(\d+)',old)[1]);b=a+1;x=a+2
 s=f'import AspisPinnedChallengeCertificates\nimport AspisPinnedTranscriptState{i-1:02}\nimport AspisPinnedTranscriptFrame{i:02}\nimport AspisPinnedRecordedAnswers\nimport AspisHonestCausalTranscript\n'+head
 s+=f'''theorem challenge{i:02}_of_recorded (D : LiteralByteProtocol.Decoder)
    (E : LiteralByteProtocol.Extractor) (H : Bytes → State) (h : RecordedAgreement H) :
    (eval H (LiteralByteSampler.samp {i} (pinnedTranscript D E H {i}) (pinnedInput.proof {i})).toProgram).2 =
      (.ordinary (SelectedChallengeMap.sigma {i} reply{b:04}),reply{x:04}) := by
  have ha : H (RawTranscriptFrameBytes.absorb (UnifiedSampler.stateOf SelectedTranscriptParams.params
      (LiteralTranscript.erasePrefix (pinnedTranscript D E H {i}))) {i} row{i:02}Carrier.val) = reply{a:04} := by
    rw [transcript_state{i:02}_of_recorded D E H h,frame{i:02}Address]
    exact recorded_answer{a:04} H h
  apply payload_value H {i} _ _ row{i:02}Carrier (by omega) (by omega) (by omega)
    row{i:02}Erased reply{a:04} reply{b:04} reply{x:04} ha
  · change H request{b:04} = reply{b:04}
    exact recorded_answer{b:04} H h
  · change H request{x:04} = reply{x:04}
    exact recorded_answer{x:04} H h

/-- The reader observes this challenge in the actual forty-row transcript. -/
theorem ordinary{i:02}_of_recorded (D : LiteralByteProtocol.Decoder)
    (E : LiteralByteProtocol.Extractor) (H : Bytes → State) (h : RecordedAgreement H) :
    LiteralChallengeRead.ordinaryAt (pinnedTranscript D E H 40).rounds {i} =
      some (SelectedChallengeMap.sigma {i} reply{b:04}) := by
  have entry := HonestCausalTranscript.transcript_entry (AspisR33.protocolR33 D E)
    pinnedInput.stored H pinnedInput.statement pinnedInput.proof 40 {i} (by omega)
  dsimp only at entry
  rw [AspisR33.message_off33 D E pinnedInput.stored pinnedInput.proof {i} _ (by omega)] at entry
  rw [LiteralChallengeRead.ordinaryAt,entry]
  change (match (eval H (LiteralByteSampler.samp {i} (pinnedTranscript D E H {i}) (pinnedInput.proof {i})).toProgram).2.1 with
    | .ordinary v => some v
    | _ => none) = _
  rw [challenge{i:02}_of_recorded D E H h]
#print axioms challenge{i:02}_of_recorded
#print axioms ordinary{i:02}_of_recorded
end AspisRefine.Pinned
'''
 m=f'AspisPinnedChallenge{i:02}';mods.append(m);p=out/(m+'.lean')
 if check:assert p.read_text()==s,str(p)
 else:p.write_text(s)
f=rec/'P3-JOIN-R36-CHALLENGE-MODULES.json';s=json.dumps(mods,indent=2)+'\n'
if check:assert f.read_text()==s
else:f.write_text(s)
print('Validated' if check else 'Generated',len(mods),'challenge attachments')
