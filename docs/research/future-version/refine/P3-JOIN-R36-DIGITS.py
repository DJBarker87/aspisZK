"""Bounded positional-rank identities for recorded semantic challenges."""
from pathlib import Path
exec(Path('docs/research/future-version/refine/P3-JOIN-R36-ARITHMETIC.py').read_text().split('specs=[]')[0])
data=json.loads((rec/'P3-JOIN-R36-ARITHMETIC-DATA.json').read_text())
mods=[]
for j,d in enumerate(data[:10]):
 row=15+j;pair=d['point_pair'];point=d['point'];stem=d['name'];name=f'SemanticDigits{j:02}'
 s=f'import AspisPinnedChallengeDigits\nimport AspisPinnedArithmetic{stem}\nimport AspisPinnedChallenge{row:02}\n'+head+'open AspisV8R19.SourceDuplexStep AspisV8R19.DuplexFrames\n'
 s+=f'def {name} : Fin 4 → Fin AspisCircleGroupOrder.P := !['+','.join(f'⟨{n},by norm_num [AspisCircleGroupOrder.P]⟩' for n in point[:4])+']\n'
 s+=f'''theorem {name}Rank : (R0C.ModuloField.blockRank AspisRefine.Pinned.reply{pair:04}).val % AspisCircleGroupOrder.P^4 =
    (finFunctionFinEquiv {name}).val := by
  rw [R0C.ModuloField.blockRank_value,finFunctionFinEquiv_apply]
  norm_num [Fin.sum_univ_succ,{name},AspisRefine.Pinned.reply{pair:04},
    AspisRefine.Pinned.byteState,AspisRefine.Pinned.octets,AspisCircleGroupOrder.P,
    Matrix.cons_val_zero,Matrix.cons_val_succ]

theorem {name}Value : AspisR1.SelectedChallengeMap.sigma {row} AspisRefine.Pinned.reply{pair:04} = {stem}Point := by
  rw [AspisR1.SelectedChallengeMap.semantic_row {row} (by omega),R0P.SemSource.semChal,
    qm31_of_digits _ {name} {name}Rank]
  rfl

theorem {name}Actual (D : AspisR1.LiteralByteProtocol.Decoder)
    (E : AspisR1.LiteralByteProtocol.Extractor) (H : Bytes → State)
    (h : AspisRefine.Pinned.RecordedAgreement H) :
    AspisR1.LiteralChallengeRead.ordinaryAt (AspisRefine.Pinned.pinnedTranscript D E H 40).rounds {row} =
      some {stem}Point := by
  rw [AspisRefine.Pinned.ordinary{row:02}_of_recorded D E H h,{name}Value]
#print axioms {name}Rank
#print axioms {name}Value
#print axioms {name}Actual
'''
 m='AspisPinned'+name;mods.append(m);emit(m,s+end)
f=rec/'P3-JOIN-R36-DIGIT-MODULES.json';s=json.dumps(mods,indent=2)+'\n'
if check:assert f.read_text()==s
else:f.write_text(s)
print('Validated' if check else 'Generated',len(mods),'digit certificates')
