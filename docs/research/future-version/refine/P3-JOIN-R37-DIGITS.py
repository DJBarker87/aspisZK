"""Bounded rank equalities for the reached gamma/kappa and opening challenges."""
from pathlib import Path
exec(Path('docs/research/future-version/refine/P3-JOIN-R36-ARITHMETIC.py').read_text().split('specs=[]')[0])
n=int.from_bytes(rows[84],'little')%(p**8-1)+1;g=tuple(n//p**j%p for j in range(8));mods=[]
for row,pair,point,target,imp in [(27,84,g,'PinnedGamma','AspisPinnedClaimedValue'),(28,87,challenge(87,8),'PinnedKappa','AspisPinnedClaimedValue'),(29,90,challenge(90,8),'Opening0Point','AspisPinnedArithmeticOpening0'),(30,93,challenge(93,8),'Opening1Point','AspisPinnedArithmeticOpening1')]:
 stem=f'OpeningDigits{row}';s=f'import AspisPinnedWideChallengeDigits\nimport {imp}\nimport AspisPinnedChallenge{row}\n'+head
 s+='open AspisV8R19.SourceDuplexStep AspisV8R19.DuplexFrames\n'
 s+=f'def {stem} : Fin 8 → Fin AspisCircleGroupOrder.P := !['+','.join(f'⟨{x},by norm_num [AspisCircleGroupOrder.P]⟩' for x in point)+']\n'
 rank='(AspisCircleGroupOrder.P^8-1) + 1' if row==27 else 'AspisCircleGroupOrder.P^8'
 s+=f'''theorem {stem}Rank : (R0C.ModuloField.blockRank AspisRefine.Pinned.reply{pair:04}).val % {rank} =
    (finFunctionFinEquiv {stem}).val := by
  rw [R0C.ModuloField.blockRank_value,finFunctionFinEquiv_apply]
  norm_num [Fin.sum_univ_succ,{stem},AspisRefine.Pinned.reply{pair:04},
    AspisRefine.Pinned.byteState,AspisRefine.Pinned.octets,AspisCircleGroupOrder.P,
    Matrix.cons_val_zero,Matrix.cons_val_succ]

theorem {stem}Value : AspisR1.SelectedChallengeMap.sigma {row} AspisRefine.Pinned.reply{pair:04} = {target} := by
  '''+('rw [AspisR1.SelectedChallengeMap.sigma,ite_eq_left rfl]' if row==27 else f'rw [AspisR1.SelectedChallengeMap.sigma,ite_eq_right (by omega : ({row}:Nat) ≠ 27),ite_eq_left (by omega : ({row}:Nat) = 28 ∨ {row} = 29 ∨ {row} = 30)]')+f'''
  rw [{"gamma" if row==27 else "wide"}_of_digits _ {stem} {stem}Rank]
  rfl

theorem {stem}Actual (D : AspisR1.LiteralByteProtocol.Decoder)
    (E : AspisR1.LiteralByteProtocol.Extractor) (H : Bytes → State)
    (h : AspisRefine.Pinned.RecordedAgreement H) :
    AspisR1.LiteralChallengeRead.ordinaryAt (AspisRefine.Pinned.pinnedTranscript D E H 40).rounds {row} =
      some {target} := by
  rw [AspisRefine.Pinned.ordinary{row}_of_recorded D E H h,{stem}Value]
#print axioms {stem}Rank
#print axioms {stem}Value
#print axioms {stem}Actual
'''
 m='AspisPinned'+stem;emit(m,s+end);mods.append(m)
f=rec/'P3-JOIN-R37-DIGIT-MODULES.json';s=json.dumps(mods,indent=2)+'\n'
if check:assert f.read_text()==s
else:f.write_text(s)
print('Validated' if check else 'Generated',len(mods),'wide challenge digit modules')
