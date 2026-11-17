"""Checked 22-value second-fold aggregation, with opaque Horner tails."""
from pathlib import Path
exec(Path('docs/research/future-version/refine/P3-JOIN-R39-VALUES.py').read_text().split('mods=[];summary')[0])
data=json.loads((rec/'P3-JOIN-R39-SECOND-DATA.json').read_text());vs=[tuple(d['value']) for d in data];rho=challenge(113,4)
s=''.join(f'import AspisPinnedSecondValue{i:02}\n' for i in range(22))+'import AspisPinnedFinalInitial\nimport AspisPinnedRho\n'+head
s+='open AspisR1 OraclePortCompactDraft OraclePortStoredDecisionDraftC4\nopen AspisRefine.Pinned\n'
s+='def PinnedSecondValues : Fin 22 → WideExact := !['+','.join(f'Second{i:02}Value' for i in range(22))+']\n'

acc=zero;results={22:zero}
for i in reversed(range(22)):
 txt,acc=cell(f'SecondAggregateCell{i:02}',vs[i],rho,acc);s+=txt;results[i]=acc
assert acc==tuple(json.loads((rec/'P3-JOIN-R37-FINAL-DATA.json').read_text())['rhs2'])
s+='attribute [local irreducible] horner\n'
s+='def SecondAggregateTail22 : List WideExact := []\n'
s+=f'theorem SecondAggregateHorner22 : horner (LiteralOpeningView.eK PinnedRho) SecondAggregateTail22 = {w(zero)} := by rw [SecondAggregateTail22,horner]; rfl\n'
for i in reversed(range(22)):
 s+=f'def SecondAggregateTail{i} : List WideExact := {w(vs[i])} :: SecondAggregateTail{i+1}\n'
 s+=f'theorem SecondAggregateHorner{i} : horner (LiteralOpeningView.eK PinnedRho) SecondAggregateTail{i} = {w(results[i])} := by\n  rw [SecondAggregateTail{i}]\n  exact horner_step _ _ _ _ _ SecondAggregateHorner{i+1} SecondAggregateCell{i:02}\n'
s+='theorem SecondAggregateSpine : List.ofFn PinnedSecondValues = SecondAggregateTail0 := by rfl\n'
s+='theorem SecondAggregateValue : AspisFuture.StageD.rhs2Of LiteralOpeningView.eK PinnedRho PinnedSecondValues = FinalRhs2 := by\n  rw [rhs2_horner,SecondAggregateSpine,SecondAggregateHorner0,FinalRhs2]\n'
for i in range(22):s+=f'theorem SecondAggregateInput{i:02} : PinnedSecondValues ⟨{i},by omega⟩ = Second{i:02}Value := by rfl\n'
s+='attribute [local irreducible] words PinnedOpeningPayloads PinnedSecondValues\n'
s+='theorem selected_second_values (view : LiteralOpeningView.View) :\n  QueryResidualBridge.values\n    (SelectedOpeningData.data PinnedOpeningPayloads view.word (words pinnedParsed pinnedQueries).final\n      view.functionals view.baseFunctional PinnedGamma PinnedKappa Opening0Point Opening1Point)\n    pinnedQueries = PinnedSecondValues := by\n  funext j\n  fin_cases j\n'
for i in range(22):s+=f'  · rw [SecondAggregateInput{i:02}]\n    exact Second{i:02}Actual\n'
s+='theorem selected_second_rhs2 (view : LiteralOpeningView.View) :\n  AspisFuture.StageD.rhs2Of LiteralOpeningView.eK PinnedRho\n    (QueryResidualBridge.values\n      (SelectedOpeningData.data PinnedOpeningPayloads view.word (words pinnedParsed pinnedQueries).final\n        view.functionals view.baseFunctional PinnedGamma PinnedKappa Opening0Point Opening1Point)\n      pinnedQueries) = FinalRhs2 := by\n  rw [selected_second_values]\n  exact SecondAggregateValue\n'
for n in ['SecondAggregateValue','selected_second_values','selected_second_rhs2']:s+=f'#print axioms {n}\n'
emit('AspisPinnedSecondAggregation',s+end)
