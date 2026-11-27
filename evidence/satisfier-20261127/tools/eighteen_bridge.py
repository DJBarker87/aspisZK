"""Retain the exact seventeen-premise statement when adding helper balance."""
import pathlib
E=pathlib.Path(__file__).resolve().parents[1]
s=(E/'lean/SatSeventeen.lean').read_text()
header='import SatSeventeen\n'+s.split('/-- Seventeen exact')[0].replace('import SatPaymentDegree','import SatPaymentDegree\nimport SatPaymentHelper')
statement=s.split('theorem real_payment_seventeen :',1)[1].split(':=',1)[0].strip()
tail='''/-- Eighteen exact target hypotheses simultaneously at the unchanged real
payment. Universal validity and material cube remain open. -/
theorem real_payment_eighteen :
  (STATEMENT) ∧
  (∀ lambda chi, helperClear23 pre 0 .privateTransfer lambda chi →
    ∑ r, PTOP.TraceValidityP.helperR pre 0 .privateTransfer lambda chi r = 0) :=
  ⟨real_payment_seventeen,PTOP.Satisfier.CopyReadback.helper_balance⟩

#print axioms real_payment_eighteen
end PTOP.Satisfier.Payment
end
'''
(E/'lean/SatEighteen.lean').write_text(header+tail.replace('STATEMENT',statement))
