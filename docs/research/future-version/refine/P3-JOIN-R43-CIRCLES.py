exec(open('docs/research/future-version/refine/P3-JOIN-R43-SHAPES.py').read().split('mods=[]')[0])
s='import AspisPinnedProductParameters\nimport AspisPinnedProductReader\nimport AspisPinnedProductShape\nimport AspisPinnedProductChunk17\n'+head+'open AspisV8R19.SourceDuplexStep AspisV8R19.DuplexFrames\n'
for k,(x,y) in enumerate(dag['circles']):
 p=f'ProductParameter{k}'
 s+=f'theorem ProductCircle{k}Coordinates :\n    (R0P.SemSource.circleSampleParameter{k} {p}.re).val = ({x},{y}) := by\n'
 s+=f'  rw [R0P.SemSource.circleSampleParameter{k},product_circle_coordinates _ _ {p}Outside]\n'
 s+=f'  rw [product_map_circle,{p}Embedded]\n'
 s+='  simp only ['+','.join(sorted(set(ancestors(x)+ancestors(y))))+',div_eq_mul_inv,product_word_zero,product_word_one,product_word_two]\n  rfl\n'
 s+=f'#print axioms ProductCircle{k}Coordinates\n'
s+='''theorem pinned_product_circles_of_recorded
    (D : LiteralByteProtocol.Decoder) (E : LiteralByteProtocol.Extractor)
    (H : Bytes → State) (hrecord : RecordedAgreement H)
    (view : LiteralOpeningView.View)
    (hv : LiteralOpeningView.read (pinnedReadRows D E H) = some view) :
'''
s+='    (view.circlePoints 0).val = ('+','.join(dag['circles'][0])+') ∧\n    (view.circlePoints 1).val = ('+','.join(dag['circles'][1])+') := by\n'
s+='''  obtain ⟨h25,h26,hz⟩ := product_read_circles _ view hv
  have a25 := ordinary25_of_recorded D E H hrecord
  have a26 := ordinary26_of_recorded D E H hrecord
  rw [pinned_read_rows_ordinary D E H 25 (by omega),a25] at h25
  rw [pinned_read_rows_ordinary D E H 26 (by omega),a26] at h26
  have hp0 : SelectedChallengeMap.rhoOf view.challenge25 = ProductParameter0.re := by
    rw [← Option.some.inj h25,(SelectedChallengeMap.circle_parameter_rows _).1,ProductParameter0Sample]
  have hp1 : SelectedChallengeMap.rhoOf view.challenge26 = ProductParameter1.re := by
    rw [← Option.some.inj h26,(SelectedChallengeMap.circle_parameter_rows _).2,ProductParameter1Sample]
  constructor
  · rw [hz]
    change (R0P.SemSource.circleSampleParameter0 (SelectedChallengeMap.rhoOf view.challenge25)).val = _
    rw [hp0]
    exact ProductCircle0Coordinates
  · rw [hz]
    change (R0P.SemSource.circleSampleParameter1 (SelectedChallengeMap.rhoOf view.challenge26)).val = _
    rw [hp1]
    exact ProductCircle1Coordinates
#print axioms pinned_product_circles_of_recorded
end AspisRefine.PinnedArithmetic
'''
(out/'AspisPinnedProductCircles.lean').write_text(s)
