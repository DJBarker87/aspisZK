import AspisPinnedSecondFoldCertificates
import AspisPinnedSecondGeometry00
import AspisPinnedSecondGeometry01
import AspisPinnedSecondGeometry02
import AspisPinnedSecondGeometry03
import AspisPinnedSecondGeometry04
import AspisPinnedSecondGeometry05
import AspisPinnedSecondGeometry06
import AspisPinnedSecondGeometry07
import AspisPinnedSecondGeometry08
import AspisPinnedSecondGeometry09
import AspisPinnedSecondGeometry10
import AspisPinnedSecondGeometry11
import AspisPinnedSecondGeometry12
import AspisPinnedSecondGeometry13
import AspisPinnedSecondGeometry14
import AspisPinnedSecondGeometry15
import AspisPinnedSecondGeometry16
import AspisPinnedSecondGeometry17
import AspisPinnedSecondGeometry18
import AspisPinnedSecondGeometry19
import AspisPinnedSecondGeometry20
import AspisPinnedSecondGeometry21
import AspisPinnedSecondFoldReconstruction
import AspisPinnedSecondValue00
import AspisPinnedSecondValue01
import AspisPinnedSecondValue02
import AspisPinnedSecondValue03
import AspisPinnedSecondValue04
import AspisPinnedSecondValue05
import AspisPinnedSecondValue06
import AspisPinnedSecondValue07
import AspisPinnedSecondValue08
import AspisPinnedSecondValue09
import AspisPinnedSecondValue10
import AspisPinnedSecondValue11
import AspisPinnedSecondValue12
import AspisPinnedSecondValue13
import AspisPinnedSecondValue14
import AspisPinnedSecondValue15
import AspisPinnedSecondValue16
import AspisPinnedSecondValue17
import AspisPinnedSecondValue18
import AspisPinnedSecondValue19
import AspisPinnedSecondValue20
import AspisPinnedSecondValue21
import AspisPinnedRho
import AspisPinnedSecondAggregation
import AspisPinnedRecordedDerivedRow

/-! Complete Round 39 statement and axiom audit. -/
#check @AspisRefine.PinnedArithmetic.circle_product
#print axioms AspisRefine.PinnedArithmetic.circle_product
#check @AspisRefine.PinnedArithmetic.circle_power_even
#print axioms AspisRefine.PinnedArithmetic.circle_power_even
#check @AspisRefine.PinnedArithmetic.circle_power_odd
#print axioms AspisRefine.PinnedArithmetic.circle_power_odd
#check @AspisRefine.PinnedArithmetic.circle_nat_coordinate
#print axioms AspisRefine.PinnedArithmetic.circle_nat_coordinate
#check @AspisRefine.PinnedArithmetic.rhs2_horner
#print axioms AspisRefine.PinnedArithmetic.rhs2_horner
#check @AspisRefine.PinnedArithmetic.CirclePower0
#print axioms AspisRefine.PinnedArithmetic.CirclePower0
#check @AspisRefine.PinnedArithmetic.CirclePower1
#print axioms AspisRefine.PinnedArithmetic.CirclePower1
#check @AspisRefine.PinnedArithmetic.CirclePower2
#print axioms AspisRefine.PinnedArithmetic.CirclePower2
#check @AspisRefine.PinnedArithmetic.CirclePower4
#print axioms AspisRefine.PinnedArithmetic.CirclePower4
#check @AspisRefine.PinnedArithmetic.CirclePower5
#print axioms AspisRefine.PinnedArithmetic.CirclePower5
#check @AspisRefine.PinnedArithmetic.CirclePower10
#print axioms AspisRefine.PinnedArithmetic.CirclePower10
#check @AspisRefine.PinnedArithmetic.CirclePower11
#print axioms AspisRefine.PinnedArithmetic.CirclePower11
#check @AspisRefine.PinnedArithmetic.CirclePower22
#print axioms AspisRefine.PinnedArithmetic.CirclePower22
#check @AspisRefine.PinnedArithmetic.CirclePower44
#print axioms AspisRefine.PinnedArithmetic.CirclePower44
#check @AspisRefine.PinnedArithmetic.CirclePower45
#print axioms AspisRefine.PinnedArithmetic.CirclePower45
#check @AspisRefine.PinnedArithmetic.CirclePower90
#print axioms AspisRefine.PinnedArithmetic.CirclePower90
#check @AspisRefine.PinnedArithmetic.CirclePower180
#print axioms AspisRefine.PinnedArithmetic.CirclePower180
#check @AspisRefine.PinnedArithmetic.CirclePower360
#print axioms AspisRefine.PinnedArithmetic.CirclePower360
#check @AspisRefine.PinnedArithmetic.CirclePower361
#print axioms AspisRefine.PinnedArithmetic.CirclePower361
#check @AspisRefine.PinnedArithmetic.CirclePower722
#print axioms AspisRefine.PinnedArithmetic.CirclePower722
#check @AspisRefine.PinnedArithmetic.CirclePower723
#print axioms AspisRefine.PinnedArithmetic.CirclePower723
#check @AspisRefine.PinnedArithmetic.CirclePower1446
#print axioms AspisRefine.PinnedArithmetic.CirclePower1446
#check @AspisRefine.PinnedArithmetic.CirclePower2892
#print axioms AspisRefine.PinnedArithmetic.CirclePower2892
#check @AspisRefine.PinnedArithmetic.CirclePower2893
#print axioms AspisRefine.PinnedArithmetic.CirclePower2893
#check @AspisRefine.PinnedArithmetic.CirclePower5786
#print axioms AspisRefine.PinnedArithmetic.CirclePower5786
#check @AspisRefine.PinnedArithmetic.CirclePower11572
#print axioms AspisRefine.PinnedArithmetic.CirclePower11572
#check @AspisRefine.PinnedArithmetic.CirclePower11573
#print axioms AspisRefine.PinnedArithmetic.CirclePower11573
#check @AspisRefine.PinnedArithmetic.CirclePower23146
#print axioms AspisRefine.PinnedArithmetic.CirclePower23146
#check @AspisRefine.PinnedArithmetic.CirclePower46292
#print axioms AspisRefine.PinnedArithmetic.CirclePower46292
#check @AspisRefine.PinnedArithmetic.CirclePower92584
#print axioms AspisRefine.PinnedArithmetic.CirclePower92584
#check @AspisRefine.PinnedArithmetic.CirclePower185168
#print axioms AspisRefine.PinnedArithmetic.CirclePower185168
#check @AspisRefine.PinnedArithmetic.CirclePower185169
#print axioms AspisRefine.PinnedArithmetic.CirclePower185169
#check @AspisRefine.PinnedArithmetic.CirclePower370338
#print axioms AspisRefine.PinnedArithmetic.CirclePower370338
#check @AspisRefine.PinnedArithmetic.CirclePower740676
#print axioms AspisRefine.PinnedArithmetic.CirclePower740676
#check @AspisRefine.PinnedArithmetic.CirclePower1481352
#print axioms AspisRefine.PinnedArithmetic.CirclePower1481352
#check @AspisRefine.PinnedArithmetic.CirclePower2962704
#print axioms AspisRefine.PinnedArithmetic.CirclePower2962704
#check @AspisRefine.PinnedArithmetic.CirclePower5925408
#print axioms AspisRefine.PinnedArithmetic.CirclePower5925408
#check @AspisRefine.PinnedArithmetic.CirclePower11850816
#print axioms AspisRefine.PinnedArithmetic.CirclePower11850816
#check @AspisRefine.PinnedArithmetic.CirclePower23701632
#print axioms AspisRefine.PinnedArithmetic.CirclePower23701632
#check @AspisRefine.PinnedArithmetic.CirclePower47403264
#print axioms AspisRefine.PinnedArithmetic.CirclePower47403264
#check @AspisRefine.PinnedArithmetic.CirclePower94806528
#print axioms AspisRefine.PinnedArithmetic.CirclePower94806528
#check @AspisRefine.PinnedArithmetic.CirclePower189613056
#print axioms AspisRefine.PinnedArithmetic.CirclePower189613056
#check @AspisRefine.PinnedArithmetic.CirclePower379226112
#print axioms AspisRefine.PinnedArithmetic.CirclePower379226112
#check @AspisRefine.PinnedArithmetic.CirclePower3
#print axioms AspisRefine.PinnedArithmetic.CirclePower3
#check @AspisRefine.PinnedArithmetic.CirclePower6
#print axioms AspisRefine.PinnedArithmetic.CirclePower6
#check @AspisRefine.PinnedArithmetic.CirclePower12
#print axioms AspisRefine.PinnedArithmetic.CirclePower12
#check @AspisRefine.PinnedArithmetic.CirclePower13
#print axioms AspisRefine.PinnedArithmetic.CirclePower13
#check @AspisRefine.PinnedArithmetic.CirclePower26
#print axioms AspisRefine.PinnedArithmetic.CirclePower26
#check @AspisRefine.PinnedArithmetic.CirclePower27
#print axioms AspisRefine.PinnedArithmetic.CirclePower27
#check @AspisRefine.PinnedArithmetic.CirclePower54
#print axioms AspisRefine.PinnedArithmetic.CirclePower54
#check @AspisRefine.PinnedArithmetic.CirclePower108
#print axioms AspisRefine.PinnedArithmetic.CirclePower108
#check @AspisRefine.PinnedArithmetic.CirclePower109
#print axioms AspisRefine.PinnedArithmetic.CirclePower109
#check @AspisRefine.PinnedArithmetic.CirclePower218
#print axioms AspisRefine.PinnedArithmetic.CirclePower218
#check @AspisRefine.PinnedArithmetic.CirclePower436
#print axioms AspisRefine.PinnedArithmetic.CirclePower436
#check @AspisRefine.PinnedArithmetic.CirclePower872
#print axioms AspisRefine.PinnedArithmetic.CirclePower872
#check @AspisRefine.PinnedArithmetic.CirclePower873
#print axioms AspisRefine.PinnedArithmetic.CirclePower873
#check @AspisRefine.PinnedArithmetic.CirclePower1746
#print axioms AspisRefine.PinnedArithmetic.CirclePower1746
#check @AspisRefine.PinnedArithmetic.CirclePower1747
#print axioms AspisRefine.PinnedArithmetic.CirclePower1747
#check @AspisRefine.PinnedArithmetic.CirclePower3494
#print axioms AspisRefine.PinnedArithmetic.CirclePower3494
#check @AspisRefine.PinnedArithmetic.CirclePower6988
#print axioms AspisRefine.PinnedArithmetic.CirclePower6988
#check @AspisRefine.PinnedArithmetic.CirclePower6989
#print axioms AspisRefine.PinnedArithmetic.CirclePower6989
#check @AspisRefine.PinnedArithmetic.CirclePower13978
#print axioms AspisRefine.PinnedArithmetic.CirclePower13978
#check @AspisRefine.PinnedArithmetic.CirclePower27956
#print axioms AspisRefine.PinnedArithmetic.CirclePower27956
#check @AspisRefine.PinnedArithmetic.CirclePower27957
#print axioms AspisRefine.PinnedArithmetic.CirclePower27957
#check @AspisRefine.PinnedArithmetic.CirclePower55914
#print axioms AspisRefine.PinnedArithmetic.CirclePower55914
#check @AspisRefine.PinnedArithmetic.CirclePower111828
#print axioms AspisRefine.PinnedArithmetic.CirclePower111828
#check @AspisRefine.PinnedArithmetic.CirclePower223656
#print axioms AspisRefine.PinnedArithmetic.CirclePower223656
#check @AspisRefine.PinnedArithmetic.CirclePower447312
#print axioms AspisRefine.PinnedArithmetic.CirclePower447312
#check @AspisRefine.PinnedArithmetic.CirclePower447313
#print axioms AspisRefine.PinnedArithmetic.CirclePower447313
#check @AspisRefine.PinnedArithmetic.CirclePower894626
#print axioms AspisRefine.PinnedArithmetic.CirclePower894626
#check @AspisRefine.PinnedArithmetic.CirclePower1789252
#print axioms AspisRefine.PinnedArithmetic.CirclePower1789252
#check @AspisRefine.PinnedArithmetic.CirclePower3578504
#print axioms AspisRefine.PinnedArithmetic.CirclePower3578504
#check @AspisRefine.PinnedArithmetic.CirclePower7157008
#print axioms AspisRefine.PinnedArithmetic.CirclePower7157008
#check @AspisRefine.PinnedArithmetic.CirclePower14314016
#print axioms AspisRefine.PinnedArithmetic.CirclePower14314016
#check @AspisRefine.PinnedArithmetic.CirclePower28628032
#print axioms AspisRefine.PinnedArithmetic.CirclePower28628032
#check @AspisRefine.PinnedArithmetic.CirclePower57256064
#print axioms AspisRefine.PinnedArithmetic.CirclePower57256064
#check @AspisRefine.PinnedArithmetic.CirclePower114512128
#print axioms AspisRefine.PinnedArithmetic.CirclePower114512128
#check @AspisRefine.PinnedArithmetic.CirclePower229024256
#print axioms AspisRefine.PinnedArithmetic.CirclePower229024256
#check @AspisRefine.PinnedArithmetic.CirclePower458048512
#print axioms AspisRefine.PinnedArithmetic.CirclePower458048512
#check @AspisRefine.PinnedArithmetic.CirclePower916097024
#print axioms AspisRefine.PinnedArithmetic.CirclePower916097024
#check @AspisRefine.PinnedArithmetic.CirclePower758452224
#print axioms AspisRefine.PinnedArithmetic.CirclePower758452224
#check @AspisRefine.PinnedArithmetic.SecondGeometry00X0
#print axioms AspisRefine.PinnedArithmetic.SecondGeometry00X0
#check @AspisRefine.PinnedArithmetic.SecondGeometry00X1
#print axioms AspisRefine.PinnedArithmetic.SecondGeometry00X1
#check @AspisRefine.PinnedArithmetic.SecondGeometry00X2
#print axioms AspisRefine.PinnedArithmetic.SecondGeometry00X2
#check @AspisRefine.PinnedArithmetic.CirclePower7
#print axioms AspisRefine.PinnedArithmetic.CirclePower7
#check @AspisRefine.PinnedArithmetic.CirclePower14
#print axioms AspisRefine.PinnedArithmetic.CirclePower14
#check @AspisRefine.PinnedArithmetic.CirclePower15
#print axioms AspisRefine.PinnedArithmetic.CirclePower15
#check @AspisRefine.PinnedArithmetic.CirclePower30
#print axioms AspisRefine.PinnedArithmetic.CirclePower30
#check @AspisRefine.PinnedArithmetic.CirclePower31
#print axioms AspisRefine.PinnedArithmetic.CirclePower31
#check @AspisRefine.PinnedArithmetic.CirclePower62
#print axioms AspisRefine.PinnedArithmetic.CirclePower62
#check @AspisRefine.PinnedArithmetic.CirclePower63
#print axioms AspisRefine.PinnedArithmetic.CirclePower63
#check @AspisRefine.PinnedArithmetic.CirclePower126
#print axioms AspisRefine.PinnedArithmetic.CirclePower126
#check @AspisRefine.PinnedArithmetic.CirclePower252
#print axioms AspisRefine.PinnedArithmetic.CirclePower252
#check @AspisRefine.PinnedArithmetic.CirclePower504
#print axioms AspisRefine.PinnedArithmetic.CirclePower504
#check @AspisRefine.PinnedArithmetic.CirclePower1008
#print axioms AspisRefine.PinnedArithmetic.CirclePower1008
#check @AspisRefine.PinnedArithmetic.CirclePower2016
#print axioms AspisRefine.PinnedArithmetic.CirclePower2016
#check @AspisRefine.PinnedArithmetic.CirclePower2017
#print axioms AspisRefine.PinnedArithmetic.CirclePower2017
#check @AspisRefine.PinnedArithmetic.CirclePower4034
#print axioms AspisRefine.PinnedArithmetic.CirclePower4034
#check @AspisRefine.PinnedArithmetic.CirclePower4035
#print axioms AspisRefine.PinnedArithmetic.CirclePower4035
#check @AspisRefine.PinnedArithmetic.CirclePower8070
#print axioms AspisRefine.PinnedArithmetic.CirclePower8070
#check @AspisRefine.PinnedArithmetic.CirclePower16140
#print axioms AspisRefine.PinnedArithmetic.CirclePower16140
#check @AspisRefine.PinnedArithmetic.CirclePower32280
#print axioms AspisRefine.PinnedArithmetic.CirclePower32280
#check @AspisRefine.PinnedArithmetic.CirclePower64560
#print axioms AspisRefine.PinnedArithmetic.CirclePower64560
#check @AspisRefine.PinnedArithmetic.CirclePower64561
#print axioms AspisRefine.PinnedArithmetic.CirclePower64561
#check @AspisRefine.PinnedArithmetic.CirclePower129122
#print axioms AspisRefine.PinnedArithmetic.CirclePower129122
#check @AspisRefine.PinnedArithmetic.CirclePower258244
#print axioms AspisRefine.PinnedArithmetic.CirclePower258244
#check @AspisRefine.PinnedArithmetic.CirclePower258245
#print axioms AspisRefine.PinnedArithmetic.CirclePower258245
#check @AspisRefine.PinnedArithmetic.CirclePower516490
#print axioms AspisRefine.PinnedArithmetic.CirclePower516490
#check @AspisRefine.PinnedArithmetic.CirclePower1032980
#print axioms AspisRefine.PinnedArithmetic.CirclePower1032980
#check @AspisRefine.PinnedArithmetic.CirclePower2065960
#print axioms AspisRefine.PinnedArithmetic.CirclePower2065960
#check @AspisRefine.PinnedArithmetic.CirclePower4131920
#print axioms AspisRefine.PinnedArithmetic.CirclePower4131920
#check @AspisRefine.PinnedArithmetic.CirclePower8263840
#print axioms AspisRefine.PinnedArithmetic.CirclePower8263840
#check @AspisRefine.PinnedArithmetic.CirclePower16527680
#print axioms AspisRefine.PinnedArithmetic.CirclePower16527680
#check @AspisRefine.PinnedArithmetic.CirclePower33055360
#print axioms AspisRefine.PinnedArithmetic.CirclePower33055360
#check @AspisRefine.PinnedArithmetic.CirclePower66110720
#print axioms AspisRefine.PinnedArithmetic.CirclePower66110720
#check @AspisRefine.PinnedArithmetic.CirclePower132221440
#print axioms AspisRefine.PinnedArithmetic.CirclePower132221440
#check @AspisRefine.PinnedArithmetic.CirclePower264442880
#print axioms AspisRefine.PinnedArithmetic.CirclePower264442880
#check @AspisRefine.PinnedArithmetic.CirclePower528885760
#print axioms AspisRefine.PinnedArithmetic.CirclePower528885760
#check @AspisRefine.PinnedArithmetic.CirclePower127
#print axioms AspisRefine.PinnedArithmetic.CirclePower127
#check @AspisRefine.PinnedArithmetic.CirclePower254
#print axioms AspisRefine.PinnedArithmetic.CirclePower254
#check @AspisRefine.PinnedArithmetic.CirclePower508
#print axioms AspisRefine.PinnedArithmetic.CirclePower508
#check @AspisRefine.PinnedArithmetic.CirclePower1016
#print axioms AspisRefine.PinnedArithmetic.CirclePower1016
#check @AspisRefine.PinnedArithmetic.CirclePower2032
#print axioms AspisRefine.PinnedArithmetic.CirclePower2032
#check @AspisRefine.PinnedArithmetic.CirclePower4064
#print axioms AspisRefine.PinnedArithmetic.CirclePower4064
#check @AspisRefine.PinnedArithmetic.CirclePower4065
#print axioms AspisRefine.PinnedArithmetic.CirclePower4065
#check @AspisRefine.PinnedArithmetic.CirclePower8130
#print axioms AspisRefine.PinnedArithmetic.CirclePower8130
#check @AspisRefine.PinnedArithmetic.CirclePower8131
#print axioms AspisRefine.PinnedArithmetic.CirclePower8131
#check @AspisRefine.PinnedArithmetic.CirclePower16262
#print axioms AspisRefine.PinnedArithmetic.CirclePower16262
#check @AspisRefine.PinnedArithmetic.CirclePower32524
#print axioms AspisRefine.PinnedArithmetic.CirclePower32524
#check @AspisRefine.PinnedArithmetic.CirclePower65048
#print axioms AspisRefine.PinnedArithmetic.CirclePower65048
#check @AspisRefine.PinnedArithmetic.CirclePower130096
#print axioms AspisRefine.PinnedArithmetic.CirclePower130096
#check @AspisRefine.PinnedArithmetic.CirclePower130097
#print axioms AspisRefine.PinnedArithmetic.CirclePower130097
#check @AspisRefine.PinnedArithmetic.CirclePower260194
#print axioms AspisRefine.PinnedArithmetic.CirclePower260194
#check @AspisRefine.PinnedArithmetic.CirclePower520388
#print axioms AspisRefine.PinnedArithmetic.CirclePower520388
#check @AspisRefine.PinnedArithmetic.CirclePower520389
#print axioms AspisRefine.PinnedArithmetic.CirclePower520389
#check @AspisRefine.PinnedArithmetic.CirclePower1040778
#print axioms AspisRefine.PinnedArithmetic.CirclePower1040778
#check @AspisRefine.PinnedArithmetic.CirclePower2081556
#print axioms AspisRefine.PinnedArithmetic.CirclePower2081556
#check @AspisRefine.PinnedArithmetic.CirclePower4163112
#print axioms AspisRefine.PinnedArithmetic.CirclePower4163112
#check @AspisRefine.PinnedArithmetic.CirclePower8326224
#print axioms AspisRefine.PinnedArithmetic.CirclePower8326224
#check @AspisRefine.PinnedArithmetic.CirclePower16652448
#print axioms AspisRefine.PinnedArithmetic.CirclePower16652448
#check @AspisRefine.PinnedArithmetic.CirclePower33304896
#print axioms AspisRefine.PinnedArithmetic.CirclePower33304896
#check @AspisRefine.PinnedArithmetic.CirclePower66609792
#print axioms AspisRefine.PinnedArithmetic.CirclePower66609792
#check @AspisRefine.PinnedArithmetic.CirclePower133219584
#print axioms AspisRefine.PinnedArithmetic.CirclePower133219584
#check @AspisRefine.PinnedArithmetic.CirclePower266439168
#print axioms AspisRefine.PinnedArithmetic.CirclePower266439168
#check @AspisRefine.PinnedArithmetic.CirclePower532878336
#print axioms AspisRefine.PinnedArithmetic.CirclePower532878336
#check @AspisRefine.PinnedArithmetic.CirclePower1065756672
#print axioms AspisRefine.PinnedArithmetic.CirclePower1065756672
#check @AspisRefine.PinnedArithmetic.CirclePower1057771520
#print axioms AspisRefine.PinnedArithmetic.CirclePower1057771520
#check @AspisRefine.PinnedArithmetic.SecondGeometry01X0
#print axioms AspisRefine.PinnedArithmetic.SecondGeometry01X0
#check @AspisRefine.PinnedArithmetic.SecondGeometry01X1
#print axioms AspisRefine.PinnedArithmetic.SecondGeometry01X1
#check @AspisRefine.PinnedArithmetic.SecondGeometry01X2
#print axioms AspisRefine.PinnedArithmetic.SecondGeometry01X2
#check @AspisRefine.PinnedArithmetic.CirclePower20
#print axioms AspisRefine.PinnedArithmetic.CirclePower20
#check @AspisRefine.PinnedArithmetic.CirclePower40
#print axioms AspisRefine.PinnedArithmetic.CirclePower40
#check @AspisRefine.PinnedArithmetic.CirclePower80
#print axioms AspisRefine.PinnedArithmetic.CirclePower80
#check @AspisRefine.PinnedArithmetic.CirclePower81
#print axioms AspisRefine.PinnedArithmetic.CirclePower81
#check @AspisRefine.PinnedArithmetic.CirclePower162
#print axioms AspisRefine.PinnedArithmetic.CirclePower162
#check @AspisRefine.PinnedArithmetic.CirclePower324
#print axioms AspisRefine.PinnedArithmetic.CirclePower324
#check @AspisRefine.PinnedArithmetic.CirclePower325
#print axioms AspisRefine.PinnedArithmetic.CirclePower325
#check @AspisRefine.PinnedArithmetic.CirclePower650
#print axioms AspisRefine.PinnedArithmetic.CirclePower650
#check @AspisRefine.PinnedArithmetic.CirclePower1300
#print axioms AspisRefine.PinnedArithmetic.CirclePower1300
#check @AspisRefine.PinnedArithmetic.CirclePower2600
#print axioms AspisRefine.PinnedArithmetic.CirclePower2600
#check @AspisRefine.PinnedArithmetic.CirclePower2601
#print axioms AspisRefine.PinnedArithmetic.CirclePower2601
#check @AspisRefine.PinnedArithmetic.CirclePower5202
#print axioms AspisRefine.PinnedArithmetic.CirclePower5202
#check @AspisRefine.PinnedArithmetic.CirclePower10404
#print axioms AspisRefine.PinnedArithmetic.CirclePower10404
#check @AspisRefine.PinnedArithmetic.CirclePower20808
#print axioms AspisRefine.PinnedArithmetic.CirclePower20808
#check @AspisRefine.PinnedArithmetic.CirclePower41616
#print axioms AspisRefine.PinnedArithmetic.CirclePower41616
#check @AspisRefine.PinnedArithmetic.CirclePower83232
#print axioms AspisRefine.PinnedArithmetic.CirclePower83232
#check @AspisRefine.PinnedArithmetic.CirclePower83233
#print axioms AspisRefine.PinnedArithmetic.CirclePower83233
#check @AspisRefine.PinnedArithmetic.CirclePower166466
#print axioms AspisRefine.PinnedArithmetic.CirclePower166466
#check @AspisRefine.PinnedArithmetic.CirclePower332932
#print axioms AspisRefine.PinnedArithmetic.CirclePower332932
#check @AspisRefine.PinnedArithmetic.CirclePower665864
#print axioms AspisRefine.PinnedArithmetic.CirclePower665864
#check @AspisRefine.PinnedArithmetic.CirclePower1331728
#print axioms AspisRefine.PinnedArithmetic.CirclePower1331728
#check @AspisRefine.PinnedArithmetic.CirclePower2663456
#print axioms AspisRefine.PinnedArithmetic.CirclePower2663456
#check @AspisRefine.PinnedArithmetic.CirclePower5326912
#print axioms AspisRefine.PinnedArithmetic.CirclePower5326912
#check @AspisRefine.PinnedArithmetic.CirclePower10653824
#print axioms AspisRefine.PinnedArithmetic.CirclePower10653824
#check @AspisRefine.PinnedArithmetic.CirclePower21307648
#print axioms AspisRefine.PinnedArithmetic.CirclePower21307648
#check @AspisRefine.PinnedArithmetic.CirclePower42615296
#print axioms AspisRefine.PinnedArithmetic.CirclePower42615296
#check @AspisRefine.PinnedArithmetic.CirclePower85230592
#print axioms AspisRefine.PinnedArithmetic.CirclePower85230592
#check @AspisRefine.PinnedArithmetic.CirclePower170461184
#print axioms AspisRefine.PinnedArithmetic.CirclePower170461184
#check @AspisRefine.PinnedArithmetic.CirclePower21
#print axioms AspisRefine.PinnedArithmetic.CirclePower21
#check @AspisRefine.PinnedArithmetic.CirclePower42
#print axioms AspisRefine.PinnedArithmetic.CirclePower42
#check @AspisRefine.PinnedArithmetic.CirclePower84
#print axioms AspisRefine.PinnedArithmetic.CirclePower84
#check @AspisRefine.PinnedArithmetic.CirclePower168
#print axioms AspisRefine.PinnedArithmetic.CirclePower168
#check @AspisRefine.PinnedArithmetic.CirclePower336
#print axioms AspisRefine.PinnedArithmetic.CirclePower336
#check @AspisRefine.PinnedArithmetic.CirclePower337
#print axioms AspisRefine.PinnedArithmetic.CirclePower337
#check @AspisRefine.PinnedArithmetic.CirclePower674
#print axioms AspisRefine.PinnedArithmetic.CirclePower674
#check @AspisRefine.PinnedArithmetic.CirclePower1348
#print axioms AspisRefine.PinnedArithmetic.CirclePower1348
#check @AspisRefine.PinnedArithmetic.CirclePower1349
#print axioms AspisRefine.PinnedArithmetic.CirclePower1349
#check @AspisRefine.PinnedArithmetic.CirclePower2698
#print axioms AspisRefine.PinnedArithmetic.CirclePower2698
#check @AspisRefine.PinnedArithmetic.CirclePower5396
#print axioms AspisRefine.PinnedArithmetic.CirclePower5396
#check @AspisRefine.PinnedArithmetic.CirclePower10792
#print axioms AspisRefine.PinnedArithmetic.CirclePower10792
#check @AspisRefine.PinnedArithmetic.CirclePower10793
#print axioms AspisRefine.PinnedArithmetic.CirclePower10793
#check @AspisRefine.PinnedArithmetic.CirclePower21586
#print axioms AspisRefine.PinnedArithmetic.CirclePower21586
#check @AspisRefine.PinnedArithmetic.CirclePower43172
#print axioms AspisRefine.PinnedArithmetic.CirclePower43172
#check @AspisRefine.PinnedArithmetic.CirclePower86344
#print axioms AspisRefine.PinnedArithmetic.CirclePower86344
#check @AspisRefine.PinnedArithmetic.CirclePower172688
#print axioms AspisRefine.PinnedArithmetic.CirclePower172688
#check @AspisRefine.PinnedArithmetic.CirclePower345376
#print axioms AspisRefine.PinnedArithmetic.CirclePower345376
#check @AspisRefine.PinnedArithmetic.CirclePower345377
#print axioms AspisRefine.PinnedArithmetic.CirclePower345377
#check @AspisRefine.PinnedArithmetic.CirclePower690754
#print axioms AspisRefine.PinnedArithmetic.CirclePower690754
#check @AspisRefine.PinnedArithmetic.CirclePower1381508
#print axioms AspisRefine.PinnedArithmetic.CirclePower1381508
#check @AspisRefine.PinnedArithmetic.CirclePower2763016
#print axioms AspisRefine.PinnedArithmetic.CirclePower2763016
#check @AspisRefine.PinnedArithmetic.CirclePower5526032
#print axioms AspisRefine.PinnedArithmetic.CirclePower5526032
#check @AspisRefine.PinnedArithmetic.CirclePower11052064
#print axioms AspisRefine.PinnedArithmetic.CirclePower11052064
#check @AspisRefine.PinnedArithmetic.CirclePower22104128
#print axioms AspisRefine.PinnedArithmetic.CirclePower22104128
#check @AspisRefine.PinnedArithmetic.CirclePower44208256
#print axioms AspisRefine.PinnedArithmetic.CirclePower44208256
#check @AspisRefine.PinnedArithmetic.CirclePower88416512
#print axioms AspisRefine.PinnedArithmetic.CirclePower88416512
#check @AspisRefine.PinnedArithmetic.CirclePower176833024
#print axioms AspisRefine.PinnedArithmetic.CirclePower176833024
#check @AspisRefine.PinnedArithmetic.CirclePower353666048
#print axioms AspisRefine.PinnedArithmetic.CirclePower353666048
#check @AspisRefine.PinnedArithmetic.CirclePower707332096
#print axioms AspisRefine.PinnedArithmetic.CirclePower707332096
#check @AspisRefine.PinnedArithmetic.CirclePower340922368
#print axioms AspisRefine.PinnedArithmetic.CirclePower340922368
#check @AspisRefine.PinnedArithmetic.SecondGeometry02X0
#print axioms AspisRefine.PinnedArithmetic.SecondGeometry02X0
#check @AspisRefine.PinnedArithmetic.SecondGeometry02X1
#print axioms AspisRefine.PinnedArithmetic.SecondGeometry02X1
#check @AspisRefine.PinnedArithmetic.SecondGeometry02X2
#print axioms AspisRefine.PinnedArithmetic.SecondGeometry02X2
#check @AspisRefine.PinnedArithmetic.CirclePower8
#print axioms AspisRefine.PinnedArithmetic.CirclePower8
#check @AspisRefine.PinnedArithmetic.CirclePower9
#print axioms AspisRefine.PinnedArithmetic.CirclePower9
#check @AspisRefine.PinnedArithmetic.CirclePower18
#print axioms AspisRefine.PinnedArithmetic.CirclePower18
#check @AspisRefine.PinnedArithmetic.CirclePower36
#print axioms AspisRefine.PinnedArithmetic.CirclePower36
#check @AspisRefine.PinnedArithmetic.CirclePower37
#print axioms AspisRefine.PinnedArithmetic.CirclePower37
#check @AspisRefine.PinnedArithmetic.CirclePower74
#print axioms AspisRefine.PinnedArithmetic.CirclePower74
#check @AspisRefine.PinnedArithmetic.CirclePower148
#print axioms AspisRefine.PinnedArithmetic.CirclePower148
#check @AspisRefine.PinnedArithmetic.CirclePower149
#print axioms AspisRefine.PinnedArithmetic.CirclePower149
#check @AspisRefine.PinnedArithmetic.CirclePower298
#print axioms AspisRefine.PinnedArithmetic.CirclePower298
#check @AspisRefine.PinnedArithmetic.CirclePower299
#print axioms AspisRefine.PinnedArithmetic.CirclePower299
#check @AspisRefine.PinnedArithmetic.CirclePower598
#print axioms AspisRefine.PinnedArithmetic.CirclePower598
#check @AspisRefine.PinnedArithmetic.CirclePower1196
#print axioms AspisRefine.PinnedArithmetic.CirclePower1196
#check @AspisRefine.PinnedArithmetic.CirclePower2392
#print axioms AspisRefine.PinnedArithmetic.CirclePower2392
#check @AspisRefine.PinnedArithmetic.CirclePower2393
#print axioms AspisRefine.PinnedArithmetic.CirclePower2393
#check @AspisRefine.PinnedArithmetic.CirclePower4786
#print axioms AspisRefine.PinnedArithmetic.CirclePower4786
#check @AspisRefine.PinnedArithmetic.CirclePower9572
#print axioms AspisRefine.PinnedArithmetic.CirclePower9572
#check @AspisRefine.PinnedArithmetic.CirclePower19144
#print axioms AspisRefine.PinnedArithmetic.CirclePower19144
#check @AspisRefine.PinnedArithmetic.CirclePower38288
#print axioms AspisRefine.PinnedArithmetic.CirclePower38288
#check @AspisRefine.PinnedArithmetic.CirclePower38289
#print axioms AspisRefine.PinnedArithmetic.CirclePower38289
#check @AspisRefine.PinnedArithmetic.CirclePower76578
#print axioms AspisRefine.PinnedArithmetic.CirclePower76578
#check @AspisRefine.PinnedArithmetic.CirclePower153156
#print axioms AspisRefine.PinnedArithmetic.CirclePower153156
#check @AspisRefine.PinnedArithmetic.CirclePower306312
#print axioms AspisRefine.PinnedArithmetic.CirclePower306312
#check @AspisRefine.PinnedArithmetic.CirclePower612624
#print axioms AspisRefine.PinnedArithmetic.CirclePower612624
#check @AspisRefine.PinnedArithmetic.CirclePower1225248
#print axioms AspisRefine.PinnedArithmetic.CirclePower1225248
#check @AspisRefine.PinnedArithmetic.CirclePower2450496
#print axioms AspisRefine.PinnedArithmetic.CirclePower2450496
#check @AspisRefine.PinnedArithmetic.CirclePower4900992
#print axioms AspisRefine.PinnedArithmetic.CirclePower4900992
#check @AspisRefine.PinnedArithmetic.CirclePower9801984
#print axioms AspisRefine.PinnedArithmetic.CirclePower9801984
#check @AspisRefine.PinnedArithmetic.CirclePower19603968
#print axioms AspisRefine.PinnedArithmetic.CirclePower19603968
#check @AspisRefine.PinnedArithmetic.CirclePower39207936
#print axioms AspisRefine.PinnedArithmetic.CirclePower39207936
#check @AspisRefine.PinnedArithmetic.CirclePower78415872
#print axioms AspisRefine.PinnedArithmetic.CirclePower78415872
#check @AspisRefine.PinnedArithmetic.CirclePower72
#print axioms AspisRefine.PinnedArithmetic.CirclePower72
#check @AspisRefine.PinnedArithmetic.CirclePower73
#print axioms AspisRefine.PinnedArithmetic.CirclePower73
#check @AspisRefine.PinnedArithmetic.CirclePower146
#print axioms AspisRefine.PinnedArithmetic.CirclePower146
#check @AspisRefine.PinnedArithmetic.CirclePower292
#print axioms AspisRefine.PinnedArithmetic.CirclePower292
#check @AspisRefine.PinnedArithmetic.CirclePower293
#print axioms AspisRefine.PinnedArithmetic.CirclePower293
#check @AspisRefine.PinnedArithmetic.CirclePower586
#print axioms AspisRefine.PinnedArithmetic.CirclePower586
#check @AspisRefine.PinnedArithmetic.CirclePower1172
#print axioms AspisRefine.PinnedArithmetic.CirclePower1172
#check @AspisRefine.PinnedArithmetic.CirclePower1173
#print axioms AspisRefine.PinnedArithmetic.CirclePower1173
#check @AspisRefine.PinnedArithmetic.CirclePower2346
#print axioms AspisRefine.PinnedArithmetic.CirclePower2346
#check @AspisRefine.PinnedArithmetic.CirclePower2347
#print axioms AspisRefine.PinnedArithmetic.CirclePower2347
#check @AspisRefine.PinnedArithmetic.CirclePower4694
#print axioms AspisRefine.PinnedArithmetic.CirclePower4694
#check @AspisRefine.PinnedArithmetic.CirclePower9388
#print axioms AspisRefine.PinnedArithmetic.CirclePower9388
#check @AspisRefine.PinnedArithmetic.CirclePower18776
#print axioms AspisRefine.PinnedArithmetic.CirclePower18776
#check @AspisRefine.PinnedArithmetic.CirclePower18777
#print axioms AspisRefine.PinnedArithmetic.CirclePower18777
#check @AspisRefine.PinnedArithmetic.CirclePower37554
#print axioms AspisRefine.PinnedArithmetic.CirclePower37554
#check @AspisRefine.PinnedArithmetic.CirclePower75108
#print axioms AspisRefine.PinnedArithmetic.CirclePower75108
#check @AspisRefine.PinnedArithmetic.CirclePower150216
#print axioms AspisRefine.PinnedArithmetic.CirclePower150216
#check @AspisRefine.PinnedArithmetic.CirclePower300432
#print axioms AspisRefine.PinnedArithmetic.CirclePower300432
#check @AspisRefine.PinnedArithmetic.CirclePower300433
#print axioms AspisRefine.PinnedArithmetic.CirclePower300433
#check @AspisRefine.PinnedArithmetic.CirclePower600866
#print axioms AspisRefine.PinnedArithmetic.CirclePower600866
#check @AspisRefine.PinnedArithmetic.CirclePower1201732
#print axioms AspisRefine.PinnedArithmetic.CirclePower1201732
#check @AspisRefine.PinnedArithmetic.CirclePower2403464
#print axioms AspisRefine.PinnedArithmetic.CirclePower2403464
#check @AspisRefine.PinnedArithmetic.CirclePower4806928
#print axioms AspisRefine.PinnedArithmetic.CirclePower4806928
#check @AspisRefine.PinnedArithmetic.CirclePower9613856
#print axioms AspisRefine.PinnedArithmetic.CirclePower9613856
#check @AspisRefine.PinnedArithmetic.CirclePower19227712
#print axioms AspisRefine.PinnedArithmetic.CirclePower19227712
#check @AspisRefine.PinnedArithmetic.CirclePower38455424
#print axioms AspisRefine.PinnedArithmetic.CirclePower38455424
#check @AspisRefine.PinnedArithmetic.CirclePower76910848
#print axioms AspisRefine.PinnedArithmetic.CirclePower76910848
#check @AspisRefine.PinnedArithmetic.CirclePower153821696
#print axioms AspisRefine.PinnedArithmetic.CirclePower153821696
#check @AspisRefine.PinnedArithmetic.CirclePower307643392
#print axioms AspisRefine.PinnedArithmetic.CirclePower307643392
#check @AspisRefine.PinnedArithmetic.CirclePower615286784
#print axioms AspisRefine.PinnedArithmetic.CirclePower615286784
#check @AspisRefine.PinnedArithmetic.CirclePower156831744
#print axioms AspisRefine.PinnedArithmetic.CirclePower156831744
#check @AspisRefine.PinnedArithmetic.SecondGeometry03X0
#print axioms AspisRefine.PinnedArithmetic.SecondGeometry03X0
#check @AspisRefine.PinnedArithmetic.SecondGeometry03X1
#print axioms AspisRefine.PinnedArithmetic.SecondGeometry03X1
#check @AspisRefine.PinnedArithmetic.SecondGeometry03X2
#print axioms AspisRefine.PinnedArithmetic.SecondGeometry03X2
#check @AspisRefine.PinnedArithmetic.CirclePower24
#print axioms AspisRefine.PinnedArithmetic.CirclePower24
#check @AspisRefine.PinnedArithmetic.CirclePower48
#print axioms AspisRefine.PinnedArithmetic.CirclePower48
#check @AspisRefine.PinnedArithmetic.CirclePower49
#print axioms AspisRefine.PinnedArithmetic.CirclePower49
#check @AspisRefine.PinnedArithmetic.CirclePower98
#print axioms AspisRefine.PinnedArithmetic.CirclePower98
#check @AspisRefine.PinnedArithmetic.CirclePower196
#print axioms AspisRefine.PinnedArithmetic.CirclePower196
#check @AspisRefine.PinnedArithmetic.CirclePower197
#print axioms AspisRefine.PinnedArithmetic.CirclePower197
#check @AspisRefine.PinnedArithmetic.CirclePower394
#print axioms AspisRefine.PinnedArithmetic.CirclePower394
#check @AspisRefine.PinnedArithmetic.CirclePower395
#print axioms AspisRefine.PinnedArithmetic.CirclePower395
#check @AspisRefine.PinnedArithmetic.CirclePower790
#print axioms AspisRefine.PinnedArithmetic.CirclePower790
#check @AspisRefine.PinnedArithmetic.CirclePower1580
#print axioms AspisRefine.PinnedArithmetic.CirclePower1580
#check @AspisRefine.PinnedArithmetic.CirclePower1581
#print axioms AspisRefine.PinnedArithmetic.CirclePower1581
#check @AspisRefine.PinnedArithmetic.CirclePower3162
#print axioms AspisRefine.PinnedArithmetic.CirclePower3162
#check @AspisRefine.PinnedArithmetic.CirclePower6324
#print axioms AspisRefine.PinnedArithmetic.CirclePower6324
#check @AspisRefine.PinnedArithmetic.CirclePower12648
#print axioms AspisRefine.PinnedArithmetic.CirclePower12648
#check @AspisRefine.PinnedArithmetic.CirclePower12649
#print axioms AspisRefine.PinnedArithmetic.CirclePower12649
#check @AspisRefine.PinnedArithmetic.CirclePower25298
#print axioms AspisRefine.PinnedArithmetic.CirclePower25298
#check @AspisRefine.PinnedArithmetic.CirclePower25299
#print axioms AspisRefine.PinnedArithmetic.CirclePower25299
#check @AspisRefine.PinnedArithmetic.CirclePower50598
#print axioms AspisRefine.PinnedArithmetic.CirclePower50598
#check @AspisRefine.PinnedArithmetic.CirclePower101196
#print axioms AspisRefine.PinnedArithmetic.CirclePower101196
#check @AspisRefine.PinnedArithmetic.CirclePower101197
#print axioms AspisRefine.PinnedArithmetic.CirclePower101197
#check @AspisRefine.PinnedArithmetic.CirclePower202394
#print axioms AspisRefine.PinnedArithmetic.CirclePower202394
#check @AspisRefine.PinnedArithmetic.CirclePower404788
#print axioms AspisRefine.PinnedArithmetic.CirclePower404788
#check @AspisRefine.PinnedArithmetic.CirclePower809576
#print axioms AspisRefine.PinnedArithmetic.CirclePower809576
#check @AspisRefine.PinnedArithmetic.CirclePower1619152
#print axioms AspisRefine.PinnedArithmetic.CirclePower1619152
#check @AspisRefine.PinnedArithmetic.CirclePower3238304
#print axioms AspisRefine.PinnedArithmetic.CirclePower3238304
#check @AspisRefine.PinnedArithmetic.CirclePower6476608
#print axioms AspisRefine.PinnedArithmetic.CirclePower6476608
#check @AspisRefine.PinnedArithmetic.CirclePower12953216
#print axioms AspisRefine.PinnedArithmetic.CirclePower12953216
#check @AspisRefine.PinnedArithmetic.CirclePower25906432
#print axioms AspisRefine.PinnedArithmetic.CirclePower25906432
#check @AspisRefine.PinnedArithmetic.CirclePower51812864
#print axioms AspisRefine.PinnedArithmetic.CirclePower51812864
#check @AspisRefine.PinnedArithmetic.CirclePower103625728
#print axioms AspisRefine.PinnedArithmetic.CirclePower103625728
#check @AspisRefine.PinnedArithmetic.CirclePower207251456
#print axioms AspisRefine.PinnedArithmetic.CirclePower207251456
#check @AspisRefine.PinnedArithmetic.CirclePower88
#print axioms AspisRefine.PinnedArithmetic.CirclePower88
#check @AspisRefine.PinnedArithmetic.CirclePower176
#print axioms AspisRefine.PinnedArithmetic.CirclePower176
#check @AspisRefine.PinnedArithmetic.CirclePower177
#print axioms AspisRefine.PinnedArithmetic.CirclePower177
#check @AspisRefine.PinnedArithmetic.CirclePower354
#print axioms AspisRefine.PinnedArithmetic.CirclePower354
#check @AspisRefine.PinnedArithmetic.CirclePower708
#print axioms AspisRefine.PinnedArithmetic.CirclePower708
#check @AspisRefine.PinnedArithmetic.CirclePower709
#print axioms AspisRefine.PinnedArithmetic.CirclePower709
#check @AspisRefine.PinnedArithmetic.CirclePower1418
#print axioms AspisRefine.PinnedArithmetic.CirclePower1418
#check @AspisRefine.PinnedArithmetic.CirclePower1419
#print axioms AspisRefine.PinnedArithmetic.CirclePower1419
#check @AspisRefine.PinnedArithmetic.CirclePower2838
#print axioms AspisRefine.PinnedArithmetic.CirclePower2838
#check @AspisRefine.PinnedArithmetic.CirclePower5676
#print axioms AspisRefine.PinnedArithmetic.CirclePower5676
#check @AspisRefine.PinnedArithmetic.CirclePower5677
#print axioms AspisRefine.PinnedArithmetic.CirclePower5677
#check @AspisRefine.PinnedArithmetic.CirclePower11354
#print axioms AspisRefine.PinnedArithmetic.CirclePower11354
#check @AspisRefine.PinnedArithmetic.CirclePower22708
#print axioms AspisRefine.PinnedArithmetic.CirclePower22708
#check @AspisRefine.PinnedArithmetic.CirclePower45416
#print axioms AspisRefine.PinnedArithmetic.CirclePower45416
#check @AspisRefine.PinnedArithmetic.CirclePower45417
#print axioms AspisRefine.PinnedArithmetic.CirclePower45417
#check @AspisRefine.PinnedArithmetic.CirclePower90834
#print axioms AspisRefine.PinnedArithmetic.CirclePower90834
#check @AspisRefine.PinnedArithmetic.CirclePower90835
#print axioms AspisRefine.PinnedArithmetic.CirclePower90835
#check @AspisRefine.PinnedArithmetic.CirclePower181670
#print axioms AspisRefine.PinnedArithmetic.CirclePower181670
#check @AspisRefine.PinnedArithmetic.CirclePower363340
#print axioms AspisRefine.PinnedArithmetic.CirclePower363340
#check @AspisRefine.PinnedArithmetic.CirclePower363341
#print axioms AspisRefine.PinnedArithmetic.CirclePower363341
#check @AspisRefine.PinnedArithmetic.CirclePower726682
#print axioms AspisRefine.PinnedArithmetic.CirclePower726682
#check @AspisRefine.PinnedArithmetic.CirclePower1453364
#print axioms AspisRefine.PinnedArithmetic.CirclePower1453364
#check @AspisRefine.PinnedArithmetic.CirclePower2906728
#print axioms AspisRefine.PinnedArithmetic.CirclePower2906728
#check @AspisRefine.PinnedArithmetic.CirclePower5813456
#print axioms AspisRefine.PinnedArithmetic.CirclePower5813456
#check @AspisRefine.PinnedArithmetic.CirclePower11626912
#print axioms AspisRefine.PinnedArithmetic.CirclePower11626912
#check @AspisRefine.PinnedArithmetic.CirclePower23253824
#print axioms AspisRefine.PinnedArithmetic.CirclePower23253824
#check @AspisRefine.PinnedArithmetic.CirclePower46507648
#print axioms AspisRefine.PinnedArithmetic.CirclePower46507648
#check @AspisRefine.PinnedArithmetic.CirclePower93015296
#print axioms AspisRefine.PinnedArithmetic.CirclePower93015296
#check @AspisRefine.PinnedArithmetic.CirclePower186030592
#print axioms AspisRefine.PinnedArithmetic.CirclePower186030592
#check @AspisRefine.PinnedArithmetic.CirclePower372061184
#print axioms AspisRefine.PinnedArithmetic.CirclePower372061184
#check @AspisRefine.PinnedArithmetic.CirclePower744122368
#print axioms AspisRefine.PinnedArithmetic.CirclePower744122368
#check @AspisRefine.PinnedArithmetic.CirclePower414502912
#print axioms AspisRefine.PinnedArithmetic.CirclePower414502912
#check @AspisRefine.PinnedArithmetic.SecondGeometry04X0
#print axioms AspisRefine.PinnedArithmetic.SecondGeometry04X0
#check @AspisRefine.PinnedArithmetic.SecondGeometry04X1
#print axioms AspisRefine.PinnedArithmetic.SecondGeometry04X1
#check @AspisRefine.PinnedArithmetic.SecondGeometry04X2
#print axioms AspisRefine.PinnedArithmetic.SecondGeometry04X2
#check @AspisRefine.PinnedArithmetic.CirclePower41
#print axioms AspisRefine.PinnedArithmetic.CirclePower41
#check @AspisRefine.PinnedArithmetic.CirclePower82
#print axioms AspisRefine.PinnedArithmetic.CirclePower82
#check @AspisRefine.PinnedArithmetic.CirclePower83
#print axioms AspisRefine.PinnedArithmetic.CirclePower83
#check @AspisRefine.PinnedArithmetic.CirclePower166
#print axioms AspisRefine.PinnedArithmetic.CirclePower166
#check @AspisRefine.PinnedArithmetic.CirclePower167
#print axioms AspisRefine.PinnedArithmetic.CirclePower167
#check @AspisRefine.PinnedArithmetic.CirclePower334
#print axioms AspisRefine.PinnedArithmetic.CirclePower334
#check @AspisRefine.PinnedArithmetic.CirclePower668
#print axioms AspisRefine.PinnedArithmetic.CirclePower668
#check @AspisRefine.PinnedArithmetic.CirclePower669
#print axioms AspisRefine.PinnedArithmetic.CirclePower669
#check @AspisRefine.PinnedArithmetic.CirclePower1338
#print axioms AspisRefine.PinnedArithmetic.CirclePower1338
#check @AspisRefine.PinnedArithmetic.CirclePower1339
#print axioms AspisRefine.PinnedArithmetic.CirclePower1339
#check @AspisRefine.PinnedArithmetic.CirclePower2678
#print axioms AspisRefine.PinnedArithmetic.CirclePower2678
#check @AspisRefine.PinnedArithmetic.CirclePower5356
#print axioms AspisRefine.PinnedArithmetic.CirclePower5356
#check @AspisRefine.PinnedArithmetic.CirclePower10712
#print axioms AspisRefine.PinnedArithmetic.CirclePower10712
#check @AspisRefine.PinnedArithmetic.CirclePower10713
#print axioms AspisRefine.PinnedArithmetic.CirclePower10713
#check @AspisRefine.PinnedArithmetic.CirclePower21426
#print axioms AspisRefine.PinnedArithmetic.CirclePower21426
#check @AspisRefine.PinnedArithmetic.CirclePower42852
#print axioms AspisRefine.PinnedArithmetic.CirclePower42852
#check @AspisRefine.PinnedArithmetic.CirclePower85704
#print axioms AspisRefine.PinnedArithmetic.CirclePower85704
#check @AspisRefine.PinnedArithmetic.CirclePower85705
#print axioms AspisRefine.PinnedArithmetic.CirclePower85705
#check @AspisRefine.PinnedArithmetic.CirclePower171410
#print axioms AspisRefine.PinnedArithmetic.CirclePower171410
#check @AspisRefine.PinnedArithmetic.CirclePower342820
#print axioms AspisRefine.PinnedArithmetic.CirclePower342820
#check @AspisRefine.PinnedArithmetic.CirclePower685640
#print axioms AspisRefine.PinnedArithmetic.CirclePower685640
#check @AspisRefine.PinnedArithmetic.CirclePower1371280
#print axioms AspisRefine.PinnedArithmetic.CirclePower1371280
#check @AspisRefine.PinnedArithmetic.CirclePower2742560
#print axioms AspisRefine.PinnedArithmetic.CirclePower2742560
#check @AspisRefine.PinnedArithmetic.CirclePower5485120
#print axioms AspisRefine.PinnedArithmetic.CirclePower5485120
#check @AspisRefine.PinnedArithmetic.CirclePower10970240
#print axioms AspisRefine.PinnedArithmetic.CirclePower10970240
#check @AspisRefine.PinnedArithmetic.CirclePower21940480
#print axioms AspisRefine.PinnedArithmetic.CirclePower21940480
#check @AspisRefine.PinnedArithmetic.CirclePower43880960
#print axioms AspisRefine.PinnedArithmetic.CirclePower43880960
#check @AspisRefine.PinnedArithmetic.CirclePower87761920
#print axioms AspisRefine.PinnedArithmetic.CirclePower87761920
#check @AspisRefine.PinnedArithmetic.CirclePower175523840
#print axioms AspisRefine.PinnedArithmetic.CirclePower175523840
#check @AspisRefine.PinnedArithmetic.CirclePower169
#print axioms AspisRefine.PinnedArithmetic.CirclePower169
#check @AspisRefine.PinnedArithmetic.CirclePower338
#print axioms AspisRefine.PinnedArithmetic.CirclePower338
#check @AspisRefine.PinnedArithmetic.CirclePower339
#print axioms AspisRefine.PinnedArithmetic.CirclePower339
#check @AspisRefine.PinnedArithmetic.CirclePower678
#print axioms AspisRefine.PinnedArithmetic.CirclePower678
#check @AspisRefine.PinnedArithmetic.CirclePower679
#print axioms AspisRefine.PinnedArithmetic.CirclePower679
#check @AspisRefine.PinnedArithmetic.CirclePower1358
#print axioms AspisRefine.PinnedArithmetic.CirclePower1358
#check @AspisRefine.PinnedArithmetic.CirclePower2716
#print axioms AspisRefine.PinnedArithmetic.CirclePower2716
#check @AspisRefine.PinnedArithmetic.CirclePower2717
#print axioms AspisRefine.PinnedArithmetic.CirclePower2717
#check @AspisRefine.PinnedArithmetic.CirclePower5434
#print axioms AspisRefine.PinnedArithmetic.CirclePower5434
#check @AspisRefine.PinnedArithmetic.CirclePower5435
#print axioms AspisRefine.PinnedArithmetic.CirclePower5435
#check @AspisRefine.PinnedArithmetic.CirclePower10870
#print axioms AspisRefine.PinnedArithmetic.CirclePower10870
#check @AspisRefine.PinnedArithmetic.CirclePower21740
#print axioms AspisRefine.PinnedArithmetic.CirclePower21740
#check @AspisRefine.PinnedArithmetic.CirclePower43480
#print axioms AspisRefine.PinnedArithmetic.CirclePower43480
#check @AspisRefine.PinnedArithmetic.CirclePower43481
#print axioms AspisRefine.PinnedArithmetic.CirclePower43481
#check @AspisRefine.PinnedArithmetic.CirclePower86962
#print axioms AspisRefine.PinnedArithmetic.CirclePower86962
#check @AspisRefine.PinnedArithmetic.CirclePower173924
#print axioms AspisRefine.PinnedArithmetic.CirclePower173924
#check @AspisRefine.PinnedArithmetic.CirclePower347848
#print axioms AspisRefine.PinnedArithmetic.CirclePower347848
#check @AspisRefine.PinnedArithmetic.CirclePower347849
#print axioms AspisRefine.PinnedArithmetic.CirclePower347849
#check @AspisRefine.PinnedArithmetic.CirclePower695698
#print axioms AspisRefine.PinnedArithmetic.CirclePower695698
#check @AspisRefine.PinnedArithmetic.CirclePower1391396
#print axioms AspisRefine.PinnedArithmetic.CirclePower1391396
#check @AspisRefine.PinnedArithmetic.CirclePower2782792
#print axioms AspisRefine.PinnedArithmetic.CirclePower2782792
#check @AspisRefine.PinnedArithmetic.CirclePower5565584
#print axioms AspisRefine.PinnedArithmetic.CirclePower5565584
#check @AspisRefine.PinnedArithmetic.CirclePower11131168
#print axioms AspisRefine.PinnedArithmetic.CirclePower11131168
#check @AspisRefine.PinnedArithmetic.CirclePower22262336
#print axioms AspisRefine.PinnedArithmetic.CirclePower22262336
#check @AspisRefine.PinnedArithmetic.CirclePower44524672
#print axioms AspisRefine.PinnedArithmetic.CirclePower44524672
#check @AspisRefine.PinnedArithmetic.CirclePower89049344
#print axioms AspisRefine.PinnedArithmetic.CirclePower89049344
#check @AspisRefine.PinnedArithmetic.CirclePower178098688
#print axioms AspisRefine.PinnedArithmetic.CirclePower178098688
#check @AspisRefine.PinnedArithmetic.CirclePower356197376
#print axioms AspisRefine.PinnedArithmetic.CirclePower356197376
#check @AspisRefine.PinnedArithmetic.CirclePower712394752
#print axioms AspisRefine.PinnedArithmetic.CirclePower712394752
#check @AspisRefine.PinnedArithmetic.CirclePower351047680
#print axioms AspisRefine.PinnedArithmetic.CirclePower351047680
#check @AspisRefine.PinnedArithmetic.SecondGeometry05X0
#print axioms AspisRefine.PinnedArithmetic.SecondGeometry05X0
#check @AspisRefine.PinnedArithmetic.SecondGeometry05X1
#print axioms AspisRefine.PinnedArithmetic.SecondGeometry05X1
#check @AspisRefine.PinnedArithmetic.SecondGeometry05X2
#print axioms AspisRefine.PinnedArithmetic.SecondGeometry05X2
#check @AspisRefine.PinnedArithmetic.CirclePower164
#print axioms AspisRefine.PinnedArithmetic.CirclePower164
#check @AspisRefine.PinnedArithmetic.CirclePower328
#print axioms AspisRefine.PinnedArithmetic.CirclePower328
#check @AspisRefine.PinnedArithmetic.CirclePower329
#print axioms AspisRefine.PinnedArithmetic.CirclePower329
#check @AspisRefine.PinnedArithmetic.CirclePower658
#print axioms AspisRefine.PinnedArithmetic.CirclePower658
#check @AspisRefine.PinnedArithmetic.CirclePower1316
#print axioms AspisRefine.PinnedArithmetic.CirclePower1316
#check @AspisRefine.PinnedArithmetic.CirclePower1317
#print axioms AspisRefine.PinnedArithmetic.CirclePower1317
#check @AspisRefine.PinnedArithmetic.CirclePower2634
#print axioms AspisRefine.PinnedArithmetic.CirclePower2634
#check @AspisRefine.PinnedArithmetic.CirclePower2635
#print axioms AspisRefine.PinnedArithmetic.CirclePower2635
#check @AspisRefine.PinnedArithmetic.CirclePower5270
#print axioms AspisRefine.PinnedArithmetic.CirclePower5270
#check @AspisRefine.PinnedArithmetic.CirclePower5271
#print axioms AspisRefine.PinnedArithmetic.CirclePower5271
#check @AspisRefine.PinnedArithmetic.CirclePower10542
#print axioms AspisRefine.PinnedArithmetic.CirclePower10542
#check @AspisRefine.PinnedArithmetic.CirclePower21084
#print axioms AspisRefine.PinnedArithmetic.CirclePower21084
#check @AspisRefine.PinnedArithmetic.CirclePower21085
#print axioms AspisRefine.PinnedArithmetic.CirclePower21085
#check @AspisRefine.PinnedArithmetic.CirclePower42170
#print axioms AspisRefine.PinnedArithmetic.CirclePower42170
#check @AspisRefine.PinnedArithmetic.CirclePower84340
#print axioms AspisRefine.PinnedArithmetic.CirclePower84340
#check @AspisRefine.PinnedArithmetic.CirclePower84341
#print axioms AspisRefine.PinnedArithmetic.CirclePower84341
#check @AspisRefine.PinnedArithmetic.CirclePower168682
#print axioms AspisRefine.PinnedArithmetic.CirclePower168682
#check @AspisRefine.PinnedArithmetic.CirclePower337364
#print axioms AspisRefine.PinnedArithmetic.CirclePower337364
#check @AspisRefine.PinnedArithmetic.CirclePower674728
#print axioms AspisRefine.PinnedArithmetic.CirclePower674728
#check @AspisRefine.PinnedArithmetic.CirclePower1349456
#print axioms AspisRefine.PinnedArithmetic.CirclePower1349456
#check @AspisRefine.PinnedArithmetic.CirclePower2698912
#print axioms AspisRefine.PinnedArithmetic.CirclePower2698912
#check @AspisRefine.PinnedArithmetic.CirclePower5397824
#print axioms AspisRefine.PinnedArithmetic.CirclePower5397824
#check @AspisRefine.PinnedArithmetic.CirclePower10795648
#print axioms AspisRefine.PinnedArithmetic.CirclePower10795648
#check @AspisRefine.PinnedArithmetic.CirclePower21591296
#print axioms AspisRefine.PinnedArithmetic.CirclePower21591296
#check @AspisRefine.PinnedArithmetic.CirclePower43182592
#print axioms AspisRefine.PinnedArithmetic.CirclePower43182592
#check @AspisRefine.PinnedArithmetic.CirclePower86365184
#print axioms AspisRefine.PinnedArithmetic.CirclePower86365184
#check @AspisRefine.PinnedArithmetic.CirclePower172730368
#print axioms AspisRefine.PinnedArithmetic.CirclePower172730368
#check @AspisRefine.PinnedArithmetic.CirclePower676
#print axioms AspisRefine.PinnedArithmetic.CirclePower676
#check @AspisRefine.PinnedArithmetic.CirclePower1352
#print axioms AspisRefine.PinnedArithmetic.CirclePower1352
#check @AspisRefine.PinnedArithmetic.CirclePower1353
#print axioms AspisRefine.PinnedArithmetic.CirclePower1353
#check @AspisRefine.PinnedArithmetic.CirclePower2706
#print axioms AspisRefine.PinnedArithmetic.CirclePower2706
#check @AspisRefine.PinnedArithmetic.CirclePower5412
#print axioms AspisRefine.PinnedArithmetic.CirclePower5412
#check @AspisRefine.PinnedArithmetic.CirclePower5413
#print axioms AspisRefine.PinnedArithmetic.CirclePower5413
#check @AspisRefine.PinnedArithmetic.CirclePower10826
#print axioms AspisRefine.PinnedArithmetic.CirclePower10826
#check @AspisRefine.PinnedArithmetic.CirclePower10827
#print axioms AspisRefine.PinnedArithmetic.CirclePower10827
#check @AspisRefine.PinnedArithmetic.CirclePower21654
#print axioms AspisRefine.PinnedArithmetic.CirclePower21654
#check @AspisRefine.PinnedArithmetic.CirclePower21655
#print axioms AspisRefine.PinnedArithmetic.CirclePower21655
#check @AspisRefine.PinnedArithmetic.CirclePower43310
#print axioms AspisRefine.PinnedArithmetic.CirclePower43310
#check @AspisRefine.PinnedArithmetic.CirclePower86620
#print axioms AspisRefine.PinnedArithmetic.CirclePower86620
#check @AspisRefine.PinnedArithmetic.CirclePower86621
#print axioms AspisRefine.PinnedArithmetic.CirclePower86621
#check @AspisRefine.PinnedArithmetic.CirclePower173242
#print axioms AspisRefine.PinnedArithmetic.CirclePower173242
#check @AspisRefine.PinnedArithmetic.CirclePower346484
#print axioms AspisRefine.PinnedArithmetic.CirclePower346484
#check @AspisRefine.PinnedArithmetic.CirclePower346485
#print axioms AspisRefine.PinnedArithmetic.CirclePower346485
#check @AspisRefine.PinnedArithmetic.CirclePower692970
#print axioms AspisRefine.PinnedArithmetic.CirclePower692970
#check @AspisRefine.PinnedArithmetic.CirclePower1385940
#print axioms AspisRefine.PinnedArithmetic.CirclePower1385940
#check @AspisRefine.PinnedArithmetic.CirclePower2771880
#print axioms AspisRefine.PinnedArithmetic.CirclePower2771880
#check @AspisRefine.PinnedArithmetic.CirclePower5543760
#print axioms AspisRefine.PinnedArithmetic.CirclePower5543760
#check @AspisRefine.PinnedArithmetic.CirclePower11087520
#print axioms AspisRefine.PinnedArithmetic.CirclePower11087520
#check @AspisRefine.PinnedArithmetic.CirclePower22175040
#print axioms AspisRefine.PinnedArithmetic.CirclePower22175040
#check @AspisRefine.PinnedArithmetic.CirclePower44350080
#print axioms AspisRefine.PinnedArithmetic.CirclePower44350080
#check @AspisRefine.PinnedArithmetic.CirclePower88700160
#print axioms AspisRefine.PinnedArithmetic.CirclePower88700160
#check @AspisRefine.PinnedArithmetic.CirclePower177400320
#print axioms AspisRefine.PinnedArithmetic.CirclePower177400320
#check @AspisRefine.PinnedArithmetic.CirclePower354800640
#print axioms AspisRefine.PinnedArithmetic.CirclePower354800640
#check @AspisRefine.PinnedArithmetic.CirclePower709601280
#print axioms AspisRefine.PinnedArithmetic.CirclePower709601280
#check @AspisRefine.PinnedArithmetic.CirclePower345460736
#print axioms AspisRefine.PinnedArithmetic.CirclePower345460736
#check @AspisRefine.PinnedArithmetic.SecondGeometry06X0
#print axioms AspisRefine.PinnedArithmetic.SecondGeometry06X0
#check @AspisRefine.PinnedArithmetic.SecondGeometry06X1
#print axioms AspisRefine.PinnedArithmetic.SecondGeometry06X1
#check @AspisRefine.PinnedArithmetic.SecondGeometry06X2
#print axioms AspisRefine.PinnedArithmetic.SecondGeometry06X2
#check @AspisRefine.PinnedArithmetic.CirclePower352
#print axioms AspisRefine.PinnedArithmetic.CirclePower352
#check @AspisRefine.PinnedArithmetic.CirclePower704
#print axioms AspisRefine.PinnedArithmetic.CirclePower704
#check @AspisRefine.PinnedArithmetic.CirclePower705
#print axioms AspisRefine.PinnedArithmetic.CirclePower705
#check @AspisRefine.PinnedArithmetic.CirclePower1410
#print axioms AspisRefine.PinnedArithmetic.CirclePower1410
#check @AspisRefine.PinnedArithmetic.CirclePower1411
#print axioms AspisRefine.PinnedArithmetic.CirclePower1411
#check @AspisRefine.PinnedArithmetic.CirclePower2822
#print axioms AspisRefine.PinnedArithmetic.CirclePower2822
#check @AspisRefine.PinnedArithmetic.CirclePower5644
#print axioms AspisRefine.PinnedArithmetic.CirclePower5644
#check @AspisRefine.PinnedArithmetic.CirclePower11288
#print axioms AspisRefine.PinnedArithmetic.CirclePower11288
#check @AspisRefine.PinnedArithmetic.CirclePower22576
#print axioms AspisRefine.PinnedArithmetic.CirclePower22576
#check @AspisRefine.PinnedArithmetic.CirclePower22577
#print axioms AspisRefine.PinnedArithmetic.CirclePower22577
#check @AspisRefine.PinnedArithmetic.CirclePower45154
#print axioms AspisRefine.PinnedArithmetic.CirclePower45154
#check @AspisRefine.PinnedArithmetic.CirclePower45155
#print axioms AspisRefine.PinnedArithmetic.CirclePower45155
#check @AspisRefine.PinnedArithmetic.CirclePower90310
#print axioms AspisRefine.PinnedArithmetic.CirclePower90310
#check @AspisRefine.PinnedArithmetic.CirclePower180620
#print axioms AspisRefine.PinnedArithmetic.CirclePower180620
#check @AspisRefine.PinnedArithmetic.CirclePower180621
#print axioms AspisRefine.PinnedArithmetic.CirclePower180621
#check @AspisRefine.PinnedArithmetic.CirclePower361242
#print axioms AspisRefine.PinnedArithmetic.CirclePower361242
#check @AspisRefine.PinnedArithmetic.CirclePower722484
#print axioms AspisRefine.PinnedArithmetic.CirclePower722484
#check @AspisRefine.PinnedArithmetic.CirclePower1444968
#print axioms AspisRefine.PinnedArithmetic.CirclePower1444968
#check @AspisRefine.PinnedArithmetic.CirclePower2889936
#print axioms AspisRefine.PinnedArithmetic.CirclePower2889936
#check @AspisRefine.PinnedArithmetic.CirclePower5779872
#print axioms AspisRefine.PinnedArithmetic.CirclePower5779872
#check @AspisRefine.PinnedArithmetic.CirclePower11559744
#print axioms AspisRefine.PinnedArithmetic.CirclePower11559744
#check @AspisRefine.PinnedArithmetic.CirclePower23119488
#print axioms AspisRefine.PinnedArithmetic.CirclePower23119488
#check @AspisRefine.PinnedArithmetic.CirclePower46238976
#print axioms AspisRefine.PinnedArithmetic.CirclePower46238976
#check @AspisRefine.PinnedArithmetic.CirclePower92477952
#print axioms AspisRefine.PinnedArithmetic.CirclePower92477952
#check @AspisRefine.PinnedArithmetic.CirclePower184955904
#print axioms AspisRefine.PinnedArithmetic.CirclePower184955904
#check @AspisRefine.PinnedArithmetic.CirclePower369911808
#print axioms AspisRefine.PinnedArithmetic.CirclePower369911808
#check @AspisRefine.PinnedArithmetic.CirclePower216
#print axioms AspisRefine.PinnedArithmetic.CirclePower216
#check @AspisRefine.PinnedArithmetic.CirclePower432
#print axioms AspisRefine.PinnedArithmetic.CirclePower432
#check @AspisRefine.PinnedArithmetic.CirclePower864
#print axioms AspisRefine.PinnedArithmetic.CirclePower864
#check @AspisRefine.PinnedArithmetic.CirclePower1728
#print axioms AspisRefine.PinnedArithmetic.CirclePower1728
#check @AspisRefine.PinnedArithmetic.CirclePower1729
#print axioms AspisRefine.PinnedArithmetic.CirclePower1729
#check @AspisRefine.PinnedArithmetic.CirclePower3458
#print axioms AspisRefine.PinnedArithmetic.CirclePower3458
#check @AspisRefine.PinnedArithmetic.CirclePower3459
#print axioms AspisRefine.PinnedArithmetic.CirclePower3459
#check @AspisRefine.PinnedArithmetic.CirclePower6918
#print axioms AspisRefine.PinnedArithmetic.CirclePower6918
#check @AspisRefine.PinnedArithmetic.CirclePower13836
#print axioms AspisRefine.PinnedArithmetic.CirclePower13836
#check @AspisRefine.PinnedArithmetic.CirclePower27672
#print axioms AspisRefine.PinnedArithmetic.CirclePower27672
#check @AspisRefine.PinnedArithmetic.CirclePower55344
#print axioms AspisRefine.PinnedArithmetic.CirclePower55344
#check @AspisRefine.PinnedArithmetic.CirclePower55345
#print axioms AspisRefine.PinnedArithmetic.CirclePower55345
#check @AspisRefine.PinnedArithmetic.CirclePower110690
#print axioms AspisRefine.PinnedArithmetic.CirclePower110690
#check @AspisRefine.PinnedArithmetic.CirclePower110691
#print axioms AspisRefine.PinnedArithmetic.CirclePower110691
#check @AspisRefine.PinnedArithmetic.CirclePower221382
#print axioms AspisRefine.PinnedArithmetic.CirclePower221382
#check @AspisRefine.PinnedArithmetic.CirclePower442764
#print axioms AspisRefine.PinnedArithmetic.CirclePower442764
#check @AspisRefine.PinnedArithmetic.CirclePower442765
#print axioms AspisRefine.PinnedArithmetic.CirclePower442765
#check @AspisRefine.PinnedArithmetic.CirclePower885530
#print axioms AspisRefine.PinnedArithmetic.CirclePower885530
#check @AspisRefine.PinnedArithmetic.CirclePower1771060
#print axioms AspisRefine.PinnedArithmetic.CirclePower1771060
#check @AspisRefine.PinnedArithmetic.CirclePower3542120
#print axioms AspisRefine.PinnedArithmetic.CirclePower3542120
#check @AspisRefine.PinnedArithmetic.CirclePower7084240
#print axioms AspisRefine.PinnedArithmetic.CirclePower7084240
#check @AspisRefine.PinnedArithmetic.CirclePower14168480
#print axioms AspisRefine.PinnedArithmetic.CirclePower14168480
#check @AspisRefine.PinnedArithmetic.CirclePower28336960
#print axioms AspisRefine.PinnedArithmetic.CirclePower28336960
#check @AspisRefine.PinnedArithmetic.CirclePower56673920
#print axioms AspisRefine.PinnedArithmetic.CirclePower56673920
#check @AspisRefine.PinnedArithmetic.CirclePower113347840
#print axioms AspisRefine.PinnedArithmetic.CirclePower113347840
#check @AspisRefine.PinnedArithmetic.CirclePower226695680
#print axioms AspisRefine.PinnedArithmetic.CirclePower226695680
#check @AspisRefine.PinnedArithmetic.CirclePower453391360
#print axioms AspisRefine.PinnedArithmetic.CirclePower453391360
#check @AspisRefine.PinnedArithmetic.CirclePower906782720
#print axioms AspisRefine.PinnedArithmetic.CirclePower906782720
#check @AspisRefine.PinnedArithmetic.CirclePower739823616
#print axioms AspisRefine.PinnedArithmetic.CirclePower739823616
#check @AspisRefine.PinnedArithmetic.SecondGeometry07X0
#print axioms AspisRefine.PinnedArithmetic.SecondGeometry07X0
#check @AspisRefine.PinnedArithmetic.SecondGeometry07X1
#print axioms AspisRefine.PinnedArithmetic.SecondGeometry07X1
#check @AspisRefine.PinnedArithmetic.SecondGeometry07X2
#print axioms AspisRefine.PinnedArithmetic.SecondGeometry07X2
#check @AspisRefine.PinnedArithmetic.CirclePower91
#print axioms AspisRefine.PinnedArithmetic.CirclePower91
#check @AspisRefine.PinnedArithmetic.CirclePower182
#print axioms AspisRefine.PinnedArithmetic.CirclePower182
#check @AspisRefine.PinnedArithmetic.CirclePower183
#print axioms AspisRefine.PinnedArithmetic.CirclePower183
#check @AspisRefine.PinnedArithmetic.CirclePower366
#print axioms AspisRefine.PinnedArithmetic.CirclePower366
#check @AspisRefine.PinnedArithmetic.CirclePower732
#print axioms AspisRefine.PinnedArithmetic.CirclePower732
#check @AspisRefine.PinnedArithmetic.CirclePower733
#print axioms AspisRefine.PinnedArithmetic.CirclePower733
#check @AspisRefine.PinnedArithmetic.CirclePower1466
#print axioms AspisRefine.PinnedArithmetic.CirclePower1466
#check @AspisRefine.PinnedArithmetic.CirclePower1467
#print axioms AspisRefine.PinnedArithmetic.CirclePower1467
#check @AspisRefine.PinnedArithmetic.CirclePower2934
#print axioms AspisRefine.PinnedArithmetic.CirclePower2934
#check @AspisRefine.PinnedArithmetic.CirclePower5868
#print axioms AspisRefine.PinnedArithmetic.CirclePower5868
#check @AspisRefine.PinnedArithmetic.CirclePower11736
#print axioms AspisRefine.PinnedArithmetic.CirclePower11736
#check @AspisRefine.PinnedArithmetic.CirclePower11737
#print axioms AspisRefine.PinnedArithmetic.CirclePower11737
#check @AspisRefine.PinnedArithmetic.CirclePower23474
#print axioms AspisRefine.PinnedArithmetic.CirclePower23474
#check @AspisRefine.PinnedArithmetic.CirclePower23475
#print axioms AspisRefine.PinnedArithmetic.CirclePower23475
#check @AspisRefine.PinnedArithmetic.CirclePower46950
#print axioms AspisRefine.PinnedArithmetic.CirclePower46950
#check @AspisRefine.PinnedArithmetic.CirclePower46951
#print axioms AspisRefine.PinnedArithmetic.CirclePower46951
#check @AspisRefine.PinnedArithmetic.CirclePower93902
#print axioms AspisRefine.PinnedArithmetic.CirclePower93902
#check @AspisRefine.PinnedArithmetic.CirclePower187804
#print axioms AspisRefine.PinnedArithmetic.CirclePower187804
#check @AspisRefine.PinnedArithmetic.CirclePower187805
#print axioms AspisRefine.PinnedArithmetic.CirclePower187805
#check @AspisRefine.PinnedArithmetic.CirclePower375610
#print axioms AspisRefine.PinnedArithmetic.CirclePower375610
#check @AspisRefine.PinnedArithmetic.CirclePower751220
#print axioms AspisRefine.PinnedArithmetic.CirclePower751220
#check @AspisRefine.PinnedArithmetic.CirclePower1502440
#print axioms AspisRefine.PinnedArithmetic.CirclePower1502440
#check @AspisRefine.PinnedArithmetic.CirclePower3004880
#print axioms AspisRefine.PinnedArithmetic.CirclePower3004880
#check @AspisRefine.PinnedArithmetic.CirclePower6009760
#print axioms AspisRefine.PinnedArithmetic.CirclePower6009760
#check @AspisRefine.PinnedArithmetic.CirclePower12019520
#print axioms AspisRefine.PinnedArithmetic.CirclePower12019520
#check @AspisRefine.PinnedArithmetic.CirclePower24039040
#print axioms AspisRefine.PinnedArithmetic.CirclePower24039040
#check @AspisRefine.PinnedArithmetic.CirclePower48078080
#print axioms AspisRefine.PinnedArithmetic.CirclePower48078080
#check @AspisRefine.PinnedArithmetic.CirclePower96156160
#print axioms AspisRefine.PinnedArithmetic.CirclePower96156160
#check @AspisRefine.PinnedArithmetic.CirclePower192312320
#print axioms AspisRefine.PinnedArithmetic.CirclePower192312320
#check @AspisRefine.PinnedArithmetic.CirclePower384624640
#print axioms AspisRefine.PinnedArithmetic.CirclePower384624640
#check @AspisRefine.PinnedArithmetic.CirclePower219
#print axioms AspisRefine.PinnedArithmetic.CirclePower219
#check @AspisRefine.PinnedArithmetic.CirclePower438
#print axioms AspisRefine.PinnedArithmetic.CirclePower438
#check @AspisRefine.PinnedArithmetic.CirclePower439
#print axioms AspisRefine.PinnedArithmetic.CirclePower439
#check @AspisRefine.PinnedArithmetic.CirclePower878
#print axioms AspisRefine.PinnedArithmetic.CirclePower878
#check @AspisRefine.PinnedArithmetic.CirclePower1756
#print axioms AspisRefine.PinnedArithmetic.CirclePower1756
#check @AspisRefine.PinnedArithmetic.CirclePower1757
#print axioms AspisRefine.PinnedArithmetic.CirclePower1757
#check @AspisRefine.PinnedArithmetic.CirclePower3514
#print axioms AspisRefine.PinnedArithmetic.CirclePower3514
#check @AspisRefine.PinnedArithmetic.CirclePower3515
#print axioms AspisRefine.PinnedArithmetic.CirclePower3515
#check @AspisRefine.PinnedArithmetic.CirclePower7030
#print axioms AspisRefine.PinnedArithmetic.CirclePower7030
#check @AspisRefine.PinnedArithmetic.CirclePower14060
#print axioms AspisRefine.PinnedArithmetic.CirclePower14060
#check @AspisRefine.PinnedArithmetic.CirclePower28120
#print axioms AspisRefine.PinnedArithmetic.CirclePower28120
#check @AspisRefine.PinnedArithmetic.CirclePower28121
#print axioms AspisRefine.PinnedArithmetic.CirclePower28121
#check @AspisRefine.PinnedArithmetic.CirclePower56242
#print axioms AspisRefine.PinnedArithmetic.CirclePower56242
#check @AspisRefine.PinnedArithmetic.CirclePower56243
#print axioms AspisRefine.PinnedArithmetic.CirclePower56243
#check @AspisRefine.PinnedArithmetic.CirclePower112486
#print axioms AspisRefine.PinnedArithmetic.CirclePower112486
#check @AspisRefine.PinnedArithmetic.CirclePower112487
#print axioms AspisRefine.PinnedArithmetic.CirclePower112487
#check @AspisRefine.PinnedArithmetic.CirclePower224974
#print axioms AspisRefine.PinnedArithmetic.CirclePower224974
#check @AspisRefine.PinnedArithmetic.CirclePower449948
#print axioms AspisRefine.PinnedArithmetic.CirclePower449948
#check @AspisRefine.PinnedArithmetic.CirclePower449949
#print axioms AspisRefine.PinnedArithmetic.CirclePower449949
#check @AspisRefine.PinnedArithmetic.CirclePower899898
#print axioms AspisRefine.PinnedArithmetic.CirclePower899898
#check @AspisRefine.PinnedArithmetic.CirclePower1799796
#print axioms AspisRefine.PinnedArithmetic.CirclePower1799796
#check @AspisRefine.PinnedArithmetic.CirclePower3599592
#print axioms AspisRefine.PinnedArithmetic.CirclePower3599592
#check @AspisRefine.PinnedArithmetic.CirclePower7199184
#print axioms AspisRefine.PinnedArithmetic.CirclePower7199184
#check @AspisRefine.PinnedArithmetic.CirclePower14398368
#print axioms AspisRefine.PinnedArithmetic.CirclePower14398368
#check @AspisRefine.PinnedArithmetic.CirclePower28796736
#print axioms AspisRefine.PinnedArithmetic.CirclePower28796736
#check @AspisRefine.PinnedArithmetic.CirclePower57593472
#print axioms AspisRefine.PinnedArithmetic.CirclePower57593472
#check @AspisRefine.PinnedArithmetic.CirclePower115186944
#print axioms AspisRefine.PinnedArithmetic.CirclePower115186944
#check @AspisRefine.PinnedArithmetic.CirclePower230373888
#print axioms AspisRefine.PinnedArithmetic.CirclePower230373888
#check @AspisRefine.PinnedArithmetic.CirclePower460747776
#print axioms AspisRefine.PinnedArithmetic.CirclePower460747776
#check @AspisRefine.PinnedArithmetic.CirclePower921495552
#print axioms AspisRefine.PinnedArithmetic.CirclePower921495552
#check @AspisRefine.PinnedArithmetic.CirclePower769249280
#print axioms AspisRefine.PinnedArithmetic.CirclePower769249280
#check @AspisRefine.PinnedArithmetic.SecondGeometry08X0
#print axioms AspisRefine.PinnedArithmetic.SecondGeometry08X0
#check @AspisRefine.PinnedArithmetic.SecondGeometry08X1
#print axioms AspisRefine.PinnedArithmetic.SecondGeometry08X1
#check @AspisRefine.PinnedArithmetic.SecondGeometry08X2
#print axioms AspisRefine.PinnedArithmetic.SecondGeometry08X2
#check @AspisRefine.PinnedArithmetic.CirclePower28
#print axioms AspisRefine.PinnedArithmetic.CirclePower28
#check @AspisRefine.PinnedArithmetic.CirclePower29
#print axioms AspisRefine.PinnedArithmetic.CirclePower29
#check @AspisRefine.PinnedArithmetic.CirclePower58
#print axioms AspisRefine.PinnedArithmetic.CirclePower58
#check @AspisRefine.PinnedArithmetic.CirclePower116
#print axioms AspisRefine.PinnedArithmetic.CirclePower116
#check @AspisRefine.PinnedArithmetic.CirclePower117
#print axioms AspisRefine.PinnedArithmetic.CirclePower117
#check @AspisRefine.PinnedArithmetic.CirclePower234
#print axioms AspisRefine.PinnedArithmetic.CirclePower234
#check @AspisRefine.PinnedArithmetic.CirclePower235
#print axioms AspisRefine.PinnedArithmetic.CirclePower235
#check @AspisRefine.PinnedArithmetic.CirclePower470
#print axioms AspisRefine.PinnedArithmetic.CirclePower470
#check @AspisRefine.PinnedArithmetic.CirclePower940
#print axioms AspisRefine.PinnedArithmetic.CirclePower940
#check @AspisRefine.PinnedArithmetic.CirclePower941
#print axioms AspisRefine.PinnedArithmetic.CirclePower941
#check @AspisRefine.PinnedArithmetic.CirclePower1882
#print axioms AspisRefine.PinnedArithmetic.CirclePower1882
#check @AspisRefine.PinnedArithmetic.CirclePower1883
#print axioms AspisRefine.PinnedArithmetic.CirclePower1883
#check @AspisRefine.PinnedArithmetic.CirclePower3766
#print axioms AspisRefine.PinnedArithmetic.CirclePower3766
#check @AspisRefine.PinnedArithmetic.CirclePower3767
#print axioms AspisRefine.PinnedArithmetic.CirclePower3767
#check @AspisRefine.PinnedArithmetic.CirclePower7534
#print axioms AspisRefine.PinnedArithmetic.CirclePower7534
#check @AspisRefine.PinnedArithmetic.CirclePower7535
#print axioms AspisRefine.PinnedArithmetic.CirclePower7535
#check @AspisRefine.PinnedArithmetic.CirclePower15070
#print axioms AspisRefine.PinnedArithmetic.CirclePower15070
#check @AspisRefine.PinnedArithmetic.CirclePower30140
#print axioms AspisRefine.PinnedArithmetic.CirclePower30140
#check @AspisRefine.PinnedArithmetic.CirclePower30141
#print axioms AspisRefine.PinnedArithmetic.CirclePower30141
#check @AspisRefine.PinnedArithmetic.CirclePower60282
#print axioms AspisRefine.PinnedArithmetic.CirclePower60282
#check @AspisRefine.PinnedArithmetic.CirclePower120564
#print axioms AspisRefine.PinnedArithmetic.CirclePower120564
#check @AspisRefine.PinnedArithmetic.CirclePower241128
#print axioms AspisRefine.PinnedArithmetic.CirclePower241128
#check @AspisRefine.PinnedArithmetic.CirclePower482256
#print axioms AspisRefine.PinnedArithmetic.CirclePower482256
#check @AspisRefine.PinnedArithmetic.CirclePower964512
#print axioms AspisRefine.PinnedArithmetic.CirclePower964512
#check @AspisRefine.PinnedArithmetic.CirclePower1929024
#print axioms AspisRefine.PinnedArithmetic.CirclePower1929024
#check @AspisRefine.PinnedArithmetic.CirclePower3858048
#print axioms AspisRefine.PinnedArithmetic.CirclePower3858048
#check @AspisRefine.PinnedArithmetic.CirclePower7716096
#print axioms AspisRefine.PinnedArithmetic.CirclePower7716096
#check @AspisRefine.PinnedArithmetic.CirclePower15432192
#print axioms AspisRefine.PinnedArithmetic.CirclePower15432192
#check @AspisRefine.PinnedArithmetic.CirclePower30864384
#print axioms AspisRefine.PinnedArithmetic.CirclePower30864384
#check @AspisRefine.PinnedArithmetic.CirclePower61728768
#print axioms AspisRefine.PinnedArithmetic.CirclePower61728768
#check @AspisRefine.PinnedArithmetic.CirclePower16
#print axioms AspisRefine.PinnedArithmetic.CirclePower16
#check @AspisRefine.PinnedArithmetic.CirclePower17
#print axioms AspisRefine.PinnedArithmetic.CirclePower17
#check @AspisRefine.PinnedArithmetic.CirclePower34
#print axioms AspisRefine.PinnedArithmetic.CirclePower34
#check @AspisRefine.PinnedArithmetic.CirclePower35
#print axioms AspisRefine.PinnedArithmetic.CirclePower35
#check @AspisRefine.PinnedArithmetic.CirclePower70
#print axioms AspisRefine.PinnedArithmetic.CirclePower70
#check @AspisRefine.PinnedArithmetic.CirclePower71
#print axioms AspisRefine.PinnedArithmetic.CirclePower71
#check @AspisRefine.PinnedArithmetic.CirclePower142
#print axioms AspisRefine.PinnedArithmetic.CirclePower142
#check @AspisRefine.PinnedArithmetic.CirclePower284
#print axioms AspisRefine.PinnedArithmetic.CirclePower284
#check @AspisRefine.PinnedArithmetic.CirclePower285
#print axioms AspisRefine.PinnedArithmetic.CirclePower285
#check @AspisRefine.PinnedArithmetic.CirclePower570
#print axioms AspisRefine.PinnedArithmetic.CirclePower570
#check @AspisRefine.PinnedArithmetic.CirclePower1140
#print axioms AspisRefine.PinnedArithmetic.CirclePower1140
#check @AspisRefine.PinnedArithmetic.CirclePower1141
#print axioms AspisRefine.PinnedArithmetic.CirclePower1141
#check @AspisRefine.PinnedArithmetic.CirclePower2282
#print axioms AspisRefine.PinnedArithmetic.CirclePower2282
#check @AspisRefine.PinnedArithmetic.CirclePower2283
#print axioms AspisRefine.PinnedArithmetic.CirclePower2283
#check @AspisRefine.PinnedArithmetic.CirclePower4566
#print axioms AspisRefine.PinnedArithmetic.CirclePower4566
#check @AspisRefine.PinnedArithmetic.CirclePower9132
#print axioms AspisRefine.PinnedArithmetic.CirclePower9132
#check @AspisRefine.PinnedArithmetic.CirclePower9133
#print axioms AspisRefine.PinnedArithmetic.CirclePower9133
#check @AspisRefine.PinnedArithmetic.CirclePower18266
#print axioms AspisRefine.PinnedArithmetic.CirclePower18266
#check @AspisRefine.PinnedArithmetic.CirclePower18267
#print axioms AspisRefine.PinnedArithmetic.CirclePower18267
#check @AspisRefine.PinnedArithmetic.CirclePower36534
#print axioms AspisRefine.PinnedArithmetic.CirclePower36534
#check @AspisRefine.PinnedArithmetic.CirclePower36535
#print axioms AspisRefine.PinnedArithmetic.CirclePower36535
#check @AspisRefine.PinnedArithmetic.CirclePower73070
#print axioms AspisRefine.PinnedArithmetic.CirclePower73070
#check @AspisRefine.PinnedArithmetic.CirclePower73071
#print axioms AspisRefine.PinnedArithmetic.CirclePower73071
#check @AspisRefine.PinnedArithmetic.CirclePower146142
#print axioms AspisRefine.PinnedArithmetic.CirclePower146142
#check @AspisRefine.PinnedArithmetic.CirclePower292284
#print axioms AspisRefine.PinnedArithmetic.CirclePower292284
#check @AspisRefine.PinnedArithmetic.CirclePower292285
#print axioms AspisRefine.PinnedArithmetic.CirclePower292285
#check @AspisRefine.PinnedArithmetic.CirclePower584570
#print axioms AspisRefine.PinnedArithmetic.CirclePower584570
#check @AspisRefine.PinnedArithmetic.CirclePower1169140
#print axioms AspisRefine.PinnedArithmetic.CirclePower1169140
#check @AspisRefine.PinnedArithmetic.CirclePower2338280
#print axioms AspisRefine.PinnedArithmetic.CirclePower2338280
#check @AspisRefine.PinnedArithmetic.CirclePower4676560
#print axioms AspisRefine.PinnedArithmetic.CirclePower4676560
#check @AspisRefine.PinnedArithmetic.CirclePower9353120
#print axioms AspisRefine.PinnedArithmetic.CirclePower9353120
#check @AspisRefine.PinnedArithmetic.CirclePower18706240
#print axioms AspisRefine.PinnedArithmetic.CirclePower18706240
#check @AspisRefine.PinnedArithmetic.CirclePower37412480
#print axioms AspisRefine.PinnedArithmetic.CirclePower37412480
#check @AspisRefine.PinnedArithmetic.CirclePower74824960
#print axioms AspisRefine.PinnedArithmetic.CirclePower74824960
#check @AspisRefine.PinnedArithmetic.CirclePower149649920
#print axioms AspisRefine.PinnedArithmetic.CirclePower149649920
#check @AspisRefine.PinnedArithmetic.CirclePower299299840
#print axioms AspisRefine.PinnedArithmetic.CirclePower299299840
#check @AspisRefine.PinnedArithmetic.CirclePower598599680
#print axioms AspisRefine.PinnedArithmetic.CirclePower598599680
#check @AspisRefine.PinnedArithmetic.CirclePower123457536
#print axioms AspisRefine.PinnedArithmetic.CirclePower123457536
#check @AspisRefine.PinnedArithmetic.SecondGeometry09X0
#print axioms AspisRefine.PinnedArithmetic.SecondGeometry09X0
#check @AspisRefine.PinnedArithmetic.SecondGeometry09X1
#print axioms AspisRefine.PinnedArithmetic.SecondGeometry09X1
#check @AspisRefine.PinnedArithmetic.SecondGeometry09X2
#print axioms AspisRefine.PinnedArithmetic.SecondGeometry09X2
#check @AspisRefine.PinnedArithmetic.CirclePower19
#print axioms AspisRefine.PinnedArithmetic.CirclePower19
#check @AspisRefine.PinnedArithmetic.CirclePower38
#print axioms AspisRefine.PinnedArithmetic.CirclePower38
#check @AspisRefine.PinnedArithmetic.CirclePower39
#print axioms AspisRefine.PinnedArithmetic.CirclePower39
#check @AspisRefine.PinnedArithmetic.CirclePower78
#print axioms AspisRefine.PinnedArithmetic.CirclePower78
#check @AspisRefine.PinnedArithmetic.CirclePower156
#print axioms AspisRefine.PinnedArithmetic.CirclePower156
#check @AspisRefine.PinnedArithmetic.CirclePower312
#print axioms AspisRefine.PinnedArithmetic.CirclePower312
#check @AspisRefine.PinnedArithmetic.CirclePower624
#print axioms AspisRefine.PinnedArithmetic.CirclePower624
#check @AspisRefine.PinnedArithmetic.CirclePower1248
#print axioms AspisRefine.PinnedArithmetic.CirclePower1248
#check @AspisRefine.PinnedArithmetic.CirclePower2496
#print axioms AspisRefine.PinnedArithmetic.CirclePower2496
#check @AspisRefine.PinnedArithmetic.CirclePower4992
#print axioms AspisRefine.PinnedArithmetic.CirclePower4992
#check @AspisRefine.PinnedArithmetic.CirclePower9984
#print axioms AspisRefine.PinnedArithmetic.CirclePower9984
#check @AspisRefine.PinnedArithmetic.CirclePower9985
#print axioms AspisRefine.PinnedArithmetic.CirclePower9985
#check @AspisRefine.PinnedArithmetic.CirclePower19970
#print axioms AspisRefine.PinnedArithmetic.CirclePower19970
#check @AspisRefine.PinnedArithmetic.CirclePower39940
#print axioms AspisRefine.PinnedArithmetic.CirclePower39940
#check @AspisRefine.PinnedArithmetic.CirclePower79880
#print axioms AspisRefine.PinnedArithmetic.CirclePower79880
#check @AspisRefine.PinnedArithmetic.CirclePower159760
#print axioms AspisRefine.PinnedArithmetic.CirclePower159760
#check @AspisRefine.PinnedArithmetic.CirclePower319520
#print axioms AspisRefine.PinnedArithmetic.CirclePower319520
#check @AspisRefine.PinnedArithmetic.CirclePower639040
#print axioms AspisRefine.PinnedArithmetic.CirclePower639040
#check @AspisRefine.PinnedArithmetic.CirclePower1278080
#print axioms AspisRefine.PinnedArithmetic.CirclePower1278080
#check @AspisRefine.PinnedArithmetic.CirclePower2556160
#print axioms AspisRefine.PinnedArithmetic.CirclePower2556160
#check @AspisRefine.PinnedArithmetic.CirclePower5112320
#print axioms AspisRefine.PinnedArithmetic.CirclePower5112320
#check @AspisRefine.PinnedArithmetic.CirclePower10224640
#print axioms AspisRefine.PinnedArithmetic.CirclePower10224640
#check @AspisRefine.PinnedArithmetic.CirclePower20449280
#print axioms AspisRefine.PinnedArithmetic.CirclePower20449280
#check @AspisRefine.PinnedArithmetic.CirclePower32
#print axioms AspisRefine.PinnedArithmetic.CirclePower32
#check @AspisRefine.PinnedArithmetic.CirclePower33
#print axioms AspisRefine.PinnedArithmetic.CirclePower33
#check @AspisRefine.PinnedArithmetic.CirclePower66
#print axioms AspisRefine.PinnedArithmetic.CirclePower66
#check @AspisRefine.PinnedArithmetic.CirclePower132
#print axioms AspisRefine.PinnedArithmetic.CirclePower132
#check @AspisRefine.PinnedArithmetic.CirclePower264
#print axioms AspisRefine.PinnedArithmetic.CirclePower264
#check @AspisRefine.PinnedArithmetic.CirclePower265
#print axioms AspisRefine.PinnedArithmetic.CirclePower265
#check @AspisRefine.PinnedArithmetic.CirclePower530
#print axioms AspisRefine.PinnedArithmetic.CirclePower530
#check @AspisRefine.PinnedArithmetic.CirclePower531
#print axioms AspisRefine.PinnedArithmetic.CirclePower531
#check @AspisRefine.PinnedArithmetic.CirclePower1062
#print axioms AspisRefine.PinnedArithmetic.CirclePower1062
#check @AspisRefine.PinnedArithmetic.CirclePower1063
#print axioms AspisRefine.PinnedArithmetic.CirclePower1063
#check @AspisRefine.PinnedArithmetic.CirclePower2126
#print axioms AspisRefine.PinnedArithmetic.CirclePower2126
#check @AspisRefine.PinnedArithmetic.CirclePower4252
#print axioms AspisRefine.PinnedArithmetic.CirclePower4252
#check @AspisRefine.PinnedArithmetic.CirclePower8504
#print axioms AspisRefine.PinnedArithmetic.CirclePower8504
#check @AspisRefine.PinnedArithmetic.CirclePower17008
#print axioms AspisRefine.PinnedArithmetic.CirclePower17008
#check @AspisRefine.PinnedArithmetic.CirclePower34016
#print axioms AspisRefine.PinnedArithmetic.CirclePower34016
#check @AspisRefine.PinnedArithmetic.CirclePower68032
#print axioms AspisRefine.PinnedArithmetic.CirclePower68032
#check @AspisRefine.PinnedArithmetic.CirclePower136064
#print axioms AspisRefine.PinnedArithmetic.CirclePower136064
#check @AspisRefine.PinnedArithmetic.CirclePower272128
#print axioms AspisRefine.PinnedArithmetic.CirclePower272128
#check @AspisRefine.PinnedArithmetic.CirclePower272129
#print axioms AspisRefine.PinnedArithmetic.CirclePower272129
#check @AspisRefine.PinnedArithmetic.CirclePower544258
#print axioms AspisRefine.PinnedArithmetic.CirclePower544258
#check @AspisRefine.PinnedArithmetic.CirclePower1088516
#print axioms AspisRefine.PinnedArithmetic.CirclePower1088516
#check @AspisRefine.PinnedArithmetic.CirclePower2177032
#print axioms AspisRefine.PinnedArithmetic.CirclePower2177032
#check @AspisRefine.PinnedArithmetic.CirclePower4354064
#print axioms AspisRefine.PinnedArithmetic.CirclePower4354064
#check @AspisRefine.PinnedArithmetic.CirclePower8708128
#print axioms AspisRefine.PinnedArithmetic.CirclePower8708128
#check @AspisRefine.PinnedArithmetic.CirclePower17416256
#print axioms AspisRefine.PinnedArithmetic.CirclePower17416256
#check @AspisRefine.PinnedArithmetic.CirclePower34832512
#print axioms AspisRefine.PinnedArithmetic.CirclePower34832512
#check @AspisRefine.PinnedArithmetic.CirclePower69665024
#print axioms AspisRefine.PinnedArithmetic.CirclePower69665024
#check @AspisRefine.PinnedArithmetic.CirclePower139330048
#print axioms AspisRefine.PinnedArithmetic.CirclePower139330048
#check @AspisRefine.PinnedArithmetic.CirclePower278660096
#print axioms AspisRefine.PinnedArithmetic.CirclePower278660096
#check @AspisRefine.PinnedArithmetic.CirclePower557320192
#print axioms AspisRefine.PinnedArithmetic.CirclePower557320192
#check @AspisRefine.PinnedArithmetic.CirclePower40898560
#print axioms AspisRefine.PinnedArithmetic.CirclePower40898560
#check @AspisRefine.PinnedArithmetic.SecondGeometry10X0
#print axioms AspisRefine.PinnedArithmetic.SecondGeometry10X0
#check @AspisRefine.PinnedArithmetic.SecondGeometry10X1
#print axioms AspisRefine.PinnedArithmetic.SecondGeometry10X1
#check @AspisRefine.PinnedArithmetic.SecondGeometry10X2
#print axioms AspisRefine.PinnedArithmetic.SecondGeometry10X2
#check @AspisRefine.PinnedArithmetic.CirclePower124
#print axioms AspisRefine.PinnedArithmetic.CirclePower124
#check @AspisRefine.PinnedArithmetic.CirclePower248
#print axioms AspisRefine.PinnedArithmetic.CirclePower248
#check @AspisRefine.PinnedArithmetic.CirclePower249
#print axioms AspisRefine.PinnedArithmetic.CirclePower249
#check @AspisRefine.PinnedArithmetic.CirclePower498
#print axioms AspisRefine.PinnedArithmetic.CirclePower498
#check @AspisRefine.PinnedArithmetic.CirclePower499
#print axioms AspisRefine.PinnedArithmetic.CirclePower499
#check @AspisRefine.PinnedArithmetic.CirclePower998
#print axioms AspisRefine.PinnedArithmetic.CirclePower998
#check @AspisRefine.PinnedArithmetic.CirclePower1996
#print axioms AspisRefine.PinnedArithmetic.CirclePower1996
#check @AspisRefine.PinnedArithmetic.CirclePower1997
#print axioms AspisRefine.PinnedArithmetic.CirclePower1997
#check @AspisRefine.PinnedArithmetic.CirclePower3994
#print axioms AspisRefine.PinnedArithmetic.CirclePower3994
#check @AspisRefine.PinnedArithmetic.CirclePower3995
#print axioms AspisRefine.PinnedArithmetic.CirclePower3995
#check @AspisRefine.PinnedArithmetic.CirclePower7990
#print axioms AspisRefine.PinnedArithmetic.CirclePower7990
#check @AspisRefine.PinnedArithmetic.CirclePower7991
#print axioms AspisRefine.PinnedArithmetic.CirclePower7991
#check @AspisRefine.PinnedArithmetic.CirclePower15982
#print axioms AspisRefine.PinnedArithmetic.CirclePower15982
#check @AspisRefine.PinnedArithmetic.CirclePower15983
#print axioms AspisRefine.PinnedArithmetic.CirclePower15983
#check @AspisRefine.PinnedArithmetic.CirclePower31966
#print axioms AspisRefine.PinnedArithmetic.CirclePower31966
#check @AspisRefine.PinnedArithmetic.CirclePower63932
#print axioms AspisRefine.PinnedArithmetic.CirclePower63932
#check @AspisRefine.PinnedArithmetic.CirclePower127864
#print axioms AspisRefine.PinnedArithmetic.CirclePower127864
#check @AspisRefine.PinnedArithmetic.CirclePower127865
#print axioms AspisRefine.PinnedArithmetic.CirclePower127865
#check @AspisRefine.PinnedArithmetic.CirclePower255730
#print axioms AspisRefine.PinnedArithmetic.CirclePower255730
#check @AspisRefine.PinnedArithmetic.CirclePower511460
#print axioms AspisRefine.PinnedArithmetic.CirclePower511460
#check @AspisRefine.PinnedArithmetic.CirclePower1022920
#print axioms AspisRefine.PinnedArithmetic.CirclePower1022920
#check @AspisRefine.PinnedArithmetic.CirclePower2045840
#print axioms AspisRefine.PinnedArithmetic.CirclePower2045840
#check @AspisRefine.PinnedArithmetic.CirclePower4091680
#print axioms AspisRefine.PinnedArithmetic.CirclePower4091680
#check @AspisRefine.PinnedArithmetic.CirclePower8183360
#print axioms AspisRefine.PinnedArithmetic.CirclePower8183360
#check @AspisRefine.PinnedArithmetic.CirclePower16366720
#print axioms AspisRefine.PinnedArithmetic.CirclePower16366720
#check @AspisRefine.PinnedArithmetic.CirclePower32733440
#print axioms AspisRefine.PinnedArithmetic.CirclePower32733440
#check @AspisRefine.PinnedArithmetic.CirclePower65466880
#print axioms AspisRefine.PinnedArithmetic.CirclePower65466880
#check @AspisRefine.PinnedArithmetic.CirclePower130933760
#print axioms AspisRefine.PinnedArithmetic.CirclePower130933760
#check @AspisRefine.PinnedArithmetic.CirclePower261867520
#print axioms AspisRefine.PinnedArithmetic.CirclePower261867520
#check @AspisRefine.PinnedArithmetic.CirclePower23
#print axioms AspisRefine.PinnedArithmetic.CirclePower23
#check @AspisRefine.PinnedArithmetic.CirclePower46
#print axioms AspisRefine.PinnedArithmetic.CirclePower46
#check @AspisRefine.PinnedArithmetic.CirclePower47
#print axioms AspisRefine.PinnedArithmetic.CirclePower47
#check @AspisRefine.PinnedArithmetic.CirclePower94
#print axioms AspisRefine.PinnedArithmetic.CirclePower94
#check @AspisRefine.PinnedArithmetic.CirclePower95
#print axioms AspisRefine.PinnedArithmetic.CirclePower95
#check @AspisRefine.PinnedArithmetic.CirclePower190
#print axioms AspisRefine.PinnedArithmetic.CirclePower190
#check @AspisRefine.PinnedArithmetic.CirclePower380
#print axioms AspisRefine.PinnedArithmetic.CirclePower380
#check @AspisRefine.PinnedArithmetic.CirclePower760
#print axioms AspisRefine.PinnedArithmetic.CirclePower760
#check @AspisRefine.PinnedArithmetic.CirclePower761
#print axioms AspisRefine.PinnedArithmetic.CirclePower761
#check @AspisRefine.PinnedArithmetic.CirclePower1522
#print axioms AspisRefine.PinnedArithmetic.CirclePower1522
#check @AspisRefine.PinnedArithmetic.CirclePower1523
#print axioms AspisRefine.PinnedArithmetic.CirclePower1523
#check @AspisRefine.PinnedArithmetic.CirclePower3046
#print axioms AspisRefine.PinnedArithmetic.CirclePower3046
#check @AspisRefine.PinnedArithmetic.CirclePower6092
#print axioms AspisRefine.PinnedArithmetic.CirclePower6092
#check @AspisRefine.PinnedArithmetic.CirclePower6093
#print axioms AspisRefine.PinnedArithmetic.CirclePower6093
#check @AspisRefine.PinnedArithmetic.CirclePower12186
#print axioms AspisRefine.PinnedArithmetic.CirclePower12186
#check @AspisRefine.PinnedArithmetic.CirclePower12187
#print axioms AspisRefine.PinnedArithmetic.CirclePower12187
#check @AspisRefine.PinnedArithmetic.CirclePower24374
#print axioms AspisRefine.PinnedArithmetic.CirclePower24374
#check @AspisRefine.PinnedArithmetic.CirclePower24375
#print axioms AspisRefine.PinnedArithmetic.CirclePower24375
#check @AspisRefine.PinnedArithmetic.CirclePower48750
#print axioms AspisRefine.PinnedArithmetic.CirclePower48750
#check @AspisRefine.PinnedArithmetic.CirclePower48751
#print axioms AspisRefine.PinnedArithmetic.CirclePower48751
#check @AspisRefine.PinnedArithmetic.CirclePower97502
#print axioms AspisRefine.PinnedArithmetic.CirclePower97502
#check @AspisRefine.PinnedArithmetic.CirclePower195004
#print axioms AspisRefine.PinnedArithmetic.CirclePower195004
#check @AspisRefine.PinnedArithmetic.CirclePower390008
#print axioms AspisRefine.PinnedArithmetic.CirclePower390008
#check @AspisRefine.PinnedArithmetic.CirclePower390009
#print axioms AspisRefine.PinnedArithmetic.CirclePower390009
#check @AspisRefine.PinnedArithmetic.CirclePower780018
#print axioms AspisRefine.PinnedArithmetic.CirclePower780018
#check @AspisRefine.PinnedArithmetic.CirclePower1560036
#print axioms AspisRefine.PinnedArithmetic.CirclePower1560036
#check @AspisRefine.PinnedArithmetic.CirclePower3120072
#print axioms AspisRefine.PinnedArithmetic.CirclePower3120072
#check @AspisRefine.PinnedArithmetic.CirclePower6240144
#print axioms AspisRefine.PinnedArithmetic.CirclePower6240144
#check @AspisRefine.PinnedArithmetic.CirclePower12480288
#print axioms AspisRefine.PinnedArithmetic.CirclePower12480288
#check @AspisRefine.PinnedArithmetic.CirclePower24960576
#print axioms AspisRefine.PinnedArithmetic.CirclePower24960576
#check @AspisRefine.PinnedArithmetic.CirclePower49921152
#print axioms AspisRefine.PinnedArithmetic.CirclePower49921152
#check @AspisRefine.PinnedArithmetic.CirclePower99842304
#print axioms AspisRefine.PinnedArithmetic.CirclePower99842304
#check @AspisRefine.PinnedArithmetic.CirclePower199684608
#print axioms AspisRefine.PinnedArithmetic.CirclePower199684608
#check @AspisRefine.PinnedArithmetic.CirclePower399369216
#print axioms AspisRefine.PinnedArithmetic.CirclePower399369216
#check @AspisRefine.PinnedArithmetic.CirclePower798738432
#print axioms AspisRefine.PinnedArithmetic.CirclePower798738432
#check @AspisRefine.PinnedArithmetic.CirclePower523735040
#print axioms AspisRefine.PinnedArithmetic.CirclePower523735040
#check @AspisRefine.PinnedArithmetic.SecondGeometry11X0
#print axioms AspisRefine.PinnedArithmetic.SecondGeometry11X0
#check @AspisRefine.PinnedArithmetic.SecondGeometry11X1
#print axioms AspisRefine.PinnedArithmetic.SecondGeometry11X1
#check @AspisRefine.PinnedArithmetic.SecondGeometry11X2
#print axioms AspisRefine.PinnedArithmetic.SecondGeometry11X2
#check @AspisRefine.PinnedArithmetic.CirclePower364
#print axioms AspisRefine.PinnedArithmetic.CirclePower364
#check @AspisRefine.PinnedArithmetic.CirclePower365
#print axioms AspisRefine.PinnedArithmetic.CirclePower365
#check @AspisRefine.PinnedArithmetic.CirclePower730
#print axioms AspisRefine.PinnedArithmetic.CirclePower730
#check @AspisRefine.PinnedArithmetic.CirclePower1460
#print axioms AspisRefine.PinnedArithmetic.CirclePower1460
#check @AspisRefine.PinnedArithmetic.CirclePower1461
#print axioms AspisRefine.PinnedArithmetic.CirclePower1461
#check @AspisRefine.PinnedArithmetic.CirclePower2922
#print axioms AspisRefine.PinnedArithmetic.CirclePower2922
#check @AspisRefine.PinnedArithmetic.CirclePower2923
#print axioms AspisRefine.PinnedArithmetic.CirclePower2923
#check @AspisRefine.PinnedArithmetic.CirclePower5846
#print axioms AspisRefine.PinnedArithmetic.CirclePower5846
#check @AspisRefine.PinnedArithmetic.CirclePower11692
#print axioms AspisRefine.PinnedArithmetic.CirclePower11692
#check @AspisRefine.PinnedArithmetic.CirclePower11693
#print axioms AspisRefine.PinnedArithmetic.CirclePower11693
#check @AspisRefine.PinnedArithmetic.CirclePower23386
#print axioms AspisRefine.PinnedArithmetic.CirclePower23386
#check @AspisRefine.PinnedArithmetic.CirclePower46772
#print axioms AspisRefine.PinnedArithmetic.CirclePower46772
#check @AspisRefine.PinnedArithmetic.CirclePower93544
#print axioms AspisRefine.PinnedArithmetic.CirclePower93544
#check @AspisRefine.PinnedArithmetic.CirclePower187088
#print axioms AspisRefine.PinnedArithmetic.CirclePower187088
#check @AspisRefine.PinnedArithmetic.CirclePower374176
#print axioms AspisRefine.PinnedArithmetic.CirclePower374176
#check @AspisRefine.PinnedArithmetic.CirclePower748352
#print axioms AspisRefine.PinnedArithmetic.CirclePower748352
#check @AspisRefine.PinnedArithmetic.CirclePower1496704
#print axioms AspisRefine.PinnedArithmetic.CirclePower1496704
#check @AspisRefine.PinnedArithmetic.CirclePower2993408
#print axioms AspisRefine.PinnedArithmetic.CirclePower2993408
#check @AspisRefine.PinnedArithmetic.CirclePower5986816
#print axioms AspisRefine.PinnedArithmetic.CirclePower5986816
#check @AspisRefine.PinnedArithmetic.CirclePower11973632
#print axioms AspisRefine.PinnedArithmetic.CirclePower11973632
#check @AspisRefine.PinnedArithmetic.CirclePower23947264
#print axioms AspisRefine.PinnedArithmetic.CirclePower23947264
#check @AspisRefine.PinnedArithmetic.CirclePower133
#print axioms AspisRefine.PinnedArithmetic.CirclePower133
#check @AspisRefine.PinnedArithmetic.CirclePower266
#print axioms AspisRefine.PinnedArithmetic.CirclePower266
#check @AspisRefine.PinnedArithmetic.CirclePower267
#print axioms AspisRefine.PinnedArithmetic.CirclePower267
#check @AspisRefine.PinnedArithmetic.CirclePower534
#print axioms AspisRefine.PinnedArithmetic.CirclePower534
#check @AspisRefine.PinnedArithmetic.CirclePower1068
#print axioms AspisRefine.PinnedArithmetic.CirclePower1068
#check @AspisRefine.PinnedArithmetic.CirclePower1069
#print axioms AspisRefine.PinnedArithmetic.CirclePower1069
#check @AspisRefine.PinnedArithmetic.CirclePower2138
#print axioms AspisRefine.PinnedArithmetic.CirclePower2138
#check @AspisRefine.PinnedArithmetic.CirclePower2139
#print axioms AspisRefine.PinnedArithmetic.CirclePower2139
#check @AspisRefine.PinnedArithmetic.CirclePower4278
#print axioms AspisRefine.PinnedArithmetic.CirclePower4278
#check @AspisRefine.PinnedArithmetic.CirclePower8556
#print axioms AspisRefine.PinnedArithmetic.CirclePower8556
#check @AspisRefine.PinnedArithmetic.CirclePower8557
#print axioms AspisRefine.PinnedArithmetic.CirclePower8557
#check @AspisRefine.PinnedArithmetic.CirclePower17114
#print axioms AspisRefine.PinnedArithmetic.CirclePower17114
#check @AspisRefine.PinnedArithmetic.CirclePower34228
#print axioms AspisRefine.PinnedArithmetic.CirclePower34228
#check @AspisRefine.PinnedArithmetic.CirclePower34229
#print axioms AspisRefine.PinnedArithmetic.CirclePower34229
#check @AspisRefine.PinnedArithmetic.CirclePower68458
#print axioms AspisRefine.PinnedArithmetic.CirclePower68458
#check @AspisRefine.PinnedArithmetic.CirclePower68459
#print axioms AspisRefine.PinnedArithmetic.CirclePower68459
#check @AspisRefine.PinnedArithmetic.CirclePower136918
#print axioms AspisRefine.PinnedArithmetic.CirclePower136918
#check @AspisRefine.PinnedArithmetic.CirclePower273836
#print axioms AspisRefine.PinnedArithmetic.CirclePower273836
#check @AspisRefine.PinnedArithmetic.CirclePower273837
#print axioms AspisRefine.PinnedArithmetic.CirclePower273837
#check @AspisRefine.PinnedArithmetic.CirclePower547674
#print axioms AspisRefine.PinnedArithmetic.CirclePower547674
#check @AspisRefine.PinnedArithmetic.CirclePower1095348
#print axioms AspisRefine.PinnedArithmetic.CirclePower1095348
#check @AspisRefine.PinnedArithmetic.CirclePower2190696
#print axioms AspisRefine.PinnedArithmetic.CirclePower2190696
#check @AspisRefine.PinnedArithmetic.CirclePower4381392
#print axioms AspisRefine.PinnedArithmetic.CirclePower4381392
#check @AspisRefine.PinnedArithmetic.CirclePower8762784
#print axioms AspisRefine.PinnedArithmetic.CirclePower8762784
#check @AspisRefine.PinnedArithmetic.CirclePower17525568
#print axioms AspisRefine.PinnedArithmetic.CirclePower17525568
#check @AspisRefine.PinnedArithmetic.CirclePower35051136
#print axioms AspisRefine.PinnedArithmetic.CirclePower35051136
#check @AspisRefine.PinnedArithmetic.CirclePower70102272
#print axioms AspisRefine.PinnedArithmetic.CirclePower70102272
#check @AspisRefine.PinnedArithmetic.CirclePower140204544
#print axioms AspisRefine.PinnedArithmetic.CirclePower140204544
#check @AspisRefine.PinnedArithmetic.CirclePower280409088
#print axioms AspisRefine.PinnedArithmetic.CirclePower280409088
#check @AspisRefine.PinnedArithmetic.CirclePower560818176
#print axioms AspisRefine.PinnedArithmetic.CirclePower560818176
#check @AspisRefine.PinnedArithmetic.CirclePower47894528
#print axioms AspisRefine.PinnedArithmetic.CirclePower47894528
#check @AspisRefine.PinnedArithmetic.SecondGeometry12X0
#print axioms AspisRefine.PinnedArithmetic.SecondGeometry12X0
#check @AspisRefine.PinnedArithmetic.SecondGeometry12X1
#print axioms AspisRefine.PinnedArithmetic.SecondGeometry12X1
#check @AspisRefine.PinnedArithmetic.SecondGeometry12X2
#print axioms AspisRefine.PinnedArithmetic.SecondGeometry12X2
#check @AspisRefine.PinnedArithmetic.CirclePower535
#print axioms AspisRefine.PinnedArithmetic.CirclePower535
#check @AspisRefine.PinnedArithmetic.CirclePower1070
#print axioms AspisRefine.PinnedArithmetic.CirclePower1070
#check @AspisRefine.PinnedArithmetic.CirclePower2140
#print axioms AspisRefine.PinnedArithmetic.CirclePower2140
#check @AspisRefine.PinnedArithmetic.CirclePower4280
#print axioms AspisRefine.PinnedArithmetic.CirclePower4280
#check @AspisRefine.PinnedArithmetic.CirclePower4281
#print axioms AspisRefine.PinnedArithmetic.CirclePower4281
#check @AspisRefine.PinnedArithmetic.CirclePower8562
#print axioms AspisRefine.PinnedArithmetic.CirclePower8562
#check @AspisRefine.PinnedArithmetic.CirclePower17124
#print axioms AspisRefine.PinnedArithmetic.CirclePower17124
#check @AspisRefine.PinnedArithmetic.CirclePower17125
#print axioms AspisRefine.PinnedArithmetic.CirclePower17125
#check @AspisRefine.PinnedArithmetic.CirclePower34250
#print axioms AspisRefine.PinnedArithmetic.CirclePower34250
#check @AspisRefine.PinnedArithmetic.CirclePower34251
#print axioms AspisRefine.PinnedArithmetic.CirclePower34251
#check @AspisRefine.PinnedArithmetic.CirclePower68502
#print axioms AspisRefine.PinnedArithmetic.CirclePower68502
#check @AspisRefine.PinnedArithmetic.CirclePower137004
#print axioms AspisRefine.PinnedArithmetic.CirclePower137004
#check @AspisRefine.PinnedArithmetic.CirclePower137005
#print axioms AspisRefine.PinnedArithmetic.CirclePower137005
#check @AspisRefine.PinnedArithmetic.CirclePower274010
#print axioms AspisRefine.PinnedArithmetic.CirclePower274010
#check @AspisRefine.PinnedArithmetic.CirclePower548020
#print axioms AspisRefine.PinnedArithmetic.CirclePower548020
#check @AspisRefine.PinnedArithmetic.CirclePower1096040
#print axioms AspisRefine.PinnedArithmetic.CirclePower1096040
#check @AspisRefine.PinnedArithmetic.CirclePower2192080
#print axioms AspisRefine.PinnedArithmetic.CirclePower2192080
#check @AspisRefine.PinnedArithmetic.CirclePower4384160
#print axioms AspisRefine.PinnedArithmetic.CirclePower4384160
#check @AspisRefine.PinnedArithmetic.CirclePower8768320
#print axioms AspisRefine.PinnedArithmetic.CirclePower8768320
#check @AspisRefine.PinnedArithmetic.CirclePower17536640
#print axioms AspisRefine.PinnedArithmetic.CirclePower17536640
#check @AspisRefine.PinnedArithmetic.CirclePower35073280
#print axioms AspisRefine.PinnedArithmetic.CirclePower35073280
#check @AspisRefine.PinnedArithmetic.CirclePower70146560
#print axioms AspisRefine.PinnedArithmetic.CirclePower70146560
#check @AspisRefine.PinnedArithmetic.CirclePower140293120
#print axioms AspisRefine.PinnedArithmetic.CirclePower140293120
#check @AspisRefine.PinnedArithmetic.CirclePower280586240
#print axioms AspisRefine.PinnedArithmetic.CirclePower280586240
#check @AspisRefine.PinnedArithmetic.CirclePower96
#print axioms AspisRefine.PinnedArithmetic.CirclePower96
#check @AspisRefine.PinnedArithmetic.CirclePower97
#print axioms AspisRefine.PinnedArithmetic.CirclePower97
#check @AspisRefine.PinnedArithmetic.CirclePower194
#print axioms AspisRefine.PinnedArithmetic.CirclePower194
#check @AspisRefine.PinnedArithmetic.CirclePower388
#print axioms AspisRefine.PinnedArithmetic.CirclePower388
#check @AspisRefine.PinnedArithmetic.CirclePower389
#print axioms AspisRefine.PinnedArithmetic.CirclePower389
#check @AspisRefine.PinnedArithmetic.CirclePower778
#print axioms AspisRefine.PinnedArithmetic.CirclePower778
#check @AspisRefine.PinnedArithmetic.CirclePower779
#print axioms AspisRefine.PinnedArithmetic.CirclePower779
#check @AspisRefine.PinnedArithmetic.CirclePower1558
#print axioms AspisRefine.PinnedArithmetic.CirclePower1558
#check @AspisRefine.PinnedArithmetic.CirclePower1559
#print axioms AspisRefine.PinnedArithmetic.CirclePower1559
#check @AspisRefine.PinnedArithmetic.CirclePower3118
#print axioms AspisRefine.PinnedArithmetic.CirclePower3118
#check @AspisRefine.PinnedArithmetic.CirclePower6236
#print axioms AspisRefine.PinnedArithmetic.CirclePower6236
#check @AspisRefine.PinnedArithmetic.CirclePower12472
#print axioms AspisRefine.PinnedArithmetic.CirclePower12472
#check @AspisRefine.PinnedArithmetic.CirclePower12473
#print axioms AspisRefine.PinnedArithmetic.CirclePower12473
#check @AspisRefine.PinnedArithmetic.CirclePower24946
#print axioms AspisRefine.PinnedArithmetic.CirclePower24946
#check @AspisRefine.PinnedArithmetic.CirclePower49892
#print axioms AspisRefine.PinnedArithmetic.CirclePower49892
#check @AspisRefine.PinnedArithmetic.CirclePower49893
#print axioms AspisRefine.PinnedArithmetic.CirclePower49893
#check @AspisRefine.PinnedArithmetic.CirclePower99786
#print axioms AspisRefine.PinnedArithmetic.CirclePower99786
#check @AspisRefine.PinnedArithmetic.CirclePower99787
#print axioms AspisRefine.PinnedArithmetic.CirclePower99787
#check @AspisRefine.PinnedArithmetic.CirclePower199574
#print axioms AspisRefine.PinnedArithmetic.CirclePower199574
#check @AspisRefine.PinnedArithmetic.CirclePower399148
#print axioms AspisRefine.PinnedArithmetic.CirclePower399148
#check @AspisRefine.PinnedArithmetic.CirclePower399149
#print axioms AspisRefine.PinnedArithmetic.CirclePower399149
#check @AspisRefine.PinnedArithmetic.CirclePower798298
#print axioms AspisRefine.PinnedArithmetic.CirclePower798298
#check @AspisRefine.PinnedArithmetic.CirclePower1596596
#print axioms AspisRefine.PinnedArithmetic.CirclePower1596596
#check @AspisRefine.PinnedArithmetic.CirclePower3193192
#print axioms AspisRefine.PinnedArithmetic.CirclePower3193192
#check @AspisRefine.PinnedArithmetic.CirclePower6386384
#print axioms AspisRefine.PinnedArithmetic.CirclePower6386384
#check @AspisRefine.PinnedArithmetic.CirclePower12772768
#print axioms AspisRefine.PinnedArithmetic.CirclePower12772768
#check @AspisRefine.PinnedArithmetic.CirclePower25545536
#print axioms AspisRefine.PinnedArithmetic.CirclePower25545536
#check @AspisRefine.PinnedArithmetic.CirclePower51091072
#print axioms AspisRefine.PinnedArithmetic.CirclePower51091072
#check @AspisRefine.PinnedArithmetic.CirclePower102182144
#print axioms AspisRefine.PinnedArithmetic.CirclePower102182144
#check @AspisRefine.PinnedArithmetic.CirclePower204364288
#print axioms AspisRefine.PinnedArithmetic.CirclePower204364288
#check @AspisRefine.PinnedArithmetic.CirclePower408728576
#print axioms AspisRefine.PinnedArithmetic.CirclePower408728576
#check @AspisRefine.PinnedArithmetic.CirclePower817457152
#print axioms AspisRefine.PinnedArithmetic.CirclePower817457152
#check @AspisRefine.PinnedArithmetic.CirclePower561172480
#print axioms AspisRefine.PinnedArithmetic.CirclePower561172480
#check @AspisRefine.PinnedArithmetic.SecondGeometry13X0
#print axioms AspisRefine.PinnedArithmetic.SecondGeometry13X0
#check @AspisRefine.PinnedArithmetic.SecondGeometry13X1
#print axioms AspisRefine.PinnedArithmetic.SecondGeometry13X1
#check @AspisRefine.PinnedArithmetic.SecondGeometry13X2
#print axioms AspisRefine.PinnedArithmetic.SecondGeometry13X2
#check @AspisRefine.PinnedArithmetic.CirclePower60
#print axioms AspisRefine.PinnedArithmetic.CirclePower60
#check @AspisRefine.PinnedArithmetic.CirclePower120
#print axioms AspisRefine.PinnedArithmetic.CirclePower120
#check @AspisRefine.PinnedArithmetic.CirclePower240
#print axioms AspisRefine.PinnedArithmetic.CirclePower240
#check @AspisRefine.PinnedArithmetic.CirclePower241
#print axioms AspisRefine.PinnedArithmetic.CirclePower241
#check @AspisRefine.PinnedArithmetic.CirclePower482
#print axioms AspisRefine.PinnedArithmetic.CirclePower482
#check @AspisRefine.PinnedArithmetic.CirclePower964
#print axioms AspisRefine.PinnedArithmetic.CirclePower964
#check @AspisRefine.PinnedArithmetic.CirclePower965
#print axioms AspisRefine.PinnedArithmetic.CirclePower965
#check @AspisRefine.PinnedArithmetic.CirclePower1930
#print axioms AspisRefine.PinnedArithmetic.CirclePower1930
#check @AspisRefine.PinnedArithmetic.CirclePower1931
#print axioms AspisRefine.PinnedArithmetic.CirclePower1931
#check @AspisRefine.PinnedArithmetic.CirclePower3862
#print axioms AspisRefine.PinnedArithmetic.CirclePower3862
#check @AspisRefine.PinnedArithmetic.CirclePower7724
#print axioms AspisRefine.PinnedArithmetic.CirclePower7724
#check @AspisRefine.PinnedArithmetic.CirclePower7725
#print axioms AspisRefine.PinnedArithmetic.CirclePower7725
#check @AspisRefine.PinnedArithmetic.CirclePower15450
#print axioms AspisRefine.PinnedArithmetic.CirclePower15450
#check @AspisRefine.PinnedArithmetic.CirclePower30900
#print axioms AspisRefine.PinnedArithmetic.CirclePower30900
#check @AspisRefine.PinnedArithmetic.CirclePower61800
#print axioms AspisRefine.PinnedArithmetic.CirclePower61800
#check @AspisRefine.PinnedArithmetic.CirclePower123600
#print axioms AspisRefine.PinnedArithmetic.CirclePower123600
#check @AspisRefine.PinnedArithmetic.CirclePower247200
#print axioms AspisRefine.PinnedArithmetic.CirclePower247200
#check @AspisRefine.PinnedArithmetic.CirclePower494400
#print axioms AspisRefine.PinnedArithmetic.CirclePower494400
#check @AspisRefine.PinnedArithmetic.CirclePower988800
#print axioms AspisRefine.PinnedArithmetic.CirclePower988800
#check @AspisRefine.PinnedArithmetic.CirclePower1977600
#print axioms AspisRefine.PinnedArithmetic.CirclePower1977600
#check @AspisRefine.PinnedArithmetic.CirclePower3955200
#print axioms AspisRefine.PinnedArithmetic.CirclePower3955200
#check @AspisRefine.PinnedArithmetic.CirclePower7910400
#print axioms AspisRefine.PinnedArithmetic.CirclePower7910400
#check @AspisRefine.PinnedArithmetic.CirclePower15820800
#print axioms AspisRefine.PinnedArithmetic.CirclePower15820800
#check @AspisRefine.PinnedArithmetic.CirclePower64
#print axioms AspisRefine.PinnedArithmetic.CirclePower64
#check @AspisRefine.PinnedArithmetic.CirclePower65
#print axioms AspisRefine.PinnedArithmetic.CirclePower65
#check @AspisRefine.PinnedArithmetic.CirclePower130
#print axioms AspisRefine.PinnedArithmetic.CirclePower130
#check @AspisRefine.PinnedArithmetic.CirclePower131
#print axioms AspisRefine.PinnedArithmetic.CirclePower131
#check @AspisRefine.PinnedArithmetic.CirclePower262
#print axioms AspisRefine.PinnedArithmetic.CirclePower262
#check @AspisRefine.PinnedArithmetic.CirclePower263
#print axioms AspisRefine.PinnedArithmetic.CirclePower263
#check @AspisRefine.PinnedArithmetic.CirclePower526
#print axioms AspisRefine.PinnedArithmetic.CirclePower526
#check @AspisRefine.PinnedArithmetic.CirclePower527
#print axioms AspisRefine.PinnedArithmetic.CirclePower527
#check @AspisRefine.PinnedArithmetic.CirclePower1054
#print axioms AspisRefine.PinnedArithmetic.CirclePower1054
#check @AspisRefine.PinnedArithmetic.CirclePower2108
#print axioms AspisRefine.PinnedArithmetic.CirclePower2108
#check @AspisRefine.PinnedArithmetic.CirclePower4216
#print axioms AspisRefine.PinnedArithmetic.CirclePower4216
#check @AspisRefine.PinnedArithmetic.CirclePower8432
#print axioms AspisRefine.PinnedArithmetic.CirclePower8432
#check @AspisRefine.PinnedArithmetic.CirclePower8433
#print axioms AspisRefine.PinnedArithmetic.CirclePower8433
#check @AspisRefine.PinnedArithmetic.CirclePower16866
#print axioms AspisRefine.PinnedArithmetic.CirclePower16866
#check @AspisRefine.PinnedArithmetic.CirclePower33732
#print axioms AspisRefine.PinnedArithmetic.CirclePower33732
#check @AspisRefine.PinnedArithmetic.CirclePower33733
#print axioms AspisRefine.PinnedArithmetic.CirclePower33733
#check @AspisRefine.PinnedArithmetic.CirclePower67466
#print axioms AspisRefine.PinnedArithmetic.CirclePower67466
#check @AspisRefine.PinnedArithmetic.CirclePower67467
#print axioms AspisRefine.PinnedArithmetic.CirclePower67467
#check @AspisRefine.PinnedArithmetic.CirclePower134934
#print axioms AspisRefine.PinnedArithmetic.CirclePower134934
#check @AspisRefine.PinnedArithmetic.CirclePower269868
#print axioms AspisRefine.PinnedArithmetic.CirclePower269868
#check @AspisRefine.PinnedArithmetic.CirclePower269869
#print axioms AspisRefine.PinnedArithmetic.CirclePower269869
#check @AspisRefine.PinnedArithmetic.CirclePower539738
#print axioms AspisRefine.PinnedArithmetic.CirclePower539738
#check @AspisRefine.PinnedArithmetic.CirclePower1079476
#print axioms AspisRefine.PinnedArithmetic.CirclePower1079476
#check @AspisRefine.PinnedArithmetic.CirclePower2158952
#print axioms AspisRefine.PinnedArithmetic.CirclePower2158952
#check @AspisRefine.PinnedArithmetic.CirclePower4317904
#print axioms AspisRefine.PinnedArithmetic.CirclePower4317904
#check @AspisRefine.PinnedArithmetic.CirclePower8635808
#print axioms AspisRefine.PinnedArithmetic.CirclePower8635808
#check @AspisRefine.PinnedArithmetic.CirclePower17271616
#print axioms AspisRefine.PinnedArithmetic.CirclePower17271616
#check @AspisRefine.PinnedArithmetic.CirclePower34543232
#print axioms AspisRefine.PinnedArithmetic.CirclePower34543232
#check @AspisRefine.PinnedArithmetic.CirclePower69086464
#print axioms AspisRefine.PinnedArithmetic.CirclePower69086464
#check @AspisRefine.PinnedArithmetic.CirclePower138172928
#print axioms AspisRefine.PinnedArithmetic.CirclePower138172928
#check @AspisRefine.PinnedArithmetic.CirclePower276345856
#print axioms AspisRefine.PinnedArithmetic.CirclePower276345856
#check @AspisRefine.PinnedArithmetic.CirclePower552691712
#print axioms AspisRefine.PinnedArithmetic.CirclePower552691712
#check @AspisRefine.PinnedArithmetic.CirclePower31641600
#print axioms AspisRefine.PinnedArithmetic.CirclePower31641600
#check @AspisRefine.PinnedArithmetic.SecondGeometry14X0
#print axioms AspisRefine.PinnedArithmetic.SecondGeometry14X0
#check @AspisRefine.PinnedArithmetic.SecondGeometry14X1
#print axioms AspisRefine.PinnedArithmetic.SecondGeometry14X1
#check @AspisRefine.PinnedArithmetic.SecondGeometry14X2
#print axioms AspisRefine.PinnedArithmetic.SecondGeometry14X2
#check @AspisRefine.PinnedArithmetic.CirclePower163
#print axioms AspisRefine.PinnedArithmetic.CirclePower163
#check @AspisRefine.PinnedArithmetic.CirclePower326
#print axioms AspisRefine.PinnedArithmetic.CirclePower326
#check @AspisRefine.PinnedArithmetic.CirclePower327
#print axioms AspisRefine.PinnedArithmetic.CirclePower327
#check @AspisRefine.PinnedArithmetic.CirclePower654
#print axioms AspisRefine.PinnedArithmetic.CirclePower654
#check @AspisRefine.PinnedArithmetic.CirclePower655
#print axioms AspisRefine.PinnedArithmetic.CirclePower655
#check @AspisRefine.PinnedArithmetic.CirclePower1310
#print axioms AspisRefine.PinnedArithmetic.CirclePower1310
#check @AspisRefine.PinnedArithmetic.CirclePower2620
#print axioms AspisRefine.PinnedArithmetic.CirclePower2620
#check @AspisRefine.PinnedArithmetic.CirclePower2621
#print axioms AspisRefine.PinnedArithmetic.CirclePower2621
#check @AspisRefine.PinnedArithmetic.CirclePower5242
#print axioms AspisRefine.PinnedArithmetic.CirclePower5242
#check @AspisRefine.PinnedArithmetic.CirclePower10484
#print axioms AspisRefine.PinnedArithmetic.CirclePower10484
#check @AspisRefine.PinnedArithmetic.CirclePower10485
#print axioms AspisRefine.PinnedArithmetic.CirclePower10485
#check @AspisRefine.PinnedArithmetic.CirclePower20970
#print axioms AspisRefine.PinnedArithmetic.CirclePower20970
#check @AspisRefine.PinnedArithmetic.CirclePower41940
#print axioms AspisRefine.PinnedArithmetic.CirclePower41940
#check @AspisRefine.PinnedArithmetic.CirclePower41941
#print axioms AspisRefine.PinnedArithmetic.CirclePower41941
#check @AspisRefine.PinnedArithmetic.CirclePower83882
#print axioms AspisRefine.PinnedArithmetic.CirclePower83882
#check @AspisRefine.PinnedArithmetic.CirclePower167764
#print axioms AspisRefine.PinnedArithmetic.CirclePower167764
#check @AspisRefine.PinnedArithmetic.CirclePower167765
#print axioms AspisRefine.PinnedArithmetic.CirclePower167765
#check @AspisRefine.PinnedArithmetic.CirclePower335530
#print axioms AspisRefine.PinnedArithmetic.CirclePower335530
#check @AspisRefine.PinnedArithmetic.CirclePower671060
#print axioms AspisRefine.PinnedArithmetic.CirclePower671060
#check @AspisRefine.PinnedArithmetic.CirclePower1342120
#print axioms AspisRefine.PinnedArithmetic.CirclePower1342120
#check @AspisRefine.PinnedArithmetic.CirclePower2684240
#print axioms AspisRefine.PinnedArithmetic.CirclePower2684240
#check @AspisRefine.PinnedArithmetic.CirclePower5368480
#print axioms AspisRefine.PinnedArithmetic.CirclePower5368480
#check @AspisRefine.PinnedArithmetic.CirclePower10736960
#print axioms AspisRefine.PinnedArithmetic.CirclePower10736960
#check @AspisRefine.PinnedArithmetic.CirclePower21473920
#print axioms AspisRefine.PinnedArithmetic.CirclePower21473920
#check @AspisRefine.PinnedArithmetic.CirclePower42947840
#print axioms AspisRefine.PinnedArithmetic.CirclePower42947840
#check @AspisRefine.PinnedArithmetic.CirclePower85895680
#print axioms AspisRefine.PinnedArithmetic.CirclePower85895680
#check @AspisRefine.PinnedArithmetic.CirclePower171791360
#print axioms AspisRefine.PinnedArithmetic.CirclePower171791360
#check @AspisRefine.PinnedArithmetic.CirclePower343582720
#print axioms AspisRefine.PinnedArithmetic.CirclePower343582720
#check @AspisRefine.PinnedArithmetic.CirclePower52
#print axioms AspisRefine.PinnedArithmetic.CirclePower52
#check @AspisRefine.PinnedArithmetic.CirclePower104
#print axioms AspisRefine.PinnedArithmetic.CirclePower104
#check @AspisRefine.PinnedArithmetic.CirclePower208
#print axioms AspisRefine.PinnedArithmetic.CirclePower208
#check @AspisRefine.PinnedArithmetic.CirclePower209
#print axioms AspisRefine.PinnedArithmetic.CirclePower209
#check @AspisRefine.PinnedArithmetic.CirclePower418
#print axioms AspisRefine.PinnedArithmetic.CirclePower418
#check @AspisRefine.PinnedArithmetic.CirclePower419
#print axioms AspisRefine.PinnedArithmetic.CirclePower419
#check @AspisRefine.PinnedArithmetic.CirclePower838
#print axioms AspisRefine.PinnedArithmetic.CirclePower838
#check @AspisRefine.PinnedArithmetic.CirclePower839
#print axioms AspisRefine.PinnedArithmetic.CirclePower839
#check @AspisRefine.PinnedArithmetic.CirclePower1678
#print axioms AspisRefine.PinnedArithmetic.CirclePower1678
#check @AspisRefine.PinnedArithmetic.CirclePower1679
#print axioms AspisRefine.PinnedArithmetic.CirclePower1679
#check @AspisRefine.PinnedArithmetic.CirclePower3358
#print axioms AspisRefine.PinnedArithmetic.CirclePower3358
#check @AspisRefine.PinnedArithmetic.CirclePower6716
#print axioms AspisRefine.PinnedArithmetic.CirclePower6716
#check @AspisRefine.PinnedArithmetic.CirclePower6717
#print axioms AspisRefine.PinnedArithmetic.CirclePower6717
#check @AspisRefine.PinnedArithmetic.CirclePower13434
#print axioms AspisRefine.PinnedArithmetic.CirclePower13434
#check @AspisRefine.PinnedArithmetic.CirclePower26868
#print axioms AspisRefine.PinnedArithmetic.CirclePower26868
#check @AspisRefine.PinnedArithmetic.CirclePower26869
#print axioms AspisRefine.PinnedArithmetic.CirclePower26869
#check @AspisRefine.PinnedArithmetic.CirclePower53738
#print axioms AspisRefine.PinnedArithmetic.CirclePower53738
#check @AspisRefine.PinnedArithmetic.CirclePower107476
#print axioms AspisRefine.PinnedArithmetic.CirclePower107476
#check @AspisRefine.PinnedArithmetic.CirclePower107477
#print axioms AspisRefine.PinnedArithmetic.CirclePower107477
#check @AspisRefine.PinnedArithmetic.CirclePower214954
#print axioms AspisRefine.PinnedArithmetic.CirclePower214954
#check @AspisRefine.PinnedArithmetic.CirclePower429908
#print axioms AspisRefine.PinnedArithmetic.CirclePower429908
#check @AspisRefine.PinnedArithmetic.CirclePower429909
#print axioms AspisRefine.PinnedArithmetic.CirclePower429909
#check @AspisRefine.PinnedArithmetic.CirclePower859818
#print axioms AspisRefine.PinnedArithmetic.CirclePower859818
#check @AspisRefine.PinnedArithmetic.CirclePower1719636
#print axioms AspisRefine.PinnedArithmetic.CirclePower1719636
#check @AspisRefine.PinnedArithmetic.CirclePower3439272
#print axioms AspisRefine.PinnedArithmetic.CirclePower3439272
#check @AspisRefine.PinnedArithmetic.CirclePower6878544
#print axioms AspisRefine.PinnedArithmetic.CirclePower6878544
#check @AspisRefine.PinnedArithmetic.CirclePower13757088
#print axioms AspisRefine.PinnedArithmetic.CirclePower13757088
#check @AspisRefine.PinnedArithmetic.CirclePower27514176
#print axioms AspisRefine.PinnedArithmetic.CirclePower27514176
#check @AspisRefine.PinnedArithmetic.CirclePower55028352
#print axioms AspisRefine.PinnedArithmetic.CirclePower55028352
#check @AspisRefine.PinnedArithmetic.CirclePower110056704
#print axioms AspisRefine.PinnedArithmetic.CirclePower110056704
#check @AspisRefine.PinnedArithmetic.CirclePower220113408
#print axioms AspisRefine.PinnedArithmetic.CirclePower220113408
#check @AspisRefine.PinnedArithmetic.CirclePower440226816
#print axioms AspisRefine.PinnedArithmetic.CirclePower440226816
#check @AspisRefine.PinnedArithmetic.CirclePower880453632
#print axioms AspisRefine.PinnedArithmetic.CirclePower880453632
#check @AspisRefine.PinnedArithmetic.CirclePower687165440
#print axioms AspisRefine.PinnedArithmetic.CirclePower687165440
#check @AspisRefine.PinnedArithmetic.SecondGeometry15X0
#print axioms AspisRefine.PinnedArithmetic.SecondGeometry15X0
#check @AspisRefine.PinnedArithmetic.SecondGeometry15X1
#print axioms AspisRefine.PinnedArithmetic.SecondGeometry15X1
#check @AspisRefine.PinnedArithmetic.SecondGeometry15X2
#print axioms AspisRefine.PinnedArithmetic.SecondGeometry15X2
#check @AspisRefine.PinnedArithmetic.CirclePower76
#print axioms AspisRefine.PinnedArithmetic.CirclePower76
#check @AspisRefine.PinnedArithmetic.CirclePower152
#print axioms AspisRefine.PinnedArithmetic.CirclePower152
#check @AspisRefine.PinnedArithmetic.CirclePower153
#print axioms AspisRefine.PinnedArithmetic.CirclePower153
#check @AspisRefine.PinnedArithmetic.CirclePower306
#print axioms AspisRefine.PinnedArithmetic.CirclePower306
#check @AspisRefine.PinnedArithmetic.CirclePower307
#print axioms AspisRefine.PinnedArithmetic.CirclePower307
#check @AspisRefine.PinnedArithmetic.CirclePower614
#print axioms AspisRefine.PinnedArithmetic.CirclePower614
#check @AspisRefine.PinnedArithmetic.CirclePower1228
#print axioms AspisRefine.PinnedArithmetic.CirclePower1228
#check @AspisRefine.PinnedArithmetic.CirclePower1229
#print axioms AspisRefine.PinnedArithmetic.CirclePower1229
#check @AspisRefine.PinnedArithmetic.CirclePower2458
#print axioms AspisRefine.PinnedArithmetic.CirclePower2458
#check @AspisRefine.PinnedArithmetic.CirclePower2459
#print axioms AspisRefine.PinnedArithmetic.CirclePower2459
#check @AspisRefine.PinnedArithmetic.CirclePower4918
#print axioms AspisRefine.PinnedArithmetic.CirclePower4918
#check @AspisRefine.PinnedArithmetic.CirclePower4919
#print axioms AspisRefine.PinnedArithmetic.CirclePower4919
#check @AspisRefine.PinnedArithmetic.CirclePower9838
#print axioms AspisRefine.PinnedArithmetic.CirclePower9838
#check @AspisRefine.PinnedArithmetic.CirclePower9839
#print axioms AspisRefine.PinnedArithmetic.CirclePower9839
#check @AspisRefine.PinnedArithmetic.CirclePower19678
#print axioms AspisRefine.PinnedArithmetic.CirclePower19678
#check @AspisRefine.PinnedArithmetic.CirclePower39356
#print axioms AspisRefine.PinnedArithmetic.CirclePower39356
#check @AspisRefine.PinnedArithmetic.CirclePower39357
#print axioms AspisRefine.PinnedArithmetic.CirclePower39357
#check @AspisRefine.PinnedArithmetic.CirclePower78714
#print axioms AspisRefine.PinnedArithmetic.CirclePower78714
#check @AspisRefine.PinnedArithmetic.CirclePower157428
#print axioms AspisRefine.PinnedArithmetic.CirclePower157428
#check @AspisRefine.PinnedArithmetic.CirclePower314856
#print axioms AspisRefine.PinnedArithmetic.CirclePower314856
#check @AspisRefine.PinnedArithmetic.CirclePower629712
#print axioms AspisRefine.PinnedArithmetic.CirclePower629712
#check @AspisRefine.PinnedArithmetic.CirclePower1259424
#print axioms AspisRefine.PinnedArithmetic.CirclePower1259424
#check @AspisRefine.PinnedArithmetic.CirclePower2518848
#print axioms AspisRefine.PinnedArithmetic.CirclePower2518848
#check @AspisRefine.PinnedArithmetic.CirclePower5037696
#print axioms AspisRefine.PinnedArithmetic.CirclePower5037696
#check @AspisRefine.PinnedArithmetic.CirclePower10075392
#print axioms AspisRefine.PinnedArithmetic.CirclePower10075392
#check @AspisRefine.PinnedArithmetic.CirclePower20150784
#print axioms AspisRefine.PinnedArithmetic.CirclePower20150784
#check @AspisRefine.PinnedArithmetic.CirclePower40301568
#print axioms AspisRefine.PinnedArithmetic.CirclePower40301568
#check @AspisRefine.PinnedArithmetic.CirclePower80603136
#print axioms AspisRefine.PinnedArithmetic.CirclePower80603136
#check @AspisRefine.PinnedArithmetic.CirclePower147
#print axioms AspisRefine.PinnedArithmetic.CirclePower147
#check @AspisRefine.PinnedArithmetic.CirclePower294
#print axioms AspisRefine.PinnedArithmetic.CirclePower294
#check @AspisRefine.PinnedArithmetic.CirclePower588
#print axioms AspisRefine.PinnedArithmetic.CirclePower588
#check @AspisRefine.PinnedArithmetic.CirclePower1176
#print axioms AspisRefine.PinnedArithmetic.CirclePower1176
#check @AspisRefine.PinnedArithmetic.CirclePower1177
#print axioms AspisRefine.PinnedArithmetic.CirclePower1177
#check @AspisRefine.PinnedArithmetic.CirclePower2354
#print axioms AspisRefine.PinnedArithmetic.CirclePower2354
#check @AspisRefine.PinnedArithmetic.CirclePower2355
#print axioms AspisRefine.PinnedArithmetic.CirclePower2355
#check @AspisRefine.PinnedArithmetic.CirclePower4710
#print axioms AspisRefine.PinnedArithmetic.CirclePower4710
#check @AspisRefine.PinnedArithmetic.CirclePower9420
#print axioms AspisRefine.PinnedArithmetic.CirclePower9420
#check @AspisRefine.PinnedArithmetic.CirclePower9421
#print axioms AspisRefine.PinnedArithmetic.CirclePower9421
#check @AspisRefine.PinnedArithmetic.CirclePower18842
#print axioms AspisRefine.PinnedArithmetic.CirclePower18842
#check @AspisRefine.PinnedArithmetic.CirclePower18843
#print axioms AspisRefine.PinnedArithmetic.CirclePower18843
#check @AspisRefine.PinnedArithmetic.CirclePower37686
#print axioms AspisRefine.PinnedArithmetic.CirclePower37686
#check @AspisRefine.PinnedArithmetic.CirclePower37687
#print axioms AspisRefine.PinnedArithmetic.CirclePower37687
#check @AspisRefine.PinnedArithmetic.CirclePower75374
#print axioms AspisRefine.PinnedArithmetic.CirclePower75374
#check @AspisRefine.PinnedArithmetic.CirclePower75375
#print axioms AspisRefine.PinnedArithmetic.CirclePower75375
#check @AspisRefine.PinnedArithmetic.CirclePower150750
#print axioms AspisRefine.PinnedArithmetic.CirclePower150750
#check @AspisRefine.PinnedArithmetic.CirclePower301500
#print axioms AspisRefine.PinnedArithmetic.CirclePower301500
#check @AspisRefine.PinnedArithmetic.CirclePower301501
#print axioms AspisRefine.PinnedArithmetic.CirclePower301501
#check @AspisRefine.PinnedArithmetic.CirclePower603002
#print axioms AspisRefine.PinnedArithmetic.CirclePower603002
#check @AspisRefine.PinnedArithmetic.CirclePower1206004
#print axioms AspisRefine.PinnedArithmetic.CirclePower1206004
#check @AspisRefine.PinnedArithmetic.CirclePower2412008
#print axioms AspisRefine.PinnedArithmetic.CirclePower2412008
#check @AspisRefine.PinnedArithmetic.CirclePower4824016
#print axioms AspisRefine.PinnedArithmetic.CirclePower4824016
#check @AspisRefine.PinnedArithmetic.CirclePower9648032
#print axioms AspisRefine.PinnedArithmetic.CirclePower9648032
#check @AspisRefine.PinnedArithmetic.CirclePower19296064
#print axioms AspisRefine.PinnedArithmetic.CirclePower19296064
#check @AspisRefine.PinnedArithmetic.CirclePower38592128
#print axioms AspisRefine.PinnedArithmetic.CirclePower38592128
#check @AspisRefine.PinnedArithmetic.CirclePower77184256
#print axioms AspisRefine.PinnedArithmetic.CirclePower77184256
#check @AspisRefine.PinnedArithmetic.CirclePower154368512
#print axioms AspisRefine.PinnedArithmetic.CirclePower154368512
#check @AspisRefine.PinnedArithmetic.CirclePower308737024
#print axioms AspisRefine.PinnedArithmetic.CirclePower308737024
#check @AspisRefine.PinnedArithmetic.CirclePower617474048
#print axioms AspisRefine.PinnedArithmetic.CirclePower617474048
#check @AspisRefine.PinnedArithmetic.CirclePower161206272
#print axioms AspisRefine.PinnedArithmetic.CirclePower161206272
#check @AspisRefine.PinnedArithmetic.SecondGeometry16X0
#print axioms AspisRefine.PinnedArithmetic.SecondGeometry16X0
#check @AspisRefine.PinnedArithmetic.SecondGeometry16X1
#print axioms AspisRefine.PinnedArithmetic.SecondGeometry16X1
#check @AspisRefine.PinnedArithmetic.SecondGeometry16X2
#print axioms AspisRefine.PinnedArithmetic.SecondGeometry16X2
#check @AspisRefine.PinnedArithmetic.CirclePower59
#print axioms AspisRefine.PinnedArithmetic.CirclePower59
#check @AspisRefine.PinnedArithmetic.CirclePower118
#print axioms AspisRefine.PinnedArithmetic.CirclePower118
#check @AspisRefine.PinnedArithmetic.CirclePower236
#print axioms AspisRefine.PinnedArithmetic.CirclePower236
#check @AspisRefine.PinnedArithmetic.CirclePower472
#print axioms AspisRefine.PinnedArithmetic.CirclePower472
#check @AspisRefine.PinnedArithmetic.CirclePower473
#print axioms AspisRefine.PinnedArithmetic.CirclePower473
#check @AspisRefine.PinnedArithmetic.CirclePower946
#print axioms AspisRefine.PinnedArithmetic.CirclePower946
#check @AspisRefine.PinnedArithmetic.CirclePower1892
#print axioms AspisRefine.PinnedArithmetic.CirclePower1892
#check @AspisRefine.PinnedArithmetic.CirclePower3784
#print axioms AspisRefine.PinnedArithmetic.CirclePower3784
#check @AspisRefine.PinnedArithmetic.CirclePower3785
#print axioms AspisRefine.PinnedArithmetic.CirclePower3785
#check @AspisRefine.PinnedArithmetic.CirclePower7570
#print axioms AspisRefine.PinnedArithmetic.CirclePower7570
#check @AspisRefine.PinnedArithmetic.CirclePower7571
#print axioms AspisRefine.PinnedArithmetic.CirclePower7571
#check @AspisRefine.PinnedArithmetic.CirclePower15142
#print axioms AspisRefine.PinnedArithmetic.CirclePower15142
#check @AspisRefine.PinnedArithmetic.CirclePower15143
#print axioms AspisRefine.PinnedArithmetic.CirclePower15143
#check @AspisRefine.PinnedArithmetic.CirclePower30286
#print axioms AspisRefine.PinnedArithmetic.CirclePower30286
#check @AspisRefine.PinnedArithmetic.CirclePower60572
#print axioms AspisRefine.PinnedArithmetic.CirclePower60572
#check @AspisRefine.PinnedArithmetic.CirclePower121144
#print axioms AspisRefine.PinnedArithmetic.CirclePower121144
#check @AspisRefine.PinnedArithmetic.CirclePower242288
#print axioms AspisRefine.PinnedArithmetic.CirclePower242288
#check @AspisRefine.PinnedArithmetic.CirclePower242289
#print axioms AspisRefine.PinnedArithmetic.CirclePower242289
#check @AspisRefine.PinnedArithmetic.CirclePower484578
#print axioms AspisRefine.PinnedArithmetic.CirclePower484578
#check @AspisRefine.PinnedArithmetic.CirclePower969156
#print axioms AspisRefine.PinnedArithmetic.CirclePower969156
#check @AspisRefine.PinnedArithmetic.CirclePower1938312
#print axioms AspisRefine.PinnedArithmetic.CirclePower1938312
#check @AspisRefine.PinnedArithmetic.CirclePower3876624
#print axioms AspisRefine.PinnedArithmetic.CirclePower3876624
#check @AspisRefine.PinnedArithmetic.CirclePower7753248
#print axioms AspisRefine.PinnedArithmetic.CirclePower7753248
#check @AspisRefine.PinnedArithmetic.CirclePower15506496
#print axioms AspisRefine.PinnedArithmetic.CirclePower15506496
#check @AspisRefine.PinnedArithmetic.CirclePower31012992
#print axioms AspisRefine.PinnedArithmetic.CirclePower31012992
#check @AspisRefine.PinnedArithmetic.CirclePower62025984
#print axioms AspisRefine.PinnedArithmetic.CirclePower62025984
#check @AspisRefine.PinnedArithmetic.CirclePower124051968
#print axioms AspisRefine.PinnedArithmetic.CirclePower124051968
#check @AspisRefine.PinnedArithmetic.CirclePower248103936
#print axioms AspisRefine.PinnedArithmetic.CirclePower248103936
#check @AspisRefine.PinnedArithmetic.CirclePower496207872
#print axioms AspisRefine.PinnedArithmetic.CirclePower496207872
#check @AspisRefine.PinnedArithmetic.CirclePower61
#print axioms AspisRefine.PinnedArithmetic.CirclePower61
#check @AspisRefine.PinnedArithmetic.CirclePower122
#print axioms AspisRefine.PinnedArithmetic.CirclePower122
#check @AspisRefine.PinnedArithmetic.CirclePower123
#print axioms AspisRefine.PinnedArithmetic.CirclePower123
#check @AspisRefine.PinnedArithmetic.CirclePower246
#print axioms AspisRefine.PinnedArithmetic.CirclePower246
#check @AspisRefine.PinnedArithmetic.CirclePower492
#print axioms AspisRefine.PinnedArithmetic.CirclePower492
#check @AspisRefine.PinnedArithmetic.CirclePower984
#print axioms AspisRefine.PinnedArithmetic.CirclePower984
#check @AspisRefine.PinnedArithmetic.CirclePower985
#print axioms AspisRefine.PinnedArithmetic.CirclePower985
#check @AspisRefine.PinnedArithmetic.CirclePower1970
#print axioms AspisRefine.PinnedArithmetic.CirclePower1970
#check @AspisRefine.PinnedArithmetic.CirclePower3940
#print axioms AspisRefine.PinnedArithmetic.CirclePower3940
#check @AspisRefine.PinnedArithmetic.CirclePower7880
#print axioms AspisRefine.PinnedArithmetic.CirclePower7880
#check @AspisRefine.PinnedArithmetic.CirclePower7881
#print axioms AspisRefine.PinnedArithmetic.CirclePower7881
#check @AspisRefine.PinnedArithmetic.CirclePower15762
#print axioms AspisRefine.PinnedArithmetic.CirclePower15762
#check @AspisRefine.PinnedArithmetic.CirclePower15763
#print axioms AspisRefine.PinnedArithmetic.CirclePower15763
#check @AspisRefine.PinnedArithmetic.CirclePower31526
#print axioms AspisRefine.PinnedArithmetic.CirclePower31526
#check @AspisRefine.PinnedArithmetic.CirclePower31527
#print axioms AspisRefine.PinnedArithmetic.CirclePower31527
#check @AspisRefine.PinnedArithmetic.CirclePower63054
#print axioms AspisRefine.PinnedArithmetic.CirclePower63054
#check @AspisRefine.PinnedArithmetic.CirclePower126108
#print axioms AspisRefine.PinnedArithmetic.CirclePower126108
#check @AspisRefine.PinnedArithmetic.CirclePower252216
#print axioms AspisRefine.PinnedArithmetic.CirclePower252216
#check @AspisRefine.PinnedArithmetic.CirclePower504432
#print axioms AspisRefine.PinnedArithmetic.CirclePower504432
#check @AspisRefine.PinnedArithmetic.CirclePower504433
#print axioms AspisRefine.PinnedArithmetic.CirclePower504433
#check @AspisRefine.PinnedArithmetic.CirclePower1008866
#print axioms AspisRefine.PinnedArithmetic.CirclePower1008866
#check @AspisRefine.PinnedArithmetic.CirclePower2017732
#print axioms AspisRefine.PinnedArithmetic.CirclePower2017732
#check @AspisRefine.PinnedArithmetic.CirclePower4035464
#print axioms AspisRefine.PinnedArithmetic.CirclePower4035464
#check @AspisRefine.PinnedArithmetic.CirclePower8070928
#print axioms AspisRefine.PinnedArithmetic.CirclePower8070928
#check @AspisRefine.PinnedArithmetic.CirclePower16141856
#print axioms AspisRefine.PinnedArithmetic.CirclePower16141856
#check @AspisRefine.PinnedArithmetic.CirclePower32283712
#print axioms AspisRefine.PinnedArithmetic.CirclePower32283712
#check @AspisRefine.PinnedArithmetic.CirclePower64567424
#print axioms AspisRefine.PinnedArithmetic.CirclePower64567424
#check @AspisRefine.PinnedArithmetic.CirclePower129134848
#print axioms AspisRefine.PinnedArithmetic.CirclePower129134848
#check @AspisRefine.PinnedArithmetic.CirclePower258269696
#print axioms AspisRefine.PinnedArithmetic.CirclePower258269696
#check @AspisRefine.PinnedArithmetic.CirclePower516539392
#print axioms AspisRefine.PinnedArithmetic.CirclePower516539392
#check @AspisRefine.PinnedArithmetic.CirclePower1033078784
#print axioms AspisRefine.PinnedArithmetic.CirclePower1033078784
#check @AspisRefine.PinnedArithmetic.CirclePower992415744
#print axioms AspisRefine.PinnedArithmetic.CirclePower992415744
#check @AspisRefine.PinnedArithmetic.SecondGeometry17X0
#print axioms AspisRefine.PinnedArithmetic.SecondGeometry17X0
#check @AspisRefine.PinnedArithmetic.SecondGeometry17X1
#print axioms AspisRefine.PinnedArithmetic.SecondGeometry17X1
#check @AspisRefine.PinnedArithmetic.SecondGeometry17X2
#print axioms AspisRefine.PinnedArithmetic.SecondGeometry17X2
#check @AspisRefine.PinnedArithmetic.CirclePower56
#print axioms AspisRefine.PinnedArithmetic.CirclePower56
#check @AspisRefine.PinnedArithmetic.CirclePower112
#print axioms AspisRefine.PinnedArithmetic.CirclePower112
#check @AspisRefine.PinnedArithmetic.CirclePower113
#print axioms AspisRefine.PinnedArithmetic.CirclePower113
#check @AspisRefine.PinnedArithmetic.CirclePower226
#print axioms AspisRefine.PinnedArithmetic.CirclePower226
#check @AspisRefine.PinnedArithmetic.CirclePower452
#print axioms AspisRefine.PinnedArithmetic.CirclePower452
#check @AspisRefine.PinnedArithmetic.CirclePower453
#print axioms AspisRefine.PinnedArithmetic.CirclePower453
#check @AspisRefine.PinnedArithmetic.CirclePower906
#print axioms AspisRefine.PinnedArithmetic.CirclePower906
#check @AspisRefine.PinnedArithmetic.CirclePower907
#print axioms AspisRefine.PinnedArithmetic.CirclePower907
#check @AspisRefine.PinnedArithmetic.CirclePower1814
#print axioms AspisRefine.PinnedArithmetic.CirclePower1814
#check @AspisRefine.PinnedArithmetic.CirclePower3628
#print axioms AspisRefine.PinnedArithmetic.CirclePower3628
#check @AspisRefine.PinnedArithmetic.CirclePower3629
#print axioms AspisRefine.PinnedArithmetic.CirclePower3629
#check @AspisRefine.PinnedArithmetic.CirclePower7258
#print axioms AspisRefine.PinnedArithmetic.CirclePower7258
#check @AspisRefine.PinnedArithmetic.CirclePower7259
#print axioms AspisRefine.PinnedArithmetic.CirclePower7259
#check @AspisRefine.PinnedArithmetic.CirclePower14518
#print axioms AspisRefine.PinnedArithmetic.CirclePower14518
#check @AspisRefine.PinnedArithmetic.CirclePower14519
#print axioms AspisRefine.PinnedArithmetic.CirclePower14519
#check @AspisRefine.PinnedArithmetic.CirclePower29038
#print axioms AspisRefine.PinnedArithmetic.CirclePower29038
#check @AspisRefine.PinnedArithmetic.CirclePower58076
#print axioms AspisRefine.PinnedArithmetic.CirclePower58076
#check @AspisRefine.PinnedArithmetic.CirclePower116152
#print axioms AspisRefine.PinnedArithmetic.CirclePower116152
#check @AspisRefine.PinnedArithmetic.CirclePower116153
#print axioms AspisRefine.PinnedArithmetic.CirclePower116153
#check @AspisRefine.PinnedArithmetic.CirclePower232306
#print axioms AspisRefine.PinnedArithmetic.CirclePower232306
#check @AspisRefine.PinnedArithmetic.CirclePower464612
#print axioms AspisRefine.PinnedArithmetic.CirclePower464612
#check @AspisRefine.PinnedArithmetic.CirclePower929224
#print axioms AspisRefine.PinnedArithmetic.CirclePower929224
#check @AspisRefine.PinnedArithmetic.CirclePower1858448
#print axioms AspisRefine.PinnedArithmetic.CirclePower1858448
#check @AspisRefine.PinnedArithmetic.CirclePower3716896
#print axioms AspisRefine.PinnedArithmetic.CirclePower3716896
#check @AspisRefine.PinnedArithmetic.CirclePower7433792
#print axioms AspisRefine.PinnedArithmetic.CirclePower7433792
#check @AspisRefine.PinnedArithmetic.CirclePower14867584
#print axioms AspisRefine.PinnedArithmetic.CirclePower14867584
#check @AspisRefine.PinnedArithmetic.CirclePower29735168
#print axioms AspisRefine.PinnedArithmetic.CirclePower29735168
#check @AspisRefine.PinnedArithmetic.CirclePower59470336
#print axioms AspisRefine.PinnedArithmetic.CirclePower59470336
#check @AspisRefine.PinnedArithmetic.CirclePower118940672
#print axioms AspisRefine.PinnedArithmetic.CirclePower118940672
#check @AspisRefine.PinnedArithmetic.CirclePower237881344
#print axioms AspisRefine.PinnedArithmetic.CirclePower237881344
#check @AspisRefine.PinnedArithmetic.CirclePower92
#print axioms AspisRefine.PinnedArithmetic.CirclePower92
#check @AspisRefine.PinnedArithmetic.CirclePower184
#print axioms AspisRefine.PinnedArithmetic.CirclePower184
#check @AspisRefine.PinnedArithmetic.CirclePower368
#print axioms AspisRefine.PinnedArithmetic.CirclePower368
#check @AspisRefine.PinnedArithmetic.CirclePower369
#print axioms AspisRefine.PinnedArithmetic.CirclePower369
#check @AspisRefine.PinnedArithmetic.CirclePower738
#print axioms AspisRefine.PinnedArithmetic.CirclePower738
#check @AspisRefine.PinnedArithmetic.CirclePower1476
#print axioms AspisRefine.PinnedArithmetic.CirclePower1476
#check @AspisRefine.PinnedArithmetic.CirclePower1477
#print axioms AspisRefine.PinnedArithmetic.CirclePower1477
#check @AspisRefine.PinnedArithmetic.CirclePower2954
#print axioms AspisRefine.PinnedArithmetic.CirclePower2954
#check @AspisRefine.PinnedArithmetic.CirclePower2955
#print axioms AspisRefine.PinnedArithmetic.CirclePower2955
#check @AspisRefine.PinnedArithmetic.CirclePower5910
#print axioms AspisRefine.PinnedArithmetic.CirclePower5910
#check @AspisRefine.PinnedArithmetic.CirclePower11820
#print axioms AspisRefine.PinnedArithmetic.CirclePower11820
#check @AspisRefine.PinnedArithmetic.CirclePower11821
#print axioms AspisRefine.PinnedArithmetic.CirclePower11821
#check @AspisRefine.PinnedArithmetic.CirclePower23642
#print axioms AspisRefine.PinnedArithmetic.CirclePower23642
#check @AspisRefine.PinnedArithmetic.CirclePower23643
#print axioms AspisRefine.PinnedArithmetic.CirclePower23643
#check @AspisRefine.PinnedArithmetic.CirclePower47286
#print axioms AspisRefine.PinnedArithmetic.CirclePower47286
#check @AspisRefine.PinnedArithmetic.CirclePower47287
#print axioms AspisRefine.PinnedArithmetic.CirclePower47287
#check @AspisRefine.PinnedArithmetic.CirclePower94574
#print axioms AspisRefine.PinnedArithmetic.CirclePower94574
#check @AspisRefine.PinnedArithmetic.CirclePower189148
#print axioms AspisRefine.PinnedArithmetic.CirclePower189148
#check @AspisRefine.PinnedArithmetic.CirclePower378296
#print axioms AspisRefine.PinnedArithmetic.CirclePower378296
#check @AspisRefine.PinnedArithmetic.CirclePower378297
#print axioms AspisRefine.PinnedArithmetic.CirclePower378297
#check @AspisRefine.PinnedArithmetic.CirclePower756594
#print axioms AspisRefine.PinnedArithmetic.CirclePower756594
#check @AspisRefine.PinnedArithmetic.CirclePower1513188
#print axioms AspisRefine.PinnedArithmetic.CirclePower1513188
#check @AspisRefine.PinnedArithmetic.CirclePower3026376
#print axioms AspisRefine.PinnedArithmetic.CirclePower3026376
#check @AspisRefine.PinnedArithmetic.CirclePower6052752
#print axioms AspisRefine.PinnedArithmetic.CirclePower6052752
#check @AspisRefine.PinnedArithmetic.CirclePower12105504
#print axioms AspisRefine.PinnedArithmetic.CirclePower12105504
#check @AspisRefine.PinnedArithmetic.CirclePower24211008
#print axioms AspisRefine.PinnedArithmetic.CirclePower24211008
#check @AspisRefine.PinnedArithmetic.CirclePower48422016
#print axioms AspisRefine.PinnedArithmetic.CirclePower48422016
#check @AspisRefine.PinnedArithmetic.CirclePower96844032
#print axioms AspisRefine.PinnedArithmetic.CirclePower96844032
#check @AspisRefine.PinnedArithmetic.CirclePower193688064
#print axioms AspisRefine.PinnedArithmetic.CirclePower193688064
#check @AspisRefine.PinnedArithmetic.CirclePower387376128
#print axioms AspisRefine.PinnedArithmetic.CirclePower387376128
#check @AspisRefine.PinnedArithmetic.CirclePower774752256
#print axioms AspisRefine.PinnedArithmetic.CirclePower774752256
#check @AspisRefine.PinnedArithmetic.CirclePower475762688
#print axioms AspisRefine.PinnedArithmetic.CirclePower475762688
#check @AspisRefine.PinnedArithmetic.SecondGeometry18X0
#print axioms AspisRefine.PinnedArithmetic.SecondGeometry18X0
#check @AspisRefine.PinnedArithmetic.SecondGeometry18X1
#print axioms AspisRefine.PinnedArithmetic.SecondGeometry18X1
#check @AspisRefine.PinnedArithmetic.SecondGeometry18X2
#print axioms AspisRefine.PinnedArithmetic.SecondGeometry18X2
#check @AspisRefine.PinnedArithmetic.CirclePower53
#print axioms AspisRefine.PinnedArithmetic.CirclePower53
#check @AspisRefine.PinnedArithmetic.CirclePower106
#print axioms AspisRefine.PinnedArithmetic.CirclePower106
#check @AspisRefine.PinnedArithmetic.CirclePower212
#print axioms AspisRefine.PinnedArithmetic.CirclePower212
#check @AspisRefine.PinnedArithmetic.CirclePower424
#print axioms AspisRefine.PinnedArithmetic.CirclePower424
#check @AspisRefine.PinnedArithmetic.CirclePower425
#print axioms AspisRefine.PinnedArithmetic.CirclePower425
#check @AspisRefine.PinnedArithmetic.CirclePower850
#print axioms AspisRefine.PinnedArithmetic.CirclePower850
#check @AspisRefine.PinnedArithmetic.CirclePower1700
#print axioms AspisRefine.PinnedArithmetic.CirclePower1700
#check @AspisRefine.PinnedArithmetic.CirclePower3400
#print axioms AspisRefine.PinnedArithmetic.CirclePower3400
#check @AspisRefine.PinnedArithmetic.CirclePower6800
#print axioms AspisRefine.PinnedArithmetic.CirclePower6800
#check @AspisRefine.PinnedArithmetic.CirclePower13600
#print axioms AspisRefine.PinnedArithmetic.CirclePower13600
#check @AspisRefine.PinnedArithmetic.CirclePower13601
#print axioms AspisRefine.PinnedArithmetic.CirclePower13601
#check @AspisRefine.PinnedArithmetic.CirclePower27202
#print axioms AspisRefine.PinnedArithmetic.CirclePower27202
#check @AspisRefine.PinnedArithmetic.CirclePower54404
#print axioms AspisRefine.PinnedArithmetic.CirclePower54404
#check @AspisRefine.PinnedArithmetic.CirclePower54405
#print axioms AspisRefine.PinnedArithmetic.CirclePower54405
#check @AspisRefine.PinnedArithmetic.CirclePower108810
#print axioms AspisRefine.PinnedArithmetic.CirclePower108810
#check @AspisRefine.PinnedArithmetic.CirclePower217620
#print axioms AspisRefine.PinnedArithmetic.CirclePower217620
#check @AspisRefine.PinnedArithmetic.CirclePower217621
#print axioms AspisRefine.PinnedArithmetic.CirclePower217621
#check @AspisRefine.PinnedArithmetic.CirclePower435242
#print axioms AspisRefine.PinnedArithmetic.CirclePower435242
#check @AspisRefine.PinnedArithmetic.CirclePower870484
#print axioms AspisRefine.PinnedArithmetic.CirclePower870484
#check @AspisRefine.PinnedArithmetic.CirclePower1740968
#print axioms AspisRefine.PinnedArithmetic.CirclePower1740968
#check @AspisRefine.PinnedArithmetic.CirclePower3481936
#print axioms AspisRefine.PinnedArithmetic.CirclePower3481936
#check @AspisRefine.PinnedArithmetic.CirclePower6963872
#print axioms AspisRefine.PinnedArithmetic.CirclePower6963872
#check @AspisRefine.PinnedArithmetic.CirclePower13927744
#print axioms AspisRefine.PinnedArithmetic.CirclePower13927744
#check @AspisRefine.PinnedArithmetic.CirclePower27855488
#print axioms AspisRefine.PinnedArithmetic.CirclePower27855488
#check @AspisRefine.PinnedArithmetic.CirclePower55710976
#print axioms AspisRefine.PinnedArithmetic.CirclePower55710976
#check @AspisRefine.PinnedArithmetic.CirclePower111421952
#print axioms AspisRefine.PinnedArithmetic.CirclePower111421952
#check @AspisRefine.PinnedArithmetic.CirclePower222843904
#print axioms AspisRefine.PinnedArithmetic.CirclePower222843904
#check @AspisRefine.PinnedArithmetic.CirclePower445687808
#print axioms AspisRefine.PinnedArithmetic.CirclePower445687808
#check @AspisRefine.PinnedArithmetic.CirclePower468
#print axioms AspisRefine.PinnedArithmetic.CirclePower468
#check @AspisRefine.PinnedArithmetic.CirclePower936
#print axioms AspisRefine.PinnedArithmetic.CirclePower936
#check @AspisRefine.PinnedArithmetic.CirclePower937
#print axioms AspisRefine.PinnedArithmetic.CirclePower937
#check @AspisRefine.PinnedArithmetic.CirclePower1874
#print axioms AspisRefine.PinnedArithmetic.CirclePower1874
#check @AspisRefine.PinnedArithmetic.CirclePower3748
#print axioms AspisRefine.PinnedArithmetic.CirclePower3748
#check @AspisRefine.PinnedArithmetic.CirclePower7496
#print axioms AspisRefine.PinnedArithmetic.CirclePower7496
#check @AspisRefine.PinnedArithmetic.CirclePower14992
#print axioms AspisRefine.PinnedArithmetic.CirclePower14992
#check @AspisRefine.PinnedArithmetic.CirclePower29984
#print axioms AspisRefine.PinnedArithmetic.CirclePower29984
#check @AspisRefine.PinnedArithmetic.CirclePower29985
#print axioms AspisRefine.PinnedArithmetic.CirclePower29985
#check @AspisRefine.PinnedArithmetic.CirclePower59970
#print axioms AspisRefine.PinnedArithmetic.CirclePower59970
#check @AspisRefine.PinnedArithmetic.CirclePower119940
#print axioms AspisRefine.PinnedArithmetic.CirclePower119940
#check @AspisRefine.PinnedArithmetic.CirclePower119941
#print axioms AspisRefine.PinnedArithmetic.CirclePower119941
#check @AspisRefine.PinnedArithmetic.CirclePower239882
#print axioms AspisRefine.PinnedArithmetic.CirclePower239882
#check @AspisRefine.PinnedArithmetic.CirclePower479764
#print axioms AspisRefine.PinnedArithmetic.CirclePower479764
#check @AspisRefine.PinnedArithmetic.CirclePower479765
#print axioms AspisRefine.PinnedArithmetic.CirclePower479765
#check @AspisRefine.PinnedArithmetic.CirclePower959530
#print axioms AspisRefine.PinnedArithmetic.CirclePower959530
#check @AspisRefine.PinnedArithmetic.CirclePower1919060
#print axioms AspisRefine.PinnedArithmetic.CirclePower1919060
#check @AspisRefine.PinnedArithmetic.CirclePower3838120
#print axioms AspisRefine.PinnedArithmetic.CirclePower3838120
#check @AspisRefine.PinnedArithmetic.CirclePower7676240
#print axioms AspisRefine.PinnedArithmetic.CirclePower7676240
#check @AspisRefine.PinnedArithmetic.CirclePower15352480
#print axioms AspisRefine.PinnedArithmetic.CirclePower15352480
#check @AspisRefine.PinnedArithmetic.CirclePower30704960
#print axioms AspisRefine.PinnedArithmetic.CirclePower30704960
#check @AspisRefine.PinnedArithmetic.CirclePower61409920
#print axioms AspisRefine.PinnedArithmetic.CirclePower61409920
#check @AspisRefine.PinnedArithmetic.CirclePower122819840
#print axioms AspisRefine.PinnedArithmetic.CirclePower122819840
#check @AspisRefine.PinnedArithmetic.CirclePower245639680
#print axioms AspisRefine.PinnedArithmetic.CirclePower245639680
#check @AspisRefine.PinnedArithmetic.CirclePower491279360
#print axioms AspisRefine.PinnedArithmetic.CirclePower491279360
#check @AspisRefine.PinnedArithmetic.CirclePower982558720
#print axioms AspisRefine.PinnedArithmetic.CirclePower982558720
#check @AspisRefine.PinnedArithmetic.CirclePower891375616
#print axioms AspisRefine.PinnedArithmetic.CirclePower891375616
#check @AspisRefine.PinnedArithmetic.SecondGeometry19X0
#print axioms AspisRefine.PinnedArithmetic.SecondGeometry19X0
#check @AspisRefine.PinnedArithmetic.SecondGeometry19X1
#print axioms AspisRefine.PinnedArithmetic.SecondGeometry19X1
#check @AspisRefine.PinnedArithmetic.SecondGeometry19X2
#print axioms AspisRefine.PinnedArithmetic.SecondGeometry19X2
#check @AspisRefine.PinnedArithmetic.CirclePower89
#print axioms AspisRefine.PinnedArithmetic.CirclePower89
#check @AspisRefine.PinnedArithmetic.CirclePower178
#print axioms AspisRefine.PinnedArithmetic.CirclePower178
#check @AspisRefine.PinnedArithmetic.CirclePower179
#print axioms AspisRefine.PinnedArithmetic.CirclePower179
#check @AspisRefine.PinnedArithmetic.CirclePower358
#print axioms AspisRefine.PinnedArithmetic.CirclePower358
#check @AspisRefine.PinnedArithmetic.CirclePower359
#print axioms AspisRefine.PinnedArithmetic.CirclePower359
#check @AspisRefine.PinnedArithmetic.CirclePower718
#print axioms AspisRefine.PinnedArithmetic.CirclePower718
#check @AspisRefine.PinnedArithmetic.CirclePower1436
#print axioms AspisRefine.PinnedArithmetic.CirclePower1436
#check @AspisRefine.PinnedArithmetic.CirclePower1437
#print axioms AspisRefine.PinnedArithmetic.CirclePower1437
#check @AspisRefine.PinnedArithmetic.CirclePower2874
#print axioms AspisRefine.PinnedArithmetic.CirclePower2874
#check @AspisRefine.PinnedArithmetic.CirclePower5748
#print axioms AspisRefine.PinnedArithmetic.CirclePower5748
#check @AspisRefine.PinnedArithmetic.CirclePower11496
#print axioms AspisRefine.PinnedArithmetic.CirclePower11496
#check @AspisRefine.PinnedArithmetic.CirclePower22992
#print axioms AspisRefine.PinnedArithmetic.CirclePower22992
#check @AspisRefine.PinnedArithmetic.CirclePower22993
#print axioms AspisRefine.PinnedArithmetic.CirclePower22993
#check @AspisRefine.PinnedArithmetic.CirclePower45986
#print axioms AspisRefine.PinnedArithmetic.CirclePower45986
#check @AspisRefine.PinnedArithmetic.CirclePower91972
#print axioms AspisRefine.PinnedArithmetic.CirclePower91972
#check @AspisRefine.PinnedArithmetic.CirclePower183944
#print axioms AspisRefine.PinnedArithmetic.CirclePower183944
#check @AspisRefine.PinnedArithmetic.CirclePower183945
#print axioms AspisRefine.PinnedArithmetic.CirclePower183945
#check @AspisRefine.PinnedArithmetic.CirclePower367890
#print axioms AspisRefine.PinnedArithmetic.CirclePower367890
#check @AspisRefine.PinnedArithmetic.CirclePower735780
#print axioms AspisRefine.PinnedArithmetic.CirclePower735780
#check @AspisRefine.PinnedArithmetic.CirclePower1471560
#print axioms AspisRefine.PinnedArithmetic.CirclePower1471560
#check @AspisRefine.PinnedArithmetic.CirclePower2943120
#print axioms AspisRefine.PinnedArithmetic.CirclePower2943120
#check @AspisRefine.PinnedArithmetic.CirclePower5886240
#print axioms AspisRefine.PinnedArithmetic.CirclePower5886240
#check @AspisRefine.PinnedArithmetic.CirclePower11772480
#print axioms AspisRefine.PinnedArithmetic.CirclePower11772480
#check @AspisRefine.PinnedArithmetic.CirclePower23544960
#print axioms AspisRefine.PinnedArithmetic.CirclePower23544960
#check @AspisRefine.PinnedArithmetic.CirclePower47089920
#print axioms AspisRefine.PinnedArithmetic.CirclePower47089920
#check @AspisRefine.PinnedArithmetic.CirclePower94179840
#print axioms AspisRefine.PinnedArithmetic.CirclePower94179840
#check @AspisRefine.PinnedArithmetic.CirclePower188359680
#print axioms AspisRefine.PinnedArithmetic.CirclePower188359680
#check @AspisRefine.PinnedArithmetic.CirclePower376719360
#print axioms AspisRefine.PinnedArithmetic.CirclePower376719360
#check @AspisRefine.PinnedArithmetic.CirclePower217
#print axioms AspisRefine.PinnedArithmetic.CirclePower217
#check @AspisRefine.PinnedArithmetic.CirclePower434
#print axioms AspisRefine.PinnedArithmetic.CirclePower434
#check @AspisRefine.PinnedArithmetic.CirclePower435
#print axioms AspisRefine.PinnedArithmetic.CirclePower435
#check @AspisRefine.PinnedArithmetic.CirclePower870
#print axioms AspisRefine.PinnedArithmetic.CirclePower870
#check @AspisRefine.PinnedArithmetic.CirclePower871
#print axioms AspisRefine.PinnedArithmetic.CirclePower871
#check @AspisRefine.PinnedArithmetic.CirclePower1742
#print axioms AspisRefine.PinnedArithmetic.CirclePower1742
#check @AspisRefine.PinnedArithmetic.CirclePower3484
#print axioms AspisRefine.PinnedArithmetic.CirclePower3484
#check @AspisRefine.PinnedArithmetic.CirclePower3485
#print axioms AspisRefine.PinnedArithmetic.CirclePower3485
#check @AspisRefine.PinnedArithmetic.CirclePower6970
#print axioms AspisRefine.PinnedArithmetic.CirclePower6970
#check @AspisRefine.PinnedArithmetic.CirclePower13940
#print axioms AspisRefine.PinnedArithmetic.CirclePower13940
#check @AspisRefine.PinnedArithmetic.CirclePower27880
#print axioms AspisRefine.PinnedArithmetic.CirclePower27880
#check @AspisRefine.PinnedArithmetic.CirclePower55760
#print axioms AspisRefine.PinnedArithmetic.CirclePower55760
#check @AspisRefine.PinnedArithmetic.CirclePower55761
#print axioms AspisRefine.PinnedArithmetic.CirclePower55761
#check @AspisRefine.PinnedArithmetic.CirclePower111522
#print axioms AspisRefine.PinnedArithmetic.CirclePower111522
#check @AspisRefine.PinnedArithmetic.CirclePower223044
#print axioms AspisRefine.PinnedArithmetic.CirclePower223044
#check @AspisRefine.PinnedArithmetic.CirclePower446088
#print axioms AspisRefine.PinnedArithmetic.CirclePower446088
#check @AspisRefine.PinnedArithmetic.CirclePower446089
#print axioms AspisRefine.PinnedArithmetic.CirclePower446089
#check @AspisRefine.PinnedArithmetic.CirclePower892178
#print axioms AspisRefine.PinnedArithmetic.CirclePower892178
#check @AspisRefine.PinnedArithmetic.CirclePower1784356
#print axioms AspisRefine.PinnedArithmetic.CirclePower1784356
#check @AspisRefine.PinnedArithmetic.CirclePower3568712
#print axioms AspisRefine.PinnedArithmetic.CirclePower3568712
#check @AspisRefine.PinnedArithmetic.CirclePower7137424
#print axioms AspisRefine.PinnedArithmetic.CirclePower7137424
#check @AspisRefine.PinnedArithmetic.CirclePower14274848
#print axioms AspisRefine.PinnedArithmetic.CirclePower14274848
#check @AspisRefine.PinnedArithmetic.CirclePower28549696
#print axioms AspisRefine.PinnedArithmetic.CirclePower28549696
#check @AspisRefine.PinnedArithmetic.CirclePower57099392
#print axioms AspisRefine.PinnedArithmetic.CirclePower57099392
#check @AspisRefine.PinnedArithmetic.CirclePower114198784
#print axioms AspisRefine.PinnedArithmetic.CirclePower114198784
#check @AspisRefine.PinnedArithmetic.CirclePower228397568
#print axioms AspisRefine.PinnedArithmetic.CirclePower228397568
#check @AspisRefine.PinnedArithmetic.CirclePower456795136
#print axioms AspisRefine.PinnedArithmetic.CirclePower456795136
#check @AspisRefine.PinnedArithmetic.CirclePower913590272
#print axioms AspisRefine.PinnedArithmetic.CirclePower913590272
#check @AspisRefine.PinnedArithmetic.CirclePower753438720
#print axioms AspisRefine.PinnedArithmetic.CirclePower753438720
#check @AspisRefine.PinnedArithmetic.SecondGeometry20X0
#print axioms AspisRefine.PinnedArithmetic.SecondGeometry20X0
#check @AspisRefine.PinnedArithmetic.SecondGeometry20X1
#print axioms AspisRefine.PinnedArithmetic.SecondGeometry20X1
#check @AspisRefine.PinnedArithmetic.SecondGeometry20X2
#print axioms AspisRefine.PinnedArithmetic.SecondGeometry20X2
#check @AspisRefine.PinnedArithmetic.CirclePower247
#print axioms AspisRefine.PinnedArithmetic.CirclePower247
#check @AspisRefine.PinnedArithmetic.CirclePower494
#print axioms AspisRefine.PinnedArithmetic.CirclePower494
#check @AspisRefine.PinnedArithmetic.CirclePower988
#print axioms AspisRefine.PinnedArithmetic.CirclePower988
#check @AspisRefine.PinnedArithmetic.CirclePower989
#print axioms AspisRefine.PinnedArithmetic.CirclePower989
#check @AspisRefine.PinnedArithmetic.CirclePower1978
#print axioms AspisRefine.PinnedArithmetic.CirclePower1978
#check @AspisRefine.PinnedArithmetic.CirclePower1979
#print axioms AspisRefine.PinnedArithmetic.CirclePower1979
#check @AspisRefine.PinnedArithmetic.CirclePower3958
#print axioms AspisRefine.PinnedArithmetic.CirclePower3958
#check @AspisRefine.PinnedArithmetic.CirclePower7916
#print axioms AspisRefine.PinnedArithmetic.CirclePower7916
#check @AspisRefine.PinnedArithmetic.CirclePower7917
#print axioms AspisRefine.PinnedArithmetic.CirclePower7917
#check @AspisRefine.PinnedArithmetic.CirclePower15834
#print axioms AspisRefine.PinnedArithmetic.CirclePower15834
#check @AspisRefine.PinnedArithmetic.CirclePower31668
#print axioms AspisRefine.PinnedArithmetic.CirclePower31668
#check @AspisRefine.PinnedArithmetic.CirclePower31669
#print axioms AspisRefine.PinnedArithmetic.CirclePower31669
#check @AspisRefine.PinnedArithmetic.CirclePower63338
#print axioms AspisRefine.PinnedArithmetic.CirclePower63338
#check @AspisRefine.PinnedArithmetic.CirclePower126676
#print axioms AspisRefine.PinnedArithmetic.CirclePower126676
#check @AspisRefine.PinnedArithmetic.CirclePower253352
#print axioms AspisRefine.PinnedArithmetic.CirclePower253352
#check @AspisRefine.PinnedArithmetic.CirclePower506704
#print axioms AspisRefine.PinnedArithmetic.CirclePower506704
#check @AspisRefine.PinnedArithmetic.CirclePower1013408
#print axioms AspisRefine.PinnedArithmetic.CirclePower1013408
#check @AspisRefine.PinnedArithmetic.CirclePower2026816
#print axioms AspisRefine.PinnedArithmetic.CirclePower2026816
#check @AspisRefine.PinnedArithmetic.CirclePower4053632
#print axioms AspisRefine.PinnedArithmetic.CirclePower4053632
#check @AspisRefine.PinnedArithmetic.CirclePower8107264
#print axioms AspisRefine.PinnedArithmetic.CirclePower8107264
#check @AspisRefine.PinnedArithmetic.CirclePower16214528
#print axioms AspisRefine.PinnedArithmetic.CirclePower16214528
#check @AspisRefine.PinnedArithmetic.CirclePower32429056
#print axioms AspisRefine.PinnedArithmetic.CirclePower32429056
#check @AspisRefine.PinnedArithmetic.CirclePower64858112
#print axioms AspisRefine.PinnedArithmetic.CirclePower64858112
#check @AspisRefine.PinnedArithmetic.CirclePower143
#print axioms AspisRefine.PinnedArithmetic.CirclePower143
#check @AspisRefine.PinnedArithmetic.CirclePower286
#print axioms AspisRefine.PinnedArithmetic.CirclePower286
#check @AspisRefine.PinnedArithmetic.CirclePower572
#print axioms AspisRefine.PinnedArithmetic.CirclePower572
#check @AspisRefine.PinnedArithmetic.CirclePower573
#print axioms AspisRefine.PinnedArithmetic.CirclePower573
#check @AspisRefine.PinnedArithmetic.CirclePower1146
#print axioms AspisRefine.PinnedArithmetic.CirclePower1146
#check @AspisRefine.PinnedArithmetic.CirclePower1147
#print axioms AspisRefine.PinnedArithmetic.CirclePower1147
#check @AspisRefine.PinnedArithmetic.CirclePower2294
#print axioms AspisRefine.PinnedArithmetic.CirclePower2294
#check @AspisRefine.PinnedArithmetic.CirclePower2295
#print axioms AspisRefine.PinnedArithmetic.CirclePower2295
#check @AspisRefine.PinnedArithmetic.CirclePower4590
#print axioms AspisRefine.PinnedArithmetic.CirclePower4590
#check @AspisRefine.PinnedArithmetic.CirclePower9180
#print axioms AspisRefine.PinnedArithmetic.CirclePower9180
#check @AspisRefine.PinnedArithmetic.CirclePower9181
#print axioms AspisRefine.PinnedArithmetic.CirclePower9181
#check @AspisRefine.PinnedArithmetic.CirclePower18362
#print axioms AspisRefine.PinnedArithmetic.CirclePower18362
#check @AspisRefine.PinnedArithmetic.CirclePower18363
#print axioms AspisRefine.PinnedArithmetic.CirclePower18363
#check @AspisRefine.PinnedArithmetic.CirclePower36726
#print axioms AspisRefine.PinnedArithmetic.CirclePower36726
#check @AspisRefine.PinnedArithmetic.CirclePower73452
#print axioms AspisRefine.PinnedArithmetic.CirclePower73452
#check @AspisRefine.PinnedArithmetic.CirclePower73453
#print axioms AspisRefine.PinnedArithmetic.CirclePower73453
#check @AspisRefine.PinnedArithmetic.CirclePower146906
#print axioms AspisRefine.PinnedArithmetic.CirclePower146906
#check @AspisRefine.PinnedArithmetic.CirclePower293812
#print axioms AspisRefine.PinnedArithmetic.CirclePower293812
#check @AspisRefine.PinnedArithmetic.CirclePower293813
#print axioms AspisRefine.PinnedArithmetic.CirclePower293813
#check @AspisRefine.PinnedArithmetic.CirclePower587626
#print axioms AspisRefine.PinnedArithmetic.CirclePower587626
#check @AspisRefine.PinnedArithmetic.CirclePower1175252
#print axioms AspisRefine.PinnedArithmetic.CirclePower1175252
#check @AspisRefine.PinnedArithmetic.CirclePower2350504
#print axioms AspisRefine.PinnedArithmetic.CirclePower2350504
#check @AspisRefine.PinnedArithmetic.CirclePower4701008
#print axioms AspisRefine.PinnedArithmetic.CirclePower4701008
#check @AspisRefine.PinnedArithmetic.CirclePower9402016
#print axioms AspisRefine.PinnedArithmetic.CirclePower9402016
#check @AspisRefine.PinnedArithmetic.CirclePower18804032
#print axioms AspisRefine.PinnedArithmetic.CirclePower18804032
#check @AspisRefine.PinnedArithmetic.CirclePower37608064
#print axioms AspisRefine.PinnedArithmetic.CirclePower37608064
#check @AspisRefine.PinnedArithmetic.CirclePower75216128
#print axioms AspisRefine.PinnedArithmetic.CirclePower75216128
#check @AspisRefine.PinnedArithmetic.CirclePower150432256
#print axioms AspisRefine.PinnedArithmetic.CirclePower150432256
#check @AspisRefine.PinnedArithmetic.CirclePower300864512
#print axioms AspisRefine.PinnedArithmetic.CirclePower300864512
#check @AspisRefine.PinnedArithmetic.CirclePower601729024
#print axioms AspisRefine.PinnedArithmetic.CirclePower601729024
#check @AspisRefine.PinnedArithmetic.CirclePower129716224
#print axioms AspisRefine.PinnedArithmetic.CirclePower129716224
#check @AspisRefine.PinnedArithmetic.SecondGeometry21X0
#print axioms AspisRefine.PinnedArithmetic.SecondGeometry21X0
#check @AspisRefine.PinnedArithmetic.SecondGeometry21X1
#print axioms AspisRefine.PinnedArithmetic.SecondGeometry21X1
#check @AspisRefine.PinnedArithmetic.SecondGeometry21X2
#print axioms AspisRefine.PinnedArithmetic.SecondGeometry21X2
#check @AspisRefine.PinnedArithmetic.packed_second_selected
#print axioms AspisRefine.PinnedArithmetic.packed_second_selected
#check @AspisRefine.PinnedArithmetic.selected_final_fibre
#print axioms AspisRefine.PinnedArithmetic.selected_final_fibre
#check @AspisRefine.PinnedArithmetic.second_channels
#print axioms AspisRefine.PinnedArithmetic.second_channels
#check @AspisRefine.PinnedArithmetic.cubic_horner
#print axioms AspisRefine.PinnedArithmetic.cubic_horner
#check @AspisRefine.PinnedArithmetic.second_curve_horner
#print axioms AspisRefine.PinnedArithmetic.second_curve_horner
#check @AspisRefine.PinnedArithmetic.radix4_evaluate_normalized
#print axioms AspisRefine.PinnedArithmetic.radix4_evaluate_normalized
#check @AspisRefine.PinnedArithmetic.Second00Selected
#print axioms AspisRefine.PinnedArithmetic.Second00Selected
#check @AspisRefine.PinnedArithmetic.Second00Packed
#print axioms AspisRefine.PinnedArithmetic.Second00Packed
#check @AspisRefine.PinnedArithmetic.Second00Decode
#print axioms AspisRefine.PinnedArithmetic.Second00Decode
#check @AspisRefine.PinnedArithmetic.Second00Fibre
#print axioms AspisRefine.PinnedArithmetic.Second00Fibre
#check @AspisRefine.PinnedArithmetic.Second00X0
#print axioms AspisRefine.PinnedArithmetic.Second00X0
#check @AspisRefine.PinnedArithmetic.Second00X1
#print axioms AspisRefine.PinnedArithmetic.Second00X1
#check @AspisRefine.PinnedArithmetic.Second00X2
#print axioms AspisRefine.PinnedArithmetic.Second00X2
#check @AspisRefine.PinnedArithmetic.Second00Plus0
#print axioms AspisRefine.PinnedArithmetic.Second00Plus0
#check @AspisRefine.PinnedArithmetic.Second00Product0
#print axioms AspisRefine.PinnedArithmetic.Second00Product0
#check @AspisRefine.PinnedArithmetic.Second00Minus0
#print axioms AspisRefine.PinnedArithmetic.Second00Minus0
#check @AspisRefine.PinnedArithmetic.Second00Plus1
#print axioms AspisRefine.PinnedArithmetic.Second00Plus1
#check @AspisRefine.PinnedArithmetic.Second00Product1
#print axioms AspisRefine.PinnedArithmetic.Second00Product1
#check @AspisRefine.PinnedArithmetic.Second00Minus1
#print axioms AspisRefine.PinnedArithmetic.Second00Minus1
#check @AspisRefine.PinnedArithmetic.Second00Evaluation0
#print axioms AspisRefine.PinnedArithmetic.Second00Evaluation0
#check @AspisRefine.PinnedArithmetic.Second00EvalProduct1
#print axioms AspisRefine.PinnedArithmetic.Second00EvalProduct1
#check @AspisRefine.PinnedArithmetic.Second00Evaluation1
#print axioms AspisRefine.PinnedArithmetic.Second00Evaluation1
#check @AspisRefine.PinnedArithmetic.Second00Evaluation2
#print axioms AspisRefine.PinnedArithmetic.Second00Evaluation2
#check @AspisRefine.PinnedArithmetic.Second00EvalProduct3
#print axioms AspisRefine.PinnedArithmetic.Second00EvalProduct3
#check @AspisRefine.PinnedArithmetic.Second00Evaluation3
#print axioms AspisRefine.PinnedArithmetic.Second00Evaluation3
#check @AspisRefine.PinnedArithmetic.Second00Evaluation
#print axioms AspisRefine.PinnedArithmetic.Second00Evaluation
#check @AspisRefine.PinnedArithmetic.Second00HornerCell3
#print axioms AspisRefine.PinnedArithmetic.Second00HornerCell3
#check @AspisRefine.PinnedArithmetic.Second00HornerCell2
#print axioms AspisRefine.PinnedArithmetic.Second00HornerCell2
#check @AspisRefine.PinnedArithmetic.Second00HornerCell1
#print axioms AspisRefine.PinnedArithmetic.Second00HornerCell1
#check @AspisRefine.PinnedArithmetic.Second00HornerCell0
#print axioms AspisRefine.PinnedArithmetic.Second00HornerCell0
#check @AspisRefine.PinnedArithmetic.Second00Horner4
#print axioms AspisRefine.PinnedArithmetic.Second00Horner4
#check @AspisRefine.PinnedArithmetic.Second00Horner3
#print axioms AspisRefine.PinnedArithmetic.Second00Horner3
#check @AspisRefine.PinnedArithmetic.Second00Horner2
#print axioms AspisRefine.PinnedArithmetic.Second00Horner2
#check @AspisRefine.PinnedArithmetic.Second00Horner1
#print axioms AspisRefine.PinnedArithmetic.Second00Horner1
#check @AspisRefine.PinnedArithmetic.Second00Horner0
#print axioms AspisRefine.PinnedArithmetic.Second00Horner0
#check @AspisRefine.PinnedArithmetic.Second00Spine
#print axioms AspisRefine.PinnedArithmetic.Second00Spine
#check @AspisRefine.PinnedArithmetic.Second00Horner
#print axioms AspisRefine.PinnedArithmetic.Second00Horner
#check @AspisRefine.PinnedArithmetic.Second00Actual
#print axioms AspisRefine.PinnedArithmetic.Second00Actual
#check @AspisRefine.PinnedArithmetic.Second01Selected
#print axioms AspisRefine.PinnedArithmetic.Second01Selected
#check @AspisRefine.PinnedArithmetic.Second01Packed
#print axioms AspisRefine.PinnedArithmetic.Second01Packed
#check @AspisRefine.PinnedArithmetic.Second01Decode
#print axioms AspisRefine.PinnedArithmetic.Second01Decode
#check @AspisRefine.PinnedArithmetic.Second01Fibre
#print axioms AspisRefine.PinnedArithmetic.Second01Fibre
#check @AspisRefine.PinnedArithmetic.Second01X0
#print axioms AspisRefine.PinnedArithmetic.Second01X0
#check @AspisRefine.PinnedArithmetic.Second01X1
#print axioms AspisRefine.PinnedArithmetic.Second01X1
#check @AspisRefine.PinnedArithmetic.Second01X2
#print axioms AspisRefine.PinnedArithmetic.Second01X2
#check @AspisRefine.PinnedArithmetic.Second01Plus0
#print axioms AspisRefine.PinnedArithmetic.Second01Plus0
#check @AspisRefine.PinnedArithmetic.Second01Product0
#print axioms AspisRefine.PinnedArithmetic.Second01Product0
#check @AspisRefine.PinnedArithmetic.Second01Minus0
#print axioms AspisRefine.PinnedArithmetic.Second01Minus0
#check @AspisRefine.PinnedArithmetic.Second01Plus1
#print axioms AspisRefine.PinnedArithmetic.Second01Plus1
#check @AspisRefine.PinnedArithmetic.Second01Product1
#print axioms AspisRefine.PinnedArithmetic.Second01Product1
#check @AspisRefine.PinnedArithmetic.Second01Minus1
#print axioms AspisRefine.PinnedArithmetic.Second01Minus1
#check @AspisRefine.PinnedArithmetic.Second01Evaluation0
#print axioms AspisRefine.PinnedArithmetic.Second01Evaluation0
#check @AspisRefine.PinnedArithmetic.Second01EvalProduct1
#print axioms AspisRefine.PinnedArithmetic.Second01EvalProduct1
#check @AspisRefine.PinnedArithmetic.Second01Evaluation1
#print axioms AspisRefine.PinnedArithmetic.Second01Evaluation1
#check @AspisRefine.PinnedArithmetic.Second01Evaluation2
#print axioms AspisRefine.PinnedArithmetic.Second01Evaluation2
#check @AspisRefine.PinnedArithmetic.Second01EvalProduct3
#print axioms AspisRefine.PinnedArithmetic.Second01EvalProduct3
#check @AspisRefine.PinnedArithmetic.Second01Evaluation3
#print axioms AspisRefine.PinnedArithmetic.Second01Evaluation3
#check @AspisRefine.PinnedArithmetic.Second01Evaluation
#print axioms AspisRefine.PinnedArithmetic.Second01Evaluation
#check @AspisRefine.PinnedArithmetic.Second01HornerCell3
#print axioms AspisRefine.PinnedArithmetic.Second01HornerCell3
#check @AspisRefine.PinnedArithmetic.Second01HornerCell2
#print axioms AspisRefine.PinnedArithmetic.Second01HornerCell2
#check @AspisRefine.PinnedArithmetic.Second01HornerCell1
#print axioms AspisRefine.PinnedArithmetic.Second01HornerCell1
#check @AspisRefine.PinnedArithmetic.Second01HornerCell0
#print axioms AspisRefine.PinnedArithmetic.Second01HornerCell0
#check @AspisRefine.PinnedArithmetic.Second01Horner4
#print axioms AspisRefine.PinnedArithmetic.Second01Horner4
#check @AspisRefine.PinnedArithmetic.Second01Horner3
#print axioms AspisRefine.PinnedArithmetic.Second01Horner3
#check @AspisRefine.PinnedArithmetic.Second01Horner2
#print axioms AspisRefine.PinnedArithmetic.Second01Horner2
#check @AspisRefine.PinnedArithmetic.Second01Horner1
#print axioms AspisRefine.PinnedArithmetic.Second01Horner1
#check @AspisRefine.PinnedArithmetic.Second01Horner0
#print axioms AspisRefine.PinnedArithmetic.Second01Horner0
#check @AspisRefine.PinnedArithmetic.Second01Spine
#print axioms AspisRefine.PinnedArithmetic.Second01Spine
#check @AspisRefine.PinnedArithmetic.Second01Horner
#print axioms AspisRefine.PinnedArithmetic.Second01Horner
#check @AspisRefine.PinnedArithmetic.Second01Actual
#print axioms AspisRefine.PinnedArithmetic.Second01Actual
#check @AspisRefine.PinnedArithmetic.Second02Selected
#print axioms AspisRefine.PinnedArithmetic.Second02Selected
#check @AspisRefine.PinnedArithmetic.Second02Packed
#print axioms AspisRefine.PinnedArithmetic.Second02Packed
#check @AspisRefine.PinnedArithmetic.Second02Decode
#print axioms AspisRefine.PinnedArithmetic.Second02Decode
#check @AspisRefine.PinnedArithmetic.Second02Fibre
#print axioms AspisRefine.PinnedArithmetic.Second02Fibre
#check @AspisRefine.PinnedArithmetic.Second02X0
#print axioms AspisRefine.PinnedArithmetic.Second02X0
#check @AspisRefine.PinnedArithmetic.Second02X1
#print axioms AspisRefine.PinnedArithmetic.Second02X1
#check @AspisRefine.PinnedArithmetic.Second02X2
#print axioms AspisRefine.PinnedArithmetic.Second02X2
#check @AspisRefine.PinnedArithmetic.Second02Plus0
#print axioms AspisRefine.PinnedArithmetic.Second02Plus0
#check @AspisRefine.PinnedArithmetic.Second02Product0
#print axioms AspisRefine.PinnedArithmetic.Second02Product0
#check @AspisRefine.PinnedArithmetic.Second02Minus0
#print axioms AspisRefine.PinnedArithmetic.Second02Minus0
#check @AspisRefine.PinnedArithmetic.Second02Plus1
#print axioms AspisRefine.PinnedArithmetic.Second02Plus1
#check @AspisRefine.PinnedArithmetic.Second02Product1
#print axioms AspisRefine.PinnedArithmetic.Second02Product1
#check @AspisRefine.PinnedArithmetic.Second02Minus1
#print axioms AspisRefine.PinnedArithmetic.Second02Minus1
#check @AspisRefine.PinnedArithmetic.Second02Evaluation0
#print axioms AspisRefine.PinnedArithmetic.Second02Evaluation0
#check @AspisRefine.PinnedArithmetic.Second02EvalProduct1
#print axioms AspisRefine.PinnedArithmetic.Second02EvalProduct1
#check @AspisRefine.PinnedArithmetic.Second02Evaluation1
#print axioms AspisRefine.PinnedArithmetic.Second02Evaluation1
#check @AspisRefine.PinnedArithmetic.Second02Evaluation2
#print axioms AspisRefine.PinnedArithmetic.Second02Evaluation2
#check @AspisRefine.PinnedArithmetic.Second02EvalProduct3
#print axioms AspisRefine.PinnedArithmetic.Second02EvalProduct3
#check @AspisRefine.PinnedArithmetic.Second02Evaluation3
#print axioms AspisRefine.PinnedArithmetic.Second02Evaluation3
#check @AspisRefine.PinnedArithmetic.Second02Evaluation
#print axioms AspisRefine.PinnedArithmetic.Second02Evaluation
#check @AspisRefine.PinnedArithmetic.Second02HornerCell3
#print axioms AspisRefine.PinnedArithmetic.Second02HornerCell3
#check @AspisRefine.PinnedArithmetic.Second02HornerCell2
#print axioms AspisRefine.PinnedArithmetic.Second02HornerCell2
#check @AspisRefine.PinnedArithmetic.Second02HornerCell1
#print axioms AspisRefine.PinnedArithmetic.Second02HornerCell1
#check @AspisRefine.PinnedArithmetic.Second02HornerCell0
#print axioms AspisRefine.PinnedArithmetic.Second02HornerCell0
#check @AspisRefine.PinnedArithmetic.Second02Horner4
#print axioms AspisRefine.PinnedArithmetic.Second02Horner4
#check @AspisRefine.PinnedArithmetic.Second02Horner3
#print axioms AspisRefine.PinnedArithmetic.Second02Horner3
#check @AspisRefine.PinnedArithmetic.Second02Horner2
#print axioms AspisRefine.PinnedArithmetic.Second02Horner2
#check @AspisRefine.PinnedArithmetic.Second02Horner1
#print axioms AspisRefine.PinnedArithmetic.Second02Horner1
#check @AspisRefine.PinnedArithmetic.Second02Horner0
#print axioms AspisRefine.PinnedArithmetic.Second02Horner0
#check @AspisRefine.PinnedArithmetic.Second02Spine
#print axioms AspisRefine.PinnedArithmetic.Second02Spine
#check @AspisRefine.PinnedArithmetic.Second02Horner
#print axioms AspisRefine.PinnedArithmetic.Second02Horner
#check @AspisRefine.PinnedArithmetic.Second02Actual
#print axioms AspisRefine.PinnedArithmetic.Second02Actual
#check @AspisRefine.PinnedArithmetic.Second03Selected
#print axioms AspisRefine.PinnedArithmetic.Second03Selected
#check @AspisRefine.PinnedArithmetic.Second03Packed
#print axioms AspisRefine.PinnedArithmetic.Second03Packed
#check @AspisRefine.PinnedArithmetic.Second03Decode
#print axioms AspisRefine.PinnedArithmetic.Second03Decode
#check @AspisRefine.PinnedArithmetic.Second03Fibre
#print axioms AspisRefine.PinnedArithmetic.Second03Fibre
#check @AspisRefine.PinnedArithmetic.Second03X0
#print axioms AspisRefine.PinnedArithmetic.Second03X0
#check @AspisRefine.PinnedArithmetic.Second03X1
#print axioms AspisRefine.PinnedArithmetic.Second03X1
#check @AspisRefine.PinnedArithmetic.Second03X2
#print axioms AspisRefine.PinnedArithmetic.Second03X2
#check @AspisRefine.PinnedArithmetic.Second03Plus0
#print axioms AspisRefine.PinnedArithmetic.Second03Plus0
#check @AspisRefine.PinnedArithmetic.Second03Product0
#print axioms AspisRefine.PinnedArithmetic.Second03Product0
#check @AspisRefine.PinnedArithmetic.Second03Minus0
#print axioms AspisRefine.PinnedArithmetic.Second03Minus0
#check @AspisRefine.PinnedArithmetic.Second03Plus1
#print axioms AspisRefine.PinnedArithmetic.Second03Plus1
#check @AspisRefine.PinnedArithmetic.Second03Product1
#print axioms AspisRefine.PinnedArithmetic.Second03Product1
#check @AspisRefine.PinnedArithmetic.Second03Minus1
#print axioms AspisRefine.PinnedArithmetic.Second03Minus1
#check @AspisRefine.PinnedArithmetic.Second03Evaluation0
#print axioms AspisRefine.PinnedArithmetic.Second03Evaluation0
#check @AspisRefine.PinnedArithmetic.Second03EvalProduct1
#print axioms AspisRefine.PinnedArithmetic.Second03EvalProduct1
#check @AspisRefine.PinnedArithmetic.Second03Evaluation1
#print axioms AspisRefine.PinnedArithmetic.Second03Evaluation1
#check @AspisRefine.PinnedArithmetic.Second03Evaluation2
#print axioms AspisRefine.PinnedArithmetic.Second03Evaluation2
#check @AspisRefine.PinnedArithmetic.Second03EvalProduct3
#print axioms AspisRefine.PinnedArithmetic.Second03EvalProduct3
#check @AspisRefine.PinnedArithmetic.Second03Evaluation3
#print axioms AspisRefine.PinnedArithmetic.Second03Evaluation3
#check @AspisRefine.PinnedArithmetic.Second03Evaluation
#print axioms AspisRefine.PinnedArithmetic.Second03Evaluation
#check @AspisRefine.PinnedArithmetic.Second03HornerCell3
#print axioms AspisRefine.PinnedArithmetic.Second03HornerCell3
#check @AspisRefine.PinnedArithmetic.Second03HornerCell2
#print axioms AspisRefine.PinnedArithmetic.Second03HornerCell2
#check @AspisRefine.PinnedArithmetic.Second03HornerCell1
#print axioms AspisRefine.PinnedArithmetic.Second03HornerCell1
#check @AspisRefine.PinnedArithmetic.Second03HornerCell0
#print axioms AspisRefine.PinnedArithmetic.Second03HornerCell0
#check @AspisRefine.PinnedArithmetic.Second03Horner4
#print axioms AspisRefine.PinnedArithmetic.Second03Horner4
#check @AspisRefine.PinnedArithmetic.Second03Horner3
#print axioms AspisRefine.PinnedArithmetic.Second03Horner3
#check @AspisRefine.PinnedArithmetic.Second03Horner2
#print axioms AspisRefine.PinnedArithmetic.Second03Horner2
#check @AspisRefine.PinnedArithmetic.Second03Horner1
#print axioms AspisRefine.PinnedArithmetic.Second03Horner1
#check @AspisRefine.PinnedArithmetic.Second03Horner0
#print axioms AspisRefine.PinnedArithmetic.Second03Horner0
#check @AspisRefine.PinnedArithmetic.Second03Spine
#print axioms AspisRefine.PinnedArithmetic.Second03Spine
#check @AspisRefine.PinnedArithmetic.Second03Horner
#print axioms AspisRefine.PinnedArithmetic.Second03Horner
#check @AspisRefine.PinnedArithmetic.Second03Actual
#print axioms AspisRefine.PinnedArithmetic.Second03Actual
#check @AspisRefine.PinnedArithmetic.Second04Selected
#print axioms AspisRefine.PinnedArithmetic.Second04Selected
#check @AspisRefine.PinnedArithmetic.Second04Packed
#print axioms AspisRefine.PinnedArithmetic.Second04Packed
#check @AspisRefine.PinnedArithmetic.Second04Decode
#print axioms AspisRefine.PinnedArithmetic.Second04Decode
#check @AspisRefine.PinnedArithmetic.Second04Fibre
#print axioms AspisRefine.PinnedArithmetic.Second04Fibre
#check @AspisRefine.PinnedArithmetic.Second04X0
#print axioms AspisRefine.PinnedArithmetic.Second04X0
#check @AspisRefine.PinnedArithmetic.Second04X1
#print axioms AspisRefine.PinnedArithmetic.Second04X1
#check @AspisRefine.PinnedArithmetic.Second04X2
#print axioms AspisRefine.PinnedArithmetic.Second04X2
#check @AspisRefine.PinnedArithmetic.Second04Plus0
#print axioms AspisRefine.PinnedArithmetic.Second04Plus0
#check @AspisRefine.PinnedArithmetic.Second04Product0
#print axioms AspisRefine.PinnedArithmetic.Second04Product0
#check @AspisRefine.PinnedArithmetic.Second04Minus0
#print axioms AspisRefine.PinnedArithmetic.Second04Minus0
#check @AspisRefine.PinnedArithmetic.Second04Plus1
#print axioms AspisRefine.PinnedArithmetic.Second04Plus1
#check @AspisRefine.PinnedArithmetic.Second04Product1
#print axioms AspisRefine.PinnedArithmetic.Second04Product1
#check @AspisRefine.PinnedArithmetic.Second04Minus1
#print axioms AspisRefine.PinnedArithmetic.Second04Minus1
#check @AspisRefine.PinnedArithmetic.Second04Evaluation0
#print axioms AspisRefine.PinnedArithmetic.Second04Evaluation0
#check @AspisRefine.PinnedArithmetic.Second04EvalProduct1
#print axioms AspisRefine.PinnedArithmetic.Second04EvalProduct1
#check @AspisRefine.PinnedArithmetic.Second04Evaluation1
#print axioms AspisRefine.PinnedArithmetic.Second04Evaluation1
#check @AspisRefine.PinnedArithmetic.Second04Evaluation2
#print axioms AspisRefine.PinnedArithmetic.Second04Evaluation2
#check @AspisRefine.PinnedArithmetic.Second04EvalProduct3
#print axioms AspisRefine.PinnedArithmetic.Second04EvalProduct3
#check @AspisRefine.PinnedArithmetic.Second04Evaluation3
#print axioms AspisRefine.PinnedArithmetic.Second04Evaluation3
#check @AspisRefine.PinnedArithmetic.Second04Evaluation
#print axioms AspisRefine.PinnedArithmetic.Second04Evaluation
#check @AspisRefine.PinnedArithmetic.Second04HornerCell3
#print axioms AspisRefine.PinnedArithmetic.Second04HornerCell3
#check @AspisRefine.PinnedArithmetic.Second04HornerCell2
#print axioms AspisRefine.PinnedArithmetic.Second04HornerCell2
#check @AspisRefine.PinnedArithmetic.Second04HornerCell1
#print axioms AspisRefine.PinnedArithmetic.Second04HornerCell1
#check @AspisRefine.PinnedArithmetic.Second04HornerCell0
#print axioms AspisRefine.PinnedArithmetic.Second04HornerCell0
#check @AspisRefine.PinnedArithmetic.Second04Horner4
#print axioms AspisRefine.PinnedArithmetic.Second04Horner4
#check @AspisRefine.PinnedArithmetic.Second04Horner3
#print axioms AspisRefine.PinnedArithmetic.Second04Horner3
#check @AspisRefine.PinnedArithmetic.Second04Horner2
#print axioms AspisRefine.PinnedArithmetic.Second04Horner2
#check @AspisRefine.PinnedArithmetic.Second04Horner1
#print axioms AspisRefine.PinnedArithmetic.Second04Horner1
#check @AspisRefine.PinnedArithmetic.Second04Horner0
#print axioms AspisRefine.PinnedArithmetic.Second04Horner0
#check @AspisRefine.PinnedArithmetic.Second04Spine
#print axioms AspisRefine.PinnedArithmetic.Second04Spine
#check @AspisRefine.PinnedArithmetic.Second04Horner
#print axioms AspisRefine.PinnedArithmetic.Second04Horner
#check @AspisRefine.PinnedArithmetic.Second04Actual
#print axioms AspisRefine.PinnedArithmetic.Second04Actual
#check @AspisRefine.PinnedArithmetic.Second05Selected
#print axioms AspisRefine.PinnedArithmetic.Second05Selected
#check @AspisRefine.PinnedArithmetic.Second05Packed
#print axioms AspisRefine.PinnedArithmetic.Second05Packed
#check @AspisRefine.PinnedArithmetic.Second05Decode
#print axioms AspisRefine.PinnedArithmetic.Second05Decode
#check @AspisRefine.PinnedArithmetic.Second05Fibre
#print axioms AspisRefine.PinnedArithmetic.Second05Fibre
#check @AspisRefine.PinnedArithmetic.Second05X0
#print axioms AspisRefine.PinnedArithmetic.Second05X0
#check @AspisRefine.PinnedArithmetic.Second05X1
#print axioms AspisRefine.PinnedArithmetic.Second05X1
#check @AspisRefine.PinnedArithmetic.Second05X2
#print axioms AspisRefine.PinnedArithmetic.Second05X2
#check @AspisRefine.PinnedArithmetic.Second05Plus0
#print axioms AspisRefine.PinnedArithmetic.Second05Plus0
#check @AspisRefine.PinnedArithmetic.Second05Product0
#print axioms AspisRefine.PinnedArithmetic.Second05Product0
#check @AspisRefine.PinnedArithmetic.Second05Minus0
#print axioms AspisRefine.PinnedArithmetic.Second05Minus0
#check @AspisRefine.PinnedArithmetic.Second05Plus1
#print axioms AspisRefine.PinnedArithmetic.Second05Plus1
#check @AspisRefine.PinnedArithmetic.Second05Product1
#print axioms AspisRefine.PinnedArithmetic.Second05Product1
#check @AspisRefine.PinnedArithmetic.Second05Minus1
#print axioms AspisRefine.PinnedArithmetic.Second05Minus1
#check @AspisRefine.PinnedArithmetic.Second05Evaluation0
#print axioms AspisRefine.PinnedArithmetic.Second05Evaluation0
#check @AspisRefine.PinnedArithmetic.Second05EvalProduct1
#print axioms AspisRefine.PinnedArithmetic.Second05EvalProduct1
#check @AspisRefine.PinnedArithmetic.Second05Evaluation1
#print axioms AspisRefine.PinnedArithmetic.Second05Evaluation1
#check @AspisRefine.PinnedArithmetic.Second05Evaluation2
#print axioms AspisRefine.PinnedArithmetic.Second05Evaluation2
#check @AspisRefine.PinnedArithmetic.Second05EvalProduct3
#print axioms AspisRefine.PinnedArithmetic.Second05EvalProduct3
#check @AspisRefine.PinnedArithmetic.Second05Evaluation3
#print axioms AspisRefine.PinnedArithmetic.Second05Evaluation3
#check @AspisRefine.PinnedArithmetic.Second05Evaluation
#print axioms AspisRefine.PinnedArithmetic.Second05Evaluation
#check @AspisRefine.PinnedArithmetic.Second05HornerCell3
#print axioms AspisRefine.PinnedArithmetic.Second05HornerCell3
#check @AspisRefine.PinnedArithmetic.Second05HornerCell2
#print axioms AspisRefine.PinnedArithmetic.Second05HornerCell2
#check @AspisRefine.PinnedArithmetic.Second05HornerCell1
#print axioms AspisRefine.PinnedArithmetic.Second05HornerCell1
#check @AspisRefine.PinnedArithmetic.Second05HornerCell0
#print axioms AspisRefine.PinnedArithmetic.Second05HornerCell0
#check @AspisRefine.PinnedArithmetic.Second05Horner4
#print axioms AspisRefine.PinnedArithmetic.Second05Horner4
#check @AspisRefine.PinnedArithmetic.Second05Horner3
#print axioms AspisRefine.PinnedArithmetic.Second05Horner3
#check @AspisRefine.PinnedArithmetic.Second05Horner2
#print axioms AspisRefine.PinnedArithmetic.Second05Horner2
#check @AspisRefine.PinnedArithmetic.Second05Horner1
#print axioms AspisRefine.PinnedArithmetic.Second05Horner1
#check @AspisRefine.PinnedArithmetic.Second05Horner0
#print axioms AspisRefine.PinnedArithmetic.Second05Horner0
#check @AspisRefine.PinnedArithmetic.Second05Spine
#print axioms AspisRefine.PinnedArithmetic.Second05Spine
#check @AspisRefine.PinnedArithmetic.Second05Horner
#print axioms AspisRefine.PinnedArithmetic.Second05Horner
#check @AspisRefine.PinnedArithmetic.Second05Actual
#print axioms AspisRefine.PinnedArithmetic.Second05Actual
#check @AspisRefine.PinnedArithmetic.Second06Selected
#print axioms AspisRefine.PinnedArithmetic.Second06Selected
#check @AspisRefine.PinnedArithmetic.Second06Packed
#print axioms AspisRefine.PinnedArithmetic.Second06Packed
#check @AspisRefine.PinnedArithmetic.Second06Decode
#print axioms AspisRefine.PinnedArithmetic.Second06Decode
#check @AspisRefine.PinnedArithmetic.Second06Fibre
#print axioms AspisRefine.PinnedArithmetic.Second06Fibre
#check @AspisRefine.PinnedArithmetic.Second06X0
#print axioms AspisRefine.PinnedArithmetic.Second06X0
#check @AspisRefine.PinnedArithmetic.Second06X1
#print axioms AspisRefine.PinnedArithmetic.Second06X1
#check @AspisRefine.PinnedArithmetic.Second06X2
#print axioms AspisRefine.PinnedArithmetic.Second06X2
#check @AspisRefine.PinnedArithmetic.Second06Plus0
#print axioms AspisRefine.PinnedArithmetic.Second06Plus0
#check @AspisRefine.PinnedArithmetic.Second06Product0
#print axioms AspisRefine.PinnedArithmetic.Second06Product0
#check @AspisRefine.PinnedArithmetic.Second06Minus0
#print axioms AspisRefine.PinnedArithmetic.Second06Minus0
#check @AspisRefine.PinnedArithmetic.Second06Plus1
#print axioms AspisRefine.PinnedArithmetic.Second06Plus1
#check @AspisRefine.PinnedArithmetic.Second06Product1
#print axioms AspisRefine.PinnedArithmetic.Second06Product1
#check @AspisRefine.PinnedArithmetic.Second06Minus1
#print axioms AspisRefine.PinnedArithmetic.Second06Minus1
#check @AspisRefine.PinnedArithmetic.Second06Evaluation0
#print axioms AspisRefine.PinnedArithmetic.Second06Evaluation0
#check @AspisRefine.PinnedArithmetic.Second06EvalProduct1
#print axioms AspisRefine.PinnedArithmetic.Second06EvalProduct1
#check @AspisRefine.PinnedArithmetic.Second06Evaluation1
#print axioms AspisRefine.PinnedArithmetic.Second06Evaluation1
#check @AspisRefine.PinnedArithmetic.Second06Evaluation2
#print axioms AspisRefine.PinnedArithmetic.Second06Evaluation2
#check @AspisRefine.PinnedArithmetic.Second06EvalProduct3
#print axioms AspisRefine.PinnedArithmetic.Second06EvalProduct3
#check @AspisRefine.PinnedArithmetic.Second06Evaluation3
#print axioms AspisRefine.PinnedArithmetic.Second06Evaluation3
#check @AspisRefine.PinnedArithmetic.Second06Evaluation
#print axioms AspisRefine.PinnedArithmetic.Second06Evaluation
#check @AspisRefine.PinnedArithmetic.Second06HornerCell3
#print axioms AspisRefine.PinnedArithmetic.Second06HornerCell3
#check @AspisRefine.PinnedArithmetic.Second06HornerCell2
#print axioms AspisRefine.PinnedArithmetic.Second06HornerCell2
#check @AspisRefine.PinnedArithmetic.Second06HornerCell1
#print axioms AspisRefine.PinnedArithmetic.Second06HornerCell1
#check @AspisRefine.PinnedArithmetic.Second06HornerCell0
#print axioms AspisRefine.PinnedArithmetic.Second06HornerCell0
#check @AspisRefine.PinnedArithmetic.Second06Horner4
#print axioms AspisRefine.PinnedArithmetic.Second06Horner4
#check @AspisRefine.PinnedArithmetic.Second06Horner3
#print axioms AspisRefine.PinnedArithmetic.Second06Horner3
#check @AspisRefine.PinnedArithmetic.Second06Horner2
#print axioms AspisRefine.PinnedArithmetic.Second06Horner2
#check @AspisRefine.PinnedArithmetic.Second06Horner1
#print axioms AspisRefine.PinnedArithmetic.Second06Horner1
#check @AspisRefine.PinnedArithmetic.Second06Horner0
#print axioms AspisRefine.PinnedArithmetic.Second06Horner0
#check @AspisRefine.PinnedArithmetic.Second06Spine
#print axioms AspisRefine.PinnedArithmetic.Second06Spine
#check @AspisRefine.PinnedArithmetic.Second06Horner
#print axioms AspisRefine.PinnedArithmetic.Second06Horner
#check @AspisRefine.PinnedArithmetic.Second06Actual
#print axioms AspisRefine.PinnedArithmetic.Second06Actual
#check @AspisRefine.PinnedArithmetic.Second07Selected
#print axioms AspisRefine.PinnedArithmetic.Second07Selected
#check @AspisRefine.PinnedArithmetic.Second07Packed
#print axioms AspisRefine.PinnedArithmetic.Second07Packed
#check @AspisRefine.PinnedArithmetic.Second07Decode
#print axioms AspisRefine.PinnedArithmetic.Second07Decode
#check @AspisRefine.PinnedArithmetic.Second07Fibre
#print axioms AspisRefine.PinnedArithmetic.Second07Fibre
#check @AspisRefine.PinnedArithmetic.Second07X0
#print axioms AspisRefine.PinnedArithmetic.Second07X0
#check @AspisRefine.PinnedArithmetic.Second07X1
#print axioms AspisRefine.PinnedArithmetic.Second07X1
#check @AspisRefine.PinnedArithmetic.Second07X2
#print axioms AspisRefine.PinnedArithmetic.Second07X2
#check @AspisRefine.PinnedArithmetic.Second07Plus0
#print axioms AspisRefine.PinnedArithmetic.Second07Plus0
#check @AspisRefine.PinnedArithmetic.Second07Product0
#print axioms AspisRefine.PinnedArithmetic.Second07Product0
#check @AspisRefine.PinnedArithmetic.Second07Minus0
#print axioms AspisRefine.PinnedArithmetic.Second07Minus0
#check @AspisRefine.PinnedArithmetic.Second07Plus1
#print axioms AspisRefine.PinnedArithmetic.Second07Plus1
#check @AspisRefine.PinnedArithmetic.Second07Product1
#print axioms AspisRefine.PinnedArithmetic.Second07Product1
#check @AspisRefine.PinnedArithmetic.Second07Minus1
#print axioms AspisRefine.PinnedArithmetic.Second07Minus1
#check @AspisRefine.PinnedArithmetic.Second07Evaluation0
#print axioms AspisRefine.PinnedArithmetic.Second07Evaluation0
#check @AspisRefine.PinnedArithmetic.Second07EvalProduct1
#print axioms AspisRefine.PinnedArithmetic.Second07EvalProduct1
#check @AspisRefine.PinnedArithmetic.Second07Evaluation1
#print axioms AspisRefine.PinnedArithmetic.Second07Evaluation1
#check @AspisRefine.PinnedArithmetic.Second07Evaluation2
#print axioms AspisRefine.PinnedArithmetic.Second07Evaluation2
#check @AspisRefine.PinnedArithmetic.Second07EvalProduct3
#print axioms AspisRefine.PinnedArithmetic.Second07EvalProduct3
#check @AspisRefine.PinnedArithmetic.Second07Evaluation3
#print axioms AspisRefine.PinnedArithmetic.Second07Evaluation3
#check @AspisRefine.PinnedArithmetic.Second07Evaluation
#print axioms AspisRefine.PinnedArithmetic.Second07Evaluation
#check @AspisRefine.PinnedArithmetic.Second07HornerCell3
#print axioms AspisRefine.PinnedArithmetic.Second07HornerCell3
#check @AspisRefine.PinnedArithmetic.Second07HornerCell2
#print axioms AspisRefine.PinnedArithmetic.Second07HornerCell2
#check @AspisRefine.PinnedArithmetic.Second07HornerCell1
#print axioms AspisRefine.PinnedArithmetic.Second07HornerCell1
#check @AspisRefine.PinnedArithmetic.Second07HornerCell0
#print axioms AspisRefine.PinnedArithmetic.Second07HornerCell0
#check @AspisRefine.PinnedArithmetic.Second07Horner4
#print axioms AspisRefine.PinnedArithmetic.Second07Horner4
#check @AspisRefine.PinnedArithmetic.Second07Horner3
#print axioms AspisRefine.PinnedArithmetic.Second07Horner3
#check @AspisRefine.PinnedArithmetic.Second07Horner2
#print axioms AspisRefine.PinnedArithmetic.Second07Horner2
#check @AspisRefine.PinnedArithmetic.Second07Horner1
#print axioms AspisRefine.PinnedArithmetic.Second07Horner1
#check @AspisRefine.PinnedArithmetic.Second07Horner0
#print axioms AspisRefine.PinnedArithmetic.Second07Horner0
#check @AspisRefine.PinnedArithmetic.Second07Spine
#print axioms AspisRefine.PinnedArithmetic.Second07Spine
#check @AspisRefine.PinnedArithmetic.Second07Horner
#print axioms AspisRefine.PinnedArithmetic.Second07Horner
#check @AspisRefine.PinnedArithmetic.Second07Actual
#print axioms AspisRefine.PinnedArithmetic.Second07Actual
#check @AspisRefine.PinnedArithmetic.Second08Selected
#print axioms AspisRefine.PinnedArithmetic.Second08Selected
#check @AspisRefine.PinnedArithmetic.Second08Packed
#print axioms AspisRefine.PinnedArithmetic.Second08Packed
#check @AspisRefine.PinnedArithmetic.Second08Decode
#print axioms AspisRefine.PinnedArithmetic.Second08Decode
#check @AspisRefine.PinnedArithmetic.Second08Fibre
#print axioms AspisRefine.PinnedArithmetic.Second08Fibre
#check @AspisRefine.PinnedArithmetic.Second08X0
#print axioms AspisRefine.PinnedArithmetic.Second08X0
#check @AspisRefine.PinnedArithmetic.Second08X1
#print axioms AspisRefine.PinnedArithmetic.Second08X1
#check @AspisRefine.PinnedArithmetic.Second08X2
#print axioms AspisRefine.PinnedArithmetic.Second08X2
#check @AspisRefine.PinnedArithmetic.Second08Plus0
#print axioms AspisRefine.PinnedArithmetic.Second08Plus0
#check @AspisRefine.PinnedArithmetic.Second08Product0
#print axioms AspisRefine.PinnedArithmetic.Second08Product0
#check @AspisRefine.PinnedArithmetic.Second08Minus0
#print axioms AspisRefine.PinnedArithmetic.Second08Minus0
#check @AspisRefine.PinnedArithmetic.Second08Plus1
#print axioms AspisRefine.PinnedArithmetic.Second08Plus1
#check @AspisRefine.PinnedArithmetic.Second08Product1
#print axioms AspisRefine.PinnedArithmetic.Second08Product1
#check @AspisRefine.PinnedArithmetic.Second08Minus1
#print axioms AspisRefine.PinnedArithmetic.Second08Minus1
#check @AspisRefine.PinnedArithmetic.Second08Evaluation0
#print axioms AspisRefine.PinnedArithmetic.Second08Evaluation0
#check @AspisRefine.PinnedArithmetic.Second08EvalProduct1
#print axioms AspisRefine.PinnedArithmetic.Second08EvalProduct1
#check @AspisRefine.PinnedArithmetic.Second08Evaluation1
#print axioms AspisRefine.PinnedArithmetic.Second08Evaluation1
#check @AspisRefine.PinnedArithmetic.Second08Evaluation2
#print axioms AspisRefine.PinnedArithmetic.Second08Evaluation2
#check @AspisRefine.PinnedArithmetic.Second08EvalProduct3
#print axioms AspisRefine.PinnedArithmetic.Second08EvalProduct3
#check @AspisRefine.PinnedArithmetic.Second08Evaluation3
#print axioms AspisRefine.PinnedArithmetic.Second08Evaluation3
#check @AspisRefine.PinnedArithmetic.Second08Evaluation
#print axioms AspisRefine.PinnedArithmetic.Second08Evaluation
#check @AspisRefine.PinnedArithmetic.Second08HornerCell3
#print axioms AspisRefine.PinnedArithmetic.Second08HornerCell3
#check @AspisRefine.PinnedArithmetic.Second08HornerCell2
#print axioms AspisRefine.PinnedArithmetic.Second08HornerCell2
#check @AspisRefine.PinnedArithmetic.Second08HornerCell1
#print axioms AspisRefine.PinnedArithmetic.Second08HornerCell1
#check @AspisRefine.PinnedArithmetic.Second08HornerCell0
#print axioms AspisRefine.PinnedArithmetic.Second08HornerCell0
#check @AspisRefine.PinnedArithmetic.Second08Horner4
#print axioms AspisRefine.PinnedArithmetic.Second08Horner4
#check @AspisRefine.PinnedArithmetic.Second08Horner3
#print axioms AspisRefine.PinnedArithmetic.Second08Horner3
#check @AspisRefine.PinnedArithmetic.Second08Horner2
#print axioms AspisRefine.PinnedArithmetic.Second08Horner2
#check @AspisRefine.PinnedArithmetic.Second08Horner1
#print axioms AspisRefine.PinnedArithmetic.Second08Horner1
#check @AspisRefine.PinnedArithmetic.Second08Horner0
#print axioms AspisRefine.PinnedArithmetic.Second08Horner0
#check @AspisRefine.PinnedArithmetic.Second08Spine
#print axioms AspisRefine.PinnedArithmetic.Second08Spine
#check @AspisRefine.PinnedArithmetic.Second08Horner
#print axioms AspisRefine.PinnedArithmetic.Second08Horner
#check @AspisRefine.PinnedArithmetic.Second08Actual
#print axioms AspisRefine.PinnedArithmetic.Second08Actual
#check @AspisRefine.PinnedArithmetic.Second09Selected
#print axioms AspisRefine.PinnedArithmetic.Second09Selected
#check @AspisRefine.PinnedArithmetic.Second09Packed
#print axioms AspisRefine.PinnedArithmetic.Second09Packed
#check @AspisRefine.PinnedArithmetic.Second09Decode
#print axioms AspisRefine.PinnedArithmetic.Second09Decode
#check @AspisRefine.PinnedArithmetic.Second09Fibre
#print axioms AspisRefine.PinnedArithmetic.Second09Fibre
#check @AspisRefine.PinnedArithmetic.Second09X0
#print axioms AspisRefine.PinnedArithmetic.Second09X0
#check @AspisRefine.PinnedArithmetic.Second09X1
#print axioms AspisRefine.PinnedArithmetic.Second09X1
#check @AspisRefine.PinnedArithmetic.Second09X2
#print axioms AspisRefine.PinnedArithmetic.Second09X2
#check @AspisRefine.PinnedArithmetic.Second09Plus0
#print axioms AspisRefine.PinnedArithmetic.Second09Plus0
#check @AspisRefine.PinnedArithmetic.Second09Product0
#print axioms AspisRefine.PinnedArithmetic.Second09Product0
#check @AspisRefine.PinnedArithmetic.Second09Minus0
#print axioms AspisRefine.PinnedArithmetic.Second09Minus0
#check @AspisRefine.PinnedArithmetic.Second09Plus1
#print axioms AspisRefine.PinnedArithmetic.Second09Plus1
#check @AspisRefine.PinnedArithmetic.Second09Product1
#print axioms AspisRefine.PinnedArithmetic.Second09Product1
#check @AspisRefine.PinnedArithmetic.Second09Minus1
#print axioms AspisRefine.PinnedArithmetic.Second09Minus1
#check @AspisRefine.PinnedArithmetic.Second09Evaluation0
#print axioms AspisRefine.PinnedArithmetic.Second09Evaluation0
#check @AspisRefine.PinnedArithmetic.Second09EvalProduct1
#print axioms AspisRefine.PinnedArithmetic.Second09EvalProduct1
#check @AspisRefine.PinnedArithmetic.Second09Evaluation1
#print axioms AspisRefine.PinnedArithmetic.Second09Evaluation1
#check @AspisRefine.PinnedArithmetic.Second09Evaluation2
#print axioms AspisRefine.PinnedArithmetic.Second09Evaluation2
#check @AspisRefine.PinnedArithmetic.Second09EvalProduct3
#print axioms AspisRefine.PinnedArithmetic.Second09EvalProduct3
#check @AspisRefine.PinnedArithmetic.Second09Evaluation3
#print axioms AspisRefine.PinnedArithmetic.Second09Evaluation3
#check @AspisRefine.PinnedArithmetic.Second09Evaluation
#print axioms AspisRefine.PinnedArithmetic.Second09Evaluation
#check @AspisRefine.PinnedArithmetic.Second09HornerCell3
#print axioms AspisRefine.PinnedArithmetic.Second09HornerCell3
#check @AspisRefine.PinnedArithmetic.Second09HornerCell2
#print axioms AspisRefine.PinnedArithmetic.Second09HornerCell2
#check @AspisRefine.PinnedArithmetic.Second09HornerCell1
#print axioms AspisRefine.PinnedArithmetic.Second09HornerCell1
#check @AspisRefine.PinnedArithmetic.Second09HornerCell0
#print axioms AspisRefine.PinnedArithmetic.Second09HornerCell0
#check @AspisRefine.PinnedArithmetic.Second09Horner4
#print axioms AspisRefine.PinnedArithmetic.Second09Horner4
#check @AspisRefine.PinnedArithmetic.Second09Horner3
#print axioms AspisRefine.PinnedArithmetic.Second09Horner3
#check @AspisRefine.PinnedArithmetic.Second09Horner2
#print axioms AspisRefine.PinnedArithmetic.Second09Horner2
#check @AspisRefine.PinnedArithmetic.Second09Horner1
#print axioms AspisRefine.PinnedArithmetic.Second09Horner1
#check @AspisRefine.PinnedArithmetic.Second09Horner0
#print axioms AspisRefine.PinnedArithmetic.Second09Horner0
#check @AspisRefine.PinnedArithmetic.Second09Spine
#print axioms AspisRefine.PinnedArithmetic.Second09Spine
#check @AspisRefine.PinnedArithmetic.Second09Horner
#print axioms AspisRefine.PinnedArithmetic.Second09Horner
#check @AspisRefine.PinnedArithmetic.Second09Actual
#print axioms AspisRefine.PinnedArithmetic.Second09Actual
#check @AspisRefine.PinnedArithmetic.Second10Selected
#print axioms AspisRefine.PinnedArithmetic.Second10Selected
#check @AspisRefine.PinnedArithmetic.Second10Packed
#print axioms AspisRefine.PinnedArithmetic.Second10Packed
#check @AspisRefine.PinnedArithmetic.Second10Decode
#print axioms AspisRefine.PinnedArithmetic.Second10Decode
#check @AspisRefine.PinnedArithmetic.Second10Fibre
#print axioms AspisRefine.PinnedArithmetic.Second10Fibre
#check @AspisRefine.PinnedArithmetic.Second10X0
#print axioms AspisRefine.PinnedArithmetic.Second10X0
#check @AspisRefine.PinnedArithmetic.Second10X1
#print axioms AspisRefine.PinnedArithmetic.Second10X1
#check @AspisRefine.PinnedArithmetic.Second10X2
#print axioms AspisRefine.PinnedArithmetic.Second10X2
#check @AspisRefine.PinnedArithmetic.Second10Plus0
#print axioms AspisRefine.PinnedArithmetic.Second10Plus0
#check @AspisRefine.PinnedArithmetic.Second10Product0
#print axioms AspisRefine.PinnedArithmetic.Second10Product0
#check @AspisRefine.PinnedArithmetic.Second10Minus0
#print axioms AspisRefine.PinnedArithmetic.Second10Minus0
#check @AspisRefine.PinnedArithmetic.Second10Plus1
#print axioms AspisRefine.PinnedArithmetic.Second10Plus1
#check @AspisRefine.PinnedArithmetic.Second10Product1
#print axioms AspisRefine.PinnedArithmetic.Second10Product1
#check @AspisRefine.PinnedArithmetic.Second10Minus1
#print axioms AspisRefine.PinnedArithmetic.Second10Minus1
#check @AspisRefine.PinnedArithmetic.Second10Evaluation0
#print axioms AspisRefine.PinnedArithmetic.Second10Evaluation0
#check @AspisRefine.PinnedArithmetic.Second10EvalProduct1
#print axioms AspisRefine.PinnedArithmetic.Second10EvalProduct1
#check @AspisRefine.PinnedArithmetic.Second10Evaluation1
#print axioms AspisRefine.PinnedArithmetic.Second10Evaluation1
#check @AspisRefine.PinnedArithmetic.Second10Evaluation2
#print axioms AspisRefine.PinnedArithmetic.Second10Evaluation2
#check @AspisRefine.PinnedArithmetic.Second10EvalProduct3
#print axioms AspisRefine.PinnedArithmetic.Second10EvalProduct3
#check @AspisRefine.PinnedArithmetic.Second10Evaluation3
#print axioms AspisRefine.PinnedArithmetic.Second10Evaluation3
#check @AspisRefine.PinnedArithmetic.Second10Evaluation
#print axioms AspisRefine.PinnedArithmetic.Second10Evaluation
#check @AspisRefine.PinnedArithmetic.Second10HornerCell3
#print axioms AspisRefine.PinnedArithmetic.Second10HornerCell3
#check @AspisRefine.PinnedArithmetic.Second10HornerCell2
#print axioms AspisRefine.PinnedArithmetic.Second10HornerCell2
#check @AspisRefine.PinnedArithmetic.Second10HornerCell1
#print axioms AspisRefine.PinnedArithmetic.Second10HornerCell1
#check @AspisRefine.PinnedArithmetic.Second10HornerCell0
#print axioms AspisRefine.PinnedArithmetic.Second10HornerCell0
#check @AspisRefine.PinnedArithmetic.Second10Horner4
#print axioms AspisRefine.PinnedArithmetic.Second10Horner4
#check @AspisRefine.PinnedArithmetic.Second10Horner3
#print axioms AspisRefine.PinnedArithmetic.Second10Horner3
#check @AspisRefine.PinnedArithmetic.Second10Horner2
#print axioms AspisRefine.PinnedArithmetic.Second10Horner2
#check @AspisRefine.PinnedArithmetic.Second10Horner1
#print axioms AspisRefine.PinnedArithmetic.Second10Horner1
#check @AspisRefine.PinnedArithmetic.Second10Horner0
#print axioms AspisRefine.PinnedArithmetic.Second10Horner0
#check @AspisRefine.PinnedArithmetic.Second10Spine
#print axioms AspisRefine.PinnedArithmetic.Second10Spine
#check @AspisRefine.PinnedArithmetic.Second10Horner
#print axioms AspisRefine.PinnedArithmetic.Second10Horner
#check @AspisRefine.PinnedArithmetic.Second10Actual
#print axioms AspisRefine.PinnedArithmetic.Second10Actual
#check @AspisRefine.PinnedArithmetic.Second11Selected
#print axioms AspisRefine.PinnedArithmetic.Second11Selected
#check @AspisRefine.PinnedArithmetic.Second11Packed
#print axioms AspisRefine.PinnedArithmetic.Second11Packed
#check @AspisRefine.PinnedArithmetic.Second11Decode
#print axioms AspisRefine.PinnedArithmetic.Second11Decode
#check @AspisRefine.PinnedArithmetic.Second11Fibre
#print axioms AspisRefine.PinnedArithmetic.Second11Fibre
#check @AspisRefine.PinnedArithmetic.Second11X0
#print axioms AspisRefine.PinnedArithmetic.Second11X0
#check @AspisRefine.PinnedArithmetic.Second11X1
#print axioms AspisRefine.PinnedArithmetic.Second11X1
#check @AspisRefine.PinnedArithmetic.Second11X2
#print axioms AspisRefine.PinnedArithmetic.Second11X2
#check @AspisRefine.PinnedArithmetic.Second11Plus0
#print axioms AspisRefine.PinnedArithmetic.Second11Plus0
#check @AspisRefine.PinnedArithmetic.Second11Product0
#print axioms AspisRefine.PinnedArithmetic.Second11Product0
#check @AspisRefine.PinnedArithmetic.Second11Minus0
#print axioms AspisRefine.PinnedArithmetic.Second11Minus0
#check @AspisRefine.PinnedArithmetic.Second11Plus1
#print axioms AspisRefine.PinnedArithmetic.Second11Plus1
#check @AspisRefine.PinnedArithmetic.Second11Product1
#print axioms AspisRefine.PinnedArithmetic.Second11Product1
#check @AspisRefine.PinnedArithmetic.Second11Minus1
#print axioms AspisRefine.PinnedArithmetic.Second11Minus1
#check @AspisRefine.PinnedArithmetic.Second11Evaluation0
#print axioms AspisRefine.PinnedArithmetic.Second11Evaluation0
#check @AspisRefine.PinnedArithmetic.Second11EvalProduct1
#print axioms AspisRefine.PinnedArithmetic.Second11EvalProduct1
#check @AspisRefine.PinnedArithmetic.Second11Evaluation1
#print axioms AspisRefine.PinnedArithmetic.Second11Evaluation1
#check @AspisRefine.PinnedArithmetic.Second11Evaluation2
#print axioms AspisRefine.PinnedArithmetic.Second11Evaluation2
#check @AspisRefine.PinnedArithmetic.Second11EvalProduct3
#print axioms AspisRefine.PinnedArithmetic.Second11EvalProduct3
#check @AspisRefine.PinnedArithmetic.Second11Evaluation3
#print axioms AspisRefine.PinnedArithmetic.Second11Evaluation3
#check @AspisRefine.PinnedArithmetic.Second11Evaluation
#print axioms AspisRefine.PinnedArithmetic.Second11Evaluation
#check @AspisRefine.PinnedArithmetic.Second11HornerCell3
#print axioms AspisRefine.PinnedArithmetic.Second11HornerCell3
#check @AspisRefine.PinnedArithmetic.Second11HornerCell2
#print axioms AspisRefine.PinnedArithmetic.Second11HornerCell2
#check @AspisRefine.PinnedArithmetic.Second11HornerCell1
#print axioms AspisRefine.PinnedArithmetic.Second11HornerCell1
#check @AspisRefine.PinnedArithmetic.Second11HornerCell0
#print axioms AspisRefine.PinnedArithmetic.Second11HornerCell0
#check @AspisRefine.PinnedArithmetic.Second11Horner4
#print axioms AspisRefine.PinnedArithmetic.Second11Horner4
#check @AspisRefine.PinnedArithmetic.Second11Horner3
#print axioms AspisRefine.PinnedArithmetic.Second11Horner3
#check @AspisRefine.PinnedArithmetic.Second11Horner2
#print axioms AspisRefine.PinnedArithmetic.Second11Horner2
#check @AspisRefine.PinnedArithmetic.Second11Horner1
#print axioms AspisRefine.PinnedArithmetic.Second11Horner1
#check @AspisRefine.PinnedArithmetic.Second11Horner0
#print axioms AspisRefine.PinnedArithmetic.Second11Horner0
#check @AspisRefine.PinnedArithmetic.Second11Spine
#print axioms AspisRefine.PinnedArithmetic.Second11Spine
#check @AspisRefine.PinnedArithmetic.Second11Horner
#print axioms AspisRefine.PinnedArithmetic.Second11Horner
#check @AspisRefine.PinnedArithmetic.Second11Actual
#print axioms AspisRefine.PinnedArithmetic.Second11Actual
#check @AspisRefine.PinnedArithmetic.Second12Selected
#print axioms AspisRefine.PinnedArithmetic.Second12Selected
#check @AspisRefine.PinnedArithmetic.Second12Packed
#print axioms AspisRefine.PinnedArithmetic.Second12Packed
#check @AspisRefine.PinnedArithmetic.Second12Decode
#print axioms AspisRefine.PinnedArithmetic.Second12Decode
#check @AspisRefine.PinnedArithmetic.Second12Fibre
#print axioms AspisRefine.PinnedArithmetic.Second12Fibre
#check @AspisRefine.PinnedArithmetic.Second12X0
#print axioms AspisRefine.PinnedArithmetic.Second12X0
#check @AspisRefine.PinnedArithmetic.Second12X1
#print axioms AspisRefine.PinnedArithmetic.Second12X1
#check @AspisRefine.PinnedArithmetic.Second12X2
#print axioms AspisRefine.PinnedArithmetic.Second12X2
#check @AspisRefine.PinnedArithmetic.Second12Plus0
#print axioms AspisRefine.PinnedArithmetic.Second12Plus0
#check @AspisRefine.PinnedArithmetic.Second12Product0
#print axioms AspisRefine.PinnedArithmetic.Second12Product0
#check @AspisRefine.PinnedArithmetic.Second12Minus0
#print axioms AspisRefine.PinnedArithmetic.Second12Minus0
#check @AspisRefine.PinnedArithmetic.Second12Plus1
#print axioms AspisRefine.PinnedArithmetic.Second12Plus1
#check @AspisRefine.PinnedArithmetic.Second12Product1
#print axioms AspisRefine.PinnedArithmetic.Second12Product1
#check @AspisRefine.PinnedArithmetic.Second12Minus1
#print axioms AspisRefine.PinnedArithmetic.Second12Minus1
#check @AspisRefine.PinnedArithmetic.Second12Evaluation0
#print axioms AspisRefine.PinnedArithmetic.Second12Evaluation0
#check @AspisRefine.PinnedArithmetic.Second12EvalProduct1
#print axioms AspisRefine.PinnedArithmetic.Second12EvalProduct1
#check @AspisRefine.PinnedArithmetic.Second12Evaluation1
#print axioms AspisRefine.PinnedArithmetic.Second12Evaluation1
#check @AspisRefine.PinnedArithmetic.Second12Evaluation2
#print axioms AspisRefine.PinnedArithmetic.Second12Evaluation2
#check @AspisRefine.PinnedArithmetic.Second12EvalProduct3
#print axioms AspisRefine.PinnedArithmetic.Second12EvalProduct3
#check @AspisRefine.PinnedArithmetic.Second12Evaluation3
#print axioms AspisRefine.PinnedArithmetic.Second12Evaluation3
#check @AspisRefine.PinnedArithmetic.Second12Evaluation
#print axioms AspisRefine.PinnedArithmetic.Second12Evaluation
#check @AspisRefine.PinnedArithmetic.Second12HornerCell3
#print axioms AspisRefine.PinnedArithmetic.Second12HornerCell3
#check @AspisRefine.PinnedArithmetic.Second12HornerCell2
#print axioms AspisRefine.PinnedArithmetic.Second12HornerCell2
#check @AspisRefine.PinnedArithmetic.Second12HornerCell1
#print axioms AspisRefine.PinnedArithmetic.Second12HornerCell1
#check @AspisRefine.PinnedArithmetic.Second12HornerCell0
#print axioms AspisRefine.PinnedArithmetic.Second12HornerCell0
#check @AspisRefine.PinnedArithmetic.Second12Horner4
#print axioms AspisRefine.PinnedArithmetic.Second12Horner4
#check @AspisRefine.PinnedArithmetic.Second12Horner3
#print axioms AspisRefine.PinnedArithmetic.Second12Horner3
#check @AspisRefine.PinnedArithmetic.Second12Horner2
#print axioms AspisRefine.PinnedArithmetic.Second12Horner2
#check @AspisRefine.PinnedArithmetic.Second12Horner1
#print axioms AspisRefine.PinnedArithmetic.Second12Horner1
#check @AspisRefine.PinnedArithmetic.Second12Horner0
#print axioms AspisRefine.PinnedArithmetic.Second12Horner0
#check @AspisRefine.PinnedArithmetic.Second12Spine
#print axioms AspisRefine.PinnedArithmetic.Second12Spine
#check @AspisRefine.PinnedArithmetic.Second12Horner
#print axioms AspisRefine.PinnedArithmetic.Second12Horner
#check @AspisRefine.PinnedArithmetic.Second12Actual
#print axioms AspisRefine.PinnedArithmetic.Second12Actual
#check @AspisRefine.PinnedArithmetic.Second13Selected
#print axioms AspisRefine.PinnedArithmetic.Second13Selected
#check @AspisRefine.PinnedArithmetic.Second13Packed
#print axioms AspisRefine.PinnedArithmetic.Second13Packed
#check @AspisRefine.PinnedArithmetic.Second13Decode
#print axioms AspisRefine.PinnedArithmetic.Second13Decode
#check @AspisRefine.PinnedArithmetic.Second13Fibre
#print axioms AspisRefine.PinnedArithmetic.Second13Fibre
#check @AspisRefine.PinnedArithmetic.Second13X0
#print axioms AspisRefine.PinnedArithmetic.Second13X0
#check @AspisRefine.PinnedArithmetic.Second13X1
#print axioms AspisRefine.PinnedArithmetic.Second13X1
#check @AspisRefine.PinnedArithmetic.Second13X2
#print axioms AspisRefine.PinnedArithmetic.Second13X2
#check @AspisRefine.PinnedArithmetic.Second13Plus0
#print axioms AspisRefine.PinnedArithmetic.Second13Plus0
#check @AspisRefine.PinnedArithmetic.Second13Product0
#print axioms AspisRefine.PinnedArithmetic.Second13Product0
#check @AspisRefine.PinnedArithmetic.Second13Minus0
#print axioms AspisRefine.PinnedArithmetic.Second13Minus0
#check @AspisRefine.PinnedArithmetic.Second13Plus1
#print axioms AspisRefine.PinnedArithmetic.Second13Plus1
#check @AspisRefine.PinnedArithmetic.Second13Product1
#print axioms AspisRefine.PinnedArithmetic.Second13Product1
#check @AspisRefine.PinnedArithmetic.Second13Minus1
#print axioms AspisRefine.PinnedArithmetic.Second13Minus1
#check @AspisRefine.PinnedArithmetic.Second13Evaluation0
#print axioms AspisRefine.PinnedArithmetic.Second13Evaluation0
#check @AspisRefine.PinnedArithmetic.Second13EvalProduct1
#print axioms AspisRefine.PinnedArithmetic.Second13EvalProduct1
#check @AspisRefine.PinnedArithmetic.Second13Evaluation1
#print axioms AspisRefine.PinnedArithmetic.Second13Evaluation1
#check @AspisRefine.PinnedArithmetic.Second13Evaluation2
#print axioms AspisRefine.PinnedArithmetic.Second13Evaluation2
#check @AspisRefine.PinnedArithmetic.Second13EvalProduct3
#print axioms AspisRefine.PinnedArithmetic.Second13EvalProduct3
#check @AspisRefine.PinnedArithmetic.Second13Evaluation3
#print axioms AspisRefine.PinnedArithmetic.Second13Evaluation3
#check @AspisRefine.PinnedArithmetic.Second13Evaluation
#print axioms AspisRefine.PinnedArithmetic.Second13Evaluation
#check @AspisRefine.PinnedArithmetic.Second13HornerCell3
#print axioms AspisRefine.PinnedArithmetic.Second13HornerCell3
#check @AspisRefine.PinnedArithmetic.Second13HornerCell2
#print axioms AspisRefine.PinnedArithmetic.Second13HornerCell2
#check @AspisRefine.PinnedArithmetic.Second13HornerCell1
#print axioms AspisRefine.PinnedArithmetic.Second13HornerCell1
#check @AspisRefine.PinnedArithmetic.Second13HornerCell0
#print axioms AspisRefine.PinnedArithmetic.Second13HornerCell0
#check @AspisRefine.PinnedArithmetic.Second13Horner4
#print axioms AspisRefine.PinnedArithmetic.Second13Horner4
#check @AspisRefine.PinnedArithmetic.Second13Horner3
#print axioms AspisRefine.PinnedArithmetic.Second13Horner3
#check @AspisRefine.PinnedArithmetic.Second13Horner2
#print axioms AspisRefine.PinnedArithmetic.Second13Horner2
#check @AspisRefine.PinnedArithmetic.Second13Horner1
#print axioms AspisRefine.PinnedArithmetic.Second13Horner1
#check @AspisRefine.PinnedArithmetic.Second13Horner0
#print axioms AspisRefine.PinnedArithmetic.Second13Horner0
#check @AspisRefine.PinnedArithmetic.Second13Spine
#print axioms AspisRefine.PinnedArithmetic.Second13Spine
#check @AspisRefine.PinnedArithmetic.Second13Horner
#print axioms AspisRefine.PinnedArithmetic.Second13Horner
#check @AspisRefine.PinnedArithmetic.Second13Actual
#print axioms AspisRefine.PinnedArithmetic.Second13Actual
#check @AspisRefine.PinnedArithmetic.Second14Selected
#print axioms AspisRefine.PinnedArithmetic.Second14Selected
#check @AspisRefine.PinnedArithmetic.Second14Packed
#print axioms AspisRefine.PinnedArithmetic.Second14Packed
#check @AspisRefine.PinnedArithmetic.Second14Decode
#print axioms AspisRefine.PinnedArithmetic.Second14Decode
#check @AspisRefine.PinnedArithmetic.Second14Fibre
#print axioms AspisRefine.PinnedArithmetic.Second14Fibre
#check @AspisRefine.PinnedArithmetic.Second14X0
#print axioms AspisRefine.PinnedArithmetic.Second14X0
#check @AspisRefine.PinnedArithmetic.Second14X1
#print axioms AspisRefine.PinnedArithmetic.Second14X1
#check @AspisRefine.PinnedArithmetic.Second14X2
#print axioms AspisRefine.PinnedArithmetic.Second14X2
#check @AspisRefine.PinnedArithmetic.Second14Plus0
#print axioms AspisRefine.PinnedArithmetic.Second14Plus0
#check @AspisRefine.PinnedArithmetic.Second14Product0
#print axioms AspisRefine.PinnedArithmetic.Second14Product0
#check @AspisRefine.PinnedArithmetic.Second14Minus0
#print axioms AspisRefine.PinnedArithmetic.Second14Minus0
#check @AspisRefine.PinnedArithmetic.Second14Plus1
#print axioms AspisRefine.PinnedArithmetic.Second14Plus1
#check @AspisRefine.PinnedArithmetic.Second14Product1
#print axioms AspisRefine.PinnedArithmetic.Second14Product1
#check @AspisRefine.PinnedArithmetic.Second14Minus1
#print axioms AspisRefine.PinnedArithmetic.Second14Minus1
#check @AspisRefine.PinnedArithmetic.Second14Evaluation0
#print axioms AspisRefine.PinnedArithmetic.Second14Evaluation0
#check @AspisRefine.PinnedArithmetic.Second14EvalProduct1
#print axioms AspisRefine.PinnedArithmetic.Second14EvalProduct1
#check @AspisRefine.PinnedArithmetic.Second14Evaluation1
#print axioms AspisRefine.PinnedArithmetic.Second14Evaluation1
#check @AspisRefine.PinnedArithmetic.Second14Evaluation2
#print axioms AspisRefine.PinnedArithmetic.Second14Evaluation2
#check @AspisRefine.PinnedArithmetic.Second14EvalProduct3
#print axioms AspisRefine.PinnedArithmetic.Second14EvalProduct3
#check @AspisRefine.PinnedArithmetic.Second14Evaluation3
#print axioms AspisRefine.PinnedArithmetic.Second14Evaluation3
#check @AspisRefine.PinnedArithmetic.Second14Evaluation
#print axioms AspisRefine.PinnedArithmetic.Second14Evaluation
#check @AspisRefine.PinnedArithmetic.Second14HornerCell3
#print axioms AspisRefine.PinnedArithmetic.Second14HornerCell3
#check @AspisRefine.PinnedArithmetic.Second14HornerCell2
#print axioms AspisRefine.PinnedArithmetic.Second14HornerCell2
#check @AspisRefine.PinnedArithmetic.Second14HornerCell1
#print axioms AspisRefine.PinnedArithmetic.Second14HornerCell1
#check @AspisRefine.PinnedArithmetic.Second14HornerCell0
#print axioms AspisRefine.PinnedArithmetic.Second14HornerCell0
#check @AspisRefine.PinnedArithmetic.Second14Horner4
#print axioms AspisRefine.PinnedArithmetic.Second14Horner4
#check @AspisRefine.PinnedArithmetic.Second14Horner3
#print axioms AspisRefine.PinnedArithmetic.Second14Horner3
#check @AspisRefine.PinnedArithmetic.Second14Horner2
#print axioms AspisRefine.PinnedArithmetic.Second14Horner2
#check @AspisRefine.PinnedArithmetic.Second14Horner1
#print axioms AspisRefine.PinnedArithmetic.Second14Horner1
#check @AspisRefine.PinnedArithmetic.Second14Horner0
#print axioms AspisRefine.PinnedArithmetic.Second14Horner0
#check @AspisRefine.PinnedArithmetic.Second14Spine
#print axioms AspisRefine.PinnedArithmetic.Second14Spine
#check @AspisRefine.PinnedArithmetic.Second14Horner
#print axioms AspisRefine.PinnedArithmetic.Second14Horner
#check @AspisRefine.PinnedArithmetic.Second14Actual
#print axioms AspisRefine.PinnedArithmetic.Second14Actual
#check @AspisRefine.PinnedArithmetic.Second15Selected
#print axioms AspisRefine.PinnedArithmetic.Second15Selected
#check @AspisRefine.PinnedArithmetic.Second15Packed
#print axioms AspisRefine.PinnedArithmetic.Second15Packed
#check @AspisRefine.PinnedArithmetic.Second15Decode
#print axioms AspisRefine.PinnedArithmetic.Second15Decode
#check @AspisRefine.PinnedArithmetic.Second15Fibre
#print axioms AspisRefine.PinnedArithmetic.Second15Fibre
#check @AspisRefine.PinnedArithmetic.Second15X0
#print axioms AspisRefine.PinnedArithmetic.Second15X0
#check @AspisRefine.PinnedArithmetic.Second15X1
#print axioms AspisRefine.PinnedArithmetic.Second15X1
#check @AspisRefine.PinnedArithmetic.Second15X2
#print axioms AspisRefine.PinnedArithmetic.Second15X2
#check @AspisRefine.PinnedArithmetic.Second15Plus0
#print axioms AspisRefine.PinnedArithmetic.Second15Plus0
#check @AspisRefine.PinnedArithmetic.Second15Product0
#print axioms AspisRefine.PinnedArithmetic.Second15Product0
#check @AspisRefine.PinnedArithmetic.Second15Minus0
#print axioms AspisRefine.PinnedArithmetic.Second15Minus0
#check @AspisRefine.PinnedArithmetic.Second15Plus1
#print axioms AspisRefine.PinnedArithmetic.Second15Plus1
#check @AspisRefine.PinnedArithmetic.Second15Product1
#print axioms AspisRefine.PinnedArithmetic.Second15Product1
#check @AspisRefine.PinnedArithmetic.Second15Minus1
#print axioms AspisRefine.PinnedArithmetic.Second15Minus1
#check @AspisRefine.PinnedArithmetic.Second15Evaluation0
#print axioms AspisRefine.PinnedArithmetic.Second15Evaluation0
#check @AspisRefine.PinnedArithmetic.Second15EvalProduct1
#print axioms AspisRefine.PinnedArithmetic.Second15EvalProduct1
#check @AspisRefine.PinnedArithmetic.Second15Evaluation1
#print axioms AspisRefine.PinnedArithmetic.Second15Evaluation1
#check @AspisRefine.PinnedArithmetic.Second15Evaluation2
#print axioms AspisRefine.PinnedArithmetic.Second15Evaluation2
#check @AspisRefine.PinnedArithmetic.Second15EvalProduct3
#print axioms AspisRefine.PinnedArithmetic.Second15EvalProduct3
#check @AspisRefine.PinnedArithmetic.Second15Evaluation3
#print axioms AspisRefine.PinnedArithmetic.Second15Evaluation3
#check @AspisRefine.PinnedArithmetic.Second15Evaluation
#print axioms AspisRefine.PinnedArithmetic.Second15Evaluation
#check @AspisRefine.PinnedArithmetic.Second15HornerCell3
#print axioms AspisRefine.PinnedArithmetic.Second15HornerCell3
#check @AspisRefine.PinnedArithmetic.Second15HornerCell2
#print axioms AspisRefine.PinnedArithmetic.Second15HornerCell2
#check @AspisRefine.PinnedArithmetic.Second15HornerCell1
#print axioms AspisRefine.PinnedArithmetic.Second15HornerCell1
#check @AspisRefine.PinnedArithmetic.Second15HornerCell0
#print axioms AspisRefine.PinnedArithmetic.Second15HornerCell0
#check @AspisRefine.PinnedArithmetic.Second15Horner4
#print axioms AspisRefine.PinnedArithmetic.Second15Horner4
#check @AspisRefine.PinnedArithmetic.Second15Horner3
#print axioms AspisRefine.PinnedArithmetic.Second15Horner3
#check @AspisRefine.PinnedArithmetic.Second15Horner2
#print axioms AspisRefine.PinnedArithmetic.Second15Horner2
#check @AspisRefine.PinnedArithmetic.Second15Horner1
#print axioms AspisRefine.PinnedArithmetic.Second15Horner1
#check @AspisRefine.PinnedArithmetic.Second15Horner0
#print axioms AspisRefine.PinnedArithmetic.Second15Horner0
#check @AspisRefine.PinnedArithmetic.Second15Spine
#print axioms AspisRefine.PinnedArithmetic.Second15Spine
#check @AspisRefine.PinnedArithmetic.Second15Horner
#print axioms AspisRefine.PinnedArithmetic.Second15Horner
#check @AspisRefine.PinnedArithmetic.Second15Actual
#print axioms AspisRefine.PinnedArithmetic.Second15Actual
#check @AspisRefine.PinnedArithmetic.Second16Selected
#print axioms AspisRefine.PinnedArithmetic.Second16Selected
#check @AspisRefine.PinnedArithmetic.Second16Packed
#print axioms AspisRefine.PinnedArithmetic.Second16Packed
#check @AspisRefine.PinnedArithmetic.Second16Decode
#print axioms AspisRefine.PinnedArithmetic.Second16Decode
#check @AspisRefine.PinnedArithmetic.Second16Fibre
#print axioms AspisRefine.PinnedArithmetic.Second16Fibre
#check @AspisRefine.PinnedArithmetic.Second16X0
#print axioms AspisRefine.PinnedArithmetic.Second16X0
#check @AspisRefine.PinnedArithmetic.Second16X1
#print axioms AspisRefine.PinnedArithmetic.Second16X1
#check @AspisRefine.PinnedArithmetic.Second16X2
#print axioms AspisRefine.PinnedArithmetic.Second16X2
#check @AspisRefine.PinnedArithmetic.Second16Plus0
#print axioms AspisRefine.PinnedArithmetic.Second16Plus0
#check @AspisRefine.PinnedArithmetic.Second16Product0
#print axioms AspisRefine.PinnedArithmetic.Second16Product0
#check @AspisRefine.PinnedArithmetic.Second16Minus0
#print axioms AspisRefine.PinnedArithmetic.Second16Minus0
#check @AspisRefine.PinnedArithmetic.Second16Plus1
#print axioms AspisRefine.PinnedArithmetic.Second16Plus1
#check @AspisRefine.PinnedArithmetic.Second16Product1
#print axioms AspisRefine.PinnedArithmetic.Second16Product1
#check @AspisRefine.PinnedArithmetic.Second16Minus1
#print axioms AspisRefine.PinnedArithmetic.Second16Minus1
#check @AspisRefine.PinnedArithmetic.Second16Evaluation0
#print axioms AspisRefine.PinnedArithmetic.Second16Evaluation0
#check @AspisRefine.PinnedArithmetic.Second16EvalProduct1
#print axioms AspisRefine.PinnedArithmetic.Second16EvalProduct1
#check @AspisRefine.PinnedArithmetic.Second16Evaluation1
#print axioms AspisRefine.PinnedArithmetic.Second16Evaluation1
#check @AspisRefine.PinnedArithmetic.Second16Evaluation2
#print axioms AspisRefine.PinnedArithmetic.Second16Evaluation2
#check @AspisRefine.PinnedArithmetic.Second16EvalProduct3
#print axioms AspisRefine.PinnedArithmetic.Second16EvalProduct3
#check @AspisRefine.PinnedArithmetic.Second16Evaluation3
#print axioms AspisRefine.PinnedArithmetic.Second16Evaluation3
#check @AspisRefine.PinnedArithmetic.Second16Evaluation
#print axioms AspisRefine.PinnedArithmetic.Second16Evaluation
#check @AspisRefine.PinnedArithmetic.Second16HornerCell3
#print axioms AspisRefine.PinnedArithmetic.Second16HornerCell3
#check @AspisRefine.PinnedArithmetic.Second16HornerCell2
#print axioms AspisRefine.PinnedArithmetic.Second16HornerCell2
#check @AspisRefine.PinnedArithmetic.Second16HornerCell1
#print axioms AspisRefine.PinnedArithmetic.Second16HornerCell1
#check @AspisRefine.PinnedArithmetic.Second16HornerCell0
#print axioms AspisRefine.PinnedArithmetic.Second16HornerCell0
#check @AspisRefine.PinnedArithmetic.Second16Horner4
#print axioms AspisRefine.PinnedArithmetic.Second16Horner4
#check @AspisRefine.PinnedArithmetic.Second16Horner3
#print axioms AspisRefine.PinnedArithmetic.Second16Horner3
#check @AspisRefine.PinnedArithmetic.Second16Horner2
#print axioms AspisRefine.PinnedArithmetic.Second16Horner2
#check @AspisRefine.PinnedArithmetic.Second16Horner1
#print axioms AspisRefine.PinnedArithmetic.Second16Horner1
#check @AspisRefine.PinnedArithmetic.Second16Horner0
#print axioms AspisRefine.PinnedArithmetic.Second16Horner0
#check @AspisRefine.PinnedArithmetic.Second16Spine
#print axioms AspisRefine.PinnedArithmetic.Second16Spine
#check @AspisRefine.PinnedArithmetic.Second16Horner
#print axioms AspisRefine.PinnedArithmetic.Second16Horner
#check @AspisRefine.PinnedArithmetic.Second16Actual
#print axioms AspisRefine.PinnedArithmetic.Second16Actual
#check @AspisRefine.PinnedArithmetic.Second17Selected
#print axioms AspisRefine.PinnedArithmetic.Second17Selected
#check @AspisRefine.PinnedArithmetic.Second17Packed
#print axioms AspisRefine.PinnedArithmetic.Second17Packed
#check @AspisRefine.PinnedArithmetic.Second17Decode
#print axioms AspisRefine.PinnedArithmetic.Second17Decode
#check @AspisRefine.PinnedArithmetic.Second17Fibre
#print axioms AspisRefine.PinnedArithmetic.Second17Fibre
#check @AspisRefine.PinnedArithmetic.Second17X0
#print axioms AspisRefine.PinnedArithmetic.Second17X0
#check @AspisRefine.PinnedArithmetic.Second17X1
#print axioms AspisRefine.PinnedArithmetic.Second17X1
#check @AspisRefine.PinnedArithmetic.Second17X2
#print axioms AspisRefine.PinnedArithmetic.Second17X2
#check @AspisRefine.PinnedArithmetic.Second17Plus0
#print axioms AspisRefine.PinnedArithmetic.Second17Plus0
#check @AspisRefine.PinnedArithmetic.Second17Product0
#print axioms AspisRefine.PinnedArithmetic.Second17Product0
#check @AspisRefine.PinnedArithmetic.Second17Minus0
#print axioms AspisRefine.PinnedArithmetic.Second17Minus0
#check @AspisRefine.PinnedArithmetic.Second17Plus1
#print axioms AspisRefine.PinnedArithmetic.Second17Plus1
#check @AspisRefine.PinnedArithmetic.Second17Product1
#print axioms AspisRefine.PinnedArithmetic.Second17Product1
#check @AspisRefine.PinnedArithmetic.Second17Minus1
#print axioms AspisRefine.PinnedArithmetic.Second17Minus1
#check @AspisRefine.PinnedArithmetic.Second17Evaluation0
#print axioms AspisRefine.PinnedArithmetic.Second17Evaluation0
#check @AspisRefine.PinnedArithmetic.Second17EvalProduct1
#print axioms AspisRefine.PinnedArithmetic.Second17EvalProduct1
#check @AspisRefine.PinnedArithmetic.Second17Evaluation1
#print axioms AspisRefine.PinnedArithmetic.Second17Evaluation1
#check @AspisRefine.PinnedArithmetic.Second17Evaluation2
#print axioms AspisRefine.PinnedArithmetic.Second17Evaluation2
#check @AspisRefine.PinnedArithmetic.Second17EvalProduct3
#print axioms AspisRefine.PinnedArithmetic.Second17EvalProduct3
#check @AspisRefine.PinnedArithmetic.Second17Evaluation3
#print axioms AspisRefine.PinnedArithmetic.Second17Evaluation3
#check @AspisRefine.PinnedArithmetic.Second17Evaluation
#print axioms AspisRefine.PinnedArithmetic.Second17Evaluation
#check @AspisRefine.PinnedArithmetic.Second17HornerCell3
#print axioms AspisRefine.PinnedArithmetic.Second17HornerCell3
#check @AspisRefine.PinnedArithmetic.Second17HornerCell2
#print axioms AspisRefine.PinnedArithmetic.Second17HornerCell2
#check @AspisRefine.PinnedArithmetic.Second17HornerCell1
#print axioms AspisRefine.PinnedArithmetic.Second17HornerCell1
#check @AspisRefine.PinnedArithmetic.Second17HornerCell0
#print axioms AspisRefine.PinnedArithmetic.Second17HornerCell0
#check @AspisRefine.PinnedArithmetic.Second17Horner4
#print axioms AspisRefine.PinnedArithmetic.Second17Horner4
#check @AspisRefine.PinnedArithmetic.Second17Horner3
#print axioms AspisRefine.PinnedArithmetic.Second17Horner3
#check @AspisRefine.PinnedArithmetic.Second17Horner2
#print axioms AspisRefine.PinnedArithmetic.Second17Horner2
#check @AspisRefine.PinnedArithmetic.Second17Horner1
#print axioms AspisRefine.PinnedArithmetic.Second17Horner1
#check @AspisRefine.PinnedArithmetic.Second17Horner0
#print axioms AspisRefine.PinnedArithmetic.Second17Horner0
#check @AspisRefine.PinnedArithmetic.Second17Spine
#print axioms AspisRefine.PinnedArithmetic.Second17Spine
#check @AspisRefine.PinnedArithmetic.Second17Horner
#print axioms AspisRefine.PinnedArithmetic.Second17Horner
#check @AspisRefine.PinnedArithmetic.Second17Actual
#print axioms AspisRefine.PinnedArithmetic.Second17Actual
#check @AspisRefine.PinnedArithmetic.Second18Selected
#print axioms AspisRefine.PinnedArithmetic.Second18Selected
#check @AspisRefine.PinnedArithmetic.Second18Packed
#print axioms AspisRefine.PinnedArithmetic.Second18Packed
#check @AspisRefine.PinnedArithmetic.Second18Decode
#print axioms AspisRefine.PinnedArithmetic.Second18Decode
#check @AspisRefine.PinnedArithmetic.Second18Fibre
#print axioms AspisRefine.PinnedArithmetic.Second18Fibre
#check @AspisRefine.PinnedArithmetic.Second18X0
#print axioms AspisRefine.PinnedArithmetic.Second18X0
#check @AspisRefine.PinnedArithmetic.Second18X1
#print axioms AspisRefine.PinnedArithmetic.Second18X1
#check @AspisRefine.PinnedArithmetic.Second18X2
#print axioms AspisRefine.PinnedArithmetic.Second18X2
#check @AspisRefine.PinnedArithmetic.Second18Plus0
#print axioms AspisRefine.PinnedArithmetic.Second18Plus0
#check @AspisRefine.PinnedArithmetic.Second18Product0
#print axioms AspisRefine.PinnedArithmetic.Second18Product0
#check @AspisRefine.PinnedArithmetic.Second18Minus0
#print axioms AspisRefine.PinnedArithmetic.Second18Minus0
#check @AspisRefine.PinnedArithmetic.Second18Plus1
#print axioms AspisRefine.PinnedArithmetic.Second18Plus1
#check @AspisRefine.PinnedArithmetic.Second18Product1
#print axioms AspisRefine.PinnedArithmetic.Second18Product1
#check @AspisRefine.PinnedArithmetic.Second18Minus1
#print axioms AspisRefine.PinnedArithmetic.Second18Minus1
#check @AspisRefine.PinnedArithmetic.Second18Evaluation0
#print axioms AspisRefine.PinnedArithmetic.Second18Evaluation0
#check @AspisRefine.PinnedArithmetic.Second18EvalProduct1
#print axioms AspisRefine.PinnedArithmetic.Second18EvalProduct1
#check @AspisRefine.PinnedArithmetic.Second18Evaluation1
#print axioms AspisRefine.PinnedArithmetic.Second18Evaluation1
#check @AspisRefine.PinnedArithmetic.Second18Evaluation2
#print axioms AspisRefine.PinnedArithmetic.Second18Evaluation2
#check @AspisRefine.PinnedArithmetic.Second18EvalProduct3
#print axioms AspisRefine.PinnedArithmetic.Second18EvalProduct3
#check @AspisRefine.PinnedArithmetic.Second18Evaluation3
#print axioms AspisRefine.PinnedArithmetic.Second18Evaluation3
#check @AspisRefine.PinnedArithmetic.Second18Evaluation
#print axioms AspisRefine.PinnedArithmetic.Second18Evaluation
#check @AspisRefine.PinnedArithmetic.Second18HornerCell3
#print axioms AspisRefine.PinnedArithmetic.Second18HornerCell3
#check @AspisRefine.PinnedArithmetic.Second18HornerCell2
#print axioms AspisRefine.PinnedArithmetic.Second18HornerCell2
#check @AspisRefine.PinnedArithmetic.Second18HornerCell1
#print axioms AspisRefine.PinnedArithmetic.Second18HornerCell1
#check @AspisRefine.PinnedArithmetic.Second18HornerCell0
#print axioms AspisRefine.PinnedArithmetic.Second18HornerCell0
#check @AspisRefine.PinnedArithmetic.Second18Horner4
#print axioms AspisRefine.PinnedArithmetic.Second18Horner4
#check @AspisRefine.PinnedArithmetic.Second18Horner3
#print axioms AspisRefine.PinnedArithmetic.Second18Horner3
#check @AspisRefine.PinnedArithmetic.Second18Horner2
#print axioms AspisRefine.PinnedArithmetic.Second18Horner2
#check @AspisRefine.PinnedArithmetic.Second18Horner1
#print axioms AspisRefine.PinnedArithmetic.Second18Horner1
#check @AspisRefine.PinnedArithmetic.Second18Horner0
#print axioms AspisRefine.PinnedArithmetic.Second18Horner0
#check @AspisRefine.PinnedArithmetic.Second18Spine
#print axioms AspisRefine.PinnedArithmetic.Second18Spine
#check @AspisRefine.PinnedArithmetic.Second18Horner
#print axioms AspisRefine.PinnedArithmetic.Second18Horner
#check @AspisRefine.PinnedArithmetic.Second18Actual
#print axioms AspisRefine.PinnedArithmetic.Second18Actual
#check @AspisRefine.PinnedArithmetic.Second19Selected
#print axioms AspisRefine.PinnedArithmetic.Second19Selected
#check @AspisRefine.PinnedArithmetic.Second19Packed
#print axioms AspisRefine.PinnedArithmetic.Second19Packed
#check @AspisRefine.PinnedArithmetic.Second19Decode
#print axioms AspisRefine.PinnedArithmetic.Second19Decode
#check @AspisRefine.PinnedArithmetic.Second19Fibre
#print axioms AspisRefine.PinnedArithmetic.Second19Fibre
#check @AspisRefine.PinnedArithmetic.Second19X0
#print axioms AspisRefine.PinnedArithmetic.Second19X0
#check @AspisRefine.PinnedArithmetic.Second19X1
#print axioms AspisRefine.PinnedArithmetic.Second19X1
#check @AspisRefine.PinnedArithmetic.Second19X2
#print axioms AspisRefine.PinnedArithmetic.Second19X2
#check @AspisRefine.PinnedArithmetic.Second19Plus0
#print axioms AspisRefine.PinnedArithmetic.Second19Plus0
#check @AspisRefine.PinnedArithmetic.Second19Product0
#print axioms AspisRefine.PinnedArithmetic.Second19Product0
#check @AspisRefine.PinnedArithmetic.Second19Minus0
#print axioms AspisRefine.PinnedArithmetic.Second19Minus0
#check @AspisRefine.PinnedArithmetic.Second19Plus1
#print axioms AspisRefine.PinnedArithmetic.Second19Plus1
#check @AspisRefine.PinnedArithmetic.Second19Product1
#print axioms AspisRefine.PinnedArithmetic.Second19Product1
#check @AspisRefine.PinnedArithmetic.Second19Minus1
#print axioms AspisRefine.PinnedArithmetic.Second19Minus1
#check @AspisRefine.PinnedArithmetic.Second19Evaluation0
#print axioms AspisRefine.PinnedArithmetic.Second19Evaluation0
#check @AspisRefine.PinnedArithmetic.Second19EvalProduct1
#print axioms AspisRefine.PinnedArithmetic.Second19EvalProduct1
#check @AspisRefine.PinnedArithmetic.Second19Evaluation1
#print axioms AspisRefine.PinnedArithmetic.Second19Evaluation1
#check @AspisRefine.PinnedArithmetic.Second19Evaluation2
#print axioms AspisRefine.PinnedArithmetic.Second19Evaluation2
#check @AspisRefine.PinnedArithmetic.Second19EvalProduct3
#print axioms AspisRefine.PinnedArithmetic.Second19EvalProduct3
#check @AspisRefine.PinnedArithmetic.Second19Evaluation3
#print axioms AspisRefine.PinnedArithmetic.Second19Evaluation3
#check @AspisRefine.PinnedArithmetic.Second19Evaluation
#print axioms AspisRefine.PinnedArithmetic.Second19Evaluation
#check @AspisRefine.PinnedArithmetic.Second19HornerCell3
#print axioms AspisRefine.PinnedArithmetic.Second19HornerCell3
#check @AspisRefine.PinnedArithmetic.Second19HornerCell2
#print axioms AspisRefine.PinnedArithmetic.Second19HornerCell2
#check @AspisRefine.PinnedArithmetic.Second19HornerCell1
#print axioms AspisRefine.PinnedArithmetic.Second19HornerCell1
#check @AspisRefine.PinnedArithmetic.Second19HornerCell0
#print axioms AspisRefine.PinnedArithmetic.Second19HornerCell0
#check @AspisRefine.PinnedArithmetic.Second19Horner4
#print axioms AspisRefine.PinnedArithmetic.Second19Horner4
#check @AspisRefine.PinnedArithmetic.Second19Horner3
#print axioms AspisRefine.PinnedArithmetic.Second19Horner3
#check @AspisRefine.PinnedArithmetic.Second19Horner2
#print axioms AspisRefine.PinnedArithmetic.Second19Horner2
#check @AspisRefine.PinnedArithmetic.Second19Horner1
#print axioms AspisRefine.PinnedArithmetic.Second19Horner1
#check @AspisRefine.PinnedArithmetic.Second19Horner0
#print axioms AspisRefine.PinnedArithmetic.Second19Horner0
#check @AspisRefine.PinnedArithmetic.Second19Spine
#print axioms AspisRefine.PinnedArithmetic.Second19Spine
#check @AspisRefine.PinnedArithmetic.Second19Horner
#print axioms AspisRefine.PinnedArithmetic.Second19Horner
#check @AspisRefine.PinnedArithmetic.Second19Actual
#print axioms AspisRefine.PinnedArithmetic.Second19Actual
#check @AspisRefine.PinnedArithmetic.Second20Selected
#print axioms AspisRefine.PinnedArithmetic.Second20Selected
#check @AspisRefine.PinnedArithmetic.Second20Packed
#print axioms AspisRefine.PinnedArithmetic.Second20Packed
#check @AspisRefine.PinnedArithmetic.Second20Decode
#print axioms AspisRefine.PinnedArithmetic.Second20Decode
#check @AspisRefine.PinnedArithmetic.Second20Fibre
#print axioms AspisRefine.PinnedArithmetic.Second20Fibre
#check @AspisRefine.PinnedArithmetic.Second20X0
#print axioms AspisRefine.PinnedArithmetic.Second20X0
#check @AspisRefine.PinnedArithmetic.Second20X1
#print axioms AspisRefine.PinnedArithmetic.Second20X1
#check @AspisRefine.PinnedArithmetic.Second20X2
#print axioms AspisRefine.PinnedArithmetic.Second20X2
#check @AspisRefine.PinnedArithmetic.Second20Plus0
#print axioms AspisRefine.PinnedArithmetic.Second20Plus0
#check @AspisRefine.PinnedArithmetic.Second20Product0
#print axioms AspisRefine.PinnedArithmetic.Second20Product0
#check @AspisRefine.PinnedArithmetic.Second20Minus0
#print axioms AspisRefine.PinnedArithmetic.Second20Minus0
#check @AspisRefine.PinnedArithmetic.Second20Plus1
#print axioms AspisRefine.PinnedArithmetic.Second20Plus1
#check @AspisRefine.PinnedArithmetic.Second20Product1
#print axioms AspisRefine.PinnedArithmetic.Second20Product1
#check @AspisRefine.PinnedArithmetic.Second20Minus1
#print axioms AspisRefine.PinnedArithmetic.Second20Minus1
#check @AspisRefine.PinnedArithmetic.Second20Evaluation0
#print axioms AspisRefine.PinnedArithmetic.Second20Evaluation0
#check @AspisRefine.PinnedArithmetic.Second20EvalProduct1
#print axioms AspisRefine.PinnedArithmetic.Second20EvalProduct1
#check @AspisRefine.PinnedArithmetic.Second20Evaluation1
#print axioms AspisRefine.PinnedArithmetic.Second20Evaluation1
#check @AspisRefine.PinnedArithmetic.Second20Evaluation2
#print axioms AspisRefine.PinnedArithmetic.Second20Evaluation2
#check @AspisRefine.PinnedArithmetic.Second20EvalProduct3
#print axioms AspisRefine.PinnedArithmetic.Second20EvalProduct3
#check @AspisRefine.PinnedArithmetic.Second20Evaluation3
#print axioms AspisRefine.PinnedArithmetic.Second20Evaluation3
#check @AspisRefine.PinnedArithmetic.Second20Evaluation
#print axioms AspisRefine.PinnedArithmetic.Second20Evaluation
#check @AspisRefine.PinnedArithmetic.Second20HornerCell3
#print axioms AspisRefine.PinnedArithmetic.Second20HornerCell3
#check @AspisRefine.PinnedArithmetic.Second20HornerCell2
#print axioms AspisRefine.PinnedArithmetic.Second20HornerCell2
#check @AspisRefine.PinnedArithmetic.Second20HornerCell1
#print axioms AspisRefine.PinnedArithmetic.Second20HornerCell1
#check @AspisRefine.PinnedArithmetic.Second20HornerCell0
#print axioms AspisRefine.PinnedArithmetic.Second20HornerCell0
#check @AspisRefine.PinnedArithmetic.Second20Horner4
#print axioms AspisRefine.PinnedArithmetic.Second20Horner4
#check @AspisRefine.PinnedArithmetic.Second20Horner3
#print axioms AspisRefine.PinnedArithmetic.Second20Horner3
#check @AspisRefine.PinnedArithmetic.Second20Horner2
#print axioms AspisRefine.PinnedArithmetic.Second20Horner2
#check @AspisRefine.PinnedArithmetic.Second20Horner1
#print axioms AspisRefine.PinnedArithmetic.Second20Horner1
#check @AspisRefine.PinnedArithmetic.Second20Horner0
#print axioms AspisRefine.PinnedArithmetic.Second20Horner0
#check @AspisRefine.PinnedArithmetic.Second20Spine
#print axioms AspisRefine.PinnedArithmetic.Second20Spine
#check @AspisRefine.PinnedArithmetic.Second20Horner
#print axioms AspisRefine.PinnedArithmetic.Second20Horner
#check @AspisRefine.PinnedArithmetic.Second20Actual
#print axioms AspisRefine.PinnedArithmetic.Second20Actual
#check @AspisRefine.PinnedArithmetic.Second21Selected
#print axioms AspisRefine.PinnedArithmetic.Second21Selected
#check @AspisRefine.PinnedArithmetic.Second21Packed
#print axioms AspisRefine.PinnedArithmetic.Second21Packed
#check @AspisRefine.PinnedArithmetic.Second21Decode
#print axioms AspisRefine.PinnedArithmetic.Second21Decode
#check @AspisRefine.PinnedArithmetic.Second21Fibre
#print axioms AspisRefine.PinnedArithmetic.Second21Fibre
#check @AspisRefine.PinnedArithmetic.Second21X0
#print axioms AspisRefine.PinnedArithmetic.Second21X0
#check @AspisRefine.PinnedArithmetic.Second21X1
#print axioms AspisRefine.PinnedArithmetic.Second21X1
#check @AspisRefine.PinnedArithmetic.Second21X2
#print axioms AspisRefine.PinnedArithmetic.Second21X2
#check @AspisRefine.PinnedArithmetic.Second21Plus0
#print axioms AspisRefine.PinnedArithmetic.Second21Plus0
#check @AspisRefine.PinnedArithmetic.Second21Product0
#print axioms AspisRefine.PinnedArithmetic.Second21Product0
#check @AspisRefine.PinnedArithmetic.Second21Minus0
#print axioms AspisRefine.PinnedArithmetic.Second21Minus0
#check @AspisRefine.PinnedArithmetic.Second21Plus1
#print axioms AspisRefine.PinnedArithmetic.Second21Plus1
#check @AspisRefine.PinnedArithmetic.Second21Product1
#print axioms AspisRefine.PinnedArithmetic.Second21Product1
#check @AspisRefine.PinnedArithmetic.Second21Minus1
#print axioms AspisRefine.PinnedArithmetic.Second21Minus1
#check @AspisRefine.PinnedArithmetic.Second21Evaluation0
#print axioms AspisRefine.PinnedArithmetic.Second21Evaluation0
#check @AspisRefine.PinnedArithmetic.Second21EvalProduct1
#print axioms AspisRefine.PinnedArithmetic.Second21EvalProduct1
#check @AspisRefine.PinnedArithmetic.Second21Evaluation1
#print axioms AspisRefine.PinnedArithmetic.Second21Evaluation1
#check @AspisRefine.PinnedArithmetic.Second21Evaluation2
#print axioms AspisRefine.PinnedArithmetic.Second21Evaluation2
#check @AspisRefine.PinnedArithmetic.Second21EvalProduct3
#print axioms AspisRefine.PinnedArithmetic.Second21EvalProduct3
#check @AspisRefine.PinnedArithmetic.Second21Evaluation3
#print axioms AspisRefine.PinnedArithmetic.Second21Evaluation3
#check @AspisRefine.PinnedArithmetic.Second21Evaluation
#print axioms AspisRefine.PinnedArithmetic.Second21Evaluation
#check @AspisRefine.PinnedArithmetic.Second21HornerCell3
#print axioms AspisRefine.PinnedArithmetic.Second21HornerCell3
#check @AspisRefine.PinnedArithmetic.Second21HornerCell2
#print axioms AspisRefine.PinnedArithmetic.Second21HornerCell2
#check @AspisRefine.PinnedArithmetic.Second21HornerCell1
#print axioms AspisRefine.PinnedArithmetic.Second21HornerCell1
#check @AspisRefine.PinnedArithmetic.Second21HornerCell0
#print axioms AspisRefine.PinnedArithmetic.Second21HornerCell0
#check @AspisRefine.PinnedArithmetic.Second21Horner4
#print axioms AspisRefine.PinnedArithmetic.Second21Horner4
#check @AspisRefine.PinnedArithmetic.Second21Horner3
#print axioms AspisRefine.PinnedArithmetic.Second21Horner3
#check @AspisRefine.PinnedArithmetic.Second21Horner2
#print axioms AspisRefine.PinnedArithmetic.Second21Horner2
#check @AspisRefine.PinnedArithmetic.Second21Horner1
#print axioms AspisRefine.PinnedArithmetic.Second21Horner1
#check @AspisRefine.PinnedArithmetic.Second21Horner0
#print axioms AspisRefine.PinnedArithmetic.Second21Horner0
#check @AspisRefine.PinnedArithmetic.Second21Spine
#print axioms AspisRefine.PinnedArithmetic.Second21Spine
#check @AspisRefine.PinnedArithmetic.Second21Horner
#print axioms AspisRefine.PinnedArithmetic.Second21Horner
#check @AspisRefine.PinnedArithmetic.Second21Actual
#print axioms AspisRefine.PinnedArithmetic.Second21Actual
#check @AspisRefine.PinnedArithmetic.PinnedRhoRank
#print axioms AspisRefine.PinnedArithmetic.PinnedRhoRank
#check @AspisRefine.PinnedArithmetic.PinnedRhoValue
#print axioms AspisRefine.PinnedArithmetic.PinnedRhoValue
#check @AspisRefine.PinnedArithmetic.pinned_query_tail_state_of_recorded
#print axioms AspisRefine.PinnedArithmetic.pinned_query_tail_state_of_recorded
#check @AspisRefine.PinnedArithmetic.pinned_rho_tail_of_recorded
#print axioms AspisRefine.PinnedArithmetic.pinned_rho_tail_of_recorded
#check @AspisRefine.PinnedArithmetic.SecondAggregateCell21
#print axioms AspisRefine.PinnedArithmetic.SecondAggregateCell21
#check @AspisRefine.PinnedArithmetic.SecondAggregateCell20
#print axioms AspisRefine.PinnedArithmetic.SecondAggregateCell20
#check @AspisRefine.PinnedArithmetic.SecondAggregateCell19
#print axioms AspisRefine.PinnedArithmetic.SecondAggregateCell19
#check @AspisRefine.PinnedArithmetic.SecondAggregateCell18
#print axioms AspisRefine.PinnedArithmetic.SecondAggregateCell18
#check @AspisRefine.PinnedArithmetic.SecondAggregateCell17
#print axioms AspisRefine.PinnedArithmetic.SecondAggregateCell17
#check @AspisRefine.PinnedArithmetic.SecondAggregateCell16
#print axioms AspisRefine.PinnedArithmetic.SecondAggregateCell16
#check @AspisRefine.PinnedArithmetic.SecondAggregateCell15
#print axioms AspisRefine.PinnedArithmetic.SecondAggregateCell15
#check @AspisRefine.PinnedArithmetic.SecondAggregateCell14
#print axioms AspisRefine.PinnedArithmetic.SecondAggregateCell14
#check @AspisRefine.PinnedArithmetic.SecondAggregateCell13
#print axioms AspisRefine.PinnedArithmetic.SecondAggregateCell13
#check @AspisRefine.PinnedArithmetic.SecondAggregateCell12
#print axioms AspisRefine.PinnedArithmetic.SecondAggregateCell12
#check @AspisRefine.PinnedArithmetic.SecondAggregateCell11
#print axioms AspisRefine.PinnedArithmetic.SecondAggregateCell11
#check @AspisRefine.PinnedArithmetic.SecondAggregateCell10
#print axioms AspisRefine.PinnedArithmetic.SecondAggregateCell10
#check @AspisRefine.PinnedArithmetic.SecondAggregateCell09
#print axioms AspisRefine.PinnedArithmetic.SecondAggregateCell09
#check @AspisRefine.PinnedArithmetic.SecondAggregateCell08
#print axioms AspisRefine.PinnedArithmetic.SecondAggregateCell08
#check @AspisRefine.PinnedArithmetic.SecondAggregateCell07
#print axioms AspisRefine.PinnedArithmetic.SecondAggregateCell07
#check @AspisRefine.PinnedArithmetic.SecondAggregateCell06
#print axioms AspisRefine.PinnedArithmetic.SecondAggregateCell06
#check @AspisRefine.PinnedArithmetic.SecondAggregateCell05
#print axioms AspisRefine.PinnedArithmetic.SecondAggregateCell05
#check @AspisRefine.PinnedArithmetic.SecondAggregateCell04
#print axioms AspisRefine.PinnedArithmetic.SecondAggregateCell04
#check @AspisRefine.PinnedArithmetic.SecondAggregateCell03
#print axioms AspisRefine.PinnedArithmetic.SecondAggregateCell03
#check @AspisRefine.PinnedArithmetic.SecondAggregateCell02
#print axioms AspisRefine.PinnedArithmetic.SecondAggregateCell02
#check @AspisRefine.PinnedArithmetic.SecondAggregateCell01
#print axioms AspisRefine.PinnedArithmetic.SecondAggregateCell01
#check @AspisRefine.PinnedArithmetic.SecondAggregateCell00
#print axioms AspisRefine.PinnedArithmetic.SecondAggregateCell00
#check @AspisRefine.PinnedArithmetic.SecondAggregateHorner22
#print axioms AspisRefine.PinnedArithmetic.SecondAggregateHorner22
#check @AspisRefine.PinnedArithmetic.SecondAggregateHorner21
#print axioms AspisRefine.PinnedArithmetic.SecondAggregateHorner21
#check @AspisRefine.PinnedArithmetic.SecondAggregateHorner20
#print axioms AspisRefine.PinnedArithmetic.SecondAggregateHorner20
#check @AspisRefine.PinnedArithmetic.SecondAggregateHorner19
#print axioms AspisRefine.PinnedArithmetic.SecondAggregateHorner19
#check @AspisRefine.PinnedArithmetic.SecondAggregateHorner18
#print axioms AspisRefine.PinnedArithmetic.SecondAggregateHorner18
#check @AspisRefine.PinnedArithmetic.SecondAggregateHorner17
#print axioms AspisRefine.PinnedArithmetic.SecondAggregateHorner17
#check @AspisRefine.PinnedArithmetic.SecondAggregateHorner16
#print axioms AspisRefine.PinnedArithmetic.SecondAggregateHorner16
#check @AspisRefine.PinnedArithmetic.SecondAggregateHorner15
#print axioms AspisRefine.PinnedArithmetic.SecondAggregateHorner15
#check @AspisRefine.PinnedArithmetic.SecondAggregateHorner14
#print axioms AspisRefine.PinnedArithmetic.SecondAggregateHorner14
#check @AspisRefine.PinnedArithmetic.SecondAggregateHorner13
#print axioms AspisRefine.PinnedArithmetic.SecondAggregateHorner13
#check @AspisRefine.PinnedArithmetic.SecondAggregateHorner12
#print axioms AspisRefine.PinnedArithmetic.SecondAggregateHorner12
#check @AspisRefine.PinnedArithmetic.SecondAggregateHorner11
#print axioms AspisRefine.PinnedArithmetic.SecondAggregateHorner11
#check @AspisRefine.PinnedArithmetic.SecondAggregateHorner10
#print axioms AspisRefine.PinnedArithmetic.SecondAggregateHorner10
#check @AspisRefine.PinnedArithmetic.SecondAggregateHorner9
#print axioms AspisRefine.PinnedArithmetic.SecondAggregateHorner9
#check @AspisRefine.PinnedArithmetic.SecondAggregateHorner8
#print axioms AspisRefine.PinnedArithmetic.SecondAggregateHorner8
#check @AspisRefine.PinnedArithmetic.SecondAggregateHorner7
#print axioms AspisRefine.PinnedArithmetic.SecondAggregateHorner7
#check @AspisRefine.PinnedArithmetic.SecondAggregateHorner6
#print axioms AspisRefine.PinnedArithmetic.SecondAggregateHorner6
#check @AspisRefine.PinnedArithmetic.SecondAggregateHorner5
#print axioms AspisRefine.PinnedArithmetic.SecondAggregateHorner5
#check @AspisRefine.PinnedArithmetic.SecondAggregateHorner4
#print axioms AspisRefine.PinnedArithmetic.SecondAggregateHorner4
#check @AspisRefine.PinnedArithmetic.SecondAggregateHorner3
#print axioms AspisRefine.PinnedArithmetic.SecondAggregateHorner3
#check @AspisRefine.PinnedArithmetic.SecondAggregateHorner2
#print axioms AspisRefine.PinnedArithmetic.SecondAggregateHorner2
#check @AspisRefine.PinnedArithmetic.SecondAggregateHorner1
#print axioms AspisRefine.PinnedArithmetic.SecondAggregateHorner1
#check @AspisRefine.PinnedArithmetic.SecondAggregateHorner0
#print axioms AspisRefine.PinnedArithmetic.SecondAggregateHorner0
#check @AspisRefine.PinnedArithmetic.SecondAggregateSpine
#print axioms AspisRefine.PinnedArithmetic.SecondAggregateSpine
#check @AspisRefine.PinnedArithmetic.SecondAggregateValue
#print axioms AspisRefine.PinnedArithmetic.SecondAggregateValue
#check @AspisRefine.PinnedArithmetic.SecondAggregateInput00
#print axioms AspisRefine.PinnedArithmetic.SecondAggregateInput00
#check @AspisRefine.PinnedArithmetic.SecondAggregateInput01
#print axioms AspisRefine.PinnedArithmetic.SecondAggregateInput01
#check @AspisRefine.PinnedArithmetic.SecondAggregateInput02
#print axioms AspisRefine.PinnedArithmetic.SecondAggregateInput02
#check @AspisRefine.PinnedArithmetic.SecondAggregateInput03
#print axioms AspisRefine.PinnedArithmetic.SecondAggregateInput03
#check @AspisRefine.PinnedArithmetic.SecondAggregateInput04
#print axioms AspisRefine.PinnedArithmetic.SecondAggregateInput04
#check @AspisRefine.PinnedArithmetic.SecondAggregateInput05
#print axioms AspisRefine.PinnedArithmetic.SecondAggregateInput05
#check @AspisRefine.PinnedArithmetic.SecondAggregateInput06
#print axioms AspisRefine.PinnedArithmetic.SecondAggregateInput06
#check @AspisRefine.PinnedArithmetic.SecondAggregateInput07
#print axioms AspisRefine.PinnedArithmetic.SecondAggregateInput07
#check @AspisRefine.PinnedArithmetic.SecondAggregateInput08
#print axioms AspisRefine.PinnedArithmetic.SecondAggregateInput08
#check @AspisRefine.PinnedArithmetic.SecondAggregateInput09
#print axioms AspisRefine.PinnedArithmetic.SecondAggregateInput09
#check @AspisRefine.PinnedArithmetic.SecondAggregateInput10
#print axioms AspisRefine.PinnedArithmetic.SecondAggregateInput10
#check @AspisRefine.PinnedArithmetic.SecondAggregateInput11
#print axioms AspisRefine.PinnedArithmetic.SecondAggregateInput11
#check @AspisRefine.PinnedArithmetic.SecondAggregateInput12
#print axioms AspisRefine.PinnedArithmetic.SecondAggregateInput12
#check @AspisRefine.PinnedArithmetic.SecondAggregateInput13
#print axioms AspisRefine.PinnedArithmetic.SecondAggregateInput13
#check @AspisRefine.PinnedArithmetic.SecondAggregateInput14
#print axioms AspisRefine.PinnedArithmetic.SecondAggregateInput14
#check @AspisRefine.PinnedArithmetic.SecondAggregateInput15
#print axioms AspisRefine.PinnedArithmetic.SecondAggregateInput15
#check @AspisRefine.PinnedArithmetic.SecondAggregateInput16
#print axioms AspisRefine.PinnedArithmetic.SecondAggregateInput16
#check @AspisRefine.PinnedArithmetic.SecondAggregateInput17
#print axioms AspisRefine.PinnedArithmetic.SecondAggregateInput17
#check @AspisRefine.PinnedArithmetic.SecondAggregateInput18
#print axioms AspisRefine.PinnedArithmetic.SecondAggregateInput18
#check @AspisRefine.PinnedArithmetic.SecondAggregateInput19
#print axioms AspisRefine.PinnedArithmetic.SecondAggregateInput19
#check @AspisRefine.PinnedArithmetic.SecondAggregateInput20
#print axioms AspisRefine.PinnedArithmetic.SecondAggregateInput20
#check @AspisRefine.PinnedArithmetic.SecondAggregateInput21
#print axioms AspisRefine.PinnedArithmetic.SecondAggregateInput21
#check @AspisRefine.PinnedArithmetic.selected_second_values
#print axioms AspisRefine.PinnedArithmetic.selected_second_values
#check @AspisRefine.PinnedArithmetic.selected_second_rhs2
#print axioms AspisRefine.PinnedArithmetic.selected_second_rhs2
#check @AspisRefine.PinnedArithmetic.pinned_input_rhs2_of_recorded
#print axioms AspisRefine.PinnedArithmetic.pinned_input_rhs2_of_recorded
#check @AspisRefine.PinnedArithmetic.pinned_recorded_derived_row_of_recorded
#print axioms AspisRefine.PinnedArithmetic.pinned_recorded_derived_row_of_recorded
