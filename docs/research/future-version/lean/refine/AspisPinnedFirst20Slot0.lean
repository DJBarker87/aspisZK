import AspisPinnedFirst20Inputs
set_option autoImplicit false
noncomputable section
namespace AspisRefine.PinnedArithmetic
open AspisWideTower AspisV8R15.ExactTowerBase
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
open AspisR1 OraclePortCompactDraft OraclePortSelectedDraft OraclePortStoredDecisionDraftC4
open AspisRefine.Pinned AspisRefine.PinnedCertificates
attribute [local irreducible] proofBytes words
theorem First20Slot0Cell28 : (word 408709350 54478200 1799758917 1550251324 0 0 0 0) + (word 1381464199 858939652 1639812975 913586602 2050049177 1560322727 730557783 450446329) * (word 0 0 0 0 0 0 0 0) = (word 408709350 54478200 1799758917 1550251324 0 0 0 0) := by
  exact horner_zero_cell _ _
theorem First20Slot0Cell27 : (word 1183994131 697666640 1016451066 770720931 0 0 0 0) + (word 1381464199 858939652 1639812975 913586602 2050049177 1560322727 730557783 450446329) * (word 408709350 54478200 1799758917 1550251324 0 0 0 0) = (word 408327177 1583378417 1034429582 299603214 1090484076 1654581631 1858847272 1237638255) := by
  ext <;> norm_num [word,wideU,qm31R]
  · exact (ZMod.intCast_eq_intCast_iff' (-598575649892616499) 408327177 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (10334011273125879535) 1583378417 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (1775166520446604151) 1034429582 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (4150226447667720991) 299603214 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (42673458241355995) 1090484076 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (5252410278235491035) 1654581631 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (1544748204622064011) 1858847272 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (6210197291574673757) 1237638255 2147483647).mpr (by norm_num)
theorem First20Slot0Cell26 : (word 1031261780 1636338174 1708110411 372773884 0 0 0 0) + (word 1381464199 858939652 1639812975 913586602 2050049177 1560322727 730557783 450446329) * (word 408327177 1583378417 1034429582 299603214 1090484076 1654581631 1858847272 1237638255) = (word 1066869326 486893979 2144941872 222490587 1661364436 2049238152 1182943449 565105568) := by
  ext <;> norm_num [word,wideU,qm31R]
  · exact (ZMod.intCast_eq_intCast_iff' (-2662799944343128271) 1066869326 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (23039495624081535791) 486893979 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (-91887812338115034) 2144941872 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (13648831320916109389) 222490587 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (-884302172541304547) 1661364436 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (18468850055525159417) 2049238152 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (3019694123653402940) 1182943449 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (10584770850213691802) 565105568 2147483647).mpr (by norm_num)
theorem First20Slot0Cell25 : (word 177295514 0 0 0 0 0 0 0) + (word 1381464199 858939652 1639812975 913586602 2050049177 1560322727 730557783 450446329) * (word 1066869326 486893979 2144941872 222490587 1661364436 2049238152 1182943449 565105568) = (word 202402511 487235578 672098116 1567196370 207770628 1426259287 822364842 2094725098) := by
  ext <;> norm_num [word,wideU,qm31R]
  · exact (ZMod.intCast_eq_intCast_iff' (3777556366012924878) 202402511 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (21885324666781436492) 487235578 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (4558729523336031889) 672098116 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (13217183091271911635) 1567196370 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (4606888379106487006) 207770628 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (16083319342428332511) 1426259287 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (6611142166763097373) 822364842 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (11314107498569623106) 2094725098 2147483647).mpr (by norm_num)
theorem First20Slot0Cell24 : (word 1272702646 0 0 0 0 0 0 0) + (word 1381464199 858939652 1639812975 913586602 2050049177 1560322727 730557783 450446329) * (word 202402511 487235578 672098116 1567196370 207770628 1426259287 822364842 2094725098) = (word 644668453 381223506 1044280027 513092710 1282517652 217677207 168536643 204864820) := by
  ext <;> norm_num [word,wideU,qm31R]
  · exact (ZMod.intCast_eq_intCast_iff' (-14841577296319702018) 644668453 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (18237926296867094433) 381223506 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (-4916663364233105044) 1044280027 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (10433017455810060337) 513092710 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (-8477522323979758115) 1282517652 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (13951200181652308040) 217677207 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (-2764585934907819319) 168536643 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (10837409252812361882) 204864820 2147483647).mpr (by norm_num)
theorem First20Slot0Cell23 : (word 1540592033 0 0 0 0 0 0 0) + (word 1381464199 858939652 1639812975 913586602 2050049177 1560322727 730557783 450446329) * (word 644668453 381223506 1044280027 513092710 1282517652 217677207 168536643 204864820) = (word 615187784 1691940991 2026198971 1237100563 100285346 154473078 1368906514 664382965) := by
  ext <;> norm_num [word,wideU,qm31R]
  · exact (ZMod.intCast_eq_intCast_iff' (1564884098826885552) 615187784 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (9619005721087431427) 1691940991 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (3836460366805182202) 2026198971 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (5749288616642314496) 1237100563 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (2218388166940271376) 100285346 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (6481026872805333824) 154473078 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (3600564948291833237) 1368906514 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (5206590556835586279) 664382965 2147483647).mpr (by norm_num)
theorem First20Slot0Cell22 : (word 654350388 0 0 0 0 0 0 0) + (word 1381464199 858939652 1639812975 913586602 2050049177 1560322727 730557783 450446329) * (word 615187784 1691940991 2026198971 1237100563 100285346 154473078 1368906514 664382965) = (word 883340838 1944978542 1690448646 840386979 899900957 1134692439 788360000 1013373581) := by
  ext <;> norm_num [word,wideU,qm31R]
  · exact (ZMod.intCast_eq_intCast_iff' (-207625255048840630) 883340838 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (21902910508461226571) 1944978542 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (1463750758433398760) 1690448646 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (10163816355770206049) 840386979 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (-407922379785380710) 899900957 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (15601870692643508957) 1134692439 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (3254588169490279899) 788360000 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (9649366704623712962) 1013373581 2147483647).mpr (by norm_num)
theorem First20Slot0Cell21 : (word 1722059709 0 0 0 0 0 0 0) + (word 1381464199 858939652 1639812975 913586602 2050049177 1560322727 730557783 450446329) * (word 883340838 1944978542 1690448646 840386979 899900957 1134692439 788360000 1013373581) = (word 1528253708 1206420698 1408520915 1453917740 1940134505 887716903 1605193385 1762286710) := by
  ext <;> norm_num [word,wideU,qm31R]
  · exact (ZMod.intCast_eq_intCast_iff' (-3543537563665848747) 1528253708 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (20559858343509880927) 1206420698 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (502917255374234027) 1408520915 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (12650034289926021078) 1453917740 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (-2265980121959048129) 1940134505 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (16444247487524246582) 887716903 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (2581144853455383430) 1605193385 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (10939210753163040771) 1762286710 2147483647).mpr (by norm_num)
theorem First20Slot0Cell20 : (word 1148307567 0 0 0 0 0 0 0) + (word 1381464199 858939652 1639812975 913586602 2050049177 1560322727 730557783 450446329) * (word 1528253708 1206420698 1408520915 1453917740 1940134505 887716903 1605193385 1762286710) = (word 1381828497 1988193339 288012092 745153507 84507661 102137076 229699512 835629059) := by
  ext <;> norm_num [word,wideU,qm31R]
  · exact (ZMod.intCast_eq_intCast_iff' (-5155958858250169830) 1381828497 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (28140852948258300644) 1988193339 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (3440356523194024748) 288012092 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (15839847885052395627) 745153507 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (-91998201500455986) 84507661 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (21252783308780364109) 102137076 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (4266276841838819161) 229699512 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (13789577195742681396) 835629059 2147483647).mpr (by norm_num)
theorem First20Slot0Cell19 : (word 1976125603 0 0 0 0 0 0 0) + (word 1381464199 858939652 1639812975 913586602 2050049177 1560322727 730557783 450446329) * (word 1381828497 1988193339 288012092 745153507 84507661 102137076 229699512 835629059) = (word 181502147 320092865 729242204 1275947254 1108822851 1832103838 518219638 235503758) := by
  ext <;> norm_num [word,wideU,qm31R]
  · exact (ZMod.intCast_eq_intCast_iff' (-5519400213786971323) 181502147 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (10246234879246227987) 320092865 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (-909869104457294689) 729242204 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (7360006340259179370) 1275947254 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (-3518624526839537665) 1108822851 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (10442155670061954329) 1832103838 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (-813477413534596542) 518219638 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (5648303255122601160) 235503758 2147483647).mpr (by norm_num)
theorem First20Slot0Cell18 : (word 441095542 0 0 0 0 0 0 0) + (word 1381464199 858939652 1639812975 913586602 2050049177 1560322727 730557783 450446329) * (word 181502147 320092865 729242204 1275947254 1108822851 1832103838 518219638 235503758) = (word 288935988 260852239 1752136353 2071274890 811720066 918722763 2042090434 1163938771) := by
  ext <;> norm_num [word,wideU,qm31R]
  · exact (ZMod.intCast_eq_intCast_iff' (-4492367362092629802) 288935988 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (13083632997514050628) 260852239 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (-529338617548462088) 1752136353 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (9649251379367319430) 2071274890 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (-1104209674279338187) 811720066 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (9255960447861590736) 918722763 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (150600970769382961) 2042090434 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (8856983863672153094) 1163938771 2147483647).mpr (by norm_num)
theorem First20Slot0Cell17 : (word 833901077 0 0 0 0 0 0 0) + (word 1381464199 858939652 1639812975 913586602 2050049177 1560322727 730557783 450446329) * (word 288935988 260852239 1752136353 2071274890 811720066 918722763 2042090434 1163938771) = (word 1582087106 143959111 1270407259 1453493390 152031083 564192206 635410520 286824678) := by
  ext <;> norm_num [word,wideU,qm31R]
  · exact (ZMod.intCast_eq_intCast_iff' (-4370750068322678829) 1582087106 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (27351862274775709852) 143959111 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (1272434987545112217) 1270407259 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (12715986989500991221) 1453493390 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (-294491226999338025) 152031083 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (17737716143789889045) 564192206 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (2766750856925980122) 635410520 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (12910913617263528404) 286824678 2147483647).mpr (by norm_num)
theorem First20Slot0Cell16 : (word 1600741425 0 0 0 0 0 0 0) + (word 1381464199 858939652 1639812975 913586602 2050049177 1560322727 730557783 450446329) * (word 1582087106 143959111 1270407259 1453493390 152031083 564192206 635410520 286824678) = (word 1792000693 1101421161 814222953 1879137160 1036116283 931441949 95257196 1611442558) := by
  ext <;> norm_num [word,wideU,qm31R]
  · exact (ZMod.intCast_eq_intCast_iff' (-607544577453416484) 1792000693 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (14233525642096742933) 1101421161 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (2574965782002782960) 814222953 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (7500956825170205324) 1879137160 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (2165800339220263261) 1036116283 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (10096892087439323492) 931441949 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (1792734679496613129) 95257196 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (7785874600020324888) 1611442558 2147483647).mpr (by norm_num)
theorem First20Slot0Cell15 : (word 504872945 0 0 0 0 0 0 0) + (word 1381464199 858939652 1639812975 913586602 2050049177 1560322727 730557783 450446329) * (word 1792000693 1101421161 814222953 1879137160 1036116283 931441949 95257196 1611442558) = (word 1573921658 1723984915 1819865717 1912481634 1159346975 1381971814 838708780 1604280178) := by
  ext <;> norm_num [word,wideU,qm31R]
  · exact (ZMod.intCast_eq_intCast_iff' (-11621704526987177760) 1573921658 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (17546807034869734400) 1723984915 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (-418919049916216378) 1819865717 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (12048822026233847753) 1912481634 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (-5017853656853104190) 1159346975 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (14601324414979707136) 1381971814 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (-854287853139279174) 838708780 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (11516569035092867686) 1604280178 2147483647).mpr (by norm_num)
theorem First20Slot0Cell14 : (word 630926815 0 0 0 0 0 0 0) + (word 1381464199 858939652 1639812975 913586602 2050049177 1560322727 730557783 450446329) * (word 1573921658 1723984915 1819865717 1912481634 1159346975 1381971814 838708780 1604280178) = (word 1147703150 1169916005 1535765101 463844568 650076006 21161998 1402786426 564469691) := by
  ext <;> norm_num [word,wideU,qm31R]
  · exact (ZMod.intCast_eq_intCast_iff' (-8879169066093585950) 1147703150 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (26267335460861434755) 1169916005 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (328050503247133194) 1535765101 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (16101880351864583960) 463844568 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (-3907226031971245529) 650076006 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (20500522117175046026) 21161998 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (1539231271432219931) 1402786426 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (14990692102345709986) 564469691 2147483647).mpr (by norm_num)
theorem First20Slot0Cell13 : (word 1424559409 0 0 0 0 0 0 0) + (word 1381464199 858939652 1639812975 913586602 2050049177 1560322727 730557783 450446329) * (word 1147703150 1169916005 1535765101 463844568 650076006 21161998 1402786426 564469691) = (word 1365754129 1447794471 1399733371 1153065876 1247738686 1548538594 434671712 1878975762) := by
  ext <;> norm_num [word,wideU,qm31R]
  · exact (ZMod.intCast_eq_intCast_iff' (3872710963847920860) 1365754129 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (18792916871390683773) 1447794471 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (4332905937656026750) 1399733371 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (8843664059833540700) 1153065876 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (3564731597950159421) 1247738686 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (13950099990603589328) 1548538594 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (5235849437180698042) 434671712 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (7332169281292776151) 1878975762 2147483647).mpr (by norm_num)
theorem First20Slot0Cell12 : (word 1531754930 0 0 0 0 0 0 0) + (word 1381464199 858939652 1639812975 913586602 2050049177 1560322727 730557783 450446329) * (word 1365754129 1447794471 1399733371 1153065876 1247738686 1548538594 434671712 1878975762) = (word 1096638485 719113797 1690640673 1634053866 1794810028 1440541655 481613379 28440661) := by
  ext <;> norm_num [word,wideU,qm31R]
  · exact (ZMod.intCast_eq_intCast_iff' (-9919620997580814957) 1096638485 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (21374647770799459444) 719113797 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (-624277555383835804) 1690640673 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (14146676209181753545) 1634053866 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (-5017993362913780369) 1794810028 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (17711745171076638475) 1440541655 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (1033866553055167989) 481613379 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (12869099533417677987) 28440661 2147483647).mpr (by norm_num)
theorem First20Slot0Cell11 : (word 219663633 0 0 0 0 0 0 0) + (word 1381464199 858939652 1639812975 913586602 2050049177 1560322727 730557783 450446329) * (word 1096638485 719113797 1690640673 1634053866 1794810028 1440541655 481613379 28440661) = (word 308351393 2066916883 1530251824 1476631028 1238285289 374066794 154351461 1886806634) := by
  ext <;> norm_num [word,wideU,qm31R]
  · exact (ZMod.intCast_eq_intCast_iff' (-227909449850521983) 308351393 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (18609603192545965837) 2066916883 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (3945406425084460469) 1530251824 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (12458768160712473262) 1476631028 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (2451954118080630106) 1238285289 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (12863741920693808169) 374066794 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (3661476791716076520) 154351461 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (11462066684246065297) 1886806634 2147483647).mpr (by norm_num)
theorem First20Slot0Cell10 : (word 1982423339 0 0 0 0 0 0 0) + (word 1381464199 858939652 1639812975 913586602 2050049177 1560322727 730557783 450446329) * (word 308351393 2066916883 1530251824 1476631028 1238285289 374066794 154351461 1886806634) = (word 579024533 664491265 398618497 1698451381 568243639 355136780 2121305674 21259281) := by
  ext <;> norm_num [word,wideU,qm31R]
  · exact (ZMod.intCast_eq_intCast_iff' (-11571061235031176098) 579024533 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (19907784607970231229) 664491265 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (-1504370211958841093) 398618497 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (11883103876224239531) 1698451381 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (-8242378665700862675) 568243639 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (15287089848089683607) 355136780 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (408695784009668862) 2121305674 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (11547565728718782556) 21259281 2147483647).mpr (by norm_num)
theorem First20Slot0Cell9 : (word 714362001 0 0 0 0 0 0 0) + (word 1381464199 858939652 1639812975 913586602 2050049177 1560322727 730557783 450446329) * (word 579024533 664491265 398618497 1698451381 568243639 355136780 2121305674 21259281) = (word 339962018 1638101970 2120136293 1473666586 1362439600 1420844637 1544889398 35137478) := by
  ext <;> norm_num [word,wideU,qm31R]
  · exact (ZMod.intCast_eq_intCast_iff' (556416859420873795) 339962018 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (19124530458832108942) 1638101970 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (2154285908798707496) 2120136293 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (9404351970003676548) 1473666586 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (3207494384114110308) 1362439600 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (13016137282706155152) 1420844637 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (1810360951842914515) 1544889398 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (7803091264752311153) 35137478 2147483647).mpr (by norm_num)
theorem First20Slot0Cell8 : (word 1983278018 0 0 0 0 0 0 0) + (word 1381464199 858939652 1639812975 913586602 2050049177 1560322727 730557783 450446329) * (word 339962018 1638101970 2120136293 1473666586 1362439600 1420844637 1544889398 35137478) = (word 229833507 1994600079 1225474533 258226324 1723393207 527793862 1330788841 391442200) := by
  ext <;> norm_num [word,wideU,qm31R]
  · exact (ZMod.intCast_eq_intCast_iff' (1770684281036571441) 229833507 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (25128371714410896554) 1994600079 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (2804166974051349474) 1225474533 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (14448222077651479989) 258226324 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (2074703336277491029) 1723393207 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (17409273073441516420) 527793862 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (4597583007169539875) 1330788841 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (12629182566248559058) 391442200 2147483647).mpr (by norm_num)
theorem First20Slot0Cell7 : (word 1758075203 0 0 0 0 0 0 0) + (word 1381464199 858939652 1639812975 913586602 2050049177 1560322727 730557783 450446329) * (word 229833507 1994600079 1225474533 258226324 1723393207 527793862 1330788841 391442200) = (word 494875242 12897634 1362427904 1565093791 866737957 1684640276 695156897 1079085908) := by
  ext <;> norm_num [word,wideU,qm31R]
  · exact (ZMod.intCast_eq_intCast_iff' (2845107484182937100) 494875242 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (19032892326352517096) 12897634 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (3441673283931369668) 1362427904 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (11227870584910552575) 1565093791 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (1895253122919352780) 866737957 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (14457338316810617054) 1684640276 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (5224882083837131643) 695156897 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (8125993555568550695) 1079085908 2147483647).mpr (by norm_num)
theorem First20Slot0Cell6 : (word 1229446076 0 0 0 0 0 0 0) + (word 1381464199 858939652 1639812975 913586602 2050049177 1560322727 730557783 450446329) * (word 494875242 12897634 1362427904 1565093791 866737957 1684640276 695156897 1079085908) = (word 35272650 828852170 1491050130 1501254424 874078021 1922566243 47440757 1745722101) := by
  ext <;> norm_num [word,wideU,qm31R]
  · exact (ZMod.intCast_eq_intCast_iff' (-7216529269262467567) 35272650 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (18321212041779690806) 828852170 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (-572084569713375656) 1491050130 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (10836324789899402015) 1501254424 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (-2528059106761879552) 874078021 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (12638136524468169718) 1922566243 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (622406113170386261) 47440757 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (11208835204144827005) 1745722101 2147483647).mpr (by norm_num)
theorem First20Slot0Cell5 : (word 1381464848 0 0 0 0 0 0 0) + (word 1381464199 858939652 1639812975 913586602 2050049177 1560322727 730557783 450446329) * (word 35272650 828852170 1491050130 1501254424 874078021 1922566243 47440757 1745722101) = (word 1870161420 1712715156 61427017 1868408211 787179793 180306327 667370184 313524817) := by
  ext <;> norm_num [word,wideU,qm31R]
  · exact (ZMod.intCast_eq_intCast_iff' (-13499425946584246576) 1870161420 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (17944941550152940298) 1712715156 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (-3937075320813787244) 61427017 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (11892982496591408238) 1868408211 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (-8547238491289341614) 787179793 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (13405730818356793158) 180306327 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (-1390338520796744238) 667370184 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (12429174011680090748) 313524817 2147483647).mpr (by norm_num)
theorem First20Slot0Cell4 : (word 1488799957 0 0 0 0 0 0 0) + (word 1381464199 858939652 1639812975 913586602 2050049177 1560322727 730557783 450446329) * (word 1870161420 1712715156 61427017 1868408211 787179793 180306327 667370184 313524817) = (word 1427267595 1713312758 364086126 222108991 1306006207 2051228637 1463939966 2120127499) := by
  ext <;> norm_num [word,wideU,qm31R]
  · exact (ZMod.intCast_eq_intCast_iff' (-4644717611878378453) 1427267595 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (14319629429031828930) 1713312758 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (1477422209234488342) 364086126 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (10154530732499064176) 222108991 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (-399972150104945702) 1306006207 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (12398565428633413817) 2051228637 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (-415865350000944599) 1463939966 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (8040999010014582796) 2120127499 2147483647).mpr (by norm_num)
theorem First20Slot0Cell3 : (word 1681068372 0 0 0 0 0 0 0) + (word 1381464199 858939652 1639812975 913586602 2050049177 1560322727 730557783 450446329) * (word 1427267595 1713312758 364086126 222108991 1306006207 2051228637 1463939966 2120127499) = (word 1689471979 434473275 354431134 1763208663 74074482 1310036947 1156195324 1117397935) := by
  ext <;> norm_num [word,wideU,qm31R]
  · exact (ZMod.intCast_eq_intCast_iff' (-8679510278165304025) 1689471979 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (22538649901508774879) 434473275 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (-1415139496216273826) 354431134 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (15507012563160300108) 1763208663 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (-3586135207508226204) 74074482 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (20605084828108170457) 1310036947 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (1139728763710857585) 1156195324 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (11661105058542584100) 1117397935 2147483647).mpr (by norm_num)
theorem First20Slot0Cell2 : (word 77861233 0 0 0 0 0 0 0) + (word 1381464199 858939652 1639812975 913586602 2050049177 1560322727 730557783 450446329) * (word 1689471979 434473275 354431134 1763208663 74074482 1310036947 1156195324 1117397935) = (word 727049000 1541120271 1161790929 582753984 2095151958 2008023873 6573016 2003892618) := by
  ext <;> norm_num [word,wideU,qm31R]
  · exact (ZMod.intCast_eq_intCast_iff' (-8217305679419319521) 727049000 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (17713128550077843433) 1541120271 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (-1198039202323752337) 1161790929 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (10812993828707708300) 582753984 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (-1894103793152039406) 2095151958 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (14412786030835335726) 2008023873 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (-1423922135597195489) 6573016 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (9998751995649560987) 2003892618 2147483647).mpr (by norm_num)
theorem First20Slot0Cell1 : (word 1137146335 0 0 0 0 0 0 0) + (word 1381464199 858939652 1639812975 913586602 2050049177 1560322727 730557783 450446329) * (word 727049000 1541120271 1161790929 582753984 2095151958 2008023873 6573016 2003892618) = (word 1253157060 779814610 1924135291 214496884 1801590133 1085384539 1281869151 1783026294) := by
  ext <;> norm_num [word,wideU,qm31R]
  · exact (ZMod.intCast_eq_intCast_iff' (-11094202717342616074) 1253157060 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (18731234876171065613) 779814610 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (-1211909465577415690) 1924135291 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (14415990381733294258) 214496884 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (-6453016573774035396) 1801590133 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (16115878793358570135) 1085384539 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (1198414806099723658) 1281869151 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (12441655170926087049) 1783026294 2147483647).mpr (by norm_num)
theorem First20Slot0Cell0 : (word 353841331 0 0 0 0 0 0 0) + (word 1381464199 858939652 1639812975 913586602 2050049177 1560322727 730557783 450446329) * (word 1253157060 779814610 1924135291 214496884 1801590133 1085384539 1281869151 1783026294) = (word 1593217703 1756555464 1920864022 1715125784 620553233 630590763 304542557 1191273966) := by
  ext <;> norm_num [word,wideU,qm31R]
  · exact (ZMod.intCast_eq_intCast_iff' (-1043463816460053432) 1593217703 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (24524941223968815246) 1756555464 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (4202824055437865642) 1920864022 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (13302163005061279881) 1715125784 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (1354772235077986234) 620553233 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (18619714596386702747) 630590763 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (6376149080215498687) 304542557 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (11566152306080280944) 1191273966 2147483647).mpr (by norm_num)
def First20Slot0Tail29 : List WideExact := []
theorem First20Slot0Horner29 : horner PinnedGamma First20Slot0Tail29 = (word 0 0 0 0 0 0 0 0) := by rfl
def First20Slot0Tail28 : List WideExact := (word 408709350 54478200 1799758917 1550251324 0 0 0 0) :: First20Slot0Tail29
theorem First20Slot0Horner28 : horner PinnedGamma First20Slot0Tail28 = (word 408709350 54478200 1799758917 1550251324 0 0 0 0) := by
  rw [First20Slot0Tail28]
  exact horner_step _ _ _ _ _ First20Slot0Horner29 First20Slot0Cell28
def First20Slot0Tail27 : List WideExact := (word 1183994131 697666640 1016451066 770720931 0 0 0 0) :: First20Slot0Tail28
theorem First20Slot0Horner27 : horner PinnedGamma First20Slot0Tail27 = (word 408327177 1583378417 1034429582 299603214 1090484076 1654581631 1858847272 1237638255) := by
  rw [First20Slot0Tail27]
  exact horner_step _ _ _ _ _ First20Slot0Horner28 First20Slot0Cell27
def First20Slot0Tail26 : List WideExact := (word 1031261780 1636338174 1708110411 372773884 0 0 0 0) :: First20Slot0Tail27
theorem First20Slot0Horner26 : horner PinnedGamma First20Slot0Tail26 = (word 1066869326 486893979 2144941872 222490587 1661364436 2049238152 1182943449 565105568) := by
  rw [First20Slot0Tail26]
  exact horner_step _ _ _ _ _ First20Slot0Horner27 First20Slot0Cell26
def First20Slot0Tail25 : List WideExact := (word 177295514 0 0 0 0 0 0 0) :: First20Slot0Tail26
theorem First20Slot0Horner25 : horner PinnedGamma First20Slot0Tail25 = (word 202402511 487235578 672098116 1567196370 207770628 1426259287 822364842 2094725098) := by
  rw [First20Slot0Tail25]
  exact horner_step _ _ _ _ _ First20Slot0Horner26 First20Slot0Cell25
def First20Slot0Tail24 : List WideExact := (word 1272702646 0 0 0 0 0 0 0) :: First20Slot0Tail25
theorem First20Slot0Horner24 : horner PinnedGamma First20Slot0Tail24 = (word 644668453 381223506 1044280027 513092710 1282517652 217677207 168536643 204864820) := by
  rw [First20Slot0Tail24]
  exact horner_step _ _ _ _ _ First20Slot0Horner25 First20Slot0Cell24
def First20Slot0Tail23 : List WideExact := (word 1540592033 0 0 0 0 0 0 0) :: First20Slot0Tail24
theorem First20Slot0Horner23 : horner PinnedGamma First20Slot0Tail23 = (word 615187784 1691940991 2026198971 1237100563 100285346 154473078 1368906514 664382965) := by
  rw [First20Slot0Tail23]
  exact horner_step _ _ _ _ _ First20Slot0Horner24 First20Slot0Cell23
def First20Slot0Tail22 : List WideExact := (word 654350388 0 0 0 0 0 0 0) :: First20Slot0Tail23
theorem First20Slot0Horner22 : horner PinnedGamma First20Slot0Tail22 = (word 883340838 1944978542 1690448646 840386979 899900957 1134692439 788360000 1013373581) := by
  rw [First20Slot0Tail22]
  exact horner_step _ _ _ _ _ First20Slot0Horner23 First20Slot0Cell22
def First20Slot0Tail21 : List WideExact := (word 1722059709 0 0 0 0 0 0 0) :: First20Slot0Tail22
theorem First20Slot0Horner21 : horner PinnedGamma First20Slot0Tail21 = (word 1528253708 1206420698 1408520915 1453917740 1940134505 887716903 1605193385 1762286710) := by
  rw [First20Slot0Tail21]
  exact horner_step _ _ _ _ _ First20Slot0Horner22 First20Slot0Cell21
def First20Slot0Tail20 : List WideExact := (word 1148307567 0 0 0 0 0 0 0) :: First20Slot0Tail21
theorem First20Slot0Horner20 : horner PinnedGamma First20Slot0Tail20 = (word 1381828497 1988193339 288012092 745153507 84507661 102137076 229699512 835629059) := by
  rw [First20Slot0Tail20]
  exact horner_step _ _ _ _ _ First20Slot0Horner21 First20Slot0Cell20
def First20Slot0Tail19 : List WideExact := (word 1976125603 0 0 0 0 0 0 0) :: First20Slot0Tail20
theorem First20Slot0Horner19 : horner PinnedGamma First20Slot0Tail19 = (word 181502147 320092865 729242204 1275947254 1108822851 1832103838 518219638 235503758) := by
  rw [First20Slot0Tail19]
  exact horner_step _ _ _ _ _ First20Slot0Horner20 First20Slot0Cell19
def First20Slot0Tail18 : List WideExact := (word 441095542 0 0 0 0 0 0 0) :: First20Slot0Tail19
theorem First20Slot0Horner18 : horner PinnedGamma First20Slot0Tail18 = (word 288935988 260852239 1752136353 2071274890 811720066 918722763 2042090434 1163938771) := by
  rw [First20Slot0Tail18]
  exact horner_step _ _ _ _ _ First20Slot0Horner19 First20Slot0Cell18
def First20Slot0Tail17 : List WideExact := (word 833901077 0 0 0 0 0 0 0) :: First20Slot0Tail18
theorem First20Slot0Horner17 : horner PinnedGamma First20Slot0Tail17 = (word 1582087106 143959111 1270407259 1453493390 152031083 564192206 635410520 286824678) := by
  rw [First20Slot0Tail17]
  exact horner_step _ _ _ _ _ First20Slot0Horner18 First20Slot0Cell17
def First20Slot0Tail16 : List WideExact := (word 1600741425 0 0 0 0 0 0 0) :: First20Slot0Tail17
theorem First20Slot0Horner16 : horner PinnedGamma First20Slot0Tail16 = (word 1792000693 1101421161 814222953 1879137160 1036116283 931441949 95257196 1611442558) := by
  rw [First20Slot0Tail16]
  exact horner_step _ _ _ _ _ First20Slot0Horner17 First20Slot0Cell16
def First20Slot0Tail15 : List WideExact := (word 504872945 0 0 0 0 0 0 0) :: First20Slot0Tail16
theorem First20Slot0Horner15 : horner PinnedGamma First20Slot0Tail15 = (word 1573921658 1723984915 1819865717 1912481634 1159346975 1381971814 838708780 1604280178) := by
  rw [First20Slot0Tail15]
  exact horner_step _ _ _ _ _ First20Slot0Horner16 First20Slot0Cell15
def First20Slot0Tail14 : List WideExact := (word 630926815 0 0 0 0 0 0 0) :: First20Slot0Tail15
theorem First20Slot0Horner14 : horner PinnedGamma First20Slot0Tail14 = (word 1147703150 1169916005 1535765101 463844568 650076006 21161998 1402786426 564469691) := by
  rw [First20Slot0Tail14]
  exact horner_step _ _ _ _ _ First20Slot0Horner15 First20Slot0Cell14
def First20Slot0Tail13 : List WideExact := (word 1424559409 0 0 0 0 0 0 0) :: First20Slot0Tail14
theorem First20Slot0Horner13 : horner PinnedGamma First20Slot0Tail13 = (word 1365754129 1447794471 1399733371 1153065876 1247738686 1548538594 434671712 1878975762) := by
  rw [First20Slot0Tail13]
  exact horner_step _ _ _ _ _ First20Slot0Horner14 First20Slot0Cell13
def First20Slot0Tail12 : List WideExact := (word 1531754930 0 0 0 0 0 0 0) :: First20Slot0Tail13
theorem First20Slot0Horner12 : horner PinnedGamma First20Slot0Tail12 = (word 1096638485 719113797 1690640673 1634053866 1794810028 1440541655 481613379 28440661) := by
  rw [First20Slot0Tail12]
  exact horner_step _ _ _ _ _ First20Slot0Horner13 First20Slot0Cell12
def First20Slot0Tail11 : List WideExact := (word 219663633 0 0 0 0 0 0 0) :: First20Slot0Tail12
theorem First20Slot0Horner11 : horner PinnedGamma First20Slot0Tail11 = (word 308351393 2066916883 1530251824 1476631028 1238285289 374066794 154351461 1886806634) := by
  rw [First20Slot0Tail11]
  exact horner_step _ _ _ _ _ First20Slot0Horner12 First20Slot0Cell11
def First20Slot0Tail10 : List WideExact := (word 1982423339 0 0 0 0 0 0 0) :: First20Slot0Tail11
theorem First20Slot0Horner10 : horner PinnedGamma First20Slot0Tail10 = (word 579024533 664491265 398618497 1698451381 568243639 355136780 2121305674 21259281) := by
  rw [First20Slot0Tail10]
  exact horner_step _ _ _ _ _ First20Slot0Horner11 First20Slot0Cell10
def First20Slot0Tail9 : List WideExact := (word 714362001 0 0 0 0 0 0 0) :: First20Slot0Tail10
theorem First20Slot0Horner9 : horner PinnedGamma First20Slot0Tail9 = (word 339962018 1638101970 2120136293 1473666586 1362439600 1420844637 1544889398 35137478) := by
  rw [First20Slot0Tail9]
  exact horner_step _ _ _ _ _ First20Slot0Horner10 First20Slot0Cell9
def First20Slot0Tail8 : List WideExact := (word 1983278018 0 0 0 0 0 0 0) :: First20Slot0Tail9
theorem First20Slot0Horner8 : horner PinnedGamma First20Slot0Tail8 = (word 229833507 1994600079 1225474533 258226324 1723393207 527793862 1330788841 391442200) := by
  rw [First20Slot0Tail8]
  exact horner_step _ _ _ _ _ First20Slot0Horner9 First20Slot0Cell8
def First20Slot0Tail7 : List WideExact := (word 1758075203 0 0 0 0 0 0 0) :: First20Slot0Tail8
theorem First20Slot0Horner7 : horner PinnedGamma First20Slot0Tail7 = (word 494875242 12897634 1362427904 1565093791 866737957 1684640276 695156897 1079085908) := by
  rw [First20Slot0Tail7]
  exact horner_step _ _ _ _ _ First20Slot0Horner8 First20Slot0Cell7
def First20Slot0Tail6 : List WideExact := (word 1229446076 0 0 0 0 0 0 0) :: First20Slot0Tail7
theorem First20Slot0Horner6 : horner PinnedGamma First20Slot0Tail6 = (word 35272650 828852170 1491050130 1501254424 874078021 1922566243 47440757 1745722101) := by
  rw [First20Slot0Tail6]
  exact horner_step _ _ _ _ _ First20Slot0Horner7 First20Slot0Cell6
def First20Slot0Tail5 : List WideExact := (word 1381464848 0 0 0 0 0 0 0) :: First20Slot0Tail6
theorem First20Slot0Horner5 : horner PinnedGamma First20Slot0Tail5 = (word 1870161420 1712715156 61427017 1868408211 787179793 180306327 667370184 313524817) := by
  rw [First20Slot0Tail5]
  exact horner_step _ _ _ _ _ First20Slot0Horner6 First20Slot0Cell5
def First20Slot0Tail4 : List WideExact := (word 1488799957 0 0 0 0 0 0 0) :: First20Slot0Tail5
theorem First20Slot0Horner4 : horner PinnedGamma First20Slot0Tail4 = (word 1427267595 1713312758 364086126 222108991 1306006207 2051228637 1463939966 2120127499) := by
  rw [First20Slot0Tail4]
  exact horner_step _ _ _ _ _ First20Slot0Horner5 First20Slot0Cell4
def First20Slot0Tail3 : List WideExact := (word 1681068372 0 0 0 0 0 0 0) :: First20Slot0Tail4
theorem First20Slot0Horner3 : horner PinnedGamma First20Slot0Tail3 = (word 1689471979 434473275 354431134 1763208663 74074482 1310036947 1156195324 1117397935) := by
  rw [First20Slot0Tail3]
  exact horner_step _ _ _ _ _ First20Slot0Horner4 First20Slot0Cell3
def First20Slot0Tail2 : List WideExact := (word 77861233 0 0 0 0 0 0 0) :: First20Slot0Tail3
theorem First20Slot0Horner2 : horner PinnedGamma First20Slot0Tail2 = (word 727049000 1541120271 1161790929 582753984 2095151958 2008023873 6573016 2003892618) := by
  rw [First20Slot0Tail2]
  exact horner_step _ _ _ _ _ First20Slot0Horner3 First20Slot0Cell2
def First20Slot0Tail1 : List WideExact := (word 1137146335 0 0 0 0 0 0 0) :: First20Slot0Tail2
theorem First20Slot0Horner1 : horner PinnedGamma First20Slot0Tail1 = (word 1253157060 779814610 1924135291 214496884 1801590133 1085384539 1281869151 1783026294) := by
  rw [First20Slot0Tail1]
  exact horner_step _ _ _ _ _ First20Slot0Horner2 First20Slot0Cell1
def First20Slot0Tail0 : List WideExact := (word 353841331 0 0 0 0 0 0 0) :: First20Slot0Tail1
theorem First20Slot0Horner0 : horner PinnedGamma First20Slot0Tail0 = (word 1593217703 1756555464 1920864022 1715125784 620553233 630590763 304542557 1191273966) := by
  rw [First20Slot0Tail0]
  exact horner_step _ _ _ _ _ First20Slot0Horner1 First20Slot0Cell0
theorem First20Slot0Spine : List.ofFn First20Slot0 = First20Slot0Tail0 := by rfl
attribute [local irreducible] PinnedGamma word
theorem First20Slot0Actual : TwoFoldExtraction.batchedWord
    (LiteralTypedWords.word ExactBaseProjection.embed LiteralOpeningView.eK
      (words pinnedParsed pinnedQueries).c1 (words pinnedParsed pinnedQueries).c2) PinnedGamma
    (AspisR1.childIndex (⟨71479,by omega⟩ : Fin 262144) 0) = (word 1593217703 1756555464 1920864022 1715125784 620553233 630590763 304542557 1191273966) := by
  rw [first_batched_horner,First20Word0,First20Slot0Spine,First20Slot0Horner0]
#print axioms First20Slot0Actual
end AspisRefine.PinnedArithmetic
