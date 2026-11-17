import AspisPinnedFirst19Slot0
import AspisPinnedFirst19Slot1
import AspisPinnedFirst19Slot2
import AspisPinnedFirst19Slot3
import AspisPinnedFirstGeometry19
import AspisPinnedSecondValue19
set_option autoImplicit false
noncomputable section
namespace AspisRefine.PinnedArithmetic
open AspisWideTower AspisV8R15.ExactTowerBase
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
open AspisR1 OraclePortCompactDraft OraclePortSelectedDraft OraclePortStoredDecisionDraftC4
open AspisRefine.Pinned AspisRefine.PinnedCertificates
attribute [local irreducible] proofBytes words
open AspisV5FriConcreteEncoderCommutation
def First19FoldCoefficients : Fin 4 → WideExact := ![(word 283429765 1312185733 1929766457 1921004252 555930197 1305286047 1975953497 574638310),(word 990005459 36656819 1456676087 1081411135 1286280763 1339118100 997870738 2034319139),(word 1355536003 1024990992 871882231 2096103458 573116801 267197331 338915703 1690973562),(word 1066898289 295193651 53245410 61861470 61558590 245560883 800401153 1385466857)]
def First19FoldFibre : Fin 4 → WideExact := ![(word 865679141 923476199 1721512898 1858398368 209659517 1355086710 718297663 268247395),(word 528685714 1755394733 1465270086 443996450 14802987 1629457016 1501635692 1345344009),(word 615528848 323627333 784561603 1882641930 1948615378 1443796121 712849933 1585673928),(word 1271309004 98761020 1600237594 1351496613 50642906 792804341 676063406 1246771555)]
theorem First19FoldWords : FirstFold.fibre
    (TwoFoldExtraction.batchedWord (LiteralTypedWords.word ExactBaseProjection.embed LiteralOpeningView.eK
      (words pinnedParsed pinnedQueries).c1 (words pinnedParsed pinnedQueries).c2) PinnedGamma)
    ⟨165038,by omega⟩ = First19FoldFibre := by
  funext t
  fin_cases t
  · exact First19Slot0Actual
  · exact First19Slot1Actual
  · exact First19Slot2Actual
  · exact First19Slot3Actual
theorem First19FoldPlus0 : (word 283429765 1312185733 1929766457 1921004252 555930197 1305286047 1975953497 574638310) + (word 768647957 0 0 0 0 0 0 0) * (word 1355536003 1024990992 871882231 2096103458 573116801 267197331 338915703 1690973562) = (word 1770924251 1339435466 1593391492 1151197409 112231252 1492271863 36224854 806795702) := by
  ext <;> norm_num [word,wideU,qm31R]
  · exact (ZMod.intCast_eq_intCast_iff' (1041929979629325636) 1770924251 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (787857233256389077) 1339435466 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (670170497532518524) 1593391492 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (1611165642573339558) 1151197409 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (440525058766955754) 112231252 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (205380683894288814) 1492271863 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (260506864682122268) 36224854 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (1299763374346951144) 806795702 2147483647).mpr (by norm_num)
theorem First19FoldProduct0 : (word 0 0 0 0 0 0 0 0) + (word 768647957 0 0 0 0 0 0 0) * (word 1355536003 1024990992 871882231 2096103458 573116801 267197331 338915703 1690973562) = (word 1487494486 27249733 1811108682 1377676804 1703784702 186985816 207755004 232157392) := by
  ext <;> norm_num [word,wideU,qm31R]
  · exact (ZMod.intCast_eq_intCast_iff' (1041929979345895871) 1487494486 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (787857231944203344) 27249733 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (670170495602752067) 1811108682 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (1611165640652335306) 1377676804 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (440525058211025557) 1703784702 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (205380682589002767) 186985816 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (260506862706168771) 207755004 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (1299763373772312834) 232157392 2147483647).mpr (by norm_num)
theorem First19FoldMinus0 : (word 283429765 1312185733 1929766457 1921004252 555930197 1305286047 1975953497 574638310) - (word 1487494486 27249733 1811108682 1377676804 1703784702 186985816 207755004 232157392) = (word 943418926 1284936000 118657775 543327448 999629142 1118300231 1768198493 342480918) := by
  ext <;> norm_num [word,wideU,qm31R]
  · exact (ZMod.intCast_eq_intCast_iff' (-1204064721) 943418926 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (1284936000) 1284936000 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (118657775) 118657775 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (543327448) 543327448 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (-1147854505) 999629142 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (1118300231) 1118300231 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (1768198493) 1768198493 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (342480918) 342480918 2147483647).mpr (by norm_num)
theorem First19FoldPlus1 : (word 990005459 36656819 1456676087 1081411135 1286280763 1339118100 997870738 2034319139) + (word 768647957 0 0 0 0 0 0 0) * (word 1066898289 295193651 53245410 61861470 61558590 245560883 800401153 1385466857) = (word 887440707 1391347858 1800043581 1180387928 1994212666 1268720455 1812960645 342157323) := by
  ext <;> norm_num [word,wideU,qm31R]
  · exact (ZMod.intCast_eq_intCast_iff' (820069191156651032) 887440707 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (226899996797177826) 1391347858 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (40926977072803457) 1800043581 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (47549693613927925) 1180387928 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (47316885725581393) 1994212666 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (188749872376184131) 1268720455 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (615226712031765159) 1812960645 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (1064936271158580288) 342157323 2147483647).mpr (by norm_num)
theorem First19FoldProduct1 : (word 0 0 0 0 0 0 0 0) + (word 768647957 0 0 0 0 0 0 0) * (word 1066898289 295193651 53245410 61861470 61558590 245560883 800401153 1385466857) = (word 2044918895 1354691039 343367494 98976793 707931903 2077086002 815089907 455321831) := by
  ext <;> norm_num [word,wideU,qm31R]
  · exact (ZMod.intCast_eq_intCast_iff' (820069190166645573) 2044918895 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (226899996760521007) 1354691039 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (40926975616127370) 343367494 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (47549692532516790) 98976793 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (47316884439300630) 707931903 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (188749871037066031) 2077086002 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (615226711033894421) 815089907 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (1064936269124261149) 455321831 2147483647).mpr (by norm_num)
theorem First19FoldMinus1 : (word 990005459 36656819 1456676087 1081411135 1286280763 1339118100 997870738 2034319139) - (word 2044918895 1354691039 343367494 98976793 707931903 2077086002 815089907 455321831) = (word 1092570211 829449427 1113308593 982434342 578348860 1409515745 182780831 1578997308) := by
  ext <;> norm_num [word,wideU,qm31R]
  · exact (ZMod.intCast_eq_intCast_iff' (-1054913436) 1092570211 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (-1318034220) 829449427 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (1113308593) 1113308593 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (982434342) 982434342 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (578348860) 578348860 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (-737967902) 1409515745 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (182780831) 182780831 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (1578997308) 1578997308 2147483647).mpr (by norm_num)
theorem First19FoldEvaluation0 : (word 1770924251 1339435466 1593391492 1151197409 112231252 1492271863 36224854 806795702) + (word 2104386432 0 0 0 0 0 0 0) * (word 887440707 1391347858 1800043581 1180387928 1994212666 1268720455 1812960645 342157323) = (word 865679141 923476199 1721512898 1858398368 209659517 1355086710 718297663 268247395) := by
  ext <;> norm_num [word,wideU,qm31R]
  · exact (ZMod.intCast_eq_intCast_iff' (1867518184786211675) 865679141 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (2927933555906898122) 923476199 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (3787987290458484484) 1721512898 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (2483992341330990305) 1858398368 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (4196594076965178964) 209659517 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (2669878112995138423) 1355086710 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (3815169783124193494) 718297663 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (720031228937437238) 268247395 2147483647).mpr (by norm_num)
theorem First19FoldEvalProduct1 : (word 0 0 0 0 0 0 0 0) + (word 2104386432 0 0 0 0 0 0 0) * (word 887440707 1391347858 1800043581 1180387928 1994212666 1268720455 1812960645 342157323) = (word 1242238537 1731524380 128121406 707200959 97428265 2010298494 682072809 1608935340) := by
  ext <;> norm_num [word,wideU,qm31R]
  · exact (ZMod.intCast_eq_intCast_iff' (1867518183015287424) 1242238537 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (2927933554567462656) 1731524380 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (3787987288865092992) 128121406 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (2483992340179792896) 707200959 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (4196594076852947712) 97428265 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (2669878111502866560) 2010298494 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (3815169783087968640) 682072809 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (720031228130641536) 1608935340 2147483647).mpr (by norm_num)
theorem First19FoldEvaluation1 : (word 1770924251 1339435466 1593391492 1151197409 112231252 1492271863 36224854 806795702) - (word 1242238537 1731524380 128121406 707200959 97428265 2010298494 682072809 1608935340) = (word 528685714 1755394733 1465270086 443996450 14802987 1629457016 1501635692 1345344009) := by
  ext <;> norm_num [word,wideU,qm31R]
  · exact (ZMod.intCast_eq_intCast_iff' (528685714) 528685714 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (-392088914) 1755394733 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (1465270086) 1465270086 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (443996450) 443996450 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (14802987) 14802987 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (-518026631) 1629457016 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (-645847955) 1501635692 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (-802139638) 1345344009 2147483647).mpr (by norm_num)
theorem First19FoldEvaluation2 : (word 943418926 1284936000 118657775 543327448 999629142 1118300231 1768198493 342480918) + (word 43097215 0 0 0 0 0 0 0) * (word 1092570211 829449427 1113308593 982434342 578348860 1409515745 182780831 1578997308) = (word 615528848 323627333 784561603 1882641930 1948615378 1443796121 712849933 1585673928) := by
  ext <;> norm_num [word,wideU,qm31R]
  · exact (ZMod.intCast_eq_intCast_iff' (47086734229481291) 615528848 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (35746961571981805) 323627333 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (47980499912526270) 784561603 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (42340184603884978) 1882641930 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (24925226164054042) 1948615378 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (60746204226450406) 1443796121 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (7877346539684158) 712849933 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (68050386809778138) 1585673928 2147483647).mpr (by norm_num)
theorem First19FoldEvalProduct3 : (word 0 0 0 0 0 0 0 0) + (word 43097215 0 0 0 0 0 0 0) * (word 1092570211 829449427 1113308593 982434342 578348860 1409515745 182780831 1578997308) = (word 1819593569 1186174980 665903828 1339314482 948986236 325495890 1092135087 1243193010) := by
  ext <;> norm_num [word,wideU,qm31R]
  · exact (ZMod.intCast_eq_intCast_iff' (47086733286062365) 1819593569 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (35746960287045805) 1186174980 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (47980499793868495) 665903828 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (42340184060557530) 1339314482 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (24925225164424900) 948986236 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (60746203108150175) 325495890 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (7877344771485665) 1092135087 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (68050386467297220) 1243193010 2147483647).mpr (by norm_num)
theorem First19FoldEvaluation3 : (word 943418926 1284936000 118657775 543327448 999629142 1118300231 1768198493 342480918) - (word 1819593569 1186174980 665903828 1339314482 948986236 325495890 1092135087 1243193010) = (word 1271309004 98761020 1600237594 1351496613 50642906 792804341 676063406 1246771555) := by
  ext <;> norm_num [word,wideU,qm31R]
  · exact (ZMod.intCast_eq_intCast_iff' (-876174643) 1271309004 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (98761020) 98761020 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (-547246053) 1600237594 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (-795987034) 1351496613 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (50642906) 50642906 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (792804341) 792804341 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (676063406) 676063406 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (-900712092) 1246771555 2147483647).mpr (by norm_num)
theorem First19FoldNegY : -(word 2104386432 0 0 0 0 0 0 0) = (word 43097215 0 0 0 0 0 0 0) := by
  ext <;> norm_num [word]
  exact (ZMod.intCast_eq_intCast_iff' (-2104386432) 43097215 2147483647).mpr (by norm_num)
theorem First19FoldEvaluation : FirstFold.fibreEvaluate ⟨165038,by omega⟩ First19FoldCoefficients = First19FoldFibre := by
  unfold FirstFold.fibreEvaluate
  rw [FirstGeometry19X,FirstGeometry19Y,First19FoldNegY]
  unfold First19FoldCoefficients
  rw [radix4_evaluate_normalized,First19FoldPlus0,First19FoldPlus1]
  have p0 : (word 768647957 0 0 0 0 0 0 0) * (word 1355536003 1024990992 871882231 2096103458 573116801 267197331 338915703 1690973562) = (word 1487494486 27249733 1811108682 1377676804 1703784702 186985816 207755004 232157392) := by simpa only [show (word 0 0 0 0 0 0 0 0) = (0:WideExact) from rfl,zero_add] using First19FoldProduct0
  have p1 : (word 768647957 0 0 0 0 0 0 0) * (word 1066898289 295193651 53245410 61861470 61558590 245560883 800401153 1385466857) = (word 2044918895 1354691039 343367494 98976793 707931903 2077086002 815089907 455321831) := by simpa only [show (word 0 0 0 0 0 0 0 0) = (0:WideExact) from rfl,zero_add] using First19FoldProduct1
  rw [p0,p1,First19FoldMinus0,First19FoldMinus1]
  have ep1 : (word 2104386432 0 0 0 0 0 0 0) * (word 887440707 1391347858 1800043581 1180387928 1994212666 1268720455 1812960645 342157323) = (word 1242238537 1731524380 128121406 707200959 97428265 2010298494 682072809 1608935340) := by simpa only [show (word 0 0 0 0 0 0 0 0) = (0:WideExact) from rfl,zero_add] using First19FoldEvalProduct1
  have ep3 : (word 43097215 0 0 0 0 0 0 0) * (word 1092570211 829449427 1113308593 982434342 578348860 1409515745 182780831 1578997308) = (word 1819593569 1186174980 665903828 1339314482 948986236 325495890 1092135087 1243193010) := by simpa only [show (word 0 0 0 0 0 0 0 0) = (0:WideExact) from rfl,zero_add] using First19FoldEvalProduct3
  rw [First19FoldEvaluation0,First19FoldEvaluation2,ep1,ep3,First19FoldEvaluation1,First19FoldEvaluation3]
  rfl
theorem First19FoldHornerCell3 : (word 1066898289 295193651 53245410 61861470 61558590 245560883 800401153 1385466857) + (word 1361318910 364259840 1651809092 932083656 895105837 2013534656 171579535 1818913953) * (word 0 0 0 0 0 0 0 0) = (word 1066898289 295193651 53245410 61861470 61558590 245560883 800401153 1385466857) := by
  exact horner_zero_cell _ _
theorem First19FoldHornerCell2 : (word 1355536003 1024990992 871882231 2096103458 573116801 267197331 338915703 1690973562) + (word 1361318910 364259840 1651809092 932083656 895105837 2013534656 171579535 1818913953) * (word 1066898289 295193651 53245410 61861470 61558590 245560883 800401153 1385466857) = (word 1242581884 1616548840 1118209414 2033362510 1041437307 1621039731 1349546024 845863018) := by
  ext <;> norm_num [word,wideU,qm31R]
  · exact (ZMod.intCast_eq_intCast_iff' (-6770913865703192559) 1242581884 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (4626819270732352686) 1616548840 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (-5361230107296638391) 1118209414 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (2933848332571010887) 2033362510 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (-2932365380368807926) 1041437307 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (8980591386468035040) 1621039731 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (26957168149325147) 1349546024 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (4794443098893076280) 845863018 2147483647).mpr (by norm_num)
theorem First19FoldHornerCell1 : (word 990005459 36656819 1456676087 1081411135 1286280763 1339118100 997870738 2034319139) + (word 1361318910 364259840 1651809092 932083656 895105837 2013534656 171579535 1818913953) * (word 1242581884 1616548840 1118209414 2033362510 1041437307 1621039731 1349546024 845863018) = (word 377768076 1129985695 1124856046 807419188 914660806 387937389 670762843 1486810250) := by
  ext <;> norm_num [word,wideU,qm31R]
  · exact (ZMod.intCast_eq_intCast_iff' (-15571653549665842851) 377768076 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (19435851476162195129) 1129985695 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (-6218342454167081992) 1124856046 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (14444450377509519108) 807419188 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (-10485134885335205111) 914660806 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (14545005755547449618) 387937389 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (-4082132158317571456) 670762843 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (11900573885261693629) 1486810250 2147483647).mpr (by norm_num)
theorem First19FoldHornerCell0 : (word 283429765 1312185733 1929766457 1921004252 555930197 1305286047 1975953497 574638310) + (word 1361318910 364259840 1651809092 932083656 895105837 2013534656 171579535 1818913953) * (word 377768076 1129985695 1124856046 807419188 914660806 387937389 670762843 1486810250) = (word 1333171164 1472598624 360467867 1881660968 2133935856 1315308042 8351328 589835009) := by
  ext <;> norm_num [word,wideU,qm31R]
  · exact (ZMod.intCast_eq_intCast_iff' (-10364341392936687862) 1333171164 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (13427054915651967937) 1472598624 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (-5808217752456778712) 360467867 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (6277514719799243110) 1881660968 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (-9205940886335820833) 2133935856 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (11611276963466898502) 1315308042 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (-1088638964795527906) 8351328 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (7630366073939765239) 589835009 2147483647).mpr (by norm_num)
def First19FoldTail4 : List WideExact := []
theorem First19FoldHorner4 : horner Opening0Point First19FoldTail4 = (word 0 0 0 0 0 0 0 0) := by rfl
def First19FoldTail3 : List WideExact := (word 1066898289 295193651 53245410 61861470 61558590 245560883 800401153 1385466857) :: First19FoldTail4
theorem First19FoldHorner3 : horner Opening0Point First19FoldTail3 = (word 1066898289 295193651 53245410 61861470 61558590 245560883 800401153 1385466857) := by
  rw [First19FoldTail3]
  exact horner_step _ _ _ _ _ First19FoldHorner4 First19FoldHornerCell3
def First19FoldTail2 : List WideExact := (word 1355536003 1024990992 871882231 2096103458 573116801 267197331 338915703 1690973562) :: First19FoldTail3
theorem First19FoldHorner2 : horner Opening0Point First19FoldTail2 = (word 1242581884 1616548840 1118209414 2033362510 1041437307 1621039731 1349546024 845863018) := by
  rw [First19FoldTail2]
  exact horner_step _ _ _ _ _ First19FoldHorner3 First19FoldHornerCell2
def First19FoldTail1 : List WideExact := (word 990005459 36656819 1456676087 1081411135 1286280763 1339118100 997870738 2034319139) :: First19FoldTail2
theorem First19FoldHorner1 : horner Opening0Point First19FoldTail1 = (word 377768076 1129985695 1124856046 807419188 914660806 387937389 670762843 1486810250) := by
  rw [First19FoldTail1]
  exact horner_step _ _ _ _ _ First19FoldHorner2 First19FoldHornerCell1
def First19FoldTail0 : List WideExact := (word 283429765 1312185733 1929766457 1921004252 555930197 1305286047 1975953497 574638310) :: First19FoldTail1
theorem First19FoldHorner0 : horner Opening0Point First19FoldTail0 = (word 1333171164 1472598624 360467867 1881660968 2133935856 1315308042 8351328 589835009) := by
  rw [First19FoldTail0]
  exact horner_step _ _ _ _ _ First19FoldHorner1 First19FoldHornerCell0
theorem First19FoldSpine : List.ofFn First19FoldCoefficients = First19FoldTail0 := by rfl
attribute [local irreducible] word Opening0Point PinnedGamma
theorem First19FoldActual : FirstFold.foldWord Opening0Point
    (TwoFoldExtraction.batchedWord (LiteralTypedWords.word ExactBaseProjection.embed LiteralOpeningView.eK
      (words pinnedParsed pinnedQueries).c1 (words pinnedParsed pinnedQueries).c2) PinnedGamma)
    (pinnedQueries ⟨19,by omega⟩) = (words pinnedParsed pinnedQueries).final (pinnedQueries ⟨19,by omega⟩) := by
  have hc := first_channels _ (⟨165038,by omega⟩ : Fin 262144) First19FoldCoefficients (First19FoldWords.trans First19FoldEvaluation.symm)
  change FirstFold.foldWord Opening0Point _ (⟨165038,by omega⟩ : Fin 262144) = _
  rw [first_curve_horner _ _ _ _ hc,First19FoldSpine,First19FoldHorner0]
  have hv := congrFun Second19Fibre (2 : Fin 4)
  exact hv.symm
#print axioms First19FoldWords
#print axioms First19FoldEvaluation
#print axioms First19FoldActual
end AspisRefine.PinnedArithmetic
