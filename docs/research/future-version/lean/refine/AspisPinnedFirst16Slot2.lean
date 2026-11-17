import AspisPinnedFirst16Inputs
set_option autoImplicit false
noncomputable section
namespace AspisRefine.PinnedArithmetic
open AspisWideTower AspisV8R15.ExactTowerBase
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
open AspisR1 OraclePortCompactDraft OraclePortSelectedDraft OraclePortStoredDecisionDraftC4
open AspisRefine.Pinned AspisRefine.PinnedCertificates
attribute [local irreducible] proofBytes words
theorem First16Slot2Cell28 : (word 1657463822 179712540 865699671 357597602 0 0 0 0) + (word 1381464199 858939652 1639812975 913586602 2050049177 1560322727 730557783 450446329) * (word 0 0 0 0 0 0 0 0) = (word 1657463822 179712540 865699671 357597602 0 0 0 0) := by
  exact horner_zero_cell _ _
theorem First16Slot2Cell27 : (word 1209487073 1304644965 2051100404 1100068505 0 0 0 0) + (word 1381464199 858939652 1639812975 913586602 2050049177 1560322727 730557783 450446329) * (word 1657463822 179712540 865699671 357597602 0 0 0 0) = (word 1494117134 367154779 43965747 1486282561 1535620938 553349513 1099463827 1860816126) := by
  ext <;> norm_num [word,wideU,qm31R]
  · exact (ZMod.intCast_eq_intCast_iff' (2943858247231671321) 1494117134 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (5519386631501560974) 367154779 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (3442526056959065799) 43965747 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (3046523755997693139) 1486282561 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (3409006044186756459) 1535620938 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (4728357020963336759) 553349513 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (2346681473826181079) 1099463827 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (2961752429964904629) 1860816126 2147483647).mpr (by norm_num)
theorem First16Slot2Cell26 : (word 863330529 345096576 2030038985 146720402 0 0 0 0) + (word 1381464199 858939652 1639812975 913586602 2050049177 1560322727 730557783 450446329) * (word 1494117134 367154779 43965747 1486282561 1535620938 553349513 1099463827 1860816126) = (word 1623881202 699409372 1257343022 1837352574 1415353346 1518019900 593589380 966702747) := by
  ext <;> norm_num [word,wideU,qm31R]
  · exact (ZMod.intCast_eq_intCast_iff' (-9480268863902068080) 1623881202 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (18935189229919110984) 699409372 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (1258814654105329066) 1257343022 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (11262928960094722574) 1837352574 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (-2094165459887946549) 1415353346 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (14955886594586783229) 1518019900 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (630346460271121148) 593589380 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (9882136816467175538) 966702747 2147483647).mpr (by norm_num)
theorem First16Slot2Cell25 : (word 1384337263 0 0 0 0 0 0 0) + (word 1381464199 858939652 1639812975 913586602 2050049177 1560322727 730557783 450446329) * (word 1623881202 699409372 1257343022 1837352574 1415353346 1518019900 593589380 966702747) = (word 1212419744 1068143023 11951858 1978526516 1202071145 2014714079 1371494663 2009499608) := by
  ext <;> norm_num [word,wideU,qm31R]
  · exact (ZMod.intCast_eq_intCast_iff' (-6289630626168008168) 1212419744 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (20435236678322977457) 1068143023 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (1738427738558437711) 11951858 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (13514527074765991335) 1978526516 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (-784776512951922029) 1202071145 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (15533867074050807106) 2014714079 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (1505800010488610500) 1371494663 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (12598593585312965531) 2009499608 2147483647).mpr (by norm_num)
theorem First16Slot2Cell24 : (word 713438066 0 0 0 0 0 0 0) + (word 1381464199 858939652 1639812975 913586602 2050049177 1560322727 730557783 450446329) * (word 1212419744 1068143023 11951858 1978526516 1202071145 2014714079 1371494663 2009499608) = (word 1995173514 693125552 37228259 716347128 355065936 1787883467 1910771268 1285471521) := by
  ext <;> norm_num [word,wideU,qm31R]
  · exact (ZMod.intCast_eq_intCast_iff' (-15053031406869797075) 1995173514 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (23432292510995566052) 693125552 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (-3242194102087500901) 37228259 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (15877081570675598290) 716347128 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (-6188712905799675004) 355065936 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (19425916680598159151) 1787883467 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (-2358848462472302943) 1910771268 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (13757228928463257466) 1285471521 2147483647).mpr (by norm_num)
theorem First16Slot2Cell23 : (word 1589577777 0 0 0 0 0 0 0) + (word 1381464199 858939652 1639812975 913586602 2050049177 1560322727 730557783 450446329) * (word 1995173514 693125552 37228259 716347128 355065936 1787883467 1910771268 1285471521) = (word 695982647 1011335823 135267798 1950328886 591019493 1866457804 1624078404 1024629344) := by
  ext <;> norm_num [word,wideU,qm31R]
  · exact (ZMod.intCast_eq_intCast_iff' (-4586413753716160451) 695982647 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (20026292402455078111) 1011335823 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (-153186165240858151) 135267798 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (12616726432510405764) 1950328886 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (896719771349199394) 591019493 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (17759753100439142422) 1866457804 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (588335721899169747) 1624078404 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (9604969872530026483) 1024629344 2147483647).mpr (by norm_num)
theorem First16Slot2Cell22 : (word 915376960 0 0 0 0 0 0 0) + (word 1381464199 858939652 1639812975 913586602 2050049177 1560322727 730557783 450446329) * (word 695982647 1011335823 135267798 1950328886 591019493 1866457804 1624078404 1024629344) = (word 2137376299 501190930 631742839 1458346681 887196938 2000449287 100708623 676788479) := by
  ext <;> norm_num [word,wideU,qm31R]
  · exact (ZMod.intCast_eq_intCast_iff' (-9969874577043620252) 2137376299 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (20928990412841559364) 501190930 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (-3001892096585409694) 631742839 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (13538414651542888940) 1458346681 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (-3692810247826535487) 887196938 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (16492131267248966400) 2000449287 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (-2085431827746352267) 100708623 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (11672736941930655790) 676788479 2147483647).mpr (by norm_num)
theorem First16Slot2Cell21 : (word 1992899825 0 0 0 0 0 0 0) + (word 1381464199 858939652 1639812975 913586602 2050049177 1560322727 730557783 450446329) * (word 2137376299 501190930 631742839 1458346681 887196938 2000449287 100708623 676788479) = (word 1379591040 355377089 1245225357 740819751 549004302 1508513746 1750830271 1338272893) := by
  ext <;> norm_num [word,wideU,qm31R]
  · exact (ZMod.intCast_eq_intCast_iff' (-6649783764114443850) 1379591040 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (13877838713024587310) 355377089 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (362201503750621403) 1245225357 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (11665463827199158286) 740819751 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (-741800503925542064) 549004302 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (12343087406421061277) 1508513746 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (-459612026849899992) 1750830271 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (10416682980904104069) 1338272893 2147483647).mpr (by norm_num)
theorem First16Slot2Cell20 : (word 908293994 0 0 0 0 0 0 0) + (word 1381464199 858939652 1639812975 913586602 2050049177 1560322727 730557783 450446329) * (word 1379591040 355377089 1245225357 740819751 549004302 1508513746 1750830271 1338272893) = (word 819738635 1048827503 598908081 1500208498 1594114854 883602554 334666703 1471044780) := by
  ext <;> norm_num [word,wideU,qm31R]
  · exact (ZMod.intCast_eq_intCast_iff' (-2400839557785373245) 819738635 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (22618117261749940938) 1048827503 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (1379420259935141339) 598908081 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (12094212565181976816) 1500208498 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (1289093984886239962) 1594114854 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (17453424925262784888) 883602554 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (3035968106069410302) 334666703 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (10670602585624488866) 1471044780 2147483647).mpr (by norm_num)
theorem First16Slot2Cell19 : (word 1377506226 0 0 0 0 0 0 0) + (word 1381464199 858939652 1639812975 913586602 2050049177 1560322727 730557783 450446329) * (word 819738635 1048827503 598908081 1500208498 1594114854 883602554 334666703 1471044780) = (word 848250908 976332642 750569236 1632742198 1102830932 2075223955 2085591038 1138885610) := by
  ext <;> norm_num [word,wideU,qm31R]
  · exact (ZMod.intCast_eq_intCast_iff' (-10139377938639100634) 848250908 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (16739314343460842485) 976332642 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (-247585813421098227) 750569236 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (11387187582090794408) 1632742198 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (-4663228721523975945) 1102830932 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (13153256631072318754) 2075223955 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (19001689013523488) 2085591038 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (10370427546600452631) 1138885610 2147483647).mpr (by norm_num)
theorem First16Slot2Cell18 : (word 1103429855 0 0 0 0 0 0 0) + (word 1381464199 858939652 1639812975 913586602 2050049177 1560322727 730557783 450446329) * (word 848250908 976332642 750569236 1632742198 1102830932 2075223955 2085591038 1138885610) = (word 1202285119 1013104385 1068600961 515502769 1355383998 1260772873 1462414254 1846895953) := by
  ext <;> norm_num [word,wideU,qm31R]
  · exact (ZMod.intCast_eq_intCast_iff' (-6414525008765035706) 1202285119 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (26115757702598041717) 1013104385 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (-593888246481722641) 1068600961 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (15804880567512433767) 515502769 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (-962479577702049562) 1355383998 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (19939230207314566543) 1260772873 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (986484947294963204) 1462414254 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (13388928222921971391) 1846895953 2147483647).mpr (by norm_num)
theorem First16Slot2Cell17 : (word 188677378 0 0 0 0 0 0 0) + (word 1381464199 858939652 1639812975 913586602 2050049177 1560322727 730557783 450446329) * (word 1202285119 1013104385 1068600961 515502769 1355383998 1260772873 1462414254 1846895953) = (word 1401089568 984417085 1794243636 1287035438 742252372 1287362780 177416671 2065010940) := by
  ext <;> norm_num [word,wideU,qm31R]
  · exact (ZMod.intCast_eq_intCast_iff' (-4990745190998716736) 1401089568 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (23094647434892782658) 984417085 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (1355701510407792006) 1794243636 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (13341645799300825558) 1287035438 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (-1030587698637134993) 742252372 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (18563143055225948245) 1287362780 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (3312975264238997240) 177416671 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (11119103210159576592) 2065010940 2147483647).mpr (by norm_num)
theorem First16Slot2Cell16 : (word 905026100 0 0 0 0 0 0 0) + (word 1381464199 858939652 1639812975 913586602 2050049177 1560322727 730557783 450446329) * (word 1401089568 984417085 1794243636 1287035438 742252372 1287362780 177416671 2065010940) = (word 1083139564 1718213841 105891855 1170661328 1742894114 743783917 810250304 90561887) := by
  ext <;> norm_num [word,wideU,qm31R]
  · exact (ZMod.intCast_eq_intCast_iff' (-10703922202750265601) 1083139564 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (20503260523446759212) 1718213841 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (-905328807107328111) 105891855 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (12387216741182629840) 1170661328 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (-5770014944707157969) 1742894114 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (16349235895939690256) 743783917 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (762659555113986714) 810250304 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (12582649189477434321) 90561887 2147483647).mpr (by norm_num)
theorem First16Slot2Cell15 : (word 577616677 0 0 0 0 0 0 0) + (word 1381464199 858939652 1639812975 913586602 2050049177 1560322727 730557783 450446329) * (word 1083139564 1718213841 105891855 1170661328 1742894114 743783917 810250304 90561887) = (word 986955590 1254273148 1120257089 729831912 1447835083 534376691 979134608 1308721785) := by
  ext <;> norm_num [word,wideU,qm31R]
  · exact (ZMod.intCast_eq_intCast_iff' (-1650016840834887059) 986955590 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (14455687455506487852) 1254273148 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (2430791059610924307) 1120257089 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (11172954803689208705) 729831912 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (1108654578993643229) 1447835083 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (12116330164016528579) 534376691 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (1627860908270011090) 979134608 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (7941304842555172124) 1308721785 2147483647).mpr (by norm_num)
theorem First16Slot2Cell14 : (word 609549887 0 0 0 0 0 0 0) + (word 1381464199 858939652 1639812975 913586602 2050049177 1560322727 730557783 450446329) * (word 986955590 1254273148 1120257089 729831912 1447835083 534376691 979134608 1308721785) = (word 243939906 554344289 1451279530 869955214 722914710 1193748703 1075649974 31733125) := by
  ext <;> norm_num [word,wideU,qm31R]
  · exact (ZMod.intCast_eq_intCast_iff' (-3282391130282064654) 243939906 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (19480010626348929652) 554344289 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (2382048451079916486) 1451279530 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (11203595594425966817) 869955214 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (-671752947998399211) 722914710 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (15149512077882386156) 1193748703 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (3428359898645473122) 1075649974 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (9453013836333613443) 31733125 2147483647).mpr (by norm_num)
theorem First16Slot2Cell13 : (word 814939726 0 0 0 0 0 0 0) + (word 1381464199 858939652 1639812975 913586602 2050049177 1560322727 730557783 450446329) * (word 243939906 554344289 1451279530 869955214 722914710 1193748703 1075649974 31733125) = (word 745085043 1536359778 1938527092 290394724 623156406 641468202 1278719334 719038196) := by
  ext <;> norm_num [word,wideU,qm31R]
  · exact (ZMod.intCast_eq_intCast_iff' (1629420825124756796) 745085043 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (16093587962945809255) 1536359778 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (1805958784706377616) 1938527092 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (8942419820362292093) 290394724 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (2090942121184564006) 623156406 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (10838392255298444926) 641468202 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (3099860551580114919) 1278719334 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (8148504170286091317) 719038196 2147483647).mpr (by norm_num)
theorem First16Slot2Cell12 : (word 1741983844 0 0 0 0 0 0 0) + (word 1381464199 858939652 1639812975 913586602 2050049177 1560322727 730557783 450446329) * (word 745085043 1536359778 1938527092 290394724 623156406 641468202 1278719334 719038196) = (word 42744938 563971916 797418677 144908180 590613926 399341083 157823798 889931265) := by
  ext <;> norm_num [word,wideU,qm31R]
  · exact (ZMod.intCast_eq_intCast_iff' (2402519550137290447) 42744938 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (20273364948260395844) 563971916 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (2642667619876756559) 797418677 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (10366533580081363158) 144908180 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (1458179559835504763) 590613926 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (15324284142493360031) 399341083 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (4957964204726009563) 157823798 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (8790935248613141487) 889931265 2147483647).mpr (by norm_num)
theorem First16Slot2Cell11 : (word 1814436769 0 0 0 0 0 0 0) + (word 1381464199 858939652 1639812975 913586602 2050049177 1560322727 730557783 450446329) * (word 42744938 563971916 797418677 144908180 590613926 399341083 157823798 889931265) = (word 1854925374 2128890649 1199753183 85144041 1769359282 420048438 715419382 2041412261) := by
  ext <;> norm_num [word,wideU,qm31R]
  · exact (ZMod.intCast_eq_intCast_iff' (-3296353566980183435) 1854925374 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (8366763820335160413) 2128890649 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (-172689982173097697) 1199753183 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (4746104699379783616) 85144041 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (-2461892937826757410) 1769359282 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (6382031798249348606) 420048438 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (1243126935482235965) 715419382 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (4531958712241486277) 2041412261 2147483647).mpr (by norm_num)
theorem First16Slot2Cell10 : (word 952108723 0 0 0 0 0 0 0) + (word 1381464199 858939652 1639812975 913586602 2050049177 1560322727 730557783 450446329) * (word 1854925374 2128890649 1199753183 85144041 1769359282 420048438 715419382 2041412261) = (word 904902448 569365161 1078215301 1435066447 1954149365 653054731 886806891 553026511) := by
  ext <;> norm_num [word,wideU,qm31R]
  · exact (ZMod.intCast_eq_intCast_iff' (-4358171492775206155) 904902448 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (21090333303145233881) 569365161 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (3045539041995679558) 1078215301 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (13186011796920410257) 1435066447 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (-1746750318056219576) 1954149365 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (18712468632780979423) 653054731 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (4475424043711057025) 886806891 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (10177277429374819328) 553026511 2147483647).mpr (by norm_num)
theorem First16Slot2Cell9 : (word 1197637229 0 0 0 0 0 0 0) + (word 1381464199 858939652 1639812975 913586602 2050049177 1560322727 730557783 450446329) * (word 904902448 569365161 1078215301 1435066447 1954149365 653054731 886806891 553026511) = (word 2048862843 461687370 72523991 558927737 1426534219 92573101 1736652965 782086965) := by
  ext <;> norm_num [word,wideU,qm31R]
  · exact (ZMod.intCast_eq_intCast_iff' (-1360884151256558506) 2048862843 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (18535486460766600400) 461687370 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (4201746012503764317) 72523991 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (11062580281570767656) 558927737 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (2034717877668259081) 1426534219 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (12752296600841357639) 92573101 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (3733735681682403073) 1736652965 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (9829756990745285477) 782086965 2147483647).mpr (by norm_num)
theorem First16Slot2Cell8 : (word 1602910000 0 0 0 0 0 0 0) + (word 1381464199 858939652 1639812975 913586602 2050049177 1560322727 730557783 450446329) * (word 2048862843 461687370 72523991 558927737 1426534219 92573101 1736652965 782086965) = (word 603309024 1012434664 634299823 664219355 946148959 1473109512 416381299 41430960) := by
  ext <;> norm_num [word,wideU,qm31R]
  · exact (ZMod.intCast_eq_intCast_iff' (2325170782473055964) 603309024 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (17358447043001800617) 1012434664 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (5817331570970199346) 634299823 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (9502654626568520391) 664219355 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (5930018948149789885) 946148959 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (14051173028508616493) 1473109512 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (4547451581063881525) 416381299 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (6546352584352173491) 41430960 2147483647).mpr (by norm_num)
theorem First16Slot2Cell7 : (word 526929710 0 0 0 0 0 0 0) + (word 1381464199 858939652 1639812975 913586602 2050049177 1560322727 730557783 450446329) * (word 603309024 1012434664 634299823 664219355 946148959 1473109512 416381299 41430960) = (word 1578164634 1374120149 357373067 894061695 455351488 1783564222 581307936 831949648) := by
  ext <;> norm_num [word,wideU,qm31R]
  · exact (ZMod.intCast_eq_intCast_iff' (-1442004728017391379) 1578164634 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (10978153627103981493) 1374120149 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (364462231912410011) 357373067 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (8891222185176358285) 894061695 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (97807424478324245) 455351488 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (9112380825959377811) 1783564222 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (993977289224973304) 581307936 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (7057690030146495470) 831949648 2147483647).mpr (by norm_num)
theorem First16Slot2Cell6 : (word 479973677 0 0 0 0 0 0 0) + (word 1381464199 858939652 1639812975 913586602 2050049177 1560322727 730557783 450446329) * (word 1578164634 1374120149 357373067 894061695 455351488 1783564222 581307936 831949648) = (word 1158466370 2116278837 524328884 1157086158 990678645 1307607053 2104784397 318723558) := by
  ext <;> norm_num [word,wideU,qm31R]
  · exact (ZMod.intCast_eq_intCast_iff' (-6529201887541620656) 1158466370 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (14272446746251494606) 2116278837 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (-1560947276978597309) 524328884 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (11393256881502668354) 1157086158 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (-2418069905541039617) 990678645 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (13604958875338109955) 1307607053 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (-922706878435119081) 2104784397 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (9094572258006041427) 318723558 2147483647).mpr (by norm_num)
theorem First16Slot2Cell5 : (word 1994084423 0 0 0 0 0 0 0) + (word 1381464199 858939652 1639812975 913586602 2050049177 1560322727 730557783 450446329) * (word 1158466370 2116278837 524328884 1157086158 990678645 1307607053 2104784397 318723558) = (word 1499409553 1269335327 617208937 1614489366 1946740931 1432965224 950584895 531366760) := by
  ext <;> norm_num [word,wideU,qm31R]
  · exact (ZMod.intCast_eq_intCast_iff' (-422784688304997008) 1499409553 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (23104653562216453402) 1269335327 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (1294648682290533421) 617208937 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (14559913517384515244) 1614489366 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (1835453478321207894) 1946740931 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (18879621461346453763) 1432965224 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (2226364158278730095) 950584895 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (10555586409978269586) 531366760 2147483647).mpr (by norm_num)
theorem First16Slot2Cell4 : (word 213316902 0 0 0 0 0 0 0) + (word 1381464199 858939652 1639812975 913586602 2050049177 1560322727 730557783 450446329) * (word 1499409553 1269335327 617208937 1614489366 1946740931 1432965224 950584895 531366760) = (word 1937347424 894242961 786651168 2014856820 507592901 994632300 364093440 1290256558) := by
  ext <;> norm_num [word,wideU,qm31R]
  · exact (ZMod.intCast_eq_intCast_iff' (-3859536994479031225) 1937347424 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (19890245630366080644) 894242961 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (2613861420254019046) 786651168 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (14274878986128664789) 2014856820 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (948527560846577456) 507592901 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (15785045661703562142) 994632300 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (2009762332068767645) 364093440 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (11554424672497213601) 1290256558 2147483647).mpr (by norm_num)
theorem First16Slot2Cell3 : (word 322774721 0 0 0 0 0 0 0) + (word 1381464199 858939652 1639812975 913586602 2050049177 1560322727 730557783 450446329) * (word 1937347424 894242961 786651168 2014856820 507592901 994632300 364093440 1290256558) = (word 101827003 521660705 1372301766 1707830973 683177936 2138897109 804246457 1878401355) := by
  ext <;> norm_num [word,wideU,qm31R]
  · exact (ZMod.intCast_eq_intCast_iff' (-10072449547794984772) 101827003 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (17386903485756377066) 521660705 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (-532359500354400751) 1372301766 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (11424541185452224352) 1707830973 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (-3680694984960286466) 683177936 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (14301010754827857869) 2138897109 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (-1200213312978035962) 804246457 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (11073871011024309059) 1878401355 2147483647).mpr (by norm_num)
theorem First16Slot2Cell2 : (word 1992179409 0 0 0 0 0 0 0) + (word 1381464199 858939652 1639812975 913586602 2050049177 1560322727 730557783 450446329) * (word 101827003 521660705 1372301766 1707830973 683177936 2138897109 804246457 1878401355) = (word 87343407 958234588 1475068150 1105373702 546850854 1778260488 2129262431 1066402537) := by
  ext <;> norm_num [word,wideU,qm31R]
  · exact (ZMod.intCast_eq_intCast_iff' (-13450583067051104956) 87343407 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (21812184647000693530) 958234588 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (-4069255942202618264) 1475068150 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (13147838546040956677) 1105373702 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (-7507417557360987868) 546850854 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (15967508901919596679) 1778260488 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (-1348250431866413920) 2129262431 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (13486618838086439461) 1066402537 2147483647).mpr (by norm_num)
theorem First16Slot2Cell1 : (word 1537703861 0 0 0 0 0 0 0) + (word 1381464199 858939652 1639812975 913586602 2050049177 1560322727 730557783 450446329) * (word 87343407 958234588 1475068150 1105373702 546850854 1778260488 2129262431 1066402537) = (word 1314930938 1821753256 1111543667 1931275131 1673017525 479365204 2008233093 1602674035) := by
  ext <;> norm_num [word,wideU,qm31R]
  · exact (ZMod.intCast_eq_intCast_iff' (-3499301524612298400) 1314930938 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (25535770285007122452) 1821753256 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (-885290855234851293) 1111543667 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (13495501632326704386) 1931275131 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (-1059901068531251834) 1673017525 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (18455968577309703434) 479365204 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (2229061254915605944) 2008233093 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (12024757152377066394) 1602674035 2147483647).mpr (by norm_num)
theorem First16Slot2Cell0 : (word 472285940 0 0 0 0 0 0 0) + (word 1381464199 858939652 1639812975 913586602 2050049177 1560322727 730557783 450446329) * (word 1314930938 1821753256 1111543667 1931275131 1673017525 479365204 2008233093 1602674035) = (word 1389732861 1697450126 1357487953 1495271298 1005294574 524783004 1987257854 277280932) := by
  ext <;> norm_num [word,wideU,qm31R]
  · exact (ZMod.intCast_eq_intCast_iff' (-6091664019210795956) 1389732861 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (29737630075292645002) 1697450126 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (2465400363717223982) 1357487953 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (16300649914548941320) 1495271298 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (-1079648772618522212) 1005294574 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (22405462323714534155) 524783004 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (3108533725490294806) 1987257854 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (13870281185416753697) 277280932 2147483647).mpr (by norm_num)
def First16Slot2Tail29 : List WideExact := []
theorem First16Slot2Horner29 : horner PinnedGamma First16Slot2Tail29 = (word 0 0 0 0 0 0 0 0) := by rfl
def First16Slot2Tail28 : List WideExact := (word 1657463822 179712540 865699671 357597602 0 0 0 0) :: First16Slot2Tail29
theorem First16Slot2Horner28 : horner PinnedGamma First16Slot2Tail28 = (word 1657463822 179712540 865699671 357597602 0 0 0 0) := by
  rw [First16Slot2Tail28]
  exact horner_step _ _ _ _ _ First16Slot2Horner29 First16Slot2Cell28
def First16Slot2Tail27 : List WideExact := (word 1209487073 1304644965 2051100404 1100068505 0 0 0 0) :: First16Slot2Tail28
theorem First16Slot2Horner27 : horner PinnedGamma First16Slot2Tail27 = (word 1494117134 367154779 43965747 1486282561 1535620938 553349513 1099463827 1860816126) := by
  rw [First16Slot2Tail27]
  exact horner_step _ _ _ _ _ First16Slot2Horner28 First16Slot2Cell27
def First16Slot2Tail26 : List WideExact := (word 863330529 345096576 2030038985 146720402 0 0 0 0) :: First16Slot2Tail27
theorem First16Slot2Horner26 : horner PinnedGamma First16Slot2Tail26 = (word 1623881202 699409372 1257343022 1837352574 1415353346 1518019900 593589380 966702747) := by
  rw [First16Slot2Tail26]
  exact horner_step _ _ _ _ _ First16Slot2Horner27 First16Slot2Cell26
def First16Slot2Tail25 : List WideExact := (word 1384337263 0 0 0 0 0 0 0) :: First16Slot2Tail26
theorem First16Slot2Horner25 : horner PinnedGamma First16Slot2Tail25 = (word 1212419744 1068143023 11951858 1978526516 1202071145 2014714079 1371494663 2009499608) := by
  rw [First16Slot2Tail25]
  exact horner_step _ _ _ _ _ First16Slot2Horner26 First16Slot2Cell25
def First16Slot2Tail24 : List WideExact := (word 713438066 0 0 0 0 0 0 0) :: First16Slot2Tail25
theorem First16Slot2Horner24 : horner PinnedGamma First16Slot2Tail24 = (word 1995173514 693125552 37228259 716347128 355065936 1787883467 1910771268 1285471521) := by
  rw [First16Slot2Tail24]
  exact horner_step _ _ _ _ _ First16Slot2Horner25 First16Slot2Cell24
def First16Slot2Tail23 : List WideExact := (word 1589577777 0 0 0 0 0 0 0) :: First16Slot2Tail24
theorem First16Slot2Horner23 : horner PinnedGamma First16Slot2Tail23 = (word 695982647 1011335823 135267798 1950328886 591019493 1866457804 1624078404 1024629344) := by
  rw [First16Slot2Tail23]
  exact horner_step _ _ _ _ _ First16Slot2Horner24 First16Slot2Cell23
def First16Slot2Tail22 : List WideExact := (word 915376960 0 0 0 0 0 0 0) :: First16Slot2Tail23
theorem First16Slot2Horner22 : horner PinnedGamma First16Slot2Tail22 = (word 2137376299 501190930 631742839 1458346681 887196938 2000449287 100708623 676788479) := by
  rw [First16Slot2Tail22]
  exact horner_step _ _ _ _ _ First16Slot2Horner23 First16Slot2Cell22
def First16Slot2Tail21 : List WideExact := (word 1992899825 0 0 0 0 0 0 0) :: First16Slot2Tail22
theorem First16Slot2Horner21 : horner PinnedGamma First16Slot2Tail21 = (word 1379591040 355377089 1245225357 740819751 549004302 1508513746 1750830271 1338272893) := by
  rw [First16Slot2Tail21]
  exact horner_step _ _ _ _ _ First16Slot2Horner22 First16Slot2Cell21
def First16Slot2Tail20 : List WideExact := (word 908293994 0 0 0 0 0 0 0) :: First16Slot2Tail21
theorem First16Slot2Horner20 : horner PinnedGamma First16Slot2Tail20 = (word 819738635 1048827503 598908081 1500208498 1594114854 883602554 334666703 1471044780) := by
  rw [First16Slot2Tail20]
  exact horner_step _ _ _ _ _ First16Slot2Horner21 First16Slot2Cell20
def First16Slot2Tail19 : List WideExact := (word 1377506226 0 0 0 0 0 0 0) :: First16Slot2Tail20
theorem First16Slot2Horner19 : horner PinnedGamma First16Slot2Tail19 = (word 848250908 976332642 750569236 1632742198 1102830932 2075223955 2085591038 1138885610) := by
  rw [First16Slot2Tail19]
  exact horner_step _ _ _ _ _ First16Slot2Horner20 First16Slot2Cell19
def First16Slot2Tail18 : List WideExact := (word 1103429855 0 0 0 0 0 0 0) :: First16Slot2Tail19
theorem First16Slot2Horner18 : horner PinnedGamma First16Slot2Tail18 = (word 1202285119 1013104385 1068600961 515502769 1355383998 1260772873 1462414254 1846895953) := by
  rw [First16Slot2Tail18]
  exact horner_step _ _ _ _ _ First16Slot2Horner19 First16Slot2Cell18
def First16Slot2Tail17 : List WideExact := (word 188677378 0 0 0 0 0 0 0) :: First16Slot2Tail18
theorem First16Slot2Horner17 : horner PinnedGamma First16Slot2Tail17 = (word 1401089568 984417085 1794243636 1287035438 742252372 1287362780 177416671 2065010940) := by
  rw [First16Slot2Tail17]
  exact horner_step _ _ _ _ _ First16Slot2Horner18 First16Slot2Cell17
def First16Slot2Tail16 : List WideExact := (word 905026100 0 0 0 0 0 0 0) :: First16Slot2Tail17
theorem First16Slot2Horner16 : horner PinnedGamma First16Slot2Tail16 = (word 1083139564 1718213841 105891855 1170661328 1742894114 743783917 810250304 90561887) := by
  rw [First16Slot2Tail16]
  exact horner_step _ _ _ _ _ First16Slot2Horner17 First16Slot2Cell16
def First16Slot2Tail15 : List WideExact := (word 577616677 0 0 0 0 0 0 0) :: First16Slot2Tail16
theorem First16Slot2Horner15 : horner PinnedGamma First16Slot2Tail15 = (word 986955590 1254273148 1120257089 729831912 1447835083 534376691 979134608 1308721785) := by
  rw [First16Slot2Tail15]
  exact horner_step _ _ _ _ _ First16Slot2Horner16 First16Slot2Cell15
def First16Slot2Tail14 : List WideExact := (word 609549887 0 0 0 0 0 0 0) :: First16Slot2Tail15
theorem First16Slot2Horner14 : horner PinnedGamma First16Slot2Tail14 = (word 243939906 554344289 1451279530 869955214 722914710 1193748703 1075649974 31733125) := by
  rw [First16Slot2Tail14]
  exact horner_step _ _ _ _ _ First16Slot2Horner15 First16Slot2Cell14
def First16Slot2Tail13 : List WideExact := (word 814939726 0 0 0 0 0 0 0) :: First16Slot2Tail14
theorem First16Slot2Horner13 : horner PinnedGamma First16Slot2Tail13 = (word 745085043 1536359778 1938527092 290394724 623156406 641468202 1278719334 719038196) := by
  rw [First16Slot2Tail13]
  exact horner_step _ _ _ _ _ First16Slot2Horner14 First16Slot2Cell13
def First16Slot2Tail12 : List WideExact := (word 1741983844 0 0 0 0 0 0 0) :: First16Slot2Tail13
theorem First16Slot2Horner12 : horner PinnedGamma First16Slot2Tail12 = (word 42744938 563971916 797418677 144908180 590613926 399341083 157823798 889931265) := by
  rw [First16Slot2Tail12]
  exact horner_step _ _ _ _ _ First16Slot2Horner13 First16Slot2Cell12
def First16Slot2Tail11 : List WideExact := (word 1814436769 0 0 0 0 0 0 0) :: First16Slot2Tail12
theorem First16Slot2Horner11 : horner PinnedGamma First16Slot2Tail11 = (word 1854925374 2128890649 1199753183 85144041 1769359282 420048438 715419382 2041412261) := by
  rw [First16Slot2Tail11]
  exact horner_step _ _ _ _ _ First16Slot2Horner12 First16Slot2Cell11
def First16Slot2Tail10 : List WideExact := (word 952108723 0 0 0 0 0 0 0) :: First16Slot2Tail11
theorem First16Slot2Horner10 : horner PinnedGamma First16Slot2Tail10 = (word 904902448 569365161 1078215301 1435066447 1954149365 653054731 886806891 553026511) := by
  rw [First16Slot2Tail10]
  exact horner_step _ _ _ _ _ First16Slot2Horner11 First16Slot2Cell10
def First16Slot2Tail9 : List WideExact := (word 1197637229 0 0 0 0 0 0 0) :: First16Slot2Tail10
theorem First16Slot2Horner9 : horner PinnedGamma First16Slot2Tail9 = (word 2048862843 461687370 72523991 558927737 1426534219 92573101 1736652965 782086965) := by
  rw [First16Slot2Tail9]
  exact horner_step _ _ _ _ _ First16Slot2Horner10 First16Slot2Cell9
def First16Slot2Tail8 : List WideExact := (word 1602910000 0 0 0 0 0 0 0) :: First16Slot2Tail9
theorem First16Slot2Horner8 : horner PinnedGamma First16Slot2Tail8 = (word 603309024 1012434664 634299823 664219355 946148959 1473109512 416381299 41430960) := by
  rw [First16Slot2Tail8]
  exact horner_step _ _ _ _ _ First16Slot2Horner9 First16Slot2Cell8
def First16Slot2Tail7 : List WideExact := (word 526929710 0 0 0 0 0 0 0) :: First16Slot2Tail8
theorem First16Slot2Horner7 : horner PinnedGamma First16Slot2Tail7 = (word 1578164634 1374120149 357373067 894061695 455351488 1783564222 581307936 831949648) := by
  rw [First16Slot2Tail7]
  exact horner_step _ _ _ _ _ First16Slot2Horner8 First16Slot2Cell7
def First16Slot2Tail6 : List WideExact := (word 479973677 0 0 0 0 0 0 0) :: First16Slot2Tail7
theorem First16Slot2Horner6 : horner PinnedGamma First16Slot2Tail6 = (word 1158466370 2116278837 524328884 1157086158 990678645 1307607053 2104784397 318723558) := by
  rw [First16Slot2Tail6]
  exact horner_step _ _ _ _ _ First16Slot2Horner7 First16Slot2Cell6
def First16Slot2Tail5 : List WideExact := (word 1994084423 0 0 0 0 0 0 0) :: First16Slot2Tail6
theorem First16Slot2Horner5 : horner PinnedGamma First16Slot2Tail5 = (word 1499409553 1269335327 617208937 1614489366 1946740931 1432965224 950584895 531366760) := by
  rw [First16Slot2Tail5]
  exact horner_step _ _ _ _ _ First16Slot2Horner6 First16Slot2Cell5
def First16Slot2Tail4 : List WideExact := (word 213316902 0 0 0 0 0 0 0) :: First16Slot2Tail5
theorem First16Slot2Horner4 : horner PinnedGamma First16Slot2Tail4 = (word 1937347424 894242961 786651168 2014856820 507592901 994632300 364093440 1290256558) := by
  rw [First16Slot2Tail4]
  exact horner_step _ _ _ _ _ First16Slot2Horner5 First16Slot2Cell4
def First16Slot2Tail3 : List WideExact := (word 322774721 0 0 0 0 0 0 0) :: First16Slot2Tail4
theorem First16Slot2Horner3 : horner PinnedGamma First16Slot2Tail3 = (word 101827003 521660705 1372301766 1707830973 683177936 2138897109 804246457 1878401355) := by
  rw [First16Slot2Tail3]
  exact horner_step _ _ _ _ _ First16Slot2Horner4 First16Slot2Cell3
def First16Slot2Tail2 : List WideExact := (word 1992179409 0 0 0 0 0 0 0) :: First16Slot2Tail3
theorem First16Slot2Horner2 : horner PinnedGamma First16Slot2Tail2 = (word 87343407 958234588 1475068150 1105373702 546850854 1778260488 2129262431 1066402537) := by
  rw [First16Slot2Tail2]
  exact horner_step _ _ _ _ _ First16Slot2Horner3 First16Slot2Cell2
def First16Slot2Tail1 : List WideExact := (word 1537703861 0 0 0 0 0 0 0) :: First16Slot2Tail2
theorem First16Slot2Horner1 : horner PinnedGamma First16Slot2Tail1 = (word 1314930938 1821753256 1111543667 1931275131 1673017525 479365204 2008233093 1602674035) := by
  rw [First16Slot2Tail1]
  exact horner_step _ _ _ _ _ First16Slot2Horner2 First16Slot2Cell1
def First16Slot2Tail0 : List WideExact := (word 472285940 0 0 0 0 0 0 0) :: First16Slot2Tail1
theorem First16Slot2Horner0 : horner PinnedGamma First16Slot2Tail0 = (word 1389732861 1697450126 1357487953 1495271298 1005294574 524783004 1987257854 277280932) := by
  rw [First16Slot2Tail0]
  exact horner_step _ _ _ _ _ First16Slot2Horner1 First16Slot2Cell0
theorem First16Slot2Spine : List.ofFn First16Slot2 = First16Slot2Tail0 := by rfl
attribute [local irreducible] PinnedGamma word
theorem First16Slot2Actual : TwoFoldExtraction.batchedWord
    (LiteralTypedWords.word ExactBaseProjection.embed LiteralOpeningView.eK
      (words pinnedParsed pinnedQueries).c1 (words pinnedParsed pinnedQueries).c2) PinnedGamma
    (AspisR1.childIndex (⟨252307,by omega⟩ : Fin 262144) 2) = (word 1389732861 1697450126 1357487953 1495271298 1005294574 524783004 1987257854 277280932) := by
  rw [first_batched_horner,First16Word2,First16Slot2Spine,First16Slot2Horner0]
#print axioms First16Slot2Actual
end AspisRefine.PinnedArithmetic
