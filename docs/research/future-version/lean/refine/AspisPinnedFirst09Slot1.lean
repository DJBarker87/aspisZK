import AspisPinnedFirst09Inputs
set_option autoImplicit false
noncomputable section
namespace AspisRefine.PinnedArithmetic
open AspisWideTower AspisV8R15.ExactTowerBase
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
open AspisR1 OraclePortCompactDraft OraclePortSelectedDraft OraclePortStoredDecisionDraftC4
open AspisRefine.Pinned AspisRefine.PinnedCertificates
attribute [local irreducible] proofBytes words
theorem First09Slot1Cell28 : (word 1042890526 1792551515 338417307 1484112534 0 0 0 0) + (word 1381464199 858939652 1639812975 913586602 2050049177 1560322727 730557783 450446329) * (word 0 0 0 0 0 0 0 0) = (word 1042890526 1792551515 338417307 1484112534 0 0 0 0) := by
  exact horner_zero_cell _ _
theorem First09Slot1Cell27 : (word 1989856944 1309955295 482752086 1758827485 0 0 0 0) + (word 1381464199 858939652 1639812975 913586602 2050049177 1560322727 730557783 450446329) * (word 1042890526 1792551515 338417307 1484112534 0 0 0 0) = (word 899659469 1610131417 1710957181 201494452 1819792701 1017763099 425107994 447003744) := by
  ext <;> norm_num [word,wideU,qm31R]
  · exact (ZMod.intCast_eq_intCast_iff' (-4443666626403508912) 899659469 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (8056882548029591517) 1610131417 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (-734757340516981169) 1710957181 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (6233148423231594692) 201494452 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (-2738210090280027038) 1819792701 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (7354122494653736502) 1017763099 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (-1667478853416728456) 425107994 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (5349872563921591006) 447003744 2147483647).mpr (by norm_num)
theorem First09Slot1Cell26 : (word 123043420 504006802 1364801921 1404111395 0 0 0 0) + (word 1381464199 858939652 1639812975 913586602 2050049177 1560322727 730557783 450446329) * (word 899659469 1610131417 1710957181 201494452 1819792701 1017763099 425107994 447003744) = (word 1352566653 286127672 743762400 2142199779 1596976763 2043972899 136160151 1354233687) := by
  ext <;> norm_num [word,wideU,qm31R]
  · exact (ZMod.intCast_eq_intCast_iff' (2156592668392752199) 1352566653 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (16736617096867554574) 286127672 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (4037838050359925055) 743762400 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (11281441435520330100) 2142199779 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (1828352909191984106) 1596976763 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (13200161174289892308) 2043972899 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (5382752614863004062) 136160151 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (8978402400285267074) 1354233687 2147483647).mpr (by norm_num)
theorem First09Slot1Cell25 : (word 1495023658 0 0 0 0 0 0 0) + (word 1381464199 858939652 1639812975 913586602 2050049177 1560322727 730557783 450446329) * (word 1352566653 286127672 743762400 2142199779 1596976763 2043972899 136160151 1354233687) = (word 1132350152 570723636 845811912 1748399669 931730558 454919175 859223378 808590826) := by
  ext <;> norm_num [word,wideU,qm31R]
  · exact (ZMod.intCast_eq_intCast_iff' (-12421587738635863228) 1132350152 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (18018852442877519752) 570723636 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (-843114003943079879) 845811912 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (13575966923126434361) 1748399669 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (-4339250699381944438) 931730558 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (13947100798816184180) 454919175 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (-1182238245584960470) 859223378 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (13168904314496707712) 808590826 2147483647).mpr (by norm_num)
theorem First09Slot1Cell24 : (word 226892355 0 0 0 0 0 0 0) + (word 1381464199 858939652 1639812975 913586602 2050049177 1560322727 730557783 450446329) * (word 1132350152 570723636 845811912 1748399669 931730558 454919175 859223378 808590826) = (word 1833976085 762159761 1929796703 388364160 490043621 9676737 1679290042 207391203) := by
  ext <;> norm_num [word,wideU,qm31R]
  · exact (ZMod.intCast_eq_intCast_iff' (-4785617513949684573) 1833976085 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (17306521362760951701) 762159761 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (1751613588569089489) 1929796703 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (9717638166221815460) 388364160 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (-440743500201253721) 490043621 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (12404625335533403572) 9676737 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (1180766532483028203) 1679290042 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (9283313642146799804) 207391203 2147483647).mpr (by norm_num)
theorem First09Slot1Cell23 : (word 303223925 0 0 0 0 0 0 0) + (word 1381464199 858939652 1639812975 913586602 2050049177 1560322727 730557783 450446329) * (word 1833976085 762159761 1929796703 388364160 490043621 9676737 1679290042 207391203) = (word 218594288 1976977990 1538204927 397115702 2111502329 170761396 875895236 1773218324) := by
  ext <;> norm_num [word,wideU,qm31R]
  · exact (ZMod.intCast_eq_intCast_iff' (8770593056624258073) 218594288 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (20256719574144754689) 1976977990 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (6991815519009459879) 1538204927 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (8853131910750287890) 397115702 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (7810225115162213183) 2111502329 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (14711992024284176152) 170761396 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (7283200049625881100) 875895236 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (7382658472858892427) 1773218324 2147483647).mpr (by norm_num)
theorem First09Slot1Cell22 : (word 22309150 0 0 0 0 0 0 0) + (word 1381464199 858939652 1639812975 913586602 2050049177 1560322727 730557783 450446329) * (word 218594288 1976977990 1538204927 397115702 2111502329 170761396 875895236 1773218324) = (word 152724189 287379592 1793583339 1888958474 241773462 878450815 869586043 2116045969) := by
  ext <;> norm_num [word,wideU,qm31R]
  · exact (ZMod.intCast_eq_intCast_iff' (-4222217273805698215) 152724189 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (21841368386451853020) 287379592 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (2390753038014649978) 1793583339 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (12177216512936567867) 1888958474 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (-3034882524592124226) 241773462 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (16586612302405247095) 878450815 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (4796334342667555618) 869586043 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (10168000247895707611) 2116045969 2147483647).mpr (by norm_num)
theorem First09Slot1Cell21 : (word 1300643303 0 0 0 0 0 0 0) + (word 1381464199 858939652 1639812975 913586602 2050049177 1560322727 730557783 450446329) * (word 152724189 287379592 1793583339 1888958474 241773462 878450815 869586043 2116045969) = (word 1649845505 913581993 1222340871 1741735836 1891466391 1124698507 1079451498 766210366) := by
  ext <;> norm_num [word,wideU,qm31R]
  · exact (ZMod.intCast_eq_intCast_iff' (-12262832956519526343) 1649845505 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (22368774700593083262) 913581993 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (-2605216752888799565) 1222340871 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (10496305007001603077) 1741735836 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (-7103697631177061551) 1891466391 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (15105403850330681342) 1124698507 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (-310657463639180787) 1079451498 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (12281307782225559684) 766210366 2147483647).mpr (by norm_num)
theorem First09Slot1Cell20 : (word 1324217072 0 0 0 0 0 0 0) + (word 1381464199 858939652 1639812975 913586602 2050049177 1560322727 730557783 450446329) * (word 1649845505 913581993 1222340871 1741735836 1891466391 1124698507 1079451498 766210366) = (word 515492458 36865696 966921187 918480417 648855321 1288022199 2093259220 206940193) := by
  ext <;> norm_num [word,wideU,qm31R]
  · exact (ZMod.intCast_eq_intCast_iff' (-2795494973782296025) 515492458 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (22788101305193944014) 36865696 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (4027016635672715084) 966921187 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (14253885212816503797) 918480417 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (1895137218714074260) 648855321 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (16935400336845727474) 1288022199 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (3489213483070537594) 2093259220 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (12446471086111992090) 206940193 2147483647).mpr (by norm_num)
theorem First09Slot1Cell19 : (word 52273516 0 0 0 0 0 0 0) + (word 1381464199 858939652 1639812975 913586602 2050049177 1560322727 730557783 450446329) * (word 515492458 36865696 966921187 918480417 648855321 1288022199 2093259220 206940193) = (word 153472095 1202083923 1914856572 137007474 1174117985 1905296905 877511845 8744829) := by
  ext <;> norm_num [word,wideU,qm31R]
  · exact (ZMod.intCast_eq_intCast_iff' (2584701561664463774) 153472095 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (19728694331445447264) 1202083923 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (2456914004970371058) 1914856572 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (9907903928604470574) 137007474 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (4503356670885058640) 1174117985 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (13469288529929926891) 1905296905 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (3510396209009190691) 877511845 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (8439538188573665522) 8744829 2147483647).mpr (by norm_num)
theorem First09Slot1Cell18 : (word 687522048 0 0 0 0 0 0 0) + (word 1381464199 858939652 1639812975 913586602 2050049177 1560322727 730557783 450446329) * (word 153472095 1202083923 1914856572 137007474 1174117985 1905296905 877511845 8744829) = (word 1848698005 1137819764 90048188 1250691622 42889639 602847620 1842573939 1026971223) := by
  ext <;> norm_num [word,wideU,qm31R]
  · exact (ZMod.intCast_eq_intCast_iff' (3496835443455058423) 1848698005 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (17156101478820368805) 1137819764 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (1987811432559920845) 90048188 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (11123830566029129783) 1250691622 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (2182128457406577948) 42889639 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (12669867997067077088) 602847620 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (4671840305692542576) 1842573939 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (9178788428386606962) 1026971223 2147483647).mpr (by norm_num)
theorem First09Slot1Cell17 : (word 1163145299 0 0 0 0 0 0 0) + (word 1381464199 858939652 1639812975 913586602 2050049177 1560322727 730557783 450446329) * (word 1848698005 1137819764 90048188 1250691622 42889639 602847620 1842573939 1026971223) = (word 1743420435 1083292279 353514057 1181593431 478303929 983191806 569589982 1379376514) := by
  ext <;> norm_num [word,wideU,qm31R]
  · exact (ZMod.intCast_eq_intCast_iff' (-4117080398457988685) 1743420435 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (19246074223061509473) 1083292279 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (376220974038711378) 353514057 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (10706674233225916507) 1181593431 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (405671502621433487) 478303929 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (16315781405936170878) 983191806 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (254095735323478891) 569589982 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (8397590423352321410) 1379376514 2147483647).mpr (by norm_num)
theorem First09Slot1Cell16 : (word 1388911643 0 0 0 0 0 0 0) + (word 1381464199 858939652 1639812975 913586602 2050049177 1560322727 730557783 450446329) * (word 1743420435 1083292279 353514057 1181593431 478303929 983191806 569589982 1379376514) = (word 1026453713 1453618882 130643388 1911410418 656792730 85328643 935872279 1656781785) := by
  ext <;> norm_num [word,wideU,qm31R]
  · exact (ZMod.intCast_eq_intCast_iff' (-8588475322443285906) 1026453713 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (15237840923811714963) 1453618882 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (-885615592250399971) 130643388 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (10390389829506016753) 1911410418 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (-3304962950378223311) 656792730 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (13719539962193039664) 85328643 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (-845076432391706581) 935872279 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (8994671032322850956) 1656781785 2147483647).mpr (by norm_num)
theorem First09Slot1Cell15 : (word 970696729 0 0 0 0 0 0 0) + (word 1381464199 858939652 1639812975 913586602 2050049177 1560322727 730557783 450446329) * (word 1026453713 1453618882 130643388 1911410418 656792730 85328643 935872279 1656781785) = (word 1202990528 1635027673 1645428417 1178317104 971015470 963269934 501900189 7396291) := by
  ext <;> norm_num [word,wideU,qm31R]
  · exact (ZMod.intCast_eq_intCast_iff' (-11813504265478460201) 1202990528 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (18069922907897332875) 1635027673 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (-1649904531076643426) 1645428417 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (10475201474185717939) 1178317104 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (-5845853530188820784) 971015470 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (14573222106401430677) 963269934 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (-1750624672065432744) 501900189 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (9479248681952001753) 7396291 2147483647).mpr (by norm_num)
theorem First09Slot1Cell14 : (word 2127830544 0 0 0 0 0 0 0) + (word 1381464199 858939652 1639812975 913586602 2050049177 1560322727 730557783 450446329) * (word 1202990528 1635027673 1645428417 1178317104 971015470 963269934 501900189 7396291) = (word 1136297056 1949377326 129282821 1328962391 1691051662 1374144802 345174098 302668595) := by
  ext <;> norm_num [word,wideU,qm31R]
  · exact (ZMod.intCast_eq_intCast_iff' (711755723330629698) 1136297056 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (16956319111003979362) 1949377326 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (2722743161236648463) 129282821 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (11137450957516177935) 1328962391 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (1331541952056146395) 1691051662 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (13026611913320571927) 1374144802 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (3076273530865759069) 345174098 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (9627381167914463965) 302668595 2147483647).mpr (by norm_num)
theorem First09Slot1Cell13 : (word 84371065 0 0 0 0 0 0 0) + (word 1381464199 858939652 1639812975 913586602 2050049177 1560322727 730557783 450446329) * (word 1136297056 1949377326 129282821 1328962391 1691051662 1374144802 345174098 302668595) = (word 1173126782 744697628 1181867050 603015957 929274895 599613610 625286533 1274756814) := by
  ext <;> norm_num [word,wideU,qm31R]
  · exact (ZMod.intCast_eq_intCast_iff' (-5627347148361354411) 1173126782 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (13962777680984649332) 744697628 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (297188476383802746) 1181867050 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (12506363138407546124) 603015957 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (-1826499475807032511) 929274895 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (12587052231542504966) 599613610 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (-122053505909761138) 625286533 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (9375006960103313531) 1274756814 2147483647).mpr (by norm_num)
theorem First09Slot1Cell12 : (word 1773699849 0 0 0 0 0 0 0) + (word 1381464199 858939652 1639812975 913586602 2050049177 1560322727 730557783 450446329) * (word 1173126782 744697628 1181867050 603015957 929274895 599613610 625286533 1274756814) = (word 1575480579 37769327 2092485340 469106187 1687404512 1721747749 1790050653 1024596950) := by
  ext <;> norm_num [word,wideU,qm31R]
  · exact (ZMod.intCast_eq_intCast_iff' (-3355662770622474230) 1575480579 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (16153533404085128788) 37769327 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (1879839231703759672) 2092485340 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (9128802784564867713) 469106187 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (-717698640981832166) 1687404512 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (12705250675340840138) 1721747749 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (2748486513957852549) 1790050653 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (8283123254632839783) 1024596950 2147483647).mpr (by norm_num)
theorem First09Slot1Cell11 : (word 356710875 0 0 0 0 0 0 0) + (word 1381464199 858939652 1639812975 913586602 2050049177 1560322727 730557783 450446329) * (word 1575480579 37769327 2092485340 469106187 1687404512 1721747749 1790050653 1024596950) = (word 217148057 1745914247 1845769623 179547179 624667294 1735525351 685993939 1929792023) := by
  ext <;> norm_num [word,wideU,qm31R]
  · exact (ZMod.intCast_eq_intCast_iff' (3613457204153565755) 217148057 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (26121047144531973515) 1745914247 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (5947097693220473319) 1845769623 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (14065115324275033196) 179547179 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (6055645716828108601) 624667294 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (18881813546383878433) 1735525351 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (7478593429640893854) 685993939 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (12281829246105724116) 1929792023 2147483647).mpr (by norm_num)
theorem First09Slot1Cell10 : (word 1096331550 0 0 0 0 0 0 0) + (word 1381464199 858939652 1639812975 913586602 2050049177 1560322727 730557783 450446329) * (word 217148057 1745914247 1845769623 179547179 624667294 1735525351 685993939 1929792023) = (word 783670676 1476643124 2059635526 848996396 656650847 592176560 654328261 1924290843) := by
  ext <;> norm_num [word,wideU,qm31R]
  · exact (ZMod.intCast_eq_intCast_iff' (-7891162888306691261) 783670676 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (20643968303206207897) 1476643124 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (-2725745253139406589) 2059635526 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (12496940547346173371) 848996396 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (-6401714889251709459) 656650847 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (16989188601721942946) 592176560 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (1604851496840927719) 654328261 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (11293172270882588776) 1924290843 2147483647).mpr (by norm_num)
theorem First09Slot1Cell9 : (word 932720693 0 0 0 0 0 0 0) + (word 1381464199 858939652 1639812975 913586602 2050049177 1560322727 730557783 450446329) * (word 783670676 1476643124 2059635526 848996396 656650847 592176560 654328261 1924290843) = (word 7546170 367133529 1031858605 164899007 1518407827 1603421170 1443349613 1794988854) := by
  ext <;> norm_num [word,wideU,qm31R]
  · exact (ZMod.intCast_eq_intCast_iff' (-6846537681808475974) 7546170 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (21802928764257755889) 367133529 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (-3787674790145173) 1031858605 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (11330234330029621389) 164899007 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (-4725789317792018106) 1518407827 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (16671807070363054985) 1603421170 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (2591875348041261730) 1443349613 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (11177288809006100813) 1794988854 2147483647).mpr (by norm_num)
theorem First09Slot1Cell8 : (word 792073518 0 0 0 0 0 0 0) + (word 1381464199 858939652 1639812975 913586602 2050049177 1560322727 730557783 450446329) * (word 7546170 367133529 1031858605 164899007 1518407827 1603421170 1443349613 1794988854) = (word 1771282875 1832398823 1356964439 1165247207 624303965 1163998994 528192517 1418188565) := by
  ext <;> norm_num [word,wideU,qm31R]
  · exact (ZMod.intCast_eq_intCast_iff' (-5132054455029263767) 1771282875 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (20600985198596547100) 1832398823 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (102073378022382579) 1356964439 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (11548222619340584018) 1165247207 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (-1871329118513613004) 624303965 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (15384877829604578640) 1163998994 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (3175393651695619229) 528192517 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (9955665847390606437) 1418188565 2147483647).mpr (by norm_num)
theorem First09Slot1Cell7 : (word 789489362 0 0 0 0 0 0 0) + (word 1381464199 858939652 1639812975 913586602 2050049177 1560322727 730557783 450446329) * (word 1771282875 1832398823 1356964439 1165247207 624303965 1163998994 528192517 1418188565) = (word 509303129 553079829 673979054 292784461 991827019 582795011 1330739127 851345572) := by
  ext <;> norm_num [word,wideU,qm31R]
  · exact (ZMod.intCast_eq_intCast_iff' (-7215792211598597395) 509303129 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (20042358083642314519) 553079829 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (-211998298615156393) 673979054 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (13053719845275911991) 292784461 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (-3561984573284056962) 991827019 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (17242768835164471603) 582795011 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (904177815291225562) 1330739127 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (11534616239948701675) 851345572 2147483647).mpr (by norm_num)
theorem First09Slot1Cell6 : (word 1144529925 0 0 0 0 0 0 0) + (word 1381464199 858939652 1639812975 913586602 2050049177 1560322727 730557783 450446329) * (word 509303129 553079829 673979054 292784461 991827019 582795011 1330739127 851345572) = (word 136253766 125526221 2035501336 1268390092 722970237 1488776407 901743513 1718336723) := by
  ext <;> norm_num [word,wideU,qm31R]
  · exact (ZMod.intCast_eq_intCast_iff' (-162558172569920290) 136253766 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (15481138265499321940) 125526221 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (2089424160896125104) 2035501336 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (8129410966744410211) 1268390092 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (1451185570801802064) 722970237 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (11608991048902513953) 1488776407 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (3248885636300720909) 901743513 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (6466240605498529198) 1718336723 2147483647).mpr (by norm_num)
theorem First09Slot1Cell5 : (word 1476077460 0 0 0 0 0 0 0) + (word 1381464199 858939652 1639812975 913586602 2050049177 1560322727 730557783 450446329) * (word 136253766 125526221 2035501336 1268390092 722970237 1488776407 901743513 1718336723) = (word 1716231701 1150552391 461669124 1010949479 674296993 965846203 90416651 839307420) := by
  ext <;> norm_num [word,wideU,qm31R]
  · exact (ZMod.intCast_eq_intCast_iff' (-7793953831752106618) 1716231701 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (22059540304804811571) 1150552391 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (-901610602025527514) 461669124 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (11218879108981124909) 1010949479 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (-4032532112918851119) 674296993 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (14942340879222172927) 965846203 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (1831967004551724409) 90416651 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (12179554941189873465) 839307420 2147483647).mpr (by norm_num)
theorem First09Slot1Cell4 : (word 1858419318 0 0 0 0 0 0 0) + (word 1381464199 858939652 1639812975 913586602 2050049177 1560322727 730557783 450446329) * (word 1716231701 1150552391 461669124 1010949479 674296993 965846203 90416651 839307420) = (word 1677528342 895754660 95340150 514782790 1593770293 1431097280 1915437128 1688558477) := by
  ext <;> norm_num [word,wideU,qm31R]
  · exact (ZMod.intCast_eq_intCast_iff' (-6034366324837593729) 1677528342 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (11731535707976928894) 895754660 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (130007616407667708) 95340150 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (9275679067506166869) 514782790 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (-2053617167408114412) 1593770293 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (11024260180518943563) 1431097280 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (-268088963915570363) 1915437128 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (7843435680904668456) 1688558477 2147483647).mpr (by norm_num)
theorem First09Slot1Cell3 : (word 1018315152 0 0 0 0 0 0 0) + (word 1381464199 858939652 1639812975 913586602 2050049177 1560322727 730557783 450446329) * (word 1677528342 895754660 95340150 514782790 1593770293 1431097280 1915437128 1688558477) = (word 2094426831 83728062 954323079 2091617120 1205495828 1265156537 1294673116 234160266) := by
  ext <;> norm_num [word,wideU,qm31R]
  · exact (ZMod.intCast_eq_intCast_iff' (-4601349520409954090) 2094426831 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (22466111305176466514) 83728062 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (1837432714221982180) 954323079 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (14046613627139283462) 2091617120 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (948165102812088782) 1205495828 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (19111596566032724498) 1265156537 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (2716058589122290449) 1294673116 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (10394835518410014943) 234160266 2147483647).mpr (by norm_num)
theorem First09Slot1Cell2 : (word 341597061 0 0 0 0 0 0 0) + (word 1381464199 858939652 1639812975 913586602 2050049177 1560322727 730557783 450446329) * (word 2094426831 83728062 954323079 2091617120 1205495828 1265156537 1294673116 234160266) = (word 528715565 10300178 816269219 1429768695 1252851577 1928023345 294194383 207334962) := by
  ext <;> norm_num [word,wideU,qm31R]
  · exact (ZMod.intCast_eq_intCast_iff' (-940458005607093677) 528715565 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (20706562263876907446) 10300178 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (4303504397011585725) 816269219 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (12583388015385522303) 1429768695 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (4545243850599635218) 1252851577 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (14936355147475459441) 1928023345 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (2593568998525018696) 294194383 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (11393040051276563215) 207334962 2147483647).mpr (by norm_num)
theorem First09Slot1Cell1 : (word 954663916 0 0 0 0 0 0 0) + (word 1381464199 858939652 1639812975 913586602 2050049177 1560322727 730557783 450446329) * (word 528715565 10300178 816269219 1429768695 1252851577 1928023345 294194383 207334962) = (word 514528050 282675890 2006744898 719851366 1777276570 2125349174 2065826565 1318897570) := by
  ext <;> norm_num [word,wideU,qm31R]
  · exact (ZMod.intCast_eq_intCast_iff' (-4508242860213268175) 514528050 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (12721579922657707932) 282675890 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (276291414771455003) 2006744898 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (9773124170419656214) 719851366 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (-387835334417526024) 1777276570 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (8872958458612684747) 2125349174 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (345465808027866209) 2065826565 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (9295729571219023370) 1318897570 2147483647).mpr (by norm_num)
theorem First09Slot1Cell0 : (word 269179978 0 0 0 0 0 0 0) + (word 1381464199 858939652 1639812975 913586602 2050049177 1560322727 730557783 450446329) * (word 514528050 282675890 2006744898 719851366 1777276570 2125349174 2065826565 1318897570) = (word 764061322 1410487121 903968254 1959178182 357543737 274260805 1355485773 1192423386) := by
  ext <;> norm_num [word,wideU,qm31R]
  · exact (ZMod.intCast_eq_intCast_iff' (-523720513553176421) 764061322 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (28572034551947841333) 1410487121 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (3002843304527722967) 903968254 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (15485181390629755623) 1959178182 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (2412420261813577812) 357543737 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (20129188573857867401) 274260805 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (5933010105516589001) 1355485773 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (13750480055135102548) 1192423386 2147483647).mpr (by norm_num)
def First09Slot1Tail29 : List WideExact := []
theorem First09Slot1Horner29 : horner PinnedGamma First09Slot1Tail29 = (word 0 0 0 0 0 0 0 0) := by rfl
def First09Slot1Tail28 : List WideExact := (word 1042890526 1792551515 338417307 1484112534 0 0 0 0) :: First09Slot1Tail29
theorem First09Slot1Horner28 : horner PinnedGamma First09Slot1Tail28 = (word 1042890526 1792551515 338417307 1484112534 0 0 0 0) := by
  rw [First09Slot1Tail28]
  exact horner_step _ _ _ _ _ First09Slot1Horner29 First09Slot1Cell28
def First09Slot1Tail27 : List WideExact := (word 1989856944 1309955295 482752086 1758827485 0 0 0 0) :: First09Slot1Tail28
theorem First09Slot1Horner27 : horner PinnedGamma First09Slot1Tail27 = (word 899659469 1610131417 1710957181 201494452 1819792701 1017763099 425107994 447003744) := by
  rw [First09Slot1Tail27]
  exact horner_step _ _ _ _ _ First09Slot1Horner28 First09Slot1Cell27
def First09Slot1Tail26 : List WideExact := (word 123043420 504006802 1364801921 1404111395 0 0 0 0) :: First09Slot1Tail27
theorem First09Slot1Horner26 : horner PinnedGamma First09Slot1Tail26 = (word 1352566653 286127672 743762400 2142199779 1596976763 2043972899 136160151 1354233687) := by
  rw [First09Slot1Tail26]
  exact horner_step _ _ _ _ _ First09Slot1Horner27 First09Slot1Cell26
def First09Slot1Tail25 : List WideExact := (word 1495023658 0 0 0 0 0 0 0) :: First09Slot1Tail26
theorem First09Slot1Horner25 : horner PinnedGamma First09Slot1Tail25 = (word 1132350152 570723636 845811912 1748399669 931730558 454919175 859223378 808590826) := by
  rw [First09Slot1Tail25]
  exact horner_step _ _ _ _ _ First09Slot1Horner26 First09Slot1Cell25
def First09Slot1Tail24 : List WideExact := (word 226892355 0 0 0 0 0 0 0) :: First09Slot1Tail25
theorem First09Slot1Horner24 : horner PinnedGamma First09Slot1Tail24 = (word 1833976085 762159761 1929796703 388364160 490043621 9676737 1679290042 207391203) := by
  rw [First09Slot1Tail24]
  exact horner_step _ _ _ _ _ First09Slot1Horner25 First09Slot1Cell24
def First09Slot1Tail23 : List WideExact := (word 303223925 0 0 0 0 0 0 0) :: First09Slot1Tail24
theorem First09Slot1Horner23 : horner PinnedGamma First09Slot1Tail23 = (word 218594288 1976977990 1538204927 397115702 2111502329 170761396 875895236 1773218324) := by
  rw [First09Slot1Tail23]
  exact horner_step _ _ _ _ _ First09Slot1Horner24 First09Slot1Cell23
def First09Slot1Tail22 : List WideExact := (word 22309150 0 0 0 0 0 0 0) :: First09Slot1Tail23
theorem First09Slot1Horner22 : horner PinnedGamma First09Slot1Tail22 = (word 152724189 287379592 1793583339 1888958474 241773462 878450815 869586043 2116045969) := by
  rw [First09Slot1Tail22]
  exact horner_step _ _ _ _ _ First09Slot1Horner23 First09Slot1Cell22
def First09Slot1Tail21 : List WideExact := (word 1300643303 0 0 0 0 0 0 0) :: First09Slot1Tail22
theorem First09Slot1Horner21 : horner PinnedGamma First09Slot1Tail21 = (word 1649845505 913581993 1222340871 1741735836 1891466391 1124698507 1079451498 766210366) := by
  rw [First09Slot1Tail21]
  exact horner_step _ _ _ _ _ First09Slot1Horner22 First09Slot1Cell21
def First09Slot1Tail20 : List WideExact := (word 1324217072 0 0 0 0 0 0 0) :: First09Slot1Tail21
theorem First09Slot1Horner20 : horner PinnedGamma First09Slot1Tail20 = (word 515492458 36865696 966921187 918480417 648855321 1288022199 2093259220 206940193) := by
  rw [First09Slot1Tail20]
  exact horner_step _ _ _ _ _ First09Slot1Horner21 First09Slot1Cell20
def First09Slot1Tail19 : List WideExact := (word 52273516 0 0 0 0 0 0 0) :: First09Slot1Tail20
theorem First09Slot1Horner19 : horner PinnedGamma First09Slot1Tail19 = (word 153472095 1202083923 1914856572 137007474 1174117985 1905296905 877511845 8744829) := by
  rw [First09Slot1Tail19]
  exact horner_step _ _ _ _ _ First09Slot1Horner20 First09Slot1Cell19
def First09Slot1Tail18 : List WideExact := (word 687522048 0 0 0 0 0 0 0) :: First09Slot1Tail19
theorem First09Slot1Horner18 : horner PinnedGamma First09Slot1Tail18 = (word 1848698005 1137819764 90048188 1250691622 42889639 602847620 1842573939 1026971223) := by
  rw [First09Slot1Tail18]
  exact horner_step _ _ _ _ _ First09Slot1Horner19 First09Slot1Cell18
def First09Slot1Tail17 : List WideExact := (word 1163145299 0 0 0 0 0 0 0) :: First09Slot1Tail18
theorem First09Slot1Horner17 : horner PinnedGamma First09Slot1Tail17 = (word 1743420435 1083292279 353514057 1181593431 478303929 983191806 569589982 1379376514) := by
  rw [First09Slot1Tail17]
  exact horner_step _ _ _ _ _ First09Slot1Horner18 First09Slot1Cell17
def First09Slot1Tail16 : List WideExact := (word 1388911643 0 0 0 0 0 0 0) :: First09Slot1Tail17
theorem First09Slot1Horner16 : horner PinnedGamma First09Slot1Tail16 = (word 1026453713 1453618882 130643388 1911410418 656792730 85328643 935872279 1656781785) := by
  rw [First09Slot1Tail16]
  exact horner_step _ _ _ _ _ First09Slot1Horner17 First09Slot1Cell16
def First09Slot1Tail15 : List WideExact := (word 970696729 0 0 0 0 0 0 0) :: First09Slot1Tail16
theorem First09Slot1Horner15 : horner PinnedGamma First09Slot1Tail15 = (word 1202990528 1635027673 1645428417 1178317104 971015470 963269934 501900189 7396291) := by
  rw [First09Slot1Tail15]
  exact horner_step _ _ _ _ _ First09Slot1Horner16 First09Slot1Cell15
def First09Slot1Tail14 : List WideExact := (word 2127830544 0 0 0 0 0 0 0) :: First09Slot1Tail15
theorem First09Slot1Horner14 : horner PinnedGamma First09Slot1Tail14 = (word 1136297056 1949377326 129282821 1328962391 1691051662 1374144802 345174098 302668595) := by
  rw [First09Slot1Tail14]
  exact horner_step _ _ _ _ _ First09Slot1Horner15 First09Slot1Cell14
def First09Slot1Tail13 : List WideExact := (word 84371065 0 0 0 0 0 0 0) :: First09Slot1Tail14
theorem First09Slot1Horner13 : horner PinnedGamma First09Slot1Tail13 = (word 1173126782 744697628 1181867050 603015957 929274895 599613610 625286533 1274756814) := by
  rw [First09Slot1Tail13]
  exact horner_step _ _ _ _ _ First09Slot1Horner14 First09Slot1Cell13
def First09Slot1Tail12 : List WideExact := (word 1773699849 0 0 0 0 0 0 0) :: First09Slot1Tail13
theorem First09Slot1Horner12 : horner PinnedGamma First09Slot1Tail12 = (word 1575480579 37769327 2092485340 469106187 1687404512 1721747749 1790050653 1024596950) := by
  rw [First09Slot1Tail12]
  exact horner_step _ _ _ _ _ First09Slot1Horner13 First09Slot1Cell12
def First09Slot1Tail11 : List WideExact := (word 356710875 0 0 0 0 0 0 0) :: First09Slot1Tail12
theorem First09Slot1Horner11 : horner PinnedGamma First09Slot1Tail11 = (word 217148057 1745914247 1845769623 179547179 624667294 1735525351 685993939 1929792023) := by
  rw [First09Slot1Tail11]
  exact horner_step _ _ _ _ _ First09Slot1Horner12 First09Slot1Cell11
def First09Slot1Tail10 : List WideExact := (word 1096331550 0 0 0 0 0 0 0) :: First09Slot1Tail11
theorem First09Slot1Horner10 : horner PinnedGamma First09Slot1Tail10 = (word 783670676 1476643124 2059635526 848996396 656650847 592176560 654328261 1924290843) := by
  rw [First09Slot1Tail10]
  exact horner_step _ _ _ _ _ First09Slot1Horner11 First09Slot1Cell10
def First09Slot1Tail9 : List WideExact := (word 932720693 0 0 0 0 0 0 0) :: First09Slot1Tail10
theorem First09Slot1Horner9 : horner PinnedGamma First09Slot1Tail9 = (word 7546170 367133529 1031858605 164899007 1518407827 1603421170 1443349613 1794988854) := by
  rw [First09Slot1Tail9]
  exact horner_step _ _ _ _ _ First09Slot1Horner10 First09Slot1Cell9
def First09Slot1Tail8 : List WideExact := (word 792073518 0 0 0 0 0 0 0) :: First09Slot1Tail9
theorem First09Slot1Horner8 : horner PinnedGamma First09Slot1Tail8 = (word 1771282875 1832398823 1356964439 1165247207 624303965 1163998994 528192517 1418188565) := by
  rw [First09Slot1Tail8]
  exact horner_step _ _ _ _ _ First09Slot1Horner9 First09Slot1Cell8
def First09Slot1Tail7 : List WideExact := (word 789489362 0 0 0 0 0 0 0) :: First09Slot1Tail8
theorem First09Slot1Horner7 : horner PinnedGamma First09Slot1Tail7 = (word 509303129 553079829 673979054 292784461 991827019 582795011 1330739127 851345572) := by
  rw [First09Slot1Tail7]
  exact horner_step _ _ _ _ _ First09Slot1Horner8 First09Slot1Cell7
def First09Slot1Tail6 : List WideExact := (word 1144529925 0 0 0 0 0 0 0) :: First09Slot1Tail7
theorem First09Slot1Horner6 : horner PinnedGamma First09Slot1Tail6 = (word 136253766 125526221 2035501336 1268390092 722970237 1488776407 901743513 1718336723) := by
  rw [First09Slot1Tail6]
  exact horner_step _ _ _ _ _ First09Slot1Horner7 First09Slot1Cell6
def First09Slot1Tail5 : List WideExact := (word 1476077460 0 0 0 0 0 0 0) :: First09Slot1Tail6
theorem First09Slot1Horner5 : horner PinnedGamma First09Slot1Tail5 = (word 1716231701 1150552391 461669124 1010949479 674296993 965846203 90416651 839307420) := by
  rw [First09Slot1Tail5]
  exact horner_step _ _ _ _ _ First09Slot1Horner6 First09Slot1Cell5
def First09Slot1Tail4 : List WideExact := (word 1858419318 0 0 0 0 0 0 0) :: First09Slot1Tail5
theorem First09Slot1Horner4 : horner PinnedGamma First09Slot1Tail4 = (word 1677528342 895754660 95340150 514782790 1593770293 1431097280 1915437128 1688558477) := by
  rw [First09Slot1Tail4]
  exact horner_step _ _ _ _ _ First09Slot1Horner5 First09Slot1Cell4
def First09Slot1Tail3 : List WideExact := (word 1018315152 0 0 0 0 0 0 0) :: First09Slot1Tail4
theorem First09Slot1Horner3 : horner PinnedGamma First09Slot1Tail3 = (word 2094426831 83728062 954323079 2091617120 1205495828 1265156537 1294673116 234160266) := by
  rw [First09Slot1Tail3]
  exact horner_step _ _ _ _ _ First09Slot1Horner4 First09Slot1Cell3
def First09Slot1Tail2 : List WideExact := (word 341597061 0 0 0 0 0 0 0) :: First09Slot1Tail3
theorem First09Slot1Horner2 : horner PinnedGamma First09Slot1Tail2 = (word 528715565 10300178 816269219 1429768695 1252851577 1928023345 294194383 207334962) := by
  rw [First09Slot1Tail2]
  exact horner_step _ _ _ _ _ First09Slot1Horner3 First09Slot1Cell2
def First09Slot1Tail1 : List WideExact := (word 954663916 0 0 0 0 0 0 0) :: First09Slot1Tail2
theorem First09Slot1Horner1 : horner PinnedGamma First09Slot1Tail1 = (word 514528050 282675890 2006744898 719851366 1777276570 2125349174 2065826565 1318897570) := by
  rw [First09Slot1Tail1]
  exact horner_step _ _ _ _ _ First09Slot1Horner2 First09Slot1Cell1
def First09Slot1Tail0 : List WideExact := (word 269179978 0 0 0 0 0 0 0) :: First09Slot1Tail1
theorem First09Slot1Horner0 : horner PinnedGamma First09Slot1Tail0 = (word 764061322 1410487121 903968254 1959178182 357543737 274260805 1355485773 1192423386) := by
  rw [First09Slot1Tail0]
  exact horner_step _ _ _ _ _ First09Slot1Horner1 First09Slot1Cell0
theorem First09Slot1Spine : List.ofFn First09Slot1 = First09Slot1Tail0 := by rfl
attribute [local irreducible] PinnedGamma word
theorem First09Slot1Actual : TwoFoldExtraction.batchedWord
    (LiteralTypedWords.word ExactBaseProjection.embed LiteralOpeningView.eK
      (words pinnedParsed pinnedQueries).c1 (words pinnedParsed pinnedQueries).c2) PinnedGamma
    (AspisR1.childIndex (⟨252643,by omega⟩ : Fin 262144) 1) = (word 764061322 1410487121 903968254 1959178182 357543737 274260805 1355485773 1192423386) := by
  rw [first_batched_horner,First09Word1,First09Slot1Spine,First09Slot1Horner0]
#print axioms First09Slot1Actual
end AspisRefine.PinnedArithmetic
