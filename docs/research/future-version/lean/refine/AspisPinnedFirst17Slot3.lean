import AspisPinnedFirst17Inputs
set_option autoImplicit false
noncomputable section
namespace AspisRefine.PinnedArithmetic
open AspisWideTower AspisV8R15.ExactTowerBase
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
open AspisR1 OraclePortCompactDraft OraclePortSelectedDraft OraclePortStoredDecisionDraftC4
open AspisRefine.Pinned AspisRefine.PinnedCertificates
attribute [local irreducible] proofBytes words
theorem First17Slot3Cell28 : (word 610222741 1182364164 867337243 529212590 0 0 0 0) + (word 1381464199 858939652 1639812975 913586602 2050049177 1560322727 730557783 450446329) * (word 0 0 0 0 0 0 0 0) = (word 610222741 1182364164 867337243 529212590 0 0 0 0) := by
  exact horner_zero_cell _ _
theorem First17Slot3Cell27 : (word 507430708 769670277 1160040924 821456939 0 0 0 0) + (word 1381464199 858939652 1639812975 913586602 2050049177 1560322727 730557783 450446329) * (word 610222741 1182364164 867337243 529212590 0 0 0 0) = (word 1588033363 340801990 141151248 1542487003 343261249 2027244988 1883461122 1122565227) := by
  ext <;> norm_num [word,wideU,qm31R]
  · exact (ZMod.intCast_eq_intCast_iff' (44802716692193193) 1588033363 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (6416722317723216862) 340801990 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (664092782351819348) 141151248 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (3972426014951125767) 1542487003 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (-580676092439579670) 343261249 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (5325925704771195728) 2027244988 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (865552945188255328) 1883461122 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (3576895782720216292) 1122565227 2147483647).mpr (by norm_num)
theorem First17Slot3Cell26 : (word 1130213445 1333200925 1959453201 873677781 0 0 0 0) + (word 1381464199 858939652 1639812975 913586602 2050049177 1560322727 730557783 450446329) * (word 1588033363 340801990 141151248 1542487003 343261249 2027244988 1883461122 1122565227) = (word 1612355569 1801728719 40848417 1880455777 1283626324 1087058601 746566202 1440120869) := by
  ext <;> norm_num [word,wideU,qm31R]
  · exact (ZMod.intCast_eq_intCast_iff' (-7094028302867713469) 1612355569 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (21172538918255215323) 1801728719 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (-1224489576988683854) 40848417 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (13160654372739049350) 1880455777 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (-352701458769203828) 1283626324 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (17247105062566045004) 1087058601 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (-762234684655029493) 746566202 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (11153179681908745339) 1440120869 2147483647).mpr (by norm_num)
theorem First17Slot3Cell25 : (word 2118933114 0 0 0 0 0 0 0) + (word 1381464199 858939652 1639812975 913586602 2050049177 1560322727 730557783 450446329) * (word 1612355569 1801728719 40848417 1880455777 1283626324 1087058601 746566202 1440120869) = (word 503639362 2021642113 701912722 1391421315 964717158 1347351110 702792474 1224753625) := by
  ext <;> norm_num [word,wideU,qm31R]
  · exact (ZMod.intCast_eq_intCast_iff' (-11769505167371646348) 503639362 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (19175472265278382754) 2021642113 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (-1220460525491176618) 701912722 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (13965259771147863030) 1391421315 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (-4919364293150205459) 964717158 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (16776595922664165389) 1347351110 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (-1577877309876125386) 702792474 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (11547317463632814524) 1224753625 2147483647).mpr (by norm_num)
theorem First17Slot3Cell24 : (word 1495118490 0 0 0 0 0 0 0) + (word 1381464199 858939652 1639812975 913586602 2050049177 1560322727 730557783 450446329) * (word 503639362 2021642113 701912722 1391421315 964717158 1347351110 702792474 1224753625) = (word 1598939529 1025689054 808845922 610529188 803748265 1375171575 1785498471 570720031) := by
  ext <;> norm_num [word,wideU,qm31R]
  · exact (ZMod.intCast_eq_intCast_iff' (-9975012578236392518) 1598939529 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (18631240536652241086) 1025689054 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (-2658969482314965069) 808845922 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (12952130586904200023) 610529188 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (-6090502319190583079) 803748265 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (15506046435649281484) 1375171575 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (-1004887334861098286) 1785498471 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (11037847486934278015) 570720031 2147483647).mpr (by norm_num)
theorem First17Slot3Cell23 : (word 700354862 0 0 0 0 0 0 0) + (word 1381464199 858939652 1639812975 913586602 2050049177 1560322727 730557783 450446329) * (word 1598939529 1025689054 808845922 610529188 803748265 1375171575 1785498471 570720031) = (word 1705323801 478131484 2140692350 1441439288 1346971437 122108727 1586679333 70224283) := by
  ext <;> norm_num [word,wideU,qm31R]
  · exact (ZMod.intCast_eq_intCast_iff' (1277483610364976115) 1705323801 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (20422026234509949894) 478131484 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (2653348902085014005) 2140692350 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (12243919487016130152) 1441439288 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (3673967539199675175) 1346971437 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (16664975916958184601) 122108727 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (3449697855018842701) 1586679333 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (9294619660227267309) 70224283 2147483647).mpr (by norm_num)
theorem First17Slot3Cell22 : (word 131680061 0 0 0 0 0 0 0) + (word 1381464199 858939652 1639812975 913586602 2050049177 1560322727 730557783 450446329) * (word 1705323801 478131484 2140692350 1441439288 1346971437 122108727 1586679333 70224283) = (word 803528226 1752815103 1740511476 205482616 958445275 2046664453 1445737937 608622727) := by
  ext <;> norm_num [word,wideU,qm31R]
  · exact (ZMod.intCast_eq_intCast_iff' (6841499363861141320) 803528226 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (23661061533346030022) 1752815103 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (8138647277202409419) 1740511476 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (11183630762565365916) 205482616 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (7828441281483787037) 958445275 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (15583105109569634289) 2046664453 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (7398725728282417693) 1445737937 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (10303336534132997259) 608622727 2147483647).mpr (by norm_num)
theorem First17Slot3Cell21 : (word 666626066 0 0 0 0 0 0 0) + (word 1381464199 858939652 1639812975 913586602 2050049177 1560322727 730557783 450446329) * (word 803528226 1752815103 1740511476 205482616 958445275 2046664453 1445737937 608622727) = (word 1970912082 1982478456 1899749105 1872076824 514694637 475247888 1216179162 976579642) := by
  ext <;> norm_num [word,wideU,qm31R]
  · exact (ZMod.intCast_eq_intCast_iff' (1164683570328250432) 1970912082 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (22285534077975919133) 1982478456 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (1183872670230377242) 1899749105 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (14052255553939200035) 1872076824 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (1212844682112128589) 514694637 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (17997372772326354607) 475247888 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (4221320376481948369) 1216179162 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (11093849971761012909) 976579642 2147483647).mpr (by norm_num)
theorem First17Slot3Cell20 : (word 1841030544 0 0 0 0 0 0 0) + (word 1381464199 858939652 1639812975 913586602 2050049177 1560322727 730557783 450446329) * (word 1970912082 1982478456 1899749105 1872076824 514694637 475247888 1216179162 976579642) = (word 585834965 350004348 1922441028 605991963 1607669619 431751190 1596396869 2131244856) := by
  ext <;> norm_num [word,wideU,qm31R]
  · exact (ZMod.intCast_eq_intCast_iff' (-3191598471987540573) 585834965 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (25536230317482233884) 350004348 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (2386718622892914530) 1922441028 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (14017976024982814271) 605991963 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (-392459491796865252) 1607669619 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (19756565992648550369) 431751190 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (2771507927154578872) 1596396869 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (12781446530872021865) 2131244856 2147483647).mpr (by norm_num)
theorem First17Slot3Cell19 : (word 1192004663 0 0 0 0 0 0 0) + (word 1381464199 858939652 1639812975 913586602 2050049177 1560322727 730557783 450446329) * (word 585834965 350004348 1922441028 605991963 1607669619 431751190 1596396869 2131244856) = (word 1029297010 678798046 730234079 1128342828 1691813712 81395407 725571228 311909747) := by
  ext <;> norm_num [word,wideU,qm31R]
  · exact (ZMod.intCast_eq_intCast_iff' (-3088802142361414191) 1029297010 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (25812148074863610628) 678798046 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (3534712853391660965) 730234079 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (11749590279687194867) 1128342828 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (-152591946369252749) 1691813712 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (17935077499000953567) 81395407 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (5882473539725547922) 725571228 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (11253711028895936596) 311909747 2147483647).mpr (by norm_num)
theorem First17Slot3Cell18 : (word 1789839197 0 0 0 0 0 0 0) + (word 1381464199 858939652 1639812975 913586602 2050049177 1560322727 730557783 450446329) * (word 1029297010 678798046 730234079 1128342828 1691813712 81395407 725571228 311909747) = (word 669577335 32098171 2055433621 921599652 46469494 1880266437 1236474377 1708638572) := by
  ext <;> norm_num [word,wideU,qm31R]
  · exact (ZMod.intCast_eq_intCast_iff' (461773555312875331) 669577335 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (14409516289585840647) 32098171 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (4673073062450511667) 2055433621 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (8545057085551949400) 921599652 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (2850764810359220858) 46469494 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (10148473863905040472) 1880266437 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (3616971016700361237) 1236474377 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (7145309002350807055) 1708638572 2147483647).mpr (by norm_num)
theorem First17Slot3Cell17 : (word 2134852982 0 0 0 0 0 0 0) + (word 1381464199 858939652 1639812975 913586602 2050049177 1560322727 730557783 450446329) * (word 669577335 32098171 2055433621 921599652 46469494 1880266437 1236474377 1708638572) = (word 325802041 1201179223 1132679051 2117453940 2066289440 508191599 53484158 2012091388) := by
  ext <;> norm_num [word,wideU,qm31R]
  · exact (ZMod.intCast_eq_intCast_iff' (-6149586728738174637) 325802041 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (22635300137555398458) 1201179223 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (-1259883623977627006) 1132679051 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (11374263422544955343) 2117453940 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (-2652716412404383187) 2066289440 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (16362310993770261787) 508191599 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (1849396269556652614) 53484158 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (11969741716274279074) 2012091388 2147483647).mpr (by norm_num)
theorem First17Slot3Cell16 : (word 33187267 0 0 0 0 0 0 0) + (word 1381464199 858939652 1639812975 913586602 2050049177 1560322727 730557783 450446329) * (word 325802041 1201179223 1132679051 2117453940 2066289440 508191599 53484158 2012091388) = (word 1799445134 199337920 1556561860 1980948168 2132516220 466352812 652711191 1477042392) := by
  ext <;> norm_num [word,wideU,qm31R]
  · exact (ZMod.intCast_eq_intCast_iff' (-14251703562134238123) 1799445134 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (20147665688437973335) 199337920 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (-602656947857956257) 1556561860 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (12552159179893008956) 1980948168 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (-7947422766621166773) 2132516220 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (14381770766941116936) 466352812 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (-15240733739720749) 652711191 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (12679162143956730688) 1477042392 2147483647).mpr (by norm_num)
theorem First17Slot3Cell15 : (word 643878920 0 0 0 0 0 0 0) + (word 1381464199 858939652 1639812975 913586602 2050049177 1560322727 730557783 450446329) * (word 1799445134 199337920 1556561860 1980948168 2132516220 466352812 652711191 1477042392) = (word 756932374 2141758215 2075586092 742219320 1561820861 1922122275 1616856632 1323390911) := by
  ext <;> norm_num [word,wideU,qm31R]
  · exact (ZMod.intCast_eq_intCast_iff' (-5455541675264191593) 756932374 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (22981322230769419621) 2141758215 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (5111516468589587425) 2075586092 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (12885554539529764619) 742219320 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (688150645785355266) 1561820861 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (15991538133824342967) 1922122275 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (4028798476519010427) 1616856632 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (12760051678770084082) 1323390911 2147483647).mpr (by norm_num)
theorem First17Slot3Cell14 : (word 1112822964 0 0 0 0 0 0 0) + (word 1381464199 858939652 1639812975 913586602 2050049177 1560322727 730557783 450446329) * (word 756932374 2141758215 2075586092 742219320 1561820861 1922122275 1616856632 1323390911) = (word 2009282912 894124301 2085125691 480162346 2038246778 142159845 381228823 1503452141) := by
  ext <;> norm_num [word,wideU,qm31R]
  · exact (ZMod.intCast_eq_intCast_iff' (-2750071986597680849) 2009282912 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (28773121009568837326) 894124301 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (1192111265941686393) 2085125691 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (17364480520182342678) 480162346 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (-1159267472974920517) 2038246778 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (22441790071532596618) 142159845 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (4587173175877911472) 381228823 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (14461584896821894715) 1503452141 2147483647).mpr (by norm_num)
theorem First17Slot3Cell13 : (word 1507408204 0 0 0 0 0 0 0) + (word 1381464199 858939652 1639812975 913586602 2050049177 1560322727 730557783 450446329) * (word 2009282912 894124301 2085125691 480162346 2038246778 142159845 381228823 1503452141) = (word 2054601674 1016040150 2118589158 1157988510 32795643 1547078554 300474419 1730336665) := by
  ext <;> norm_num [word,wideU,qm31R]
  · exact (ZMod.intCast_eq_intCast_iff' (298937140978034765) 2054601674 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (20584862551983475703) 1016040150 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (6835263699730539176) 2118589158 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (11369381007992369416) 1157988510 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (2431230459447442825) 32795643 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (15681254818364032830) 1547078554 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (7038291741112192537) 300474419 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (10295757371827230216) 1730336665 2147483647).mpr (by norm_num)
theorem First17Slot3Cell12 : (word 688813085 0 0 0 0 0 0 0) + (word 1381464199 858939652 1639812975 913586602 2050049177 1560322727 730557783 450446329) * (word 2054601674 1016040150 2118589158 1157988510 32795643 1547078554 300474419 1730336665) = (word 141829875 1187196283 1921717097 1097398603 1906597736 2139537051 1389860456 1109579370) := by
  ext <;> norm_num [word,wideU,qm31R]
  · exact (ZMod.intCast_eq_intCast_iff' (-7711164705192327720) 141829875 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (20818785169125986265) 1187196283 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (-492952769008126137) 1921717097 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (12424398350282936407) 1097398603 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (-3692984156475319690) 1906597736 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (17216678946224660999) 2139537051 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (1148938219647394806) 1389860456 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (12562748719385224091) 1109579370 2147483647).mpr (by norm_num)
theorem First17Slot3Cell11 : (word 1436636867 0 0 0 0 0 0 0) + (word 1381464199 858939652 1639812975 913586602 2050049177 1560322727 730557783 450446329) * (word 141829875 1187196283 1921717097 1097398603 1906597736 2139537051 1389860456 1109579370) = (word 1457210238 1059703284 734607327 1015698363 83071185 2013353050 865478873 71993787) := by
  ext <;> norm_num [word,wideU,qm31R]
  · exact (ZMod.intCast_eq_intCast_iff' (-3852575954634705322) 1457210238 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (26298457989911937413) 1059703284 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (1024868334834227003) 734607327 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (15992979777344855801) 1015698363 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (-1172050714936247130) 83071185 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (18936686029482497309) 2013353050 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (3934957348813970208) 865478873 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (14156355391010608453) 71993787 2147483647).mpr (by norm_num)
theorem First17Slot3Cell10 : (word 502060794 0 0 0 0 0 0 0) + (word 1381464199 858939652 1639812975 913586602 2050049177 1560322727 730557783 450446329) * (word 1457210238 1059703284 734607327 1015698363 83071185 2013353050 865478873 71993787) = (word 926227707 1504556450 1059045186 552889493 764625377 1649008690 398756949 1755597078) := by
  ext <;> norm_num [word,wideU,qm31R]
  · exact (ZMod.intCast_eq_intCast_iff' (-2055303711537697624) 926227707 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (14493989085026433296) 1504556450 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (-650090272945149292) 1059045186 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (10844975647650102474) 552889493 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (602823719464202220) 764625377 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (12694844351766828245) 1649008690 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (-60960671575723226) 398756949 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (8879291722525384583) 1755597078 2147483647).mpr (by norm_num)
theorem First17Slot3Cell9 : (word 270870160 0 0 0 0 0 0 0) + (word 1381464199 858939652 1639812975 913586602 2050049177 1560322727 730557783 450446329) * (word 926227707 1504556450 1059045186 552889493 764625377 1649008690 398756949 1755597078) = (word 542944365 1973911600 473410319 1990321345 1701518752 1704066171 833908932 838917465) := by
  ext <;> norm_num [word,wideU,qm31R]
  · exact (ZMod.intCast_eq_intCast_iff' (-9406286238720173202) 542944365 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (17288641741545295884) 1973911600 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (-2334192458981631383) 473410319 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (11985324776718141947) 1990321345 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (-5783701231693018909) 1701518752 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (15287307112506663635) 1704066171 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (97596475390753232) 833908932 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (10472704229537731410) 838917465 2147483647).mpr (by norm_num)
theorem First17Slot3Cell8 : (word 978129856 0 0 0 0 0 0 0) + (word 1381464199 858939652 1639812975 913586602 2050049177 1560322727 730557783 450446329) * (word 542944365 1973911600 473410319 1990321345 1701518752 1704066171 833908932 838917465) = (word 1807902741 1004174667 1971973101 856077367 1271061353 1591603563 1677813572 1060732950) := by
  ext <;> norm_num [word,wideU,qm31R]
  · exact (ZMod.intCast_eq_intCast_iff' (-10005993190731332690) 1807902741 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (20484471644991754347) 1004174667 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (-1665120715109478178) 1971973101 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (15245748127653635561) 856077367 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (-4784082546888814880) 1271061353 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (16369357118480230980) 1591603563 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (-962721832862354411) 1677813572 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (12729599737622708491) 1060732950 2147483647).mpr (by norm_num)
theorem First17Slot3Cell7 : (word 1535254783 0 0 0 0 0 0 0) + (word 1381464199 858939652 1639812975 913586602 2050049177 1560322727 730557783 450446329) * (word 1807902741 1004174667 1971973101 856077367 1271061353 1591603563 1677813572 1060732950) = (word 1007962933 1638980679 1441397263 1455219174 1027558165 52274562 2083708501 1421519483) := by
  ext <;> norm_num [word,wideU,qm31R]
  · exact (ZMod.intCast_eq_intCast_iff' (797329145489190385) 1007962933 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (26854170610227380346) 1638980679 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (4123617687609141550) 1441397263 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (15230231837348696976) 1455219174 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (3416878519012616515) 1027558165 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (20579107329205488467) 52274562 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (5612304486084971505) 2083708501 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (13057547916394050861) 1421519483 2147483647).mpr (by norm_num)
theorem First17Slot3Cell6 : (word 2094140032 0 0 0 0 0 0 0) + (word 1381464199 858939652 1639812975 913586602 2050049177 1560322727 730557783 450446329) * (word 1007962933 1638980679 1441397263 1455219174 1027558165 52274562 2083708501 1421519483) = (word 483415224 643810805 1748170023 1601983300 1767216444 2099789337 1359417373 1117308996) := by
  ext <;> norm_num [word,wideU,qm31R]
  · exact (ZMod.intCast_eq_intCast_iff' (-2754995934050402014) 483415224 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (27684186084760865997) 643810805 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (2708594247803944171) 1748170023 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (13403530613260452634) 1601983300 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (-31925286845518593) 1767216444 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (20297437410402911876) 2099789337 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (3977241175615803535) 1359417373 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (11661761078289431662) 1117308996 2147483647).mpr (by norm_num)
theorem First17Slot3Cell5 : (word 2045431275 0 0 0 0 0 0 0) + (word 1381464199 858939652 1639812975 913586602 2050049177 1560322727 730557783 450446329) * (word 483415224 643810805 1748170023 1601983300 1767216444 2099789337 1359417373 1117308996) = (word 955585779 1010875929 1382257119 1051217788 1738413185 1486069704 1851805253 810636568) := by
  ext <;> norm_num [word,wideU,qm31R]
  · exact (ZMod.intCast_eq_intCast_iff' (-5267268160928135699) 955585779 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (26028027714953575288) 1010875929 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (1141179610331283521) 1382257119 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (15621177397327768401) 1051217788 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (-879768271844723284) 1738413185 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (18320649930002371502) 1486069704 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (3045234587570183379) 1851805253 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (14468894498819254095) 810636568 2147483647).mpr (by norm_num)
theorem First17Slot3Cell4 : (word 2058134219 0 0 0 0 0 0 0) + (word 1381464199 858939652 1639812975 913586602 2050049177 1560322727 730557783 450446329) * (word 955585779 1010875929 1382257119 1051217788 1738413185 1486069704 1851805253 810636568) = (word 1072468978 347580291 356844289 631801619 1206832745 1749255552 818475876 312322380) := by
  ext <;> norm_num [word,wideU,qm31R]
  · exact (ZMod.intCast_eq_intCast_iff' (-78129332360857504) 1072468978 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (25468782767422640516) 347580291 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (3444198738727043582) 356844289 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (14769568530927480425) 631801619 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (2759789877302481374) 1206832745 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (18765210385570901668) 1749255552 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (4791155234830139081) 818475876 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (12216280475849442445) 312322380 2147483647).mpr (by norm_num)
theorem First17Slot3Cell3 : (word 344115852 0 0 0 0 0 0 0) + (word 1381464199 858939652 1639812975 913586602 2050049177 1560322727 730557783 450446329) * (word 1072468978 347580291 356844289 631801619 1206832745 1749255552 818475876 312322380) = (word 1646820897 1431289814 516478504 295311873 296869325 1548827274 5638675 1128107804) := by
  ext <;> norm_num [word,wideU,qm31R]
  · exact (ZMod.intCast_eq_intCast_iff' (-1333406432675304882) 1646820897 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (12895521741969002093) 1431289814 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (1453725182608768884) 516478504 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (9849144902120355785) 295311873 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (2004595263008562242) 296869325 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (10636412651029723297) 1548827274 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (1615980810865462810) 5638675 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (7694515592164588743) 1128107804 2147483647).mpr (by norm_num)
theorem First17Slot3Cell2 : (word 820106421 0 0 0 0 0 0 0) + (word 1381464199 858939652 1639812975 913586602 2050049177 1560322727 730557783 450446329) * (word 1646820897 1431289814 516478504 295311873 296869325 1548827274 5638675 1128107804) = (word 1023163921 922906851 335256155 1067380505 494092377 296384547 1412811256 476463870) := by
  ext <;> norm_num [word,wideU,qm31R]
  · exact (ZMod.intCast_eq_intCast_iff' (-6801779422895158587) 1023163921 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (10825114993403191146) 922906851 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (-1790114257243004615) 335256155 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (9490874867419067975) 1067380505 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (-3635035604458685543) 494092377 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (11728197212120063405) 296384547 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (-732961486140486874) 1412811256 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (7573008074105212300) 476463870 2147483647).mpr (by norm_num)
theorem First17Slot3Cell1 : (word 2120861929 0 0 0 0 0 0 0) + (word 1381464199 858939652 1639812975 913586602 2050049177 1560322727 730557783 450446329) * (word 1023163921 922906851 335256155 1067380505 494092377 296384547 1412811256 476463870) = (word 249675798 1993809723 1398075617 653968570 284600622 1615867325 708598087 1534717317) := by
  ext <;> norm_num [word,wideU,qm31R]
  · exact (ZMod.intCast_eq_intCast_iff' (-1146219480088436435) 249675798 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (15462552436352947248) 1993809723 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (1581986884860264320) 1398075617 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (8375681622661527706) 653968570 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (1373826367515593107) 284600622 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (11973562329804236475) 1615867325 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (1435534505957147449) 708598087 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (6655556327625939733) 1534717317 2147483647).mpr (by norm_num)
theorem First17Slot3Cell0 : (word 1587939157 0 0 0 0 0 0 0) + (word 1381464199 858939652 1639812975 913586602 2050049177 1560322727 730557783 450446329) * (word 249675798 1993809723 1398075617 653968570 284600622 1615867325 708598087 1534717317) = (word 1482340310 1179458109 330866995 216073273 197903365 1070621569 2130008582 2062800779) := by
  ext <;> norm_num [word,wideU,qm31R]
  · exact (ZMod.intCast_eq_intCast_iff' (-8811486931030632140) 1482340310 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (19022458572061697959) 1179458109 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (-3767910556132098412) 330866995 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (12065682807708266250) 216073273 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (-6892103973187675105) 197903365 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (15983438754516777412) 1070621569 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (-218849543087169785) 2130008582 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (10729703189460072226) 2062800779 2147483647).mpr (by norm_num)
def First17Slot3Tail29 : List WideExact := []
theorem First17Slot3Horner29 : horner PinnedGamma First17Slot3Tail29 = (word 0 0 0 0 0 0 0 0) := by rfl
def First17Slot3Tail28 : List WideExact := (word 610222741 1182364164 867337243 529212590 0 0 0 0) :: First17Slot3Tail29
theorem First17Slot3Horner28 : horner PinnedGamma First17Slot3Tail28 = (word 610222741 1182364164 867337243 529212590 0 0 0 0) := by
  rw [First17Slot3Tail28]
  exact horner_step _ _ _ _ _ First17Slot3Horner29 First17Slot3Cell28
def First17Slot3Tail27 : List WideExact := (word 507430708 769670277 1160040924 821456939 0 0 0 0) :: First17Slot3Tail28
theorem First17Slot3Horner27 : horner PinnedGamma First17Slot3Tail27 = (word 1588033363 340801990 141151248 1542487003 343261249 2027244988 1883461122 1122565227) := by
  rw [First17Slot3Tail27]
  exact horner_step _ _ _ _ _ First17Slot3Horner28 First17Slot3Cell27
def First17Slot3Tail26 : List WideExact := (word 1130213445 1333200925 1959453201 873677781 0 0 0 0) :: First17Slot3Tail27
theorem First17Slot3Horner26 : horner PinnedGamma First17Slot3Tail26 = (word 1612355569 1801728719 40848417 1880455777 1283626324 1087058601 746566202 1440120869) := by
  rw [First17Slot3Tail26]
  exact horner_step _ _ _ _ _ First17Slot3Horner27 First17Slot3Cell26
def First17Slot3Tail25 : List WideExact := (word 2118933114 0 0 0 0 0 0 0) :: First17Slot3Tail26
theorem First17Slot3Horner25 : horner PinnedGamma First17Slot3Tail25 = (word 503639362 2021642113 701912722 1391421315 964717158 1347351110 702792474 1224753625) := by
  rw [First17Slot3Tail25]
  exact horner_step _ _ _ _ _ First17Slot3Horner26 First17Slot3Cell25
def First17Slot3Tail24 : List WideExact := (word 1495118490 0 0 0 0 0 0 0) :: First17Slot3Tail25
theorem First17Slot3Horner24 : horner PinnedGamma First17Slot3Tail24 = (word 1598939529 1025689054 808845922 610529188 803748265 1375171575 1785498471 570720031) := by
  rw [First17Slot3Tail24]
  exact horner_step _ _ _ _ _ First17Slot3Horner25 First17Slot3Cell24
def First17Slot3Tail23 : List WideExact := (word 700354862 0 0 0 0 0 0 0) :: First17Slot3Tail24
theorem First17Slot3Horner23 : horner PinnedGamma First17Slot3Tail23 = (word 1705323801 478131484 2140692350 1441439288 1346971437 122108727 1586679333 70224283) := by
  rw [First17Slot3Tail23]
  exact horner_step _ _ _ _ _ First17Slot3Horner24 First17Slot3Cell23
def First17Slot3Tail22 : List WideExact := (word 131680061 0 0 0 0 0 0 0) :: First17Slot3Tail23
theorem First17Slot3Horner22 : horner PinnedGamma First17Slot3Tail22 = (word 803528226 1752815103 1740511476 205482616 958445275 2046664453 1445737937 608622727) := by
  rw [First17Slot3Tail22]
  exact horner_step _ _ _ _ _ First17Slot3Horner23 First17Slot3Cell22
def First17Slot3Tail21 : List WideExact := (word 666626066 0 0 0 0 0 0 0) :: First17Slot3Tail22
theorem First17Slot3Horner21 : horner PinnedGamma First17Slot3Tail21 = (word 1970912082 1982478456 1899749105 1872076824 514694637 475247888 1216179162 976579642) := by
  rw [First17Slot3Tail21]
  exact horner_step _ _ _ _ _ First17Slot3Horner22 First17Slot3Cell21
def First17Slot3Tail20 : List WideExact := (word 1841030544 0 0 0 0 0 0 0) :: First17Slot3Tail21
theorem First17Slot3Horner20 : horner PinnedGamma First17Slot3Tail20 = (word 585834965 350004348 1922441028 605991963 1607669619 431751190 1596396869 2131244856) := by
  rw [First17Slot3Tail20]
  exact horner_step _ _ _ _ _ First17Slot3Horner21 First17Slot3Cell20
def First17Slot3Tail19 : List WideExact := (word 1192004663 0 0 0 0 0 0 0) :: First17Slot3Tail20
theorem First17Slot3Horner19 : horner PinnedGamma First17Slot3Tail19 = (word 1029297010 678798046 730234079 1128342828 1691813712 81395407 725571228 311909747) := by
  rw [First17Slot3Tail19]
  exact horner_step _ _ _ _ _ First17Slot3Horner20 First17Slot3Cell19
def First17Slot3Tail18 : List WideExact := (word 1789839197 0 0 0 0 0 0 0) :: First17Slot3Tail19
theorem First17Slot3Horner18 : horner PinnedGamma First17Slot3Tail18 = (word 669577335 32098171 2055433621 921599652 46469494 1880266437 1236474377 1708638572) := by
  rw [First17Slot3Tail18]
  exact horner_step _ _ _ _ _ First17Slot3Horner19 First17Slot3Cell18
def First17Slot3Tail17 : List WideExact := (word 2134852982 0 0 0 0 0 0 0) :: First17Slot3Tail18
theorem First17Slot3Horner17 : horner PinnedGamma First17Slot3Tail17 = (word 325802041 1201179223 1132679051 2117453940 2066289440 508191599 53484158 2012091388) := by
  rw [First17Slot3Tail17]
  exact horner_step _ _ _ _ _ First17Slot3Horner18 First17Slot3Cell17
def First17Slot3Tail16 : List WideExact := (word 33187267 0 0 0 0 0 0 0) :: First17Slot3Tail17
theorem First17Slot3Horner16 : horner PinnedGamma First17Slot3Tail16 = (word 1799445134 199337920 1556561860 1980948168 2132516220 466352812 652711191 1477042392) := by
  rw [First17Slot3Tail16]
  exact horner_step _ _ _ _ _ First17Slot3Horner17 First17Slot3Cell16
def First17Slot3Tail15 : List WideExact := (word 643878920 0 0 0 0 0 0 0) :: First17Slot3Tail16
theorem First17Slot3Horner15 : horner PinnedGamma First17Slot3Tail15 = (word 756932374 2141758215 2075586092 742219320 1561820861 1922122275 1616856632 1323390911) := by
  rw [First17Slot3Tail15]
  exact horner_step _ _ _ _ _ First17Slot3Horner16 First17Slot3Cell15
def First17Slot3Tail14 : List WideExact := (word 1112822964 0 0 0 0 0 0 0) :: First17Slot3Tail15
theorem First17Slot3Horner14 : horner PinnedGamma First17Slot3Tail14 = (word 2009282912 894124301 2085125691 480162346 2038246778 142159845 381228823 1503452141) := by
  rw [First17Slot3Tail14]
  exact horner_step _ _ _ _ _ First17Slot3Horner15 First17Slot3Cell14
def First17Slot3Tail13 : List WideExact := (word 1507408204 0 0 0 0 0 0 0) :: First17Slot3Tail14
theorem First17Slot3Horner13 : horner PinnedGamma First17Slot3Tail13 = (word 2054601674 1016040150 2118589158 1157988510 32795643 1547078554 300474419 1730336665) := by
  rw [First17Slot3Tail13]
  exact horner_step _ _ _ _ _ First17Slot3Horner14 First17Slot3Cell13
def First17Slot3Tail12 : List WideExact := (word 688813085 0 0 0 0 0 0 0) :: First17Slot3Tail13
theorem First17Slot3Horner12 : horner PinnedGamma First17Slot3Tail12 = (word 141829875 1187196283 1921717097 1097398603 1906597736 2139537051 1389860456 1109579370) := by
  rw [First17Slot3Tail12]
  exact horner_step _ _ _ _ _ First17Slot3Horner13 First17Slot3Cell12
def First17Slot3Tail11 : List WideExact := (word 1436636867 0 0 0 0 0 0 0) :: First17Slot3Tail12
theorem First17Slot3Horner11 : horner PinnedGamma First17Slot3Tail11 = (word 1457210238 1059703284 734607327 1015698363 83071185 2013353050 865478873 71993787) := by
  rw [First17Slot3Tail11]
  exact horner_step _ _ _ _ _ First17Slot3Horner12 First17Slot3Cell11
def First17Slot3Tail10 : List WideExact := (word 502060794 0 0 0 0 0 0 0) :: First17Slot3Tail11
theorem First17Slot3Horner10 : horner PinnedGamma First17Slot3Tail10 = (word 926227707 1504556450 1059045186 552889493 764625377 1649008690 398756949 1755597078) := by
  rw [First17Slot3Tail10]
  exact horner_step _ _ _ _ _ First17Slot3Horner11 First17Slot3Cell10
def First17Slot3Tail9 : List WideExact := (word 270870160 0 0 0 0 0 0 0) :: First17Slot3Tail10
theorem First17Slot3Horner9 : horner PinnedGamma First17Slot3Tail9 = (word 542944365 1973911600 473410319 1990321345 1701518752 1704066171 833908932 838917465) := by
  rw [First17Slot3Tail9]
  exact horner_step _ _ _ _ _ First17Slot3Horner10 First17Slot3Cell9
def First17Slot3Tail8 : List WideExact := (word 978129856 0 0 0 0 0 0 0) :: First17Slot3Tail9
theorem First17Slot3Horner8 : horner PinnedGamma First17Slot3Tail8 = (word 1807902741 1004174667 1971973101 856077367 1271061353 1591603563 1677813572 1060732950) := by
  rw [First17Slot3Tail8]
  exact horner_step _ _ _ _ _ First17Slot3Horner9 First17Slot3Cell8
def First17Slot3Tail7 : List WideExact := (word 1535254783 0 0 0 0 0 0 0) :: First17Slot3Tail8
theorem First17Slot3Horner7 : horner PinnedGamma First17Slot3Tail7 = (word 1007962933 1638980679 1441397263 1455219174 1027558165 52274562 2083708501 1421519483) := by
  rw [First17Slot3Tail7]
  exact horner_step _ _ _ _ _ First17Slot3Horner8 First17Slot3Cell7
def First17Slot3Tail6 : List WideExact := (word 2094140032 0 0 0 0 0 0 0) :: First17Slot3Tail7
theorem First17Slot3Horner6 : horner PinnedGamma First17Slot3Tail6 = (word 483415224 643810805 1748170023 1601983300 1767216444 2099789337 1359417373 1117308996) := by
  rw [First17Slot3Tail6]
  exact horner_step _ _ _ _ _ First17Slot3Horner7 First17Slot3Cell6
def First17Slot3Tail5 : List WideExact := (word 2045431275 0 0 0 0 0 0 0) :: First17Slot3Tail6
theorem First17Slot3Horner5 : horner PinnedGamma First17Slot3Tail5 = (word 955585779 1010875929 1382257119 1051217788 1738413185 1486069704 1851805253 810636568) := by
  rw [First17Slot3Tail5]
  exact horner_step _ _ _ _ _ First17Slot3Horner6 First17Slot3Cell5
def First17Slot3Tail4 : List WideExact := (word 2058134219 0 0 0 0 0 0 0) :: First17Slot3Tail5
theorem First17Slot3Horner4 : horner PinnedGamma First17Slot3Tail4 = (word 1072468978 347580291 356844289 631801619 1206832745 1749255552 818475876 312322380) := by
  rw [First17Slot3Tail4]
  exact horner_step _ _ _ _ _ First17Slot3Horner5 First17Slot3Cell4
def First17Slot3Tail3 : List WideExact := (word 344115852 0 0 0 0 0 0 0) :: First17Slot3Tail4
theorem First17Slot3Horner3 : horner PinnedGamma First17Slot3Tail3 = (word 1646820897 1431289814 516478504 295311873 296869325 1548827274 5638675 1128107804) := by
  rw [First17Slot3Tail3]
  exact horner_step _ _ _ _ _ First17Slot3Horner4 First17Slot3Cell3
def First17Slot3Tail2 : List WideExact := (word 820106421 0 0 0 0 0 0 0) :: First17Slot3Tail3
theorem First17Slot3Horner2 : horner PinnedGamma First17Slot3Tail2 = (word 1023163921 922906851 335256155 1067380505 494092377 296384547 1412811256 476463870) := by
  rw [First17Slot3Tail2]
  exact horner_step _ _ _ _ _ First17Slot3Horner3 First17Slot3Cell2
def First17Slot3Tail1 : List WideExact := (word 2120861929 0 0 0 0 0 0 0) :: First17Slot3Tail2
theorem First17Slot3Horner1 : horner PinnedGamma First17Slot3Tail1 = (word 249675798 1993809723 1398075617 653968570 284600622 1615867325 708598087 1534717317) := by
  rw [First17Slot3Tail1]
  exact horner_step _ _ _ _ _ First17Slot3Horner2 First17Slot3Cell1
def First17Slot3Tail0 : List WideExact := (word 1587939157 0 0 0 0 0 0 0) :: First17Slot3Tail1
theorem First17Slot3Horner0 : horner PinnedGamma First17Slot3Tail0 = (word 1482340310 1179458109 330866995 216073273 197903365 1070621569 2130008582 2062800779) := by
  rw [First17Slot3Tail0]
  exact horner_step _ _ _ _ _ First17Slot3Horner1 First17Slot3Cell0
theorem First17Slot3Spine : List.ofFn First17Slot3 = First17Slot3Tail0 := by rfl
attribute [local irreducible] PinnedGamma word
theorem First17Slot3Actual : TwoFoldExtraction.batchedWord
    (LiteralTypedWords.word ExactBaseProjection.embed LiteralOpeningView.eK
      (words pinnedParsed pinnedQueries).c1 (words pinnedParsed pinnedQueries).c2) PinnedGamma
    (AspisR1.childIndex (⟨58591,by omega⟩ : Fin 262144) 3) = (word 1482340310 1179458109 330866995 216073273 197903365 1070621569 2130008582 2062800779) := by
  rw [first_batched_horner,First17Word3,First17Slot3Spine,First17Slot3Horner0]
#print axioms First17Slot3Actual
end AspisRefine.PinnedArithmetic
