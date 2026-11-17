import AspisPinnedFirst07Inputs
set_option autoImplicit false
noncomputable section
namespace AspisRefine.PinnedArithmetic
open AspisWideTower AspisV8R15.ExactTowerBase
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
open AspisR1 OraclePortCompactDraft OraclePortSelectedDraft OraclePortStoredDecisionDraftC4
open AspisRefine.Pinned AspisRefine.PinnedCertificates
attribute [local irreducible] proofBytes words
theorem First07Slot2Cell28 : (word 1892089872 397226743 1972519222 769009899 0 0 0 0) + (word 1381464199 858939652 1639812975 913586602 2050049177 1560322727 730557783 450446329) * (word 0 0 0 0 0 0 0 0) = (word 1892089872 397226743 1972519222 769009899 0 0 0 0) := by
  exact horner_zero_cell _ _
theorem First07Slot2Cell27 : (word 485678923 2004970383 2138393975 1569796150 0 0 0 0) + (word 1381464199 858939652 1639812975 913586602 2050049177 1560322727 730557783 450446329) * (word 1892089872 397226743 1972519222 769009899 0 0 0 0) = (word 338698000 1411371313 217210499 1040044272 1073786613 2113775913 469282624 20496950) := by
  ext <;> norm_num [word,wideU,qm31R]
  · exact (ZMod.intCast_eq_intCast_iff' (4273572022137819350) 338698000 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (10832150103074587374) 1411371313 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (4804204085749903919) 217210499 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (5136600143850378164) 1040044272 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (3998038328238205338) 1073786613 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (7761887188858315420) 2113775913 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (4047209438940203050) 469282624 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (5796756707775632174) 20496950 2147483647).mpr (by norm_num)
theorem First07Slot2Cell26 : (word 392013790 305962221 750893099 652882107 0 0 0 0) + (word 1381464199 858939652 1639812975 913586602 2050049177 1560322727 730557783 450446329) * (word 338698000 1411371313 217210499 1040044272 1073786613 2113775913 469282624 20496950) = (word 203724494 428806131 814610200 605671474 1673048974 2029420666 332644336 1529416322) := by
  ext <;> norm_num [word,wideU,qm31R]
  · exact (ZMod.intCast_eq_intCast_iff' (-5113662599190062876) 203724494 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (11821264283020553593) 428806131 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (-1983282764453377682) 814610200 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (11042294792458180344) 605671474 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (-2278029569217588427) 1673048974 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (10345284310735705583) 2029420666 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (-1105437708986983573) 332644336 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (8533309437930126095) 1529416322 2147483647).mpr (by norm_num)
theorem First07Slot2Cell25 : (word 14503688 0 0 0 0 0 0 0) + (word 1381464199 858939652 1639812975 913586602 2050049177 1560322727 730557783 450446329) * (word 203724494 428806131 814610200 605671474 1673048974 2029420666 332644336 1529416322) = (word 1245776403 1812888512 11411994 165021093 1934879909 1797863757 794779216 1744810284) := by
  ext <;> norm_num [word,wideU,qm31R]
  · exact (ZMod.intCast_eq_intCast_iff' (-8942638235092890042) 1245776403 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (15409598311230518195) 1812888512 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (-1348253936530092614) 11411994 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (11285031564491951309) 165021093 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (-4363560526795447549) 1934879909 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (12150631921573546645) 1797863757 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (715922174124257143) 794779216 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (10172646493750997245) 1744810284 2147483647).mpr (by norm_num)
theorem First07Slot2Cell24 : (word 1537678930 0 0 0 0 0 0 0) + (word 1381464199 858939652 1639812975 913586602 2050049177 1560322727 730557783 450446329) * (word 1245776403 1812888512 11411994 165021093 1934879909 1797863757 794779216 1744810284) = (word 2062075922 511348207 1067377248 1911295129 1654381565 1720857011 1043390731 748274039) := by
  ext <;> norm_num [word,wideU,qm31R]
  · exact (ZMod.intCast_eq_intCast_iff' (-8362213251051560608) 2062075922 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (17519192481310782576) 511348207 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (-621329563470941627) 1067377248 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (14113510873594168797) 1911295129 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (-3572521628484753669) 1654381565 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (16875131515815668807) 1720857011 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (989020893134812805) 1043390731 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (10050583971083063223) 748274039 2147483647).mpr (by norm_num)
theorem First07Slot2Cell23 : (word 260182856 0 0 0 0 0 0 0) + (word 1381464199 858939652 1639812975 913586602 2050049177 1560322727 730557783 450446329) * (word 2062075922 511348207 1067377248 1911295129 1654381565 1720857011 1043390731 748274039) = (word 1178680423 2086106510 1358952125 1370994859 358981738 2007601661 1910768805 357048250) := by
  ext <;> norm_num [word,wideU,qm31R]
  · exact (ZMod.intCast_eq_intCast_iff' (-4046089000584319635) 1178680423 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (22434151456964295107) 2086106510 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (3287336428094228636) 1358952125 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (14847307270036865552) 1370994859 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (2071875240683901262) 358981738 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (17125036509533625864) 2007601661 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (2421478456764031230) 1910768805 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (13149353880620914776) 357048250 2147483647).mpr (by norm_num)
theorem First07Slot2Cell22 : (word 908617965 0 0 0 0 0 0 0) + (word 1381464199 858939652 1639812975 913586602 2050049177 1560322727 730557783 450446329) * (word 1178680423 2086106510 1358952125 1370994859 358981738 2007601661 1910768805 357048250) = (word 1364904268 879411323 1255364903 1342040142 1271384536 1293001629 1723816334 260468488) := by
  ext <;> norm_num [word,wideU,qm31R]
  · exact (ZMod.intCast_eq_intCast_iff' (-1607175065685298249) 1364904268 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (25251099426616698413) 879411323 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (-321209201672213174) 1255364903 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (15712881134098394115) 1342040142 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (352678949253143187) 1271384536 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (20269600874012702309) 1293001629 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (1655660114889878874) 1723816334 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (12740501010207193776) 260468488 2147483647).mpr (by norm_num)
theorem First07Slot2Cell21 : (word 567738346 0 0 0 0 0 0 0) + (word 1381464199 858939652 1639812975 913586602 2050049177 1560322727 730557783 450446329) * (word 1364904268 879411323 1255364903 1342040142 1271384536 1293001629 1723816334 260468488) = (word 1423304462 139066740 1308585554 1835557712 1054639092 1462726223 1528486125 1118264477) := by
  ext <;> norm_num [word,wideU,qm31R]
  · exact (ZMod.intCast_eq_intCast_iff' (1654398117906920041) 1423304462 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (22870755418985955245) 139066740 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (3922447206893798506) 1308585554 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (13331346970789509230) 1835557712 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (4326580582210752440) 1054639092 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (16807956066710829137) 1462726223 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (4141785618393182406) 1528486125 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (11089582400057582523) 1118264477 2147483647).mpr (by norm_num)
theorem First07Slot2Cell20 : (word 1481721343 0 0 0 0 0 0 0) + (word 1381464199 858939652 1639812975 913586602 2050049177 1560322727 730557783 450446329) * (word 1423304462 139066740 1308585554 1835557712 1054639092 1462726223 1528486125 1118264477) = (word 1850691581 496055806 1502806242 1444114900 1999336502 1519602359 978580650 1965249232) := by
  ext <;> norm_num [word,wideU,qm31R]
  · exact (ZMod.intCast_eq_intCast_iff' (-4641560460454030006) 1850691581 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (24236897834534416803) 496055806 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (2038172270546971423) 1502806242 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (13456191518479447049) 1444114900 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (968784294544135129) 1999336502 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (17367615415702189644) 1519602359 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (2339877319946150045) 978580650 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (12767339180200422432) 1965249232 2147483647).mpr (by norm_num)
theorem First07Slot2Cell19 : (word 1429650210 0 0 0 0 0 0 0) + (word 1381464199 858939652 1639812975 913586602 2050049177 1560322727 730557783 450446329) * (word 1850691581 496055806 1502806242 1444114900 1999336502 1519602359 978580650 1965249232) = (word 932805665 527690513 1302197285 1993845764 1451471732 2049179701 1764983172 1441680778) := by
  ext <;> norm_num [word,wideU,qm31R]
  · exact (ZMod.intCast_eq_intCast_iff' (-7455261945910374754) 932805665 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (25750824454379359803) 527690513 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (2927746287121666220) 1302197285 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (15607611207201385627) 1993845764 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (-858526772644813169) 1451471732 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (19675059596768856902) 2049179701 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (3510225246576040701) 1764983172 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (14375297839887526678) 1441680778 2147483647).mpr (by norm_num)
theorem First07Slot2Cell18 : (word 2055696768 0 0 0 0 0 0 0) + (word 1381464199 858939652 1639812975 913586602 2050049177 1560322727 730557783 450446329) * (word 932805665 527690513 1302197285 1993845764 1451471732 2049179701 1764983172 1441680778) = (word 364943162 1541368837 795917668 1000485946 643673860 67888896 2033435647 1533290336) := by
  ext <;> norm_num [word,wideU,qm31R]
  · exact (ZMod.intCast_eq_intCast_iff' (-7844209479486206680) 364943162 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (27989208641334157841) 1541368837 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (343871817693618739) 795917668 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (16392676408736168840) 1000485946 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (-1425072992921358415) 643673860 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (20284699022855795304) 67888896 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (1710281134127676605) 2033435647 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (15118978187213756992) 1533290336 2147483647).mpr (by norm_num)
theorem First07Slot2Cell17 : (word 711382975 0 0 0 0 0 0 0) + (word 1381464199 858939652 1639812975 913586602 2050049177 1560322727 730557783 450446329) * (word 364943162 1541368837 795917668 1000485946 643673860 67888896 2033435647 1533290336) = (word 1202272335 260755776 1653460464 1716317759 1658766116 1174806974 522595728 1071609824) := by
  ext <;> norm_num [word,wideU,qm31R]
  · exact (ZMod.intCast_eq_intCast_iff' (-4629207138732493044) 1202272335 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (23096658116665356508) 260755776 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (197717465970569207) 1653460464 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (10937357947176113160) 1716317759 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (-2158522855895597735) 1658766116 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (17363353255171069478) 1174806974 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (2128494574913605756) 522595728 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (9147541244287272775) 1071609824 2147483647).mpr (by norm_num)
theorem First07Slot2Cell16 : (word 1386540266 0 0 0 0 0 0 0) + (word 1381464199 858939652 1639812975 913586602 2050049177 1560322727 730557783 450446329) * (word 1202272335 260755776 1653460464 1716317759 1658766116 1174806974 522595728 1071609824) = (word 1341764869 773704693 40106353 1191516459 514092301 1803000506 1293646120 683551929) := by
  ext <;> norm_num [word,wideU,qm31R]
  · exact (ZMod.intCast_eq_intCast_iff' (-5055241458634105940) 1341764869 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (20503671495037711042) 773704693 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (2890629043213357527) 40106353 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (12249479549561556905) 1191516459 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (-267468175039207724) 514092301 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (14237700316648351926) 1803000506 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (2920815994459509712) 1293646120 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (12201683089274175608) 683551929 2147483647).mpr (by norm_num)
theorem First07Slot2Cell15 : (word 1048483554 0 0 0 0 0 0 0) + (word 1381464199 858939652 1639812975 913586602 2050049177 1560322727 730557783 450446329) * (word 1341764869 773704693 40106353 1191516459 514092301 1803000506 1293646120 683551929) = (word 270202432 1062208290 2040236693 2036277695 1439811051 1228738906 2141984620 1659362290) := by
  ext <;> norm_num [word,wideU,qm31R]
  · exact (ZMod.intCast_eq_intCast_iff' (-5517839495598075436) 270202432 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (16265634213999000280) 1062208290 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (-1041718968369977766) 2040236693 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (11474789713255192792) 2036277695 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (-507426832893132300) 1439811051 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (13984098337202770598) 1228738906 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (-749391820517484747) 2141984620 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (9156593163325037057) 1659362290 2147483647).mpr (by norm_num)
theorem First07Slot2Cell14 : (word 1877050735 0 0 0 0 0 0 0) + (word 1381464199 858939652 1639812975 913586602 2050049177 1560322727 730557783 450446329) * (word 270202432 1062208290 2040236693 2036277695 1439811051 1228738906 2141984620 1659362290) = (word 341931305 704726340 418953535 286153351 1392148828 1722946728 1614615707 1970564685) := by
  ext <;> norm_num [word,wideU,qm31R]
  · exact (ZMod.intCast_eq_intCast_iff' (-6460913407327141327) 341931305 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (32471661135305391544) 704726340 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (1034261327058819802) 418953535 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (16491314448654697544) 286153351 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (-2114872523732708333) 1392148828 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (22272247658669424168) 1722946728 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (3496510292721983855) 1614615707 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (15718092527782374026) 1970564685 2147483647).mpr (by norm_num)
theorem First07Slot2Cell13 : (word 1174753529 0 0 0 0 0 0 0) + (word 1381464199 858939652 1639812975 913586602 2050049177 1560322727 730557783 450446329) * (word 341931305 704726340 418953535 286153351 1392148828 1722946728 1614615707 1970564685) = (word 907876487 610332335 428304821 675010555 2065025595 1229979829 1432958834 78718060) := by
  ext <;> norm_num [word,wideU,qm31R]
  · exact (ZMod.intCast_eq_intCast_iff' (-7626107526470706863) 907876487 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (20762836768503896729) 610332335 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (-1167559879608537918) 428304821 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (12553251259920916723) 675010555 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (-3010425825798117654) 2065025595 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (16787200132371170698) 1229979829 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (1591483270183062590) 1432958834 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (10115477112294890172) 78718060 2147483647).mpr (by norm_num)
theorem First07Slot2Cell12 : (word 539421495 0 0 0 0 0 0 0) + (word 1381464199 858939652 1639812975 913586602 2050049177 1560322727 730557783 450446329) * (word 907876487 610332335 428304821 675010555 2065025595 1229979829 1432958834 78718060) = (word 1718773035 1083743050 2067386378 803991855 1587542652 1205516763 1786626250 996748240) := by
  ext <;> norm_num [word,wideU,qm31R]
  · exact (ZMod.intCast_eq_intCast_iff' (2715867594498309835) 1718773035 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (16926400264889126030) 1083743050 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (4577111982602156504) 2067386378 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (11291630333554070848) 803991855 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (5154307313151011865) 1587542652 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (12675966073838146017) 1205516763 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (4387675846307311851) 1786626250 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (8150019190211988803) 996748240 2147483647).mpr (by norm_num)
theorem First07Slot2Cell11 : (word 1594366995 0 0 0 0 0 0 0) + (word 1381464199 858939652 1639812975 913586602 2050049177 1560322727 730557783 450446329) * (word 1718773035 1083743050 2067386378 803991855 1587542652 1205516763 1786626250 996748240) = (word 957515851 1635714675 329327142 1474005536 1631025176 8677004 2057954000 1042867729) := by
  ext <;> norm_num [word,wideU,qm31R]
  · exact (ZMod.intCast_eq_intCast_iff' (2569131103436915210) 957515851 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (27621342412069770565) 1635714675 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (5546901113219581900) 329327142 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (15104452526161785606) 1474005536 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (4539534106424779688) 1631025176 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (20670511083651044839) 8677004 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (6865194609482251920) 2057954000 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (12778720580614135995) 1042867729 2147483647).mpr (by norm_num)
theorem First07Slot2Cell10 : (word 275406382 0 0 0 0 0 0 0) + (word 1381464199 858939652 1639812975 913586602 2050049177 1560322727 730557783 450446329) * (word 957515851 1635714675 329327142 1474005536 1631025176 8677004 2057954000 1042867729) = (word 362211581 459563103 941317286 1281009481 1010941081 789634539 459812403 593186324) := by
  ext <;> norm_num [word,wideU,qm31R]
  · exact (ZMod.intCast_eq_intCast_iff' (-2944700458396924948) 362211581 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (23670865404786688770) 459563103 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (2973318434518247916) 941317286 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (12850356046143644108) 1281009481 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (838127632523361105) 1010941081 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (17889645552569109046) 789634539 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (2951809867041099604) 459812403 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (9874588183441187533) 593186324 2147483647).mpr (by norm_num)
theorem First07Slot2Cell9 : (word 1217122210 0 0 0 0 0 0 0) + (word 1381464199 858939652 1639812975 913586602 2050049177 1560322727 730557783 450446329) * (word 362211581 459563103 941317286 1281009481 1010941081 789634539 459812403 593186324) = (word 1145043738 46227331 650215752 2020338041 896233553 1962302733 1142528423 825096336) := by
  ext <;> norm_num [word,wideU,qm31R]
  · exact (ZMod.intCast_eq_intCast_iff' (-4274290639549324163) 1145043738 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (13571910022019884796) 46227331 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (711553223726570882) 650215752 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (8208572963538501179) 2020338041 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (-1363362314178087444) 896233553 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (9294537954661544703) 1962302733 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (1050624382225905417) 1142528423 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (8026637430509881376) 825096336 2147483647).mpr (by norm_num)
theorem First07Slot2Cell8 : (word 1216040505 0 0 0 0 0 0 0) + (word 1381464199 858939652 1639812975 913586602 2050049177 1560322727 730557783 450446329) * (word 1145043738 46227331 650215752 2020338041 896233553 1962302733 1142528423 825096336) = (word 132354336 256448502 528075421 1615574559 1703556626 1439082526 1791147715 1591865233) := by
  ext <;> norm_num [word,wideU,qm31R]
  · exact (ZMod.intCast_eq_intCast_iff' (-7584076897850250075) 132354336 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (19530497977329422100) 256448502 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (-417561908115095731) 528075421 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (12590530228353670411) 1615574559 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (-968377359870004677) 1703556626 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (14378096509293175530) 1439082526 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (-457131335304946734) 1791147715 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (11863691701985564177) 1591865233 2147483647).mpr (by norm_num)
theorem First07Slot2Cell7 : (word 1582721178 0 0 0 0 0 0 0) + (word 1381464199 858939652 1639812975 913586602 2050049177 1560322727 730557783 450446329) * (word 132354336 256448502 528075421 1615574559 1703556626 1439082526 1791147715 1591865233) = (word 514530993 2019043665 880273364 1099138027 952940722 1612919844 993254146 1705818500) := by
  ext <;> norm_num [word,wideU,qm31R]
  · exact (ZMod.intCast_eq_intCast_iff' (-8697153700041319137) 514530993 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (23659465014812183845) 2019043665 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (-215264973223267191) 880273364 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (13366194079818776195) 1099138027 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (-2394561116479743489) 952940722 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (16654181379296469165) 1612919844 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (1128817102784766121) 993254146 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (12036709681387192869) 1705818500 2147483647).mpr (by norm_num)
theorem First07Slot2Cell6 : (word 147422824 0 0 0 0 0 0 0) + (word 1381464199 858939652 1639812975 913586602 2050049177 1560322727 730557783 450446329) * (word 514530993 2019043665 880273364 1099138027 952940722 1612919844 993254146 1705818500) = (word 1190861023 1783301026 1578344056 1446857309 713356832 1508568187 1932404997 85052382) := by
  ext <;> norm_num [word,wideU,qm31R]
  · exact (ZMod.intCast_eq_intCast_iff' (-10717280255301520358) 1190861023 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (21536701178538593379) 1783301026 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (-3071070820310654015) 1578344056 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (14193367412627954030) 1446857309 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (-6631987977967365635) 713356832 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (18015302245324980373) 1508568187 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (-447930048488610551) 1932404997 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (12058747526319128035) 85052382 2147483647).mpr (by norm_num)
theorem First07Slot2Cell5 : (word 1572059746 0 0 0 0 0 0 0) + (word 1381464199 858939652 1639812975 913586602 2050049177 1560322727 730557783 450446329) * (word 1190861023 1783301026 1578344056 1446857309 713356832 1508568187 1932404997 85052382) = (word 1764262439 864955204 1492446888 1626409594 388929991 1657228338 1804446385 165047601) := by
  ext <;> norm_num [word,wideU,qm31R]
  · exact (ZMod.intCast_eq_intCast_iff' (1559482545096079342) 1764262439 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (25278222514431039578) 864955204 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (2184079022547672591) 1492446888 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (14811007362069594373) 1626409594 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (2860485045389992394) 388929991 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (19148888708729160328) 1657228338 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (3432887542226454689) 1804446385 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (12170877184583869581) 165047601 2147483647).mpr (by norm_num)
theorem First07Slot2Cell4 : (word 1699963546 0 0 0 0 0 0 0) + (word 1381464199 858939652 1639812975 913586602 2050049177 1560322727 730557783 450446329) * (word 1764262439 864955204 1492446888 1626409594 388929991 1657228338 1804446385 165047601) = (word 1828709822 453499172 1538158474 1786219167 699529632 1666958334 1160751438 1479920035) := by
  ext <;> norm_num [word,wideU,qm31R]
  · exact (ZMod.intCast_eq_intCast_iff' (1005641433800401570) 1828709822 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (23791596256810132387) 453499172 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (2533569245122156526) 1538158474 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (13673849008751181865) 1786219167 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (3933186129905779131) 699529632 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (17874603566518047104) 1666958334 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (2895908411689336471) 1160751438 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (11940307405080677628) 1479920035 2147483647).mpr (by norm_num)
theorem First07Slot2Cell3 : (word 1284886348 0 0 0 0 0 0 0) + (word 1381464199 858939652 1639812975 913586602 2050049177 1560322727 730557783 450446329) * (word 1828709822 453499172 1538158474 1786219167 699529632 1666958334 1160751438 1479920035) = (word 650928067 1831911851 1366405142 1235668567 552984652 1498769198 2062234135 731935265) := by
  ext <;> norm_num [word,wideU,qm31R]
  · exact (ZMod.intCast_eq_intCast_iff' (-7133418159699502128) 650928067 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (24342830749602974327) 1831911851 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (766884469900092765) 1366405142 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (14101378395619359860) 1235668567 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (-1168138795977932700) 552984652 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (18527334409868723763) 1498769198 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (1454484830724847001) 2062234135 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (13630956520098933926) 731935265 2147483647).mpr (by norm_num)
theorem First07Slot2Cell2 : (word 1529263832 0 0 0 0 0 0 0) + (word 1381464199 858939652 1639812975 913586602 2050049177 1560322727 730557783 450446329) * (word 650928067 1831911851 1366405142 1235668567 552984652 1498769198 2062234135 731935265) = (word 1578781428 1934603451 2113878178 1698560493 1374888028 1438357620 1753488739 1807801981) := by
  ext <;> norm_num [word,wideU,qm31R]
  · exact (ZMod.intCast_eq_intCast_iff' (-2158630262370187128) 1578781428 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (25689838050515250565) 1934603451 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (-94732199556786815) 2113878178 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (14518925753376230866) 1698560493 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (-340593666703282014) 1374888028 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (19676243033593707228) 1438357620 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (2281268940056475996) 1753488739 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (12042117526348659278) 1807801981 2147483647).mpr (by norm_num)
theorem First07Slot2Cell1 : (word 1462730708 0 0 0 0 0 0 0) + (word 1381464199 858939652 1639812975 913586602 2050049177 1560322727 730557783 450446329) * (word 1578781428 1934603451 2113878178 1698560493 1374888028 1438357620 1753488739 1807801981) = (word 1536375950 65854886 277370479 1806152940 586321001 1066432371 1282996775 500365870) := by
  ext <;> norm_num [word,wideU,qm31R]
  · exact (ZMod.intCast_eq_intCast_iff' (-6219220574851205917) 1536375950 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (32731242461777847915) 65854886 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (1679908315521867522) 277370479 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (18558728415629542036) 1806152940 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (-1871616720299020443) 586321001 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (25119448324076473627) 1066432371 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (3775291804785568349) 1282996775 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (16523232103177280015) 500365870 2147483647).mpr (by norm_num)
theorem First07Slot2Cell0 : (word 549511806 0 0 0 0 0 0 0) + (word 1381464199 858939652 1639812975 913586602 2050049177 1560322727 730557783 450446329) * (word 1536375950 65854886 277370479 1806152940 586321001 1066432371 1282996775 500365870) = (word 1220211335 1744220304 389607751 96959876 1974504131 101017472 1679783860 698906538) := by
  ext <;> norm_num [word,wideU,qm31R]
  · exact (ZMod.intCast_eq_intCast_iff' (-4015724956163742803) 1220211335 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (16584864556525036458) 1744220304 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (1309377557285650784) 389607751 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (9944921141422363477) 96959876 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (1575411896099967288) 1974504131 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (12419057392100225457) 101017472 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (172997442433859377) 1679783860 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (8953314505675724658) 698906538 2147483647).mpr (by norm_num)
def First07Slot2Tail29 : List WideExact := []
theorem First07Slot2Horner29 : horner PinnedGamma First07Slot2Tail29 = (word 0 0 0 0 0 0 0 0) := by rfl
def First07Slot2Tail28 : List WideExact := (word 1892089872 397226743 1972519222 769009899 0 0 0 0) :: First07Slot2Tail29
theorem First07Slot2Horner28 : horner PinnedGamma First07Slot2Tail28 = (word 1892089872 397226743 1972519222 769009899 0 0 0 0) := by
  rw [First07Slot2Tail28]
  exact horner_step _ _ _ _ _ First07Slot2Horner29 First07Slot2Cell28
def First07Slot2Tail27 : List WideExact := (word 485678923 2004970383 2138393975 1569796150 0 0 0 0) :: First07Slot2Tail28
theorem First07Slot2Horner27 : horner PinnedGamma First07Slot2Tail27 = (word 338698000 1411371313 217210499 1040044272 1073786613 2113775913 469282624 20496950) := by
  rw [First07Slot2Tail27]
  exact horner_step _ _ _ _ _ First07Slot2Horner28 First07Slot2Cell27
def First07Slot2Tail26 : List WideExact := (word 392013790 305962221 750893099 652882107 0 0 0 0) :: First07Slot2Tail27
theorem First07Slot2Horner26 : horner PinnedGamma First07Slot2Tail26 = (word 203724494 428806131 814610200 605671474 1673048974 2029420666 332644336 1529416322) := by
  rw [First07Slot2Tail26]
  exact horner_step _ _ _ _ _ First07Slot2Horner27 First07Slot2Cell26
def First07Slot2Tail25 : List WideExact := (word 14503688 0 0 0 0 0 0 0) :: First07Slot2Tail26
theorem First07Slot2Horner25 : horner PinnedGamma First07Slot2Tail25 = (word 1245776403 1812888512 11411994 165021093 1934879909 1797863757 794779216 1744810284) := by
  rw [First07Slot2Tail25]
  exact horner_step _ _ _ _ _ First07Slot2Horner26 First07Slot2Cell25
def First07Slot2Tail24 : List WideExact := (word 1537678930 0 0 0 0 0 0 0) :: First07Slot2Tail25
theorem First07Slot2Horner24 : horner PinnedGamma First07Slot2Tail24 = (word 2062075922 511348207 1067377248 1911295129 1654381565 1720857011 1043390731 748274039) := by
  rw [First07Slot2Tail24]
  exact horner_step _ _ _ _ _ First07Slot2Horner25 First07Slot2Cell24
def First07Slot2Tail23 : List WideExact := (word 260182856 0 0 0 0 0 0 0) :: First07Slot2Tail24
theorem First07Slot2Horner23 : horner PinnedGamma First07Slot2Tail23 = (word 1178680423 2086106510 1358952125 1370994859 358981738 2007601661 1910768805 357048250) := by
  rw [First07Slot2Tail23]
  exact horner_step _ _ _ _ _ First07Slot2Horner24 First07Slot2Cell23
def First07Slot2Tail22 : List WideExact := (word 908617965 0 0 0 0 0 0 0) :: First07Slot2Tail23
theorem First07Slot2Horner22 : horner PinnedGamma First07Slot2Tail22 = (word 1364904268 879411323 1255364903 1342040142 1271384536 1293001629 1723816334 260468488) := by
  rw [First07Slot2Tail22]
  exact horner_step _ _ _ _ _ First07Slot2Horner23 First07Slot2Cell22
def First07Slot2Tail21 : List WideExact := (word 567738346 0 0 0 0 0 0 0) :: First07Slot2Tail22
theorem First07Slot2Horner21 : horner PinnedGamma First07Slot2Tail21 = (word 1423304462 139066740 1308585554 1835557712 1054639092 1462726223 1528486125 1118264477) := by
  rw [First07Slot2Tail21]
  exact horner_step _ _ _ _ _ First07Slot2Horner22 First07Slot2Cell21
def First07Slot2Tail20 : List WideExact := (word 1481721343 0 0 0 0 0 0 0) :: First07Slot2Tail21
theorem First07Slot2Horner20 : horner PinnedGamma First07Slot2Tail20 = (word 1850691581 496055806 1502806242 1444114900 1999336502 1519602359 978580650 1965249232) := by
  rw [First07Slot2Tail20]
  exact horner_step _ _ _ _ _ First07Slot2Horner21 First07Slot2Cell20
def First07Slot2Tail19 : List WideExact := (word 1429650210 0 0 0 0 0 0 0) :: First07Slot2Tail20
theorem First07Slot2Horner19 : horner PinnedGamma First07Slot2Tail19 = (word 932805665 527690513 1302197285 1993845764 1451471732 2049179701 1764983172 1441680778) := by
  rw [First07Slot2Tail19]
  exact horner_step _ _ _ _ _ First07Slot2Horner20 First07Slot2Cell19
def First07Slot2Tail18 : List WideExact := (word 2055696768 0 0 0 0 0 0 0) :: First07Slot2Tail19
theorem First07Slot2Horner18 : horner PinnedGamma First07Slot2Tail18 = (word 364943162 1541368837 795917668 1000485946 643673860 67888896 2033435647 1533290336) := by
  rw [First07Slot2Tail18]
  exact horner_step _ _ _ _ _ First07Slot2Horner19 First07Slot2Cell18
def First07Slot2Tail17 : List WideExact := (word 711382975 0 0 0 0 0 0 0) :: First07Slot2Tail18
theorem First07Slot2Horner17 : horner PinnedGamma First07Slot2Tail17 = (word 1202272335 260755776 1653460464 1716317759 1658766116 1174806974 522595728 1071609824) := by
  rw [First07Slot2Tail17]
  exact horner_step _ _ _ _ _ First07Slot2Horner18 First07Slot2Cell17
def First07Slot2Tail16 : List WideExact := (word 1386540266 0 0 0 0 0 0 0) :: First07Slot2Tail17
theorem First07Slot2Horner16 : horner PinnedGamma First07Slot2Tail16 = (word 1341764869 773704693 40106353 1191516459 514092301 1803000506 1293646120 683551929) := by
  rw [First07Slot2Tail16]
  exact horner_step _ _ _ _ _ First07Slot2Horner17 First07Slot2Cell16
def First07Slot2Tail15 : List WideExact := (word 1048483554 0 0 0 0 0 0 0) :: First07Slot2Tail16
theorem First07Slot2Horner15 : horner PinnedGamma First07Slot2Tail15 = (word 270202432 1062208290 2040236693 2036277695 1439811051 1228738906 2141984620 1659362290) := by
  rw [First07Slot2Tail15]
  exact horner_step _ _ _ _ _ First07Slot2Horner16 First07Slot2Cell15
def First07Slot2Tail14 : List WideExact := (word 1877050735 0 0 0 0 0 0 0) :: First07Slot2Tail15
theorem First07Slot2Horner14 : horner PinnedGamma First07Slot2Tail14 = (word 341931305 704726340 418953535 286153351 1392148828 1722946728 1614615707 1970564685) := by
  rw [First07Slot2Tail14]
  exact horner_step _ _ _ _ _ First07Slot2Horner15 First07Slot2Cell14
def First07Slot2Tail13 : List WideExact := (word 1174753529 0 0 0 0 0 0 0) :: First07Slot2Tail14
theorem First07Slot2Horner13 : horner PinnedGamma First07Slot2Tail13 = (word 907876487 610332335 428304821 675010555 2065025595 1229979829 1432958834 78718060) := by
  rw [First07Slot2Tail13]
  exact horner_step _ _ _ _ _ First07Slot2Horner14 First07Slot2Cell13
def First07Slot2Tail12 : List WideExact := (word 539421495 0 0 0 0 0 0 0) :: First07Slot2Tail13
theorem First07Slot2Horner12 : horner PinnedGamma First07Slot2Tail12 = (word 1718773035 1083743050 2067386378 803991855 1587542652 1205516763 1786626250 996748240) := by
  rw [First07Slot2Tail12]
  exact horner_step _ _ _ _ _ First07Slot2Horner13 First07Slot2Cell12
def First07Slot2Tail11 : List WideExact := (word 1594366995 0 0 0 0 0 0 0) :: First07Slot2Tail12
theorem First07Slot2Horner11 : horner PinnedGamma First07Slot2Tail11 = (word 957515851 1635714675 329327142 1474005536 1631025176 8677004 2057954000 1042867729) := by
  rw [First07Slot2Tail11]
  exact horner_step _ _ _ _ _ First07Slot2Horner12 First07Slot2Cell11
def First07Slot2Tail10 : List WideExact := (word 275406382 0 0 0 0 0 0 0) :: First07Slot2Tail11
theorem First07Slot2Horner10 : horner PinnedGamma First07Slot2Tail10 = (word 362211581 459563103 941317286 1281009481 1010941081 789634539 459812403 593186324) := by
  rw [First07Slot2Tail10]
  exact horner_step _ _ _ _ _ First07Slot2Horner11 First07Slot2Cell10
def First07Slot2Tail9 : List WideExact := (word 1217122210 0 0 0 0 0 0 0) :: First07Slot2Tail10
theorem First07Slot2Horner9 : horner PinnedGamma First07Slot2Tail9 = (word 1145043738 46227331 650215752 2020338041 896233553 1962302733 1142528423 825096336) := by
  rw [First07Slot2Tail9]
  exact horner_step _ _ _ _ _ First07Slot2Horner10 First07Slot2Cell9
def First07Slot2Tail8 : List WideExact := (word 1216040505 0 0 0 0 0 0 0) :: First07Slot2Tail9
theorem First07Slot2Horner8 : horner PinnedGamma First07Slot2Tail8 = (word 132354336 256448502 528075421 1615574559 1703556626 1439082526 1791147715 1591865233) := by
  rw [First07Slot2Tail8]
  exact horner_step _ _ _ _ _ First07Slot2Horner9 First07Slot2Cell8
def First07Slot2Tail7 : List WideExact := (word 1582721178 0 0 0 0 0 0 0) :: First07Slot2Tail8
theorem First07Slot2Horner7 : horner PinnedGamma First07Slot2Tail7 = (word 514530993 2019043665 880273364 1099138027 952940722 1612919844 993254146 1705818500) := by
  rw [First07Slot2Tail7]
  exact horner_step _ _ _ _ _ First07Slot2Horner8 First07Slot2Cell7
def First07Slot2Tail6 : List WideExact := (word 147422824 0 0 0 0 0 0 0) :: First07Slot2Tail7
theorem First07Slot2Horner6 : horner PinnedGamma First07Slot2Tail6 = (word 1190861023 1783301026 1578344056 1446857309 713356832 1508568187 1932404997 85052382) := by
  rw [First07Slot2Tail6]
  exact horner_step _ _ _ _ _ First07Slot2Horner7 First07Slot2Cell6
def First07Slot2Tail5 : List WideExact := (word 1572059746 0 0 0 0 0 0 0) :: First07Slot2Tail6
theorem First07Slot2Horner5 : horner PinnedGamma First07Slot2Tail5 = (word 1764262439 864955204 1492446888 1626409594 388929991 1657228338 1804446385 165047601) := by
  rw [First07Slot2Tail5]
  exact horner_step _ _ _ _ _ First07Slot2Horner6 First07Slot2Cell5
def First07Slot2Tail4 : List WideExact := (word 1699963546 0 0 0 0 0 0 0) :: First07Slot2Tail5
theorem First07Slot2Horner4 : horner PinnedGamma First07Slot2Tail4 = (word 1828709822 453499172 1538158474 1786219167 699529632 1666958334 1160751438 1479920035) := by
  rw [First07Slot2Tail4]
  exact horner_step _ _ _ _ _ First07Slot2Horner5 First07Slot2Cell4
def First07Slot2Tail3 : List WideExact := (word 1284886348 0 0 0 0 0 0 0) :: First07Slot2Tail4
theorem First07Slot2Horner3 : horner PinnedGamma First07Slot2Tail3 = (word 650928067 1831911851 1366405142 1235668567 552984652 1498769198 2062234135 731935265) := by
  rw [First07Slot2Tail3]
  exact horner_step _ _ _ _ _ First07Slot2Horner4 First07Slot2Cell3
def First07Slot2Tail2 : List WideExact := (word 1529263832 0 0 0 0 0 0 0) :: First07Slot2Tail3
theorem First07Slot2Horner2 : horner PinnedGamma First07Slot2Tail2 = (word 1578781428 1934603451 2113878178 1698560493 1374888028 1438357620 1753488739 1807801981) := by
  rw [First07Slot2Tail2]
  exact horner_step _ _ _ _ _ First07Slot2Horner3 First07Slot2Cell2
def First07Slot2Tail1 : List WideExact := (word 1462730708 0 0 0 0 0 0 0) :: First07Slot2Tail2
theorem First07Slot2Horner1 : horner PinnedGamma First07Slot2Tail1 = (word 1536375950 65854886 277370479 1806152940 586321001 1066432371 1282996775 500365870) := by
  rw [First07Slot2Tail1]
  exact horner_step _ _ _ _ _ First07Slot2Horner2 First07Slot2Cell1
def First07Slot2Tail0 : List WideExact := (word 549511806 0 0 0 0 0 0 0) :: First07Slot2Tail1
theorem First07Slot2Horner0 : horner PinnedGamma First07Slot2Tail0 = (word 1220211335 1744220304 389607751 96959876 1974504131 101017472 1679783860 698906538) := by
  rw [First07Slot2Tail0]
  exact horner_step _ _ _ _ _ First07Slot2Horner1 First07Slot2Cell0
theorem First07Slot2Spine : List.ofFn First07Slot2 = First07Slot2Tail0 := by rfl
attribute [local irreducible] PinnedGamma word
theorem First07Slot2Actual : TwoFoldExtraction.batchedWord
    (LiteralTypedWords.word ExactBaseProjection.embed LiteralOpeningView.eK
      (words pinnedParsed pinnedQueries).c1 (words pinnedParsed pinnedQueries).c2) PinnedGamma
    (AspisR1.childIndex (⟨202807,by omega⟩ : Fin 262144) 2) = (word 1220211335 1744220304 389607751 96959876 1974504131 101017472 1679783860 698906538) := by
  rw [first_batched_horner,First07Word2,First07Slot2Spine,First07Slot2Horner0]
#print axioms First07Slot2Actual
end AspisRefine.PinnedArithmetic
