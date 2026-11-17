import AspisPinnedFirst04Inputs
set_option autoImplicit false
noncomputable section
namespace AspisRefine.PinnedArithmetic
open AspisWideTower AspisV8R15.ExactTowerBase
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
open AspisR1 OraclePortCompactDraft OraclePortSelectedDraft OraclePortStoredDecisionDraftC4
open AspisRefine.Pinned AspisRefine.PinnedCertificates
attribute [local irreducible] proofBytes words
theorem First04Slot0Cell28 : (word 2043359104 1813931073 2019501407 362330109 0 0 0 0) + (word 1381464199 858939652 1639812975 913586602 2050049177 1560322727 730557783 450446329) * (word 0 0 0 0 0 0 0 0) = (word 2043359104 1813931073 2019501407 362330109 0 0 0 0) := by
  exact horner_zero_cell _ _
theorem First04Slot0Cell27 : (word 1399490944 1792364153 530058607 863043463 0 0 0 0) + (word 1381464199 858939652 1639812975 913586602 2050049177 1560322727 730557783 450446329) * (word 2043359104 1813931073 2019501407 362330109 0 0 0 0) = (word 1932661392 1382656627 1778962556 1333549814 1243650614 885144452 1959116488 479179037) := by
  ext <;> norm_num [word,wideU,qm31R]
  · exact (ZMod.intCast_eq_intCast_iff' (4786796436846401169) 1932661392 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (12119873757695494273) 1382656627 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (4172192842476394986) 1778962556 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (7076469120158598301) 1333549814 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (2808593101074749727) 1243650614 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (10567859908587360849) 885144452 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (4250438597620830211) 1959116488 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (6139473554739567557) 479179037 2147483647).mpr (by norm_num)
theorem First04Slot0Cell26 : (word 293134387 323692840 715978701 1507716841 0 0 0 0) + (word 1381464199 858939652 1639812975 913586602 2050049177 1560322727 730557783 450446329) * (word 1932661392 1382656627 1778962556 1333549814 1243650614 885144452 1959116488 479179037) = (word 734365929 1512451160 154196987 442660147 964808833 838287783 753665588 88687549) := by
  ext <;> norm_num [word,wideU,qm31R]
  · exact (ZMod.intCast_eq_intCast_iff' (3378858495422844188) 734365929 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (27163543016310151018) 1512451160 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (5584856754781294776) 154196987 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (14838803579611278007) 442660147 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (5358795365435132036) 964808833 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (20317159033519548581) 838287783 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (5880862576978557821) 753665588 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (12322654609201138066) 88687549 2147483647).mpr (by norm_num)
theorem First04Slot0Cell25 : (word 1081801335 0 0 0 0 0 0 0) + (word 1381464199 858939652 1639812975 913586602 2050049177 1560322727 730557783 450446329) * (word 734365929 1512451160 154196987 442660147 964808833 838287783 753665588 88687549) = (word 1122039195 2032200876 1097903444 839289825 485628682 503281721 1975441325 1320240610) := by
  ext <;> norm_num [word,wideU,qm31R]
  · exact (ZMod.intCast_eq_intCast_iff' (-391421613435900576) 1122039195 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (10845613849057047552) 2032200876 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (942190285654983471) 1097903444 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (8438155124036196638) 839289825 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (667772583972260809) 485628682 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (9754958371957396046) 503281721 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (1261879721725568470) 1975441325 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (5609741074894269007) 1320240610 2147483647).mpr (by norm_num)
theorem First04Slot0Cell24 : (word 252815776 0 0 0 0 0 0 0) + (word 1381464199 858939652 1639812975 913586602 2050049177 1560322727 730557783 450446329) * (word 1122039195 2032200876 1097903444 839289825 485628682 503281721 1975441325 1320240610) = (word 1250347741 287562850 2084305507 105945383 1520472121 1249881845 1485344406 947823832) := by
  ext <;> norm_num [word,wideU,qm31R]
  · exact (ZMod.intCast_eq_intCast_iff' (-2647256929969066196) 1250347741 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (24431834784061537224) 287562850 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (832049352932583791) 2084305507 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (12806641925832306479) 105945383 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (-794990234768945398) 1520472121 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (19641234868808470744) 1249881845 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (2777053339705436157) 1485344406 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (10213329488314667705) 947823832 2147483647).mpr (by norm_num)
theorem First04Slot0Cell23 : (word 577676095 0 0 0 0 0 0 0) + (word 1381464199 858939652 1639812975 913586602 2050049177 1560322727 730557783 450446329) * (word 1250347741 287562850 2084305507 105945383 1520472121 1249881845 1485344406 947823832) = (word 1785125970 1042408588 1865303890 2119042197 1752287462 337617902 1219641876 856701779) := by
  ext <;> norm_num [word,wideU,qm31R]
  · exact (ZMod.intCast_eq_intCast_iff' (4413657202978844835) 1785125970 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (22779474621723835795) 1042408588 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (5697703489531652364) 1865303890 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (11866451266243776375) 2119042197 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (5303478229732838962) 1752287462 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (16472898683363960772) 337617902 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (7480780695956102466) 1219641876 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (10266539649050350716) 856701779 2147483647).mpr (by norm_num)
theorem First04Slot0Cell22 : (word 734016069 0 0 0 0 0 0 0) + (word 1381464199 858939652 1639812975 913586602 2050049177 1560322727 730557783 450446329) * (word 1785125970 1042408588 1865303890 2119042197 1752287462 337617902 1219641876 856701779) = (word 205609974 1792888550 1907512637 653158435 1876524240 1565446260 1363007813 2065267408) := by
  ext <;> norm_num [word,wideU,qm31R]
  · exact (ZMod.intCast_eq_intCast_iff' (-1474536482416979405) 205609974 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (26136301826877667023) 1792888550 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (5632133997717855533) 1907512637 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (14151681365516790190) 653158435 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (2507471581073167508) 1876524240 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (18334150977234327063) 1565446260 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (4866180537962565231) 1363007813 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (13205858081206974180) 2065267408 2147483647).mpr (by norm_num)
theorem First04Slot0Cell21 : (word 1527893675 0 0 0 0 0 0 0) + (word 1381464199 858939652 1639812975 913586602 2050049177 1560322727 730557783 450446329) * (word 205609974 1792888550 1907512637 653158435 1876524240 1565446260 1363007813 2065267408) = (word 473135215 712850154 221149276 755447927 747493957 1117366169 367635376 1969091968) := by
  ext <;> norm_num [word,wideU,qm31R]
  · exact (ZMod.intCast_eq_intCast_iff' (-6881717303181507765) 473135215 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (27748754093392165180) 712850154 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (185873922573844906) 221149276 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (16116804828779409216) 755447927 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (-4201301720939502186) 747493957 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (21154929324032186191) 1117366169 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (3989951157520522447) 367635376 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (14023008108811812438) 1969091968 2147483647).mpr (by norm_num)
theorem First04Slot0Cell20 : (word 1789875616 0 0 0 0 0 0 0) + (word 1381464199 858939652 1639812975 913586602 2050049177 1560322727 730557783 450446329) * (word 473135215 712850154 221149276 755447927 747493957 1117366169 367635376 1969091968) = (word 1047769785 1486267422 1125137541 1186915423 605011243 918065842 393934934 1567321318) := by
  ext <;> norm_num [word,wideU,qm31R]
  · exact (ZMod.intCast_eq_intCast_iff' (-12369875814957124668) 1047769785 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (13196081579720628108) 1486267422 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (-3270742108652682813) 1125137541 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (8881636050397237889) 1186915423 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (-7035381762426068467) 605011243 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (11443112966839098741) 918065842 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (-1679340331195734373) 393934934 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (8178848557448115721) 1567321318 2147483647).mpr (by norm_num)
theorem First04Slot0Cell19 : (word 1894668920 0 0 0 0 0 0 0) + (word 1381464199 858939652 1639812975 913586602 2050049177 1560322727 730557783 450446329) * (word 1047769785 1486267422 1125137541 1186915423 605011243 918065842 393934934 1567321318) = (word 79097060 1452244439 1811947663 464018973 1677859955 472337005 1617365888 1485452482) := by
  ext <;> norm_num [word,wideU,qm31R]
  · exact (ZMod.intCast_eq_intCast_iff' (-9272003498326591229) 79097060 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (17594789640407416298) 1452244439 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (-1455884337648447809) 1811947663 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (11053357131269769884) 464018973 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (-5424906617527966692) 1677859955 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (14579019476386259065) 472337005 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (-98065938634516376) 1617365888 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (10308332017911929355) 1485452482 2147483647).mpr (by norm_num)
theorem First04Slot0Cell18 : (word 550155024 0 0 0 0 0 0 0) + (word 1381464199 858939652 1639812975 913586602 2050049177 1560322727 730557783 450446329) * (word 79097060 1452244439 1811947663 464018973 1677859955 472337005 1617365888 1485452482) = (word 871512864 1311210680 1905729586 1419006959 416659817 2007911143 1779597793 1584449530) := by
  ext <;> norm_num [word,wideU,qm31R]
  · exact (ZMod.intCast_eq_intCast_iff' (-1107636160471992943) 871512864 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (24804390921160470644) 1311210680 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (2821406951974884057) 1905729586 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (12377321108868312060) 1419006959 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (-440658754127475964) 416659817 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (17741383282798505650) 2007911143 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (5672464060455664092) 1779597793 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (10623796130952129378) 1584449530 2147483647).mpr (by norm_num)
theorem First04Slot0Cell17 : (word 590256769 0 0 0 0 0 0 0) + (word 1381464199 858939652 1639812975 913586602 2050049177 1560322727 730557783 450446329) * (word 871512864 1311210680 1905729586 1419006959 416659817 2007911143 1779597793 1584449530) = (word 890042738 1193109442 1032572090 99207806 859012692 841666456 2040161281 311024739) := by
  ext <;> norm_num [word,wideU,qm31R]
  · exact (ZMod.intCast_eq_intCast_iff' (-6860561189375037041) 890042738 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (28459528920698735155) 1193109442 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (-1420112971027820755) 1032572090 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (15814677151270551634) 99207806 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (-3079984954781722028) 859012692 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (21641591640490380725) 841666456 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (1685138597458789057) 2040161281 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (14623753151877339226) 311024739 2147483647).mpr (by norm_num)
theorem First04Slot0Cell16 : (word 1966314189 0 0 0 0 0 0 0) + (word 1381464199 858939652 1639812975 913586602 2050049177 1560322727 730557783 450446329) * (word 890042738 1193109442 1032572090 99207806 859012692 841666456 2040161281 311024739) = (word 1634191083 1099308090 1373196399 1423926005 1104156948 1346470274 1952403954 638220493) := by
  ext <;> norm_num [word,wideU,qm31R]
  · exact (ZMod.intCast_eq_intCast_iff' (5372285813277811699) 1634191083 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (19818440780359638640) 1099308090 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (3712996446044873534) 1373196399 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (10502136416922843160) 1423926005 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (5057269815219194079) 1104156948 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (15329223284961628871) 1346470274 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (5265766499388738683) 1952403954 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (7434081477332313437) 638220493 2147483647).mpr (by norm_num)
theorem First04Slot0Cell15 : (word 66694232 0 0 0 0 0 0 0) + (word 1381464199 858939652 1639812975 913586602 2050049177 1560322727 730557783 450446329) * (word 1634191083 1099308090 1373196399 1423926005 1104156948 1346470274 1952403954 638220493) = (word 1009382077 526085479 1485907330 1029063923 867134928 41365864 269070133 1632902045) := by
  ext <;> norm_num [word,wideU,qm31R]
  · exact (ZMod.intCast_eq_intCast_iff' (203504738334143943) 1009382077 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (25930679102474477278) 526085479 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (3444067137763251169) 1485907330 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (14755681950727985108) 1029063923 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (3475258871113202368) 867134928 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (19570438198683688367) 41365864 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (4021504725205331129) 269070133 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (12376349694854486696) 1632902045 2147483647).mpr (by norm_num)
theorem First04Slot0Cell14 : (word 330505515 0 0 0 0 0 0 0) + (word 1381464199 858939652 1639812975 913586602 2050049177 1560322727 730557783 450446329) * (word 1009382077 526085479 1485907330 1029063923 867134928 41365864 269070133 1632902045) = (word 959454952 1233885791 1430465963 994018677 689602246 218861291 1966639282 1171229277) := by
  ext <;> norm_num [word,wideU,qm31R]
  · exact (ZMod.intCast_eq_intCast_iff' (-6060445495813853939) 959454952 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (16175171628749559953) 1233885791 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (1664464445361910395) 1430465963 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (8009870271352535118) 994018677 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (-2790919418248352864) 689602246 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (11716025272583860502) 218861291 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (2294244180346204888) 1966639282 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (8614080772891529398) 1171229277 2147483647).mpr (by norm_num)
theorem First04Slot0Cell13 : (word 2110979486 0 0 0 0 0 0 0) + (word 1381464199 858939652 1639812975 913586602 2050049177 1560322727 730557783 450446329) * (word 959454952 1233885791 1430465963 994018677 689602246 218861291 1966639282 1171229277) = (word 1153380534 921130592 1080338534 1426835792 365109870 1599073160 1788962429 2127922371) := by
  ext <;> norm_num [word,wideU,qm31R]
  · exact (ZMod.intCast_eq_intCast_iff' (-517439016122199859) 1153380534 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (24329774984421303160) 921130592 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (2717444184011705913) 1080338534 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (11418650661149828288) 1426835792 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (1222887908928781896) 365109870 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (17849105857454171418) 1599073160 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (4168370055306762631) 1788962429 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (9899522284741275295) 2127922371 2147483647).mpr (by norm_num)
theorem First04Slot0Cell12 : (word 794195781 0 0 0 0 0 0 0) + (word 1381464199 858939652 1639812975 913586602 2050049177 1560322727 730557783 450446329) * (word 1153380534 921130592 1080338534 1426835792 365109870 1599073160 1788962429 2127922371) = (word 1514707105 1793712780 1187753116 829910665 523307947 45484673 372103101 243272293) := by
  ext <;> norm_num [word,wideU,qm31R]
  · exact (ZMod.intCast_eq_intCast_iff' (-10287615066222985361) 1514707105 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (26251078112629277084) 1793712780 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (-2093448636516629120) 1187753116 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (14380360134689084370) 829910665 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (-4322564223572199887) 523307947 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (20652312433237330179) 45484673 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (197564776454426497) 372103101 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (13235235200409405901) 243272293 2147483647).mpr (by norm_num)
theorem First04Slot0Cell11 : (word 1292821213 0 0 0 0 0 0 0) + (word 1381464199 858939652 1639812975 913586602 2050049177 1560322727 730557783 450446329) * (word 1514707105 1793712780 1187753116 829910665 523307947 45484673 372103101 243272293) = (word 469421260 941009746 1472130713 585535634 502293514 199724578 779815643 1012291879) := by
  ext <;> norm_num [word,wideU,qm31R]
  · exact (ZMod.intCast_eq_intCast_iff' (626661311636707971) 469421260 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (13302126396133433434) 941009746 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (2754142354205938391) 1472130713 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (8254580417681309249) 585535634 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (873772158293106110) 502293514 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (11195150371648256570) 199724578 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (2560297420687345914) 779815643 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (6755700501097231750) 1012291879 2147483647).mpr (by norm_num)
theorem First04Slot0Cell10 : (word 1942128800 0 0 0 0 0 0 0) + (word 1381464199 858939652 1639812975 913586602 2050049177 1560322727 730557783 450446329) * (word 469421260 941009746 1472130713 585535634 502293514 199724578 779815643 1012291879) = (word 674017299 2092580455 1282577145 1342438196 1854869383 163617865 498896152 1347234767) := by
  ext <;> norm_num [word,wideU,qm31R]
  · exact (ZMod.intCast_eq_intCast_iff' (-1778590243326634782) 674017299 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (15816938255975719759) 2092580455 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (1295548534438569451) 1282577145 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (7533812950770451782) 1342438196 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (-1115555679746814082) 1854869383 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (11461140713344093892) 163617865 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (2872372250101882472) 498896152 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (7250946076227410362) 1347234767 2147483647).mpr (by norm_num)
theorem First04Slot0Cell9 : (word 1515884717 0 0 0 0 0 0 0) + (word 1381464199 858939652 1639812975 913586602 2050049177 1560322727 730557783 450446329) * (word 674017299 2092580455 1282577145 1342438196 1854869383 163617865 498896152 1347234767) = (word 2093872205 188717920 1034272824 1996628217 515883199 2069095575 1895922383 756366471) := by
  ext <;> norm_num [word,wideU,qm31R]
  · exact (ZMod.intCast_eq_intCast_iff' (-6577186541115036433) 2093872205 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (20285508690883536385) 188717920 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (1665818873639298391) 1034272824 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (12408553033571110524) 1996628217 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (-3845730971710304093) 515883199 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (15527329004307322280) 2069095575 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (2508696396243148454) 1895922383 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (10838222943507646421) 756366471 2147483647).mpr (by norm_num)
theorem First04Slot0Cell8 : (word 756521391 0 0 0 0 0 0 0) + (word 1381464199 858939652 1639812975 913586602 2050049177 1560322727 730557783 450446329) * (word 2093872205 188717920 1034272824 1996628217 515883199 2069095575 1895922383 756366471) = (word 2043698357 934705547 1930541064 732265795 622452684 827471690 746711307 1283853216) := by
  ext <;> norm_num [word,wideU,qm31R]
  · exact (ZMod.intCast_eq_intCast_iff' (-3694602250906495217) 2043698357 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (25026173357432295776) 934705547 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (1486281472050531785) 1930541064 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (14773275719162858819) 732265795 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (2584948666634253712) 622452684 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (19023516503758602326) 827471690 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (1374742819508962924) 746711307 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (13325641681713343130) 1283853216 2147483647).mpr (by norm_num)
theorem First04Slot0Cell7 : (word 2091370167 0 0 0 0 0 0 0) + (word 1381464199 858939652 1639812975 913586602 2050049177 1560322727 730557783 450446329) * (word 2043698357 934705547 1930541064 732265795 622452684 827471690 746711307 1283853216) = (word 1004026270 4760692 685976051 1429588007 534711951 639643325 2074017038 1031244325) := by
  ext <;> norm_num [word,wideU,qm31R]
  · exact (ZMod.intCast_eq_intCast_iff' (-1413397839084321456) 1004026270 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (20445920816425313056) 4760692 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (3180420835909102118) 685976051 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (11253013138630529149) 1429588007 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (952517768025932501) 534711951 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (16298938727856423396) 639643325 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (4080679656810611712) 2074017038 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (10457421273661642663) 1031244325 2147483647).mpr (by norm_num)
theorem First04Slot0Cell6 : (word 1634332986 0 0 0 0 0 0 0) + (word 1381464199 858939652 1639812975 913586602 2050049177 1560322727 730557783 450446329) * (word 1004026270 4760692 685976051 1429588007 534711951 639643325 2074017038 1031244325) = (word 1107648118 950687019 701319438 1279653315 329984945 480733418 985117693 639408134) := by
  ext <;> norm_num [word,wideU,qm31R]
  · exact (ZMod.intCast_eq_intCast_iff' (-2518219368670010160) 1107648118 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (21491767509049025482) 950687019 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (1873644517380078984) 701319438 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (10060734682284696570) 1279653315 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (1933034420659561104) 329984945 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (15113823918318238553) 480733418 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (2178882418704764917) 985117693 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (9200291334227793810) 639408134 2147483647).mpr (by norm_num)
theorem First04Slot0Cell5 : (word 652402268 0 0 0 0 0 0 0) + (word 1381464199 858939652 1639812975 913586602 2050049177 1560322727 730557783 450446329) * (word 1107648118 950687019 701319438 1279653315 329984945 480733418 985117693 639408134) = (word 1396925142 1802933468 1605240015 1413090806 2058551755 496091634 796518884 838862471) := by
  ext <;> norm_num [word,wideU,qm31R]
  · exact (ZMod.intCast_eq_intCast_iff' (-3318590940991495015) 1396925142 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (15465830385265622851) 1802933468 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (696355107102137920) 1605240015 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (8694878687858080194) 1413090806 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (-434584979389617339) 2058551755 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (11990525209670316963) 496091634 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (735648471428550942) 796518884 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (7730363527804779822) 838862471 2147483647).mpr (by norm_num)
theorem First04Slot0Cell4 : (word 518815311 0 0 0 0 0 0 0) + (word 1381464199 858939652 1639812975 913586602 2050049177 1560322727 730557783 450446329) * (word 1396925142 1802933468 1605240015 1413090806 2058551755 496091634 796518884 838862471) = (word 234687559 331328446 1247336689 1764264370 60940781 1666833611 412725178 374855933) := by
  ext <;> norm_num [word,wideU,qm31R]
  · exact (ZMod.intCast_eq_intCast_iff' (-1763270638741629213) 234687559 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (22708223926808873223) 331328446 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (4529905863109766701) 1247336689 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (13939935358012577532) 1764264370 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (761559458621861207) 60940781 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (17122599392278903277) 1666833611 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (4596600334914478188) 412725178 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (11885167926660474486) 374855933 2147483647).mpr (by norm_num)
theorem First04Slot0Cell3 : (word 1808195495 0 0 0 0 0 0 0) + (word 1381464199 858939652 1639812975 913586602 2050049177 1560322727 730557783 450446329) * (word 234687559 331328446 1247336689 1764264370 60940781 1666833611 412725178 374855933) = (word 1997809359 870745660 803889686 1712561070 1441473686 57512294 1415412812 1316089405) := by
  ext <;> norm_num [word,wideU,qm31R]
  · exact (ZMod.intCast_eq_intCast_iff' (-6673612847633725985) 1997809359 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (14028283959638069850) 870745660 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (-2380396172759261823) 803889686 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (8830753292070507779) 1712561070 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (-3324141634271144192) 1441473686 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (9536335443801265221) 57512294 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (-1348192038204934315) 1415412812 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (9572171363670790132) 1316089405 2147483647).mpr (by norm_num)
theorem First04Slot0Cell2 : (word 34793220 0 0 0 0 0 0 0) + (word 1381464199 858939652 1639812975 913586602 2050049177 1560322727 730557783 450446329) * (word 1997809359 870745660 803889686 1712561070 1441473686 57512294 1415412812 1316089405) = (word 1078096992 1247517384 1389681933 755554751 492742794 1130779962 789289186 806880006) := by
  ext <;> norm_num [word,wideU,qm31R]
  · exact (ZMod.intCast_eq_intCast_iff' (-3870647605428940964) 1078096992 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (22829020948020701073) 1247517384 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (4268824102201527102) 1389681933 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (12315740543600836657) 755554751 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (1483474582784569342) 492742794 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (17283363799275971995) 1130779962 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (3179261963642180879) 789289186 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (10746302706367000644) 806880006 2147483647).mpr (by norm_num)
theorem First04Slot0Cell1 : (word 588849843 0 0 0 0 0 0 0) + (word 1381464199 858939652 1639812975 913586602 2050049177 1560322727 730557783 450446329) * (word 1078096992 1247517384 1389681933 755554751 492742794 1130779962 789289186 806880006) = (word 60361882 1641927391 218442645 970949675 2130879703 48644956 1864343849 206001609) := by
  ext <;> norm_num [word,wideU,qm31R]
  · exact (ZMod.intCast_eq_intCast_iff' (-2427969655760171090) 60361882 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (17332298683597483831) 1641927391 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (626073014683084647) 218442645 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (10458222216282202309) 970949675 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (-785037003936978218) 2130879703 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (13901397271897892100) 48644956 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (2067933701311435692) 1864343849 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (9211343553804684662) 206001609 2147483647).mpr (by norm_num)
theorem First04Slot0Cell0 : (word 1747161453 0 0 0 0 0 0 0) + (word 1381464199 858939652 1639812975 913586602 2050049177 1560322727 730557783 450446329) * (word 60361882 1641927391 218442645 970949675 2130879703 48644956 1864343849 206001609) = (word 1873074730 1848839075 1492746644 1722848734 1272704405 1625656751 2077053539 1093065996) := by
  ext <;> norm_num [word,wideU,qm31R]
  · exact (ZMod.intCast_eq_intCast_iff' (1567742411556347733) 1873074730 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (19063493076805011385) 1848839075 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (3907382759618109886) 1492746644 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (10950929575680249089) 1722848734 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (2797382302311077073) 1272704405 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (13646463835415091344) 1625656751 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (4085705133619848203) 2077053539 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (7470502710245965766) 1093065996 2147483647).mpr (by norm_num)
def First04Slot0Tail29 : List WideExact := []
theorem First04Slot0Horner29 : horner PinnedGamma First04Slot0Tail29 = (word 0 0 0 0 0 0 0 0) := by rfl
def First04Slot0Tail28 : List WideExact := (word 2043359104 1813931073 2019501407 362330109 0 0 0 0) :: First04Slot0Tail29
theorem First04Slot0Horner28 : horner PinnedGamma First04Slot0Tail28 = (word 2043359104 1813931073 2019501407 362330109 0 0 0 0) := by
  rw [First04Slot0Tail28]
  exact horner_step _ _ _ _ _ First04Slot0Horner29 First04Slot0Cell28
def First04Slot0Tail27 : List WideExact := (word 1399490944 1792364153 530058607 863043463 0 0 0 0) :: First04Slot0Tail28
theorem First04Slot0Horner27 : horner PinnedGamma First04Slot0Tail27 = (word 1932661392 1382656627 1778962556 1333549814 1243650614 885144452 1959116488 479179037) := by
  rw [First04Slot0Tail27]
  exact horner_step _ _ _ _ _ First04Slot0Horner28 First04Slot0Cell27
def First04Slot0Tail26 : List WideExact := (word 293134387 323692840 715978701 1507716841 0 0 0 0) :: First04Slot0Tail27
theorem First04Slot0Horner26 : horner PinnedGamma First04Slot0Tail26 = (word 734365929 1512451160 154196987 442660147 964808833 838287783 753665588 88687549) := by
  rw [First04Slot0Tail26]
  exact horner_step _ _ _ _ _ First04Slot0Horner27 First04Slot0Cell26
def First04Slot0Tail25 : List WideExact := (word 1081801335 0 0 0 0 0 0 0) :: First04Slot0Tail26
theorem First04Slot0Horner25 : horner PinnedGamma First04Slot0Tail25 = (word 1122039195 2032200876 1097903444 839289825 485628682 503281721 1975441325 1320240610) := by
  rw [First04Slot0Tail25]
  exact horner_step _ _ _ _ _ First04Slot0Horner26 First04Slot0Cell25
def First04Slot0Tail24 : List WideExact := (word 252815776 0 0 0 0 0 0 0) :: First04Slot0Tail25
theorem First04Slot0Horner24 : horner PinnedGamma First04Slot0Tail24 = (word 1250347741 287562850 2084305507 105945383 1520472121 1249881845 1485344406 947823832) := by
  rw [First04Slot0Tail24]
  exact horner_step _ _ _ _ _ First04Slot0Horner25 First04Slot0Cell24
def First04Slot0Tail23 : List WideExact := (word 577676095 0 0 0 0 0 0 0) :: First04Slot0Tail24
theorem First04Slot0Horner23 : horner PinnedGamma First04Slot0Tail23 = (word 1785125970 1042408588 1865303890 2119042197 1752287462 337617902 1219641876 856701779) := by
  rw [First04Slot0Tail23]
  exact horner_step _ _ _ _ _ First04Slot0Horner24 First04Slot0Cell23
def First04Slot0Tail22 : List WideExact := (word 734016069 0 0 0 0 0 0 0) :: First04Slot0Tail23
theorem First04Slot0Horner22 : horner PinnedGamma First04Slot0Tail22 = (word 205609974 1792888550 1907512637 653158435 1876524240 1565446260 1363007813 2065267408) := by
  rw [First04Slot0Tail22]
  exact horner_step _ _ _ _ _ First04Slot0Horner23 First04Slot0Cell22
def First04Slot0Tail21 : List WideExact := (word 1527893675 0 0 0 0 0 0 0) :: First04Slot0Tail22
theorem First04Slot0Horner21 : horner PinnedGamma First04Slot0Tail21 = (word 473135215 712850154 221149276 755447927 747493957 1117366169 367635376 1969091968) := by
  rw [First04Slot0Tail21]
  exact horner_step _ _ _ _ _ First04Slot0Horner22 First04Slot0Cell21
def First04Slot0Tail20 : List WideExact := (word 1789875616 0 0 0 0 0 0 0) :: First04Slot0Tail21
theorem First04Slot0Horner20 : horner PinnedGamma First04Slot0Tail20 = (word 1047769785 1486267422 1125137541 1186915423 605011243 918065842 393934934 1567321318) := by
  rw [First04Slot0Tail20]
  exact horner_step _ _ _ _ _ First04Slot0Horner21 First04Slot0Cell20
def First04Slot0Tail19 : List WideExact := (word 1894668920 0 0 0 0 0 0 0) :: First04Slot0Tail20
theorem First04Slot0Horner19 : horner PinnedGamma First04Slot0Tail19 = (word 79097060 1452244439 1811947663 464018973 1677859955 472337005 1617365888 1485452482) := by
  rw [First04Slot0Tail19]
  exact horner_step _ _ _ _ _ First04Slot0Horner20 First04Slot0Cell19
def First04Slot0Tail18 : List WideExact := (word 550155024 0 0 0 0 0 0 0) :: First04Slot0Tail19
theorem First04Slot0Horner18 : horner PinnedGamma First04Slot0Tail18 = (word 871512864 1311210680 1905729586 1419006959 416659817 2007911143 1779597793 1584449530) := by
  rw [First04Slot0Tail18]
  exact horner_step _ _ _ _ _ First04Slot0Horner19 First04Slot0Cell18
def First04Slot0Tail17 : List WideExact := (word 590256769 0 0 0 0 0 0 0) :: First04Slot0Tail18
theorem First04Slot0Horner17 : horner PinnedGamma First04Slot0Tail17 = (word 890042738 1193109442 1032572090 99207806 859012692 841666456 2040161281 311024739) := by
  rw [First04Slot0Tail17]
  exact horner_step _ _ _ _ _ First04Slot0Horner18 First04Slot0Cell17
def First04Slot0Tail16 : List WideExact := (word 1966314189 0 0 0 0 0 0 0) :: First04Slot0Tail17
theorem First04Slot0Horner16 : horner PinnedGamma First04Slot0Tail16 = (word 1634191083 1099308090 1373196399 1423926005 1104156948 1346470274 1952403954 638220493) := by
  rw [First04Slot0Tail16]
  exact horner_step _ _ _ _ _ First04Slot0Horner17 First04Slot0Cell16
def First04Slot0Tail15 : List WideExact := (word 66694232 0 0 0 0 0 0 0) :: First04Slot0Tail16
theorem First04Slot0Horner15 : horner PinnedGamma First04Slot0Tail15 = (word 1009382077 526085479 1485907330 1029063923 867134928 41365864 269070133 1632902045) := by
  rw [First04Slot0Tail15]
  exact horner_step _ _ _ _ _ First04Slot0Horner16 First04Slot0Cell15
def First04Slot0Tail14 : List WideExact := (word 330505515 0 0 0 0 0 0 0) :: First04Slot0Tail15
theorem First04Slot0Horner14 : horner PinnedGamma First04Slot0Tail14 = (word 959454952 1233885791 1430465963 994018677 689602246 218861291 1966639282 1171229277) := by
  rw [First04Slot0Tail14]
  exact horner_step _ _ _ _ _ First04Slot0Horner15 First04Slot0Cell14
def First04Slot0Tail13 : List WideExact := (word 2110979486 0 0 0 0 0 0 0) :: First04Slot0Tail14
theorem First04Slot0Horner13 : horner PinnedGamma First04Slot0Tail13 = (word 1153380534 921130592 1080338534 1426835792 365109870 1599073160 1788962429 2127922371) := by
  rw [First04Slot0Tail13]
  exact horner_step _ _ _ _ _ First04Slot0Horner14 First04Slot0Cell13
def First04Slot0Tail12 : List WideExact := (word 794195781 0 0 0 0 0 0 0) :: First04Slot0Tail13
theorem First04Slot0Horner12 : horner PinnedGamma First04Slot0Tail12 = (word 1514707105 1793712780 1187753116 829910665 523307947 45484673 372103101 243272293) := by
  rw [First04Slot0Tail12]
  exact horner_step _ _ _ _ _ First04Slot0Horner13 First04Slot0Cell12
def First04Slot0Tail11 : List WideExact := (word 1292821213 0 0 0 0 0 0 0) :: First04Slot0Tail12
theorem First04Slot0Horner11 : horner PinnedGamma First04Slot0Tail11 = (word 469421260 941009746 1472130713 585535634 502293514 199724578 779815643 1012291879) := by
  rw [First04Slot0Tail11]
  exact horner_step _ _ _ _ _ First04Slot0Horner12 First04Slot0Cell11
def First04Slot0Tail10 : List WideExact := (word 1942128800 0 0 0 0 0 0 0) :: First04Slot0Tail11
theorem First04Slot0Horner10 : horner PinnedGamma First04Slot0Tail10 = (word 674017299 2092580455 1282577145 1342438196 1854869383 163617865 498896152 1347234767) := by
  rw [First04Slot0Tail10]
  exact horner_step _ _ _ _ _ First04Slot0Horner11 First04Slot0Cell10
def First04Slot0Tail9 : List WideExact := (word 1515884717 0 0 0 0 0 0 0) :: First04Slot0Tail10
theorem First04Slot0Horner9 : horner PinnedGamma First04Slot0Tail9 = (word 2093872205 188717920 1034272824 1996628217 515883199 2069095575 1895922383 756366471) := by
  rw [First04Slot0Tail9]
  exact horner_step _ _ _ _ _ First04Slot0Horner10 First04Slot0Cell9
def First04Slot0Tail8 : List WideExact := (word 756521391 0 0 0 0 0 0 0) :: First04Slot0Tail9
theorem First04Slot0Horner8 : horner PinnedGamma First04Slot0Tail8 = (word 2043698357 934705547 1930541064 732265795 622452684 827471690 746711307 1283853216) := by
  rw [First04Slot0Tail8]
  exact horner_step _ _ _ _ _ First04Slot0Horner9 First04Slot0Cell8
def First04Slot0Tail7 : List WideExact := (word 2091370167 0 0 0 0 0 0 0) :: First04Slot0Tail8
theorem First04Slot0Horner7 : horner PinnedGamma First04Slot0Tail7 = (word 1004026270 4760692 685976051 1429588007 534711951 639643325 2074017038 1031244325) := by
  rw [First04Slot0Tail7]
  exact horner_step _ _ _ _ _ First04Slot0Horner8 First04Slot0Cell7
def First04Slot0Tail6 : List WideExact := (word 1634332986 0 0 0 0 0 0 0) :: First04Slot0Tail7
theorem First04Slot0Horner6 : horner PinnedGamma First04Slot0Tail6 = (word 1107648118 950687019 701319438 1279653315 329984945 480733418 985117693 639408134) := by
  rw [First04Slot0Tail6]
  exact horner_step _ _ _ _ _ First04Slot0Horner7 First04Slot0Cell6
def First04Slot0Tail5 : List WideExact := (word 652402268 0 0 0 0 0 0 0) :: First04Slot0Tail6
theorem First04Slot0Horner5 : horner PinnedGamma First04Slot0Tail5 = (word 1396925142 1802933468 1605240015 1413090806 2058551755 496091634 796518884 838862471) := by
  rw [First04Slot0Tail5]
  exact horner_step _ _ _ _ _ First04Slot0Horner6 First04Slot0Cell5
def First04Slot0Tail4 : List WideExact := (word 518815311 0 0 0 0 0 0 0) :: First04Slot0Tail5
theorem First04Slot0Horner4 : horner PinnedGamma First04Slot0Tail4 = (word 234687559 331328446 1247336689 1764264370 60940781 1666833611 412725178 374855933) := by
  rw [First04Slot0Tail4]
  exact horner_step _ _ _ _ _ First04Slot0Horner5 First04Slot0Cell4
def First04Slot0Tail3 : List WideExact := (word 1808195495 0 0 0 0 0 0 0) :: First04Slot0Tail4
theorem First04Slot0Horner3 : horner PinnedGamma First04Slot0Tail3 = (word 1997809359 870745660 803889686 1712561070 1441473686 57512294 1415412812 1316089405) := by
  rw [First04Slot0Tail3]
  exact horner_step _ _ _ _ _ First04Slot0Horner4 First04Slot0Cell3
def First04Slot0Tail2 : List WideExact := (word 34793220 0 0 0 0 0 0 0) :: First04Slot0Tail3
theorem First04Slot0Horner2 : horner PinnedGamma First04Slot0Tail2 = (word 1078096992 1247517384 1389681933 755554751 492742794 1130779962 789289186 806880006) := by
  rw [First04Slot0Tail2]
  exact horner_step _ _ _ _ _ First04Slot0Horner3 First04Slot0Cell2
def First04Slot0Tail1 : List WideExact := (word 588849843 0 0 0 0 0 0 0) :: First04Slot0Tail2
theorem First04Slot0Horner1 : horner PinnedGamma First04Slot0Tail1 = (word 60361882 1641927391 218442645 970949675 2130879703 48644956 1864343849 206001609) := by
  rw [First04Slot0Tail1]
  exact horner_step _ _ _ _ _ First04Slot0Horner2 First04Slot0Cell1
def First04Slot0Tail0 : List WideExact := (word 1747161453 0 0 0 0 0 0 0) :: First04Slot0Tail1
theorem First04Slot0Horner0 : horner PinnedGamma First04Slot0Tail0 = (word 1873074730 1848839075 1492746644 1722848734 1272704405 1625656751 2077053539 1093065996) := by
  rw [First04Slot0Tail0]
  exact horner_step _ _ _ _ _ First04Slot0Horner1 First04Slot0Cell0
theorem First04Slot0Spine : List.ofFn First04Slot0 = First04Slot0Tail0 := by rfl
attribute [local irreducible] PinnedGamma word
theorem First04Slot0Actual : TwoFoldExtraction.batchedWord
    (LiteralTypedWords.word ExactBaseProjection.embed LiteralOpeningView.eK
      (words pinnedParsed pinnedQueries).c1 (words pinnedParsed pinnedQueries).c2) PinnedGamma
    (AspisR1.childIndex (⟨208154,by omega⟩ : Fin 262144) 0) = (word 1873074730 1848839075 1492746644 1722848734 1272704405 1625656751 2077053539 1093065996) := by
  rw [first_batched_horner,First04Word0,First04Slot0Spine,First04Slot0Horner0]
#print axioms First04Slot0Actual
end AspisRefine.PinnedArithmetic
