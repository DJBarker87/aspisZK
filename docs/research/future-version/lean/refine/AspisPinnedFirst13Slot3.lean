import AspisPinnedFirst13Inputs
set_option autoImplicit false
noncomputable section
namespace AspisRefine.PinnedArithmetic
open AspisWideTower AspisV8R15.ExactTowerBase
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
open AspisR1 OraclePortCompactDraft OraclePortSelectedDraft OraclePortStoredDecisionDraftC4
open AspisRefine.Pinned AspisRefine.PinnedCertificates
attribute [local irreducible] proofBytes words
theorem First13Slot3Cell28 : (word 322554582 275948279 716749372 422031400 0 0 0 0) + (word 1381464199 858939652 1639812975 913586602 2050049177 1560322727 730557783 450446329) * (word 0 0 0 0 0 0 0 0) = (word 322554582 275948279 716749372 422031400 0 0 0 0) := by
  exact horner_zero_cell _ _
theorem First13Slot3Cell27 : (word 444960609 853578295 1657682486 142673013 0 0 0 0) + (word 1381464199 858939652 1639812975 913586602 2050049177 1560322727 730557783 450446329) * (word 322554582 275948279 716749372 422031400 0 0 0 0) = (word 339673864 1305640083 1591392222 157377217 1165346625 1293766804 1631821196 173863675) := by
  ext <;> norm_num [word,wideU,qm31R]
  · exact (ZMod.intCast_eq_intCast_iff' (441254874869380375) 339673864 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (4141770654504284068) 1305640083 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (904490633052286206) 1591392222 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (1945850839115450546) 157377217 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (266557611440063945) 1165346625 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (2664872019315016349) 1293766804 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (922211146309232959) 1631821196 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (2330435149225670179) 173863675 2147483647).mpr (by norm_num)
theorem First13Slot3Cell26 : (word 835863278 377461726 406885387 1699810423 0 0 0 0) + (word 1381464199 858939652 1639812975 913586602 2050049177 1560322727 730557783 450446329) * (word 339673864 1305640083 1591392222 157377217 1165346625 1293766804 1631821196 173863675) = (word 26647569 1557549696 678780821 1960855957 111096201 310304430 478549932 1016520140) := by
  ext <;> norm_num [word,wideU,qm31R]
  · exact (ZMod.intCast_eq_intCast_iff' (4879980515649930039) 26647569 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (20073149304325407899) 1557549696 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (3163365827867594409) 678780821 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (11344204387259178497) 1960855957 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (3767533497100354054) 111096201 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (14819085857078570630) 310304430 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (5510850323986589011) 478549932 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (8740569883122426315) 1016520140 2147483647).mpr (by norm_num)
theorem First13Slot3Cell25 : (word 730216234 0 0 0 0 0 0 0) + (word 1381464199 858939652 1639812975 913586602 2050049177 1560322727 730557783 450446329) * (word 26647569 1557549696 678780821 1960855957 111096201 310304430 478549932 1016520140) = (word 718200319 1593632363 1611881599 1958050166 369085973 1680290114 482368736 1170690859) := by
  ext <;> norm_num [word,wideU,qm31R]
  · exact (ZMod.intCast_eq_intCast_iff' (-10927937464410666891) 718200319 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (14718405599435445910) 1593632363 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (-3556973950002188691) 1611881599 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (8487900529423241302) 1958050166 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (-7393718445290334824) 369085973 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (10912158386183709895) 1680290114 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (-2663501839220232576) 482368736 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (8654520559286174201) 1170690859 2147483647).mpr (by norm_num)
theorem First13Slot3Cell24 : (word 1507767972 0 0 0 0 0 0 0) + (word 1381464199 858939652 1639812975 913586602 2050049177 1560322727 730557783 450446329) * (word 718200319 1593632363 1611881599 1958050166 369085973 1680290114 482368736 1170690859) = (word 1984515500 323106715 1362950722 630320934 1118875232 203820138 1418366232 1123880652) := by
  ext <;> norm_num [word,wideU,qm31R]
  · exact (ZMod.intCast_eq_intCast_iff' (-10547886362180416715) 1984515500 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (20807468296661910334) 323106715 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (-3020856513203440576) 1362950722 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (13349594960619068253) 630320934 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (-6430471848748913015) 1118875232 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (16076844598553293423) 203820138 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (-1212948871790652866) 1418366232 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (13141052521357263744) 1123880652 2147483647).mpr (by norm_num)
theorem First13Slot3Cell23 : (word 989515670 0 0 0 0 0 0 0) + (word 1381464199 858939652 1639812975 913586602 2050049177 1560322727 730557783 450446329) * (word 1984515500 323106715 1362950722 630320934 1118875232 203820138 1418366232 1123880652) = (word 1883971853 984550222 1766178183 1973653535 2061342786 2106981458 10482722 1411018293) := by
  ext <;> norm_num [word,wideU,qm31R]
  · exact (ZMod.intCast_eq_intCast_iff' (2092867674394880238) 1883971853 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (20587362441960425769) 984550222 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (5876175871025151970) 1766178183 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (9997833153938763661) 1973653535 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (4743407122592934135) 2061342786 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (15438720320081708965) 2106981458 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (5757488227670985229) 10482722 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (8676105957044583783) 1411018293 2147483647).mpr (by norm_num)
theorem First13Slot3Cell22 : (word 1176317563 0 0 0 0 0 0 0) + (word 1381464199 858939652 1639812975 913586602 2050049177 1560322727 730557783 450446329) * (word 1883971853 984550222 1766178183 1973653535 2061342786 2106981458 10482722 1411018293) = (word 245695977 405064402 1297026783 447063822 987354180 1144426443 1813682757 1163575204) := by
  ext <;> norm_num [word,wideU,qm31R]
  · exact (ZMod.intCast_eq_intCast_iff' (-9530233046592559400) 245695977 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (22901709048823831736) 405064402 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (1581423421557464685) 1297026783 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (16558172269798540068) 447063822 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (-2938154160964064370) 987354180 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (17890280321172666739) 1144426443 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (1731887490866400583) 1813682757 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (15666339762368066972) 1163575204 2147483647).mpr (by norm_num)
theorem First13Slot3Cell21 : (word 150765684 0 0 0 0 0 0 0) + (word 1381464199 858939652 1639812975 913586602 2050049177 1560322727 730557783 450446329) * (word 245695977 405064402 1297026783 447063822 987354180 1144426443 1813682757 1163575204) = (word 385284949 1031785356 1963328392 843346120 2140472498 909665870 1612936051 380905981) := by
  ext <;> norm_num [word,wideU,qm31R]
  · exact (ZMod.intCast_eq_intCast_iff' (-768984696417750439) 385284949 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (21425840160599182161) 1031785356 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (1613797386742352688) 1963328392 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (10642009664870705654) 843346120 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (1091307060756926648) 2140472498 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (15251775113576973562) 909665870 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (4038080628834380179) 1612936051 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (9290839393534527379) 380905981 2147483647).mpr (by norm_num)
theorem First13Slot3Cell20 : (word 1439314160 0 0 0 0 0 0 0) + (word 1381464199 858939652 1639812975 913586602 2050049177 1560322727 730557783 450446329) * (word 385284949 1031785356 1963328392 843346120 2140472498 909665870 1612936051 380905981) = (word 637814100 681671425 198870296 1714585434 1490081527 1405294661 2088008677 758934737) := by
  ext <;> norm_num [word,wideU,qm31R]
  · exact (ZMod.intCast_eq_intCast_iff' (4173640977605248157) 637814100 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (24277395171529471596) 681671425 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (5654471611951682853) 198870296 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (13116442101655310886) 1714585434 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (4459645590754109156) 1490081527 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (16360269603154977590) 1405294661 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (7105690811366081434) 2088008677 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (11078467541884939710) 758934737 2147483647).mpr (by norm_num)
theorem First13Slot3Cell19 : (word 2068659628 0 0 0 0 0 0 0) + (word 1381464199 858939652 1639812975 913586602 2050049177 1560322727 730557783 450446329) * (word 637814100 681671425 198870296 1714585434 1490081527 1405294661 2088008677 758934737) = (word 303425545 1057098781 20373350 191506981 240724161 155284926 1060421127 1977116218) := by
  ext <;> norm_num [word,wideU,qm31R]
  · exact (ZMod.intCast_eq_intCast_iff' (-4586141584178780420) 303425545 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (22811067110515518141) 1057098781 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (959285669599296750) 20373350 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (13619413943132252285) 191506981 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (808179202769204057) 240724161 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (16706002610667269121) 155284926 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (1283517673695923451) 1060421127 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (11118241238053063481) 1977116218 2147483647).mpr (by norm_num)
theorem First13Slot3Cell18 : (word 1766791582 0 0 0 0 0 0 0) + (word 1381464199 858939652 1639812975 913586602 2050049177 1560322727 730557783 450446329) * (word 303425545 1057098781 20373350 191506981 240724161 155284926 1060421127 1977116218) = (word 765917000 293599370 389542904 729424956 770161492 1650381554 409689393 2055646656) := by
  ext <;> norm_num [word,wideU,qm31R]
  · exact (ZMod.intCast_eq_intCast_iff' (-8644440075837020112) 765917000 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (13298932174622384083) 293599370 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (-2507168369148529493) 389542904 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (6714893494715544606) 729424956 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (-5465686454571383532) 770161492 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (11643022836598451142) 1650381554 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (-491956015985398791) 409689393 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (5450050025520479873) 2055646656 2147483647).mpr (by norm_num)
theorem First13Slot3Cell17 : (word 1247490878 0 0 0 0 0 0 0) + (word 1381464199 858939652 1639812975 913586602 2050049177 1560322727 730557783 450446329) * (word 765917000 293599370 389542904 729424956 770161492 1650381554 409689393 2055646656) = (word 2113198252 503072820 991176359 869263937 102254250 1534686010 572589220 1074883384) := by
  ext <;> norm_num [word,wideU,qm31R]
  · exact (ZMod.intCast_eq_intCast_iff' (-12304068806049365129) 2113198252 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (14403591702649805699) 503072820 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (-3036544349767984985) 991176359 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (9854478478979342929) 869263937 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (-6195448840698620298) 102254250 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (12395291767538162391) 1534686010 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (-1356811222363030047) 572589220 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (9264292514916903244) 1074883384 2147483647).mpr (by norm_num)
theorem First13Slot3Cell16 : (word 89447414 0 0 0 0 0 0 0) + (word 1381464199 858939652 1639812975 913586602 2050049177 1560322727 730557783 450446329) * (word 2113198252 503072820 991176359 869263937 102254250 1534686010 572589220 1074883384) = (word 1019188297 245900620 270896155 948605120 1170414196 1205015241 363824654 297438128) := by
  ext <;> norm_num [word,wideU,qm31R]
  · exact (ZMod.intCast_eq_intCast_iff' (-4685429791949877393) 1019188297 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (15411723584034653029) 245900620 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (268378835592059353) 270896155 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (10133986560333595283) 948605120 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (-417984489304813616) 1170414196 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (13560508010294533734) 1205015241 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (626194944654976022) 363824654 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (9234743620193074916) 297438128 2147483647).mpr (by norm_num)
theorem First13Slot3Cell15 : (word 1721026468 0 0 0 0 0 0 0) + (word 1381464199 858939652 1639812975 913586602 2050049177 1560322727 730557783 450446329) * (word 1019188297 245900620 270896155 948605120 1170414196 1205015241 363824654 297438128) = (word 105657277 1575163415 1174810221 154543063 937467569 2132799963 117513594 1390509061) := by
  ext <;> norm_num [word,wideU,qm31R]
  · exact (ZMod.intCast_eq_intCast_iff' (-2848041291989073748) 105657277 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (10162751292662900012) 1575163415 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (1407710282363685975) 1174810221 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (8068233092865058133) 154543063 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (843345478693702196) 937467569 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (8130176629280837815) 2132799963 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (774535160463996474) 117513594 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (6774784714052451945) 1390509061 2147483647).mpr (by norm_num)
theorem First13Slot3Cell14 : (word 942586112 0 0 0 0 0 0 0) + (word 1381464199 858939652 1639812975 913586602 2050049177 1560322727 730557783 450446329) * (word 105657277 1575163415 1174810221 154543063 937467569 2132799963 117513594 1390509061) = (word 2060050835 934476733 1859894435 194855754 742366887 1484801358 161386270 576407019) := by
  ext <;> norm_num [word,wideU,qm31R]
  · exact (ZMod.intCast_eq_intCast_iff' (-8386687404918906597) 2060050835 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (14529685979270961893) 934476733 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (-3331355804517109363) 1859894435 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (11334246368530569533) 194855754 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (-6385647942652632934) 742366887 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (12915890504155224405) 1484801358 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (91695307767875155) 161386270 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (9723971226681363786) 576407019 2147483647).mpr (by norm_num)
theorem First13Slot3Cell13 : (word 812046009 0 0 0 0 0 0 0) + (word 1381464199 858939652 1639812975 913586602 2050049177 1560322727 730557783 450446329) * (word 2060050835 934476733 1859894435 194855754 742366887 1484801358 161386270 576407019) = (word 1313867283 901699682 28129780 1332848006 2121513201 840981502 577786066 1703985717) := by
  ext <;> norm_num [word,wideU,qm31R]
  · exact (ZMod.intCast_eq_intCast_iff' (1525616349575372314) 1313867283 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (14979871639107826840) 901699682 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (3354228882362597160) 28129780 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (10329223511771453799) 1332848006 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (2460610430123903141) 2121513201 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (12973501635719992827) 840981502 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (4181590487412528136) 577786066 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (8960050722647295202) 1703985717 2147483647).mpr (by norm_num)
theorem First13Slot3Cell12 : (word 622223851 0 0 0 0 0 0 0) + (word 1381464199 858939652 1639812975 913586602 2050049177 1560322727 730557783 450446329) * (word 1313867283 901699682 28129780 1332848006 2121513201 840981502 577786066 1703985717) = (word 782484426 1591878109 222798943 341933519 1550547014 1258139558 1277587191 1238870019) := by
  ext <;> norm_num [word,wideU,qm31R]
  · exact (ZMod.intCast_eq_intCast_iff' (-10085068790236807920) 782484426 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (17251689403786297762) 1591878109 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (1065726345305338737) 222798943 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (12243487946930276086) 341933519 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (-3191683715386196189) 1550547014 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (14310457699866494137) 1258139558 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (576828361710752330) 1277587191 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (10194382949057836402) 1238870019 2147483647).mpr (by norm_num)
theorem First13Slot3Cell11 : (word 10655009 0 0 0 0 0 0 0) + (word 1381464199 858939652 1639812975 913586602 2050049177 1560322727 730557783 450446329) * (word 782484426 1591878109 222798943 341933519 1550547014 1258139558 1277587191 1238870019) = (word 1845537524 1201381655 1228906016 766033893 1684420333 840449149 708609242 431239674) := by
  ext <;> norm_num [word,wideU,qm31R]
  · exact (ZMod.intCast_eq_intCast_iff' (-4591216642692794014) 1845537524 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (18006367199070302706) 1201381655 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (328555024158365701) 1228906016 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (12323999140799936522) 766033893 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (-1423348025641159192) 1684420333 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (15623917178228678832) 840449149 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (1871830636734995650) 708609242 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (8852542387868604716) 431239674 2147483647).mpr (by norm_num)
theorem First13Slot3Cell10 : (word 256331673 0 0 0 0 0 0 0) + (word 1381464199 858939652 1639812975 913586602 2050049177 1560322727 730557783 450446329) * (word 1845537524 1201381655 1228906016 766033893 1684420333 840449149 708609242 431239674) = (word 1353417792 1232347974 1135710301 252582191 390704969 126185620 284568511 358994505) := by
  ext <;> norm_num [word,wideU,qm31R]
  · exact (ZMod.intCast_eq_intCast_iff' (1670581238920729262) 1353417792 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (17674656021603297087) 1232347974 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (5122878988309582276) 1135710301 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (11713007031596363136) 252582191 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (3687737400956468231) 390704969 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (14206566077729978217) 126185620 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (4733992198172910105) 284568511 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (9318329473411783605) 358994505 2147483647).mpr (by norm_num)
theorem First13Slot3Cell9 : (word 532249159 0 0 0 0 0 0 0) + (word 1381464199 858939652 1639812975 913586602 2050049177 1560322727 730557783 450446329) * (word 1353417792 1232347974 1135710301 252582191 390704969 126185620 284568511 358994505) = (word 1483431200 1833146363 1424958158 2001650187 909443945 1148566990 2052378098 1224705280) := by
  ext <;> norm_num [word,wideU,qm31R]
  · exact (ZMod.intCast_eq_intCast_iff' (1678119097777757253) 1483431200 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (10548190217754259902) 1833146363 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (2751482725726727394) 1424958158 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (6277121118378991934) 2001650187 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (1447495017261691216) 909443945 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (9092177737260068567) 1148566990 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (2977963696160840074) 2052378098 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (5104052862553754349) 1224705280 2147483647).mpr (by norm_num)
theorem First13Slot3Cell8 : (word 1913922409 0 0 0 0 0 0 0) + (word 1381464199 858939652 1639812975 913586602 2050049177 1560322727 730557783 450446329) * (word 1483431200 1833146363 1424958158 2001650187 909443945 1148566990 2052378098 1224705280) = (word 557475349 1475123251 1665139776 2058904679 2063539685 1559251174 984934709 916060665) := by
  ext <;> norm_num [word,wideU,qm31R]
  · exact (ZMod.intCast_eq_intCast_iff' (-5168121714677375815) 557475349 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (29850128374592875768) 1475123251 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (1155542808026506273) 1665139776 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (16710191169902696377) 2058904679 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (-764839149357653963) 2063539685 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (22801555515103083780) 1559251174 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (2281353685435083527) 984934709 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (14503347682880093750) 916060665 2147483647).mpr (by norm_num)
theorem First13Slot3Cell7 : (word 1212859838 0 0 0 0 0 0 0) + (word 1381464199 858939652 1639812975 913586602 2050049177 1560322727 730557783 450446329) * (word 557475349 1475123251 1665139776 2058904679 2063539685 1559251174 984934709 916060665) = (word 395218105 1086902439 604663583 896009797 1810976550 1015977077 7273666 1667415427) := by
  ext <;> norm_num [word,wideU,qm31R]
  · exact (ZMod.intCast_eq_intCast_iff' (-6388759180800333317) 395218105 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (25522968801392539350) 1086902439 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (1396717014504319404) 604663583 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (16151821892688964963) 896009797 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (-2169083703577963667) 1810976550 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (18200077641252814866) 1015977077 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (2476986144016757045) 7273666 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (14701393779518541312) 1667415427 2147483647).mpr (by norm_num)
theorem First13Slot3Cell6 : (word 262940711 0 0 0 0 0 0 0) + (word 1381464199 858939652 1639812975 913586602 2050049177 1560322727 730557783 450446329) * (word 395218105 1086902439 604663583 896009797 1810976550 1015977077 7273666 1667415427) = (word 1845602659 12271296 600254033 743185983 71381952 659563216 730507582 1907266700) := by
  ext <;> norm_num [word,wideU,qm31R]
  · exact (ZMod.intCast_eq_intCast_iff' (-10493840171076361863) 1845602659 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (14311146265629716308) 12271296 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (-864808480991085624) 600254033 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (10506140614250299338) 743185983 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (-5870942911101353293) 71381952 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (11666363184679330763) 659563216 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (259982960970915582) 730507582 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (9382622721579616572) 1907266700 2147483647).mpr (by norm_num)
theorem First13Slot3Cell5 : (word 631512194 0 0 0 0 0 0 0) + (word 1381464199 858939652 1639812975 913586602 2050049177 1560322727 730557783 450446329) * (word 1845602659 12271296 600254033 743185983 71381952 659563216 730507582 1907266700) = (word 823919414 639378819 303835479 881875577 486639891 1967408590 909909240 1500693320) := by
  ext <;> norm_num [word,wideU,qm31R]
  · exact (ZMod.intCast_eq_intCast_iff' (-7627766663830401548) 823919414 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (14846010857049875729) 639378819 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (-49994679571225310) 303835479 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (7831425918604327349) 881875577 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (-2193354777681575379) 486639891 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (12653095960022523475) 1967408590 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (299160143125181399) 909909240 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (7709524162472529029) 1500693320 2147483647).mpr (by norm_num)
theorem First13Slot3Cell4 : (word 778644940 0 0 0 0 0 0 0) + (word 1381464199 858939652 1639812975 913586602 2050049177 1560322727 730557783 450446329) * (word 823919414 639378819 303835479 881875577 486639891 1967408590 909909240 1500693320) = (word 1162151234 485956044 168638199 133851479 722657848 721785278 804402400 66353771) := by
  ext <;> norm_num [word,wideU,qm31R]
  · exact (ZMod.intCast_eq_intCast_iff' (-9916095611050975716) 1162151234 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (16029537067395343287) 485956044 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (-3171640371422358734) 168638199 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (11074215345397653751) 133851479 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (-4507832709955914200) 722657848 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (13824556285444501591) 721785278 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (-1470615612617945320) 804402400 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (9645685390572241637) 66353771 2147483647).mpr (by norm_num)
theorem First13Slot3Cell3 : (word 2049638469 0 0 0 0 0 0 0) + (word 1381464199 858939652 1639812975 913586602 2050049177 1560322727 730557783 450446329) * (word 1162151234 485956044 168638199 133851479 722657848 721785278 804402400 66353771) = (word 492590824 715330572 1743345684 1706931577 1941156854 1934478765 1352218622 1890774827) := by
  ext <;> norm_num [word,wideU,qm31R]
  · exact (ZMod.intCast_eq_intCast_iff' (2375724465115614535) 492590824 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (8807222327058104308) 715330572 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (2639743057333114734) 1743345684 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (6175043029839733666) 1706931577 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (3627840379182799041) 1941156854 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (7783656844588980314) 1934478765 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (2346856197643423088) 1352218622 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (4042439724562885669) 1890774827 2147483647).mpr (by norm_num)
theorem First13Slot3Cell2 : (word 1446673571 0 0 0 0 0 0 0) + (word 1381464199 858939652 1639812975 913586602 2050049177 1560322727 730557783 450446329) * (word 492590824 715330572 1743345684 1706931577 1941156854 1934478765 1352218622 1890774827) = (word 1626345488 751497035 1740617681 373070287 1008115933 1312591683 1636613347 590625631) := by
  ext <;> norm_num [word,wideU,qm31R]
  · exact (ZMod.intCast_eq_intCast_iff' (-9263438969070370458) 1626345488 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (28410204807183223238) 751497035 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (339454998827220678) 1740617681 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (16590159704366542103) 373070287 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (-3464989102074307756) 1008115933 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (20305909490301166862) 1312591683 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (2608028739554612287) 1636613347 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (15683061808932413469) 590625631 2147483647).mpr (by norm_num)
theorem First13Slot3Cell1 : (word 470798486 0 0 0 0 0 0 0) + (word 1381464199 858939652 1639812975 913586602 2050049177 1560322727 730557783 450446329) * (word 1626345488 751497035 1740617681 373070287 1008115933 1312591683 1636613347 590625631) = (word 727532211 1993906761 441101280 492999041 1733542889 1609201423 1764975470 2056373598) := by
  ext <;> norm_num [word,wideU,qm31R]
  · exact (ZMod.intCast_eq_intCast_iff' (4406317250992176719) 727532211 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (22286266945436591834) 1993906761 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (4773619879423774693) 441101280 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (12259435250838276782) 492999041 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (5401893088813973919) 1733542889 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (17045780354525096245) 1609201423 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (6043438454551227627) 1764975470 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (10057417469366863247) 2056373598 2147483647).mpr (by norm_num)
theorem First13Slot3Cell0 : (word 1904350124 0 0 0 0 0 0 0) + (word 1381464199 858939652 1639812975 913586602 2050049177 1560322727 730557783 450446329) * (word 727532211 1993906761 441101280 492999041 1733542889 1609201423 1764975470 2056373598) = (word 2038150667 1936076404 53560652 53500270 1152650822 1026563035 1726068959 163251134) := by
  ext <;> norm_num [word,wideU,qm31R]
  · exact (ZMod.intCast_eq_intCast_iff' (-8396675894696366456) 2038150667 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (24878600657328740215) 1936076404 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (-970771122886605905) 53560652 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (15955849728291452886) 53500270 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (-3918954137597122988) 1152650822 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (21137355088720964330) 1026563035 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (1812888909643800360) 1726068959 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (12062655798458495144) 163251134 2147483647).mpr (by norm_num)
def First13Slot3Tail29 : List WideExact := []
theorem First13Slot3Horner29 : horner PinnedGamma First13Slot3Tail29 = (word 0 0 0 0 0 0 0 0) := by rfl
def First13Slot3Tail28 : List WideExact := (word 322554582 275948279 716749372 422031400 0 0 0 0) :: First13Slot3Tail29
theorem First13Slot3Horner28 : horner PinnedGamma First13Slot3Tail28 = (word 322554582 275948279 716749372 422031400 0 0 0 0) := by
  rw [First13Slot3Tail28]
  exact horner_step _ _ _ _ _ First13Slot3Horner29 First13Slot3Cell28
def First13Slot3Tail27 : List WideExact := (word 444960609 853578295 1657682486 142673013 0 0 0 0) :: First13Slot3Tail28
theorem First13Slot3Horner27 : horner PinnedGamma First13Slot3Tail27 = (word 339673864 1305640083 1591392222 157377217 1165346625 1293766804 1631821196 173863675) := by
  rw [First13Slot3Tail27]
  exact horner_step _ _ _ _ _ First13Slot3Horner28 First13Slot3Cell27
def First13Slot3Tail26 : List WideExact := (word 835863278 377461726 406885387 1699810423 0 0 0 0) :: First13Slot3Tail27
theorem First13Slot3Horner26 : horner PinnedGamma First13Slot3Tail26 = (word 26647569 1557549696 678780821 1960855957 111096201 310304430 478549932 1016520140) := by
  rw [First13Slot3Tail26]
  exact horner_step _ _ _ _ _ First13Slot3Horner27 First13Slot3Cell26
def First13Slot3Tail25 : List WideExact := (word 730216234 0 0 0 0 0 0 0) :: First13Slot3Tail26
theorem First13Slot3Horner25 : horner PinnedGamma First13Slot3Tail25 = (word 718200319 1593632363 1611881599 1958050166 369085973 1680290114 482368736 1170690859) := by
  rw [First13Slot3Tail25]
  exact horner_step _ _ _ _ _ First13Slot3Horner26 First13Slot3Cell25
def First13Slot3Tail24 : List WideExact := (word 1507767972 0 0 0 0 0 0 0) :: First13Slot3Tail25
theorem First13Slot3Horner24 : horner PinnedGamma First13Slot3Tail24 = (word 1984515500 323106715 1362950722 630320934 1118875232 203820138 1418366232 1123880652) := by
  rw [First13Slot3Tail24]
  exact horner_step _ _ _ _ _ First13Slot3Horner25 First13Slot3Cell24
def First13Slot3Tail23 : List WideExact := (word 989515670 0 0 0 0 0 0 0) :: First13Slot3Tail24
theorem First13Slot3Horner23 : horner PinnedGamma First13Slot3Tail23 = (word 1883971853 984550222 1766178183 1973653535 2061342786 2106981458 10482722 1411018293) := by
  rw [First13Slot3Tail23]
  exact horner_step _ _ _ _ _ First13Slot3Horner24 First13Slot3Cell23
def First13Slot3Tail22 : List WideExact := (word 1176317563 0 0 0 0 0 0 0) :: First13Slot3Tail23
theorem First13Slot3Horner22 : horner PinnedGamma First13Slot3Tail22 = (word 245695977 405064402 1297026783 447063822 987354180 1144426443 1813682757 1163575204) := by
  rw [First13Slot3Tail22]
  exact horner_step _ _ _ _ _ First13Slot3Horner23 First13Slot3Cell22
def First13Slot3Tail21 : List WideExact := (word 150765684 0 0 0 0 0 0 0) :: First13Slot3Tail22
theorem First13Slot3Horner21 : horner PinnedGamma First13Slot3Tail21 = (word 385284949 1031785356 1963328392 843346120 2140472498 909665870 1612936051 380905981) := by
  rw [First13Slot3Tail21]
  exact horner_step _ _ _ _ _ First13Slot3Horner22 First13Slot3Cell21
def First13Slot3Tail20 : List WideExact := (word 1439314160 0 0 0 0 0 0 0) :: First13Slot3Tail21
theorem First13Slot3Horner20 : horner PinnedGamma First13Slot3Tail20 = (word 637814100 681671425 198870296 1714585434 1490081527 1405294661 2088008677 758934737) := by
  rw [First13Slot3Tail20]
  exact horner_step _ _ _ _ _ First13Slot3Horner21 First13Slot3Cell20
def First13Slot3Tail19 : List WideExact := (word 2068659628 0 0 0 0 0 0 0) :: First13Slot3Tail20
theorem First13Slot3Horner19 : horner PinnedGamma First13Slot3Tail19 = (word 303425545 1057098781 20373350 191506981 240724161 155284926 1060421127 1977116218) := by
  rw [First13Slot3Tail19]
  exact horner_step _ _ _ _ _ First13Slot3Horner20 First13Slot3Cell19
def First13Slot3Tail18 : List WideExact := (word 1766791582 0 0 0 0 0 0 0) :: First13Slot3Tail19
theorem First13Slot3Horner18 : horner PinnedGamma First13Slot3Tail18 = (word 765917000 293599370 389542904 729424956 770161492 1650381554 409689393 2055646656) := by
  rw [First13Slot3Tail18]
  exact horner_step _ _ _ _ _ First13Slot3Horner19 First13Slot3Cell18
def First13Slot3Tail17 : List WideExact := (word 1247490878 0 0 0 0 0 0 0) :: First13Slot3Tail18
theorem First13Slot3Horner17 : horner PinnedGamma First13Slot3Tail17 = (word 2113198252 503072820 991176359 869263937 102254250 1534686010 572589220 1074883384) := by
  rw [First13Slot3Tail17]
  exact horner_step _ _ _ _ _ First13Slot3Horner18 First13Slot3Cell17
def First13Slot3Tail16 : List WideExact := (word 89447414 0 0 0 0 0 0 0) :: First13Slot3Tail17
theorem First13Slot3Horner16 : horner PinnedGamma First13Slot3Tail16 = (word 1019188297 245900620 270896155 948605120 1170414196 1205015241 363824654 297438128) := by
  rw [First13Slot3Tail16]
  exact horner_step _ _ _ _ _ First13Slot3Horner17 First13Slot3Cell16
def First13Slot3Tail15 : List WideExact := (word 1721026468 0 0 0 0 0 0 0) :: First13Slot3Tail16
theorem First13Slot3Horner15 : horner PinnedGamma First13Slot3Tail15 = (word 105657277 1575163415 1174810221 154543063 937467569 2132799963 117513594 1390509061) := by
  rw [First13Slot3Tail15]
  exact horner_step _ _ _ _ _ First13Slot3Horner16 First13Slot3Cell15
def First13Slot3Tail14 : List WideExact := (word 942586112 0 0 0 0 0 0 0) :: First13Slot3Tail15
theorem First13Slot3Horner14 : horner PinnedGamma First13Slot3Tail14 = (word 2060050835 934476733 1859894435 194855754 742366887 1484801358 161386270 576407019) := by
  rw [First13Slot3Tail14]
  exact horner_step _ _ _ _ _ First13Slot3Horner15 First13Slot3Cell14
def First13Slot3Tail13 : List WideExact := (word 812046009 0 0 0 0 0 0 0) :: First13Slot3Tail14
theorem First13Slot3Horner13 : horner PinnedGamma First13Slot3Tail13 = (word 1313867283 901699682 28129780 1332848006 2121513201 840981502 577786066 1703985717) := by
  rw [First13Slot3Tail13]
  exact horner_step _ _ _ _ _ First13Slot3Horner14 First13Slot3Cell13
def First13Slot3Tail12 : List WideExact := (word 622223851 0 0 0 0 0 0 0) :: First13Slot3Tail13
theorem First13Slot3Horner12 : horner PinnedGamma First13Slot3Tail12 = (word 782484426 1591878109 222798943 341933519 1550547014 1258139558 1277587191 1238870019) := by
  rw [First13Slot3Tail12]
  exact horner_step _ _ _ _ _ First13Slot3Horner13 First13Slot3Cell12
def First13Slot3Tail11 : List WideExact := (word 10655009 0 0 0 0 0 0 0) :: First13Slot3Tail12
theorem First13Slot3Horner11 : horner PinnedGamma First13Slot3Tail11 = (word 1845537524 1201381655 1228906016 766033893 1684420333 840449149 708609242 431239674) := by
  rw [First13Slot3Tail11]
  exact horner_step _ _ _ _ _ First13Slot3Horner12 First13Slot3Cell11
def First13Slot3Tail10 : List WideExact := (word 256331673 0 0 0 0 0 0 0) :: First13Slot3Tail11
theorem First13Slot3Horner10 : horner PinnedGamma First13Slot3Tail10 = (word 1353417792 1232347974 1135710301 252582191 390704969 126185620 284568511 358994505) := by
  rw [First13Slot3Tail10]
  exact horner_step _ _ _ _ _ First13Slot3Horner11 First13Slot3Cell10
def First13Slot3Tail9 : List WideExact := (word 532249159 0 0 0 0 0 0 0) :: First13Slot3Tail10
theorem First13Slot3Horner9 : horner PinnedGamma First13Slot3Tail9 = (word 1483431200 1833146363 1424958158 2001650187 909443945 1148566990 2052378098 1224705280) := by
  rw [First13Slot3Tail9]
  exact horner_step _ _ _ _ _ First13Slot3Horner10 First13Slot3Cell9
def First13Slot3Tail8 : List WideExact := (word 1913922409 0 0 0 0 0 0 0) :: First13Slot3Tail9
theorem First13Slot3Horner8 : horner PinnedGamma First13Slot3Tail8 = (word 557475349 1475123251 1665139776 2058904679 2063539685 1559251174 984934709 916060665) := by
  rw [First13Slot3Tail8]
  exact horner_step _ _ _ _ _ First13Slot3Horner9 First13Slot3Cell8
def First13Slot3Tail7 : List WideExact := (word 1212859838 0 0 0 0 0 0 0) :: First13Slot3Tail8
theorem First13Slot3Horner7 : horner PinnedGamma First13Slot3Tail7 = (word 395218105 1086902439 604663583 896009797 1810976550 1015977077 7273666 1667415427) := by
  rw [First13Slot3Tail7]
  exact horner_step _ _ _ _ _ First13Slot3Horner8 First13Slot3Cell7
def First13Slot3Tail6 : List WideExact := (word 262940711 0 0 0 0 0 0 0) :: First13Slot3Tail7
theorem First13Slot3Horner6 : horner PinnedGamma First13Slot3Tail6 = (word 1845602659 12271296 600254033 743185983 71381952 659563216 730507582 1907266700) := by
  rw [First13Slot3Tail6]
  exact horner_step _ _ _ _ _ First13Slot3Horner7 First13Slot3Cell6
def First13Slot3Tail5 : List WideExact := (word 631512194 0 0 0 0 0 0 0) :: First13Slot3Tail6
theorem First13Slot3Horner5 : horner PinnedGamma First13Slot3Tail5 = (word 823919414 639378819 303835479 881875577 486639891 1967408590 909909240 1500693320) := by
  rw [First13Slot3Tail5]
  exact horner_step _ _ _ _ _ First13Slot3Horner6 First13Slot3Cell5
def First13Slot3Tail4 : List WideExact := (word 778644940 0 0 0 0 0 0 0) :: First13Slot3Tail5
theorem First13Slot3Horner4 : horner PinnedGamma First13Slot3Tail4 = (word 1162151234 485956044 168638199 133851479 722657848 721785278 804402400 66353771) := by
  rw [First13Slot3Tail4]
  exact horner_step _ _ _ _ _ First13Slot3Horner5 First13Slot3Cell4
def First13Slot3Tail3 : List WideExact := (word 2049638469 0 0 0 0 0 0 0) :: First13Slot3Tail4
theorem First13Slot3Horner3 : horner PinnedGamma First13Slot3Tail3 = (word 492590824 715330572 1743345684 1706931577 1941156854 1934478765 1352218622 1890774827) := by
  rw [First13Slot3Tail3]
  exact horner_step _ _ _ _ _ First13Slot3Horner4 First13Slot3Cell3
def First13Slot3Tail2 : List WideExact := (word 1446673571 0 0 0 0 0 0 0) :: First13Slot3Tail3
theorem First13Slot3Horner2 : horner PinnedGamma First13Slot3Tail2 = (word 1626345488 751497035 1740617681 373070287 1008115933 1312591683 1636613347 590625631) := by
  rw [First13Slot3Tail2]
  exact horner_step _ _ _ _ _ First13Slot3Horner3 First13Slot3Cell2
def First13Slot3Tail1 : List WideExact := (word 470798486 0 0 0 0 0 0 0) :: First13Slot3Tail2
theorem First13Slot3Horner1 : horner PinnedGamma First13Slot3Tail1 = (word 727532211 1993906761 441101280 492999041 1733542889 1609201423 1764975470 2056373598) := by
  rw [First13Slot3Tail1]
  exact horner_step _ _ _ _ _ First13Slot3Horner2 First13Slot3Cell1
def First13Slot3Tail0 : List WideExact := (word 1904350124 0 0 0 0 0 0 0) :: First13Slot3Tail1
theorem First13Slot3Horner0 : horner PinnedGamma First13Slot3Tail0 = (word 2038150667 1936076404 53560652 53500270 1152650822 1026563035 1726068959 163251134) := by
  rw [First13Slot3Tail0]
  exact horner_step _ _ _ _ _ First13Slot3Horner1 First13Slot3Cell0
theorem First13Slot3Spine : List.ofFn First13Slot3 = First13Slot3Tail0 := by rfl
attribute [local irreducible] PinnedGamma word
theorem First13Slot3Actual : TwoFoldExtraction.batchedWord
    (LiteralTypedWords.word ExactBaseProjection.embed LiteralOpeningView.eK
      (words pinnedParsed pinnedQueries).c1 (words pinnedParsed pinnedQueries).c2) PinnedGamma
    (AspisR1.childIndex (⟨216710,by omega⟩ : Fin 262144) 3) = (word 2038150667 1936076404 53560652 53500270 1152650822 1026563035 1726068959 163251134) := by
  rw [first_batched_horner,First13Word3,First13Slot3Spine,First13Slot3Horner0]
#print axioms First13Slot3Actual
end AspisRefine.PinnedArithmetic
