import b3replay.TRecord
import b3replay.RouteAll

/-!
# T coin extraction (`readCoins`, `Attempt`, `traceScanTuple`, and `OrderedAccept.distinct`)
-/

namespace V2Model.B3Replay
open V2.Sound V2.Sound.IOP V2.Sound.RO V2.Sound.RO.Exchange
open V2.Sound.RO.Exchange.Strict V2.Sound.RO.Exchange.Strict.Sequential
open V2.Sound.RO.Exchange.Strict.Run V2.Sound.RO.Exchange.Strict.Run.Online
open V2.Sound.Concrete V2.Sound.Geom V2.Sound.GeomDec V2.Cost V2.Cost2 V2.Refine.Fwd8
open scoped Classical V2.Sound.Concrete

set_option autoImplicit false
set_option maxRecDepth 4096

def tCopy_0 : F5 := (⟨122216641, 1967163142, 860897651, 1978010557, 1050872391⟩ : F5)
def tCopy_1 : F5 := (⟨135513261, 878096443, 127393500, 860659628, 1036508703⟩ : F5)
def tCopy_2 : F5 := (⟨905241968, 1295323554, 1383559184, 1626100632, 671142209⟩ : F5)
def tCopy_3 : F5 := (⟨316655505, 839934837, 484171695, 307208143, 1173863429⟩ : F5)
def tTheta : F5 := (⟨501803320, 628448499, 1024303111, 414958373, 1484349899⟩ : F5)
def tEq (i : Fin 10) : F5 := match i.val with
  | 0 => (⟨463736869, 1936209827, 243839992, 1686180652, 2127826617⟩ : F5)
  | 1 => (⟨1813994492, 375140867, 412922656, 568299771, 1076772623⟩ : F5)
  | 2 => (⟨1535108814, 83620584, 1455916258, 112938650, 1718780355⟩ : F5)
  | 3 => (⟨1229073813, 1253275208, 1632208708, 1102826634, 1058328120⟩ : F5)
  | 4 => (⟨1823358285, 1263988302, 798360223, 1125052137, 1663950168⟩ : F5)
  | 5 => (⟨615953356, 1771865058, 1615475669, 98985332, 437151253⟩ : F5)
  | 6 => (⟨194006049, 1574351949, 61833127, 174914597, 168078021⟩ : F5)
  | 7 => (⟨1657103824, 958016788, 55871321, 668541174, 1471577878⟩ : F5)
  | 8 => (⟨1575631108, 301847110, 1543412250, 1825002044, 980482018⟩ : F5)
  | _ => (⟨963003648, 419092768, 1810719627, 104623775, 881505004⟩ : F5)
def tMu : F5 := (⟨192824461, 1080045519, 952944080, 2045538855, 1205519783⟩ : F5)
def tEta : F5 := (⟨1822978772, 1121083272, 477846979, 1267555288, 1087761253⟩ : F5)
def tMasked (i : Fin 10) : F5 := match i.val with
  | 0 => (⟨1753869997, 1887064855, 1424450974, 122605474, 2064642520⟩ : F5)
  | 1 => (⟨1698737616, 1966486667, 1987652193, 220018506, 975322422⟩ : F5)
  | 2 => (⟨1426122380, 1047404282, 1741775467, 145993294, 1713355317⟩ : F5)
  | 3 => (⟨1412557742, 915824053, 240403378, 124484948, 1443724999⟩ : F5)
  | 4 => (⟨254756398, 1026008873, 1736566508, 45063353, 1496592009⟩ : F5)
  | 5 => (⟨2106737968, 227707830, 829584941, 331134768, 102709451⟩ : F5)
  | 6 => (⟨562549455, 1788573715, 618831259, 1069234705, 1833077825⟩ : F5)
  | 7 => (⟨20339877, 1323641773, 2056923822, 1872549480, 389997482⟩ : F5)
  | 8 => (⟨2111586039, 839314671, 73116188, 775287582, 1199464167⟩ : F5)
  | _ => (⟨1370783384, 2118745588, 274557856, 173322504, 1446463241⟩ : F5)
def tOod_0 : F5 := (⟨199137644, 249743974, 814202996, 1741538897, 1521651802⟩ : F5)
def tOod_1 : F5 := (⟨1030111764, 871488545, 539943294, 767218470, 1725629676⟩ : F5)
def tOod_2 : F5 := (⟨435073204, 699831120, 362249626, 916566811, 1391679370⟩ : F5)
def tAffine (i : Fin 29) : G10 := match i.val with
  | 0 => (⟨(⟨1462841680, 1323197531, 1675097272, 1258446926, 1386243774⟩ : F5), (⟨124440270, 716329169, 1493049964, 329154985, 1135100410⟩ : F5)⟩ : G10)
  | 1 => (⟨(⟨990698959, 1078832975, 1349517208, 309212657, 1043820752⟩ : F5), (⟨1484153789, 1757767091, 1364259675, 507813893, 2014039841⟩ : F5)⟩ : G10)
  | 2 => (⟨(⟨266640161, 196892510, 832019184, 422156693, 1520578001⟩ : F5), (⟨1181452641, 226061098, 1144087506, 1949053192, 1402021919⟩ : F5)⟩ : G10)
  | 3 => (⟨(⟨1628448229, 1277483783, 2090474888, 386401742, 965976777⟩ : F5), (⟨634081579, 1076030619, 173917049, 382398975, 54044219⟩ : F5)⟩ : G10)
  | 4 => (⟨(⟨833708646, 1128743780, 1726630803, 1467455250, 1546677087⟩ : F5), (⟨1458106511, 291034554, 2143692925, 1728047832, 810570753⟩ : F5)⟩ : G10)
  | 5 => (⟨(⟨631599895, 2141856881, 817476961, 570727138, 1532287025⟩ : F5), (⟨643223556, 1509483286, 1664323343, 1246713457, 1460825519⟩ : F5)⟩ : G10)
  | 6 => (⟨(⟨242523376, 136201532, 445880780, 1225782230, 417969289⟩ : F5), (⟨1067428401, 466710426, 2069172189, 1632659961, 1940420829⟩ : F5)⟩ : G10)
  | 7 => (⟨(⟨1045897200, 496824797, 1049934659, 2081411528, 1053955886⟩ : F5), (⟨1543934466, 221390112, 487352594, 601242320, 1394375373⟩ : F5)⟩ : G10)
  | 8 => (⟨(⟨1444305836, 929546763, 1248461943, 1530414382, 1479922013⟩ : F5), (⟨1845205520, 1110439897, 933069573, 739536536, 2001449446⟩ : F5)⟩ : G10)
  | 9 => (⟨(⟨1240742989, 100797182, 2075867974, 95790945, 1757410488⟩ : F5), (⟨2063456274, 1944292584, 1856939385, 882584277, 381088993⟩ : F5)⟩ : G10)
  | 10 => (⟨(⟨774692282, 773815515, 556535709, 986198407, 1026837259⟩ : F5), (⟨1709299353, 1934738896, 675163433, 1238380710, 1423196316⟩ : F5)⟩ : G10)
  | 11 => (⟨(⟨1479069904, 1409762323, 1936784244, 1044997759, 1155333616⟩ : F5), (⟨1354995762, 81920906, 365329469, 1949257859, 239281657⟩ : F5)⟩ : G10)
  | 12 => (⟨(⟨1378760317, 2142220028, 158730871, 1358238787, 1879625144⟩ : F5), (⟨308948953, 409537255, 216970155, 1106204963, 386623143⟩ : F5)⟩ : G10)
  | 13 => (⟨(⟨1580386081, 510342258, 2004019074, 388509782, 834482653⟩ : F5), (⟨1611510782, 457385655, 1284050926, 1800469038, 76756165⟩ : F5)⟩ : G10)
  | 14 => (⟨(⟨1691186178, 893114433, 527489022, 1529867496, 1969891410⟩ : F5), (⟨1156252908, 430928571, 1512520021, 1662211428, 833603205⟩ : F5)⟩ : G10)
  | 15 => (⟨(⟨1336112411, 265441580, 1007997874, 866630769, 1664351445⟩ : F5), (⟨1490629699, 89229610, 1913279418, 1211186530, 1683632207⟩ : F5)⟩ : G10)
  | 16 => (⟨(⟨1309880951, 1708543082, 1500245178, 203142418, 1882872562⟩ : F5), (⟨461057514, 2042947707, 2091159210, 846022710, 58228535⟩ : F5)⟩ : G10)
  | 17 => (⟨(⟨1273628867, 2046280409, 591783086, 473692311, 730825281⟩ : F5), (⟨428309419, 2080182403, 1888256408, 1588134629, 1171037952⟩ : F5)⟩ : G10)
  | 18 => (⟨(⟨1768677018, 2041884715, 1085049528, 1069201185, 1036388496⟩ : F5), (⟨95444137, 1973344467, 1423603969, 871257362, 1131464416⟩ : F5)⟩ : G10)
  | 19 => (⟨(⟨1123782554, 907115804, 36743104, 1013284149, 1409006956⟩ : F5), (⟨1703363507, 1571852863, 1986479608, 2131596891, 1316804295⟩ : F5)⟩ : G10)
  | 20 => (⟨(⟨791647670, 1744150831, 1545966297, 1572925283, 2115414774⟩ : F5), (⟨226506486, 1450731791, 953471628, 1955420179, 118967⟩ : F5)⟩ : G10)
  | 21 => (⟨(⟨1249195958, 1866738158, 1936956415, 367378152, 1558537897⟩ : F5), (⟨619145435, 780167537, 348523997, 515100141, 942674669⟩ : F5)⟩ : G10)
  | 22 => (⟨(⟨1612477708, 1759051304, 920459672, 1483706916, 941333844⟩ : F5), (⟨404742487, 446898934, 1698232770, 2025861004, 1603150373⟩ : F5)⟩ : G10)
  | 23 => (⟨(⟨1111428645, 600900428, 995589801, 675377983, 1292396056⟩ : F5), (⟨235955245, 1918832257, 1219767561, 2002702741, 2047839232⟩ : F5)⟩ : G10)
  | 24 => (⟨(⟨1484358689, 1652505758, 570408556, 382563460, 220323319⟩ : F5), (⟨797734298, 47846122, 154040298, 1656717132, 287802732⟩ : F5)⟩ : G10)
  | 25 => (⟨(⟨519972065, 781736835, 1843654358, 669714948, 692259826⟩ : F5), (⟨531241948, 1693709771, 1702080532, 696522244, 1216131124⟩ : F5)⟩ : G10)
  | 26 => (⟨(⟨1851225228, 2000877977, 1658522343, 710477114, 1308995504⟩ : F5), (⟨1267141821, 581358309, 557203267, 1019937910, 980702200⟩ : F5)⟩ : G10)
  | 27 => (⟨(⟨1046414185, 675751830, 2045591186, 150960454, 1782726624⟩ : F5), (⟨1762477204, 1431484085, 1762683550, 1567243354, 1452833161⟩ : F5)⟩ : G10)
  | _ => (⟨(⟨198946060, 515398277, 1628809715, 1090418577, 1572339865⟩ : F5), (⟨321518601, 1347581550, 563818318, 1453130350, 1124377511⟩ : F5)⟩ : G10)
def tKappa : F5 := (⟨1756422130, 87080277, 1927036523, 1149110321, 2089591757⟩ : F5)
def tFold0 : G10 := (⟨(⟨1243298004, 310623401, 2106772608, 710748170, 280084510⟩ : F5), (⟨644576460, 347693219, 946457760, 167544126, 1717388575⟩ : F5)⟩ : G10)
def tFold1 : G10 := (⟨(⟨1747415317, 944610838, 1453414985, 9320444, 683680403⟩ : F5), (⟨726107196, 1699574441, 1677331831, 1860393574, 911268603⟩ : F5)⟩ : G10)
def tResidual : F5 := (⟨1117914079, 1804985247, 986860531, 490051122, 1035633970⟩ : F5)
def tFinalBatch : F5 := (⟨1819611786, 1882519450, 1560967209, 1393764191, 711492416⟩ : F5)
def tFinalR (i : Fin 6) : F5 := match i.val with
  | 0 => (⟨682308081, 804969519, 1119425362, 457122563, 1976796821⟩ : F5)
  | 1 => (⟨21987270, 2038776295, 550944551, 885904563, 1070175792⟩ : F5)
  | 2 => (⟨530384707, 258237520, 1950523013, 408168477, 1725932722⟩ : F5)
  | 3 => (⟨1229102765, 1669572937, 2092304925, 566051408, 218583737⟩ : F5)
  | 4 => (⟨1347243736, 480900338, 1893650557, 391702112, 869874971⟩ : F5)
  | _ => (⟨1603546207, 1821171554, 786884984, 372492635, 95175772⟩ : F5)

private theorem tRed (i : Fin 380) (a : F5)
    (h : f5OfBaseP ((transDig i).val % p ^ 5) = a) :
    RO.reduce v2EquivF_comp (transDig i) = a.toF := by
  rw [reduce_v2EquivF_comp, h]

private theorem tOption_get_eq {α : Type} {o : Option α} {h : o.isSome} {a : α}
    (heq : o = some a) : o.get h = a := by
  subst heq; rfl

private theorem tRead_copy :
    Online.readCoins v2EquivF_comp v2Geometry v2Packing_comp tr tRecorded .copy =
      some (((tCopy_0.toF, tCopy_1.toF), (tCopy_2.toF, tCopy_3.toF))) := by
  refine readCoins_nonRound_eq v2EquivF_comp v2Geometry v2Packing_comp tr tRecorded .copy
    (by decide) (by decide)
    (fun k : Fin 4 => match k.val with | 0 => tCopy_0.toF | 1 => tCopy_1.toF | 2 => tCopy_2.toF | _ => tCopy_3.toF) ?_
  intro k; rw [tScript_copy_0]; dsimp only
  fin_cases k
  · exact ⟨transDig ⟨2, by decide⟩, tr_probe_2, tRed _ _ (by decide)⟩
  · exact ⟨transDig ⟨5, by decide⟩, tr_probe_5, tRed _ _ (by decide)⟩
  · exact ⟨transDig ⟨8, by decide⟩, tr_probe_8, tRed _ _ (by decide)⟩
  · exact ⟨transDig ⟨11, by decide⟩, tr_probe_11, tRed _ _ (by decide)⟩

private theorem tRead_theta :
    Online.readCoins v2EquivF_comp v2Geometry v2Packing_comp tr tRecorded .theta = some tTheta.toF := by
  refine readCoins_nonRound_eq v2EquivF_comp v2Geometry v2Packing_comp tr tRecorded .theta
    (by decide) (by decide) (fun _ : Fin 1 => tTheta.toF) ?_
  intro k; fin_cases k; rw [tScript_theta_0]; dsimp only
  exact ⟨transDig ⟨14, by decide⟩, tr_probe_14, tRed _ _ (by decide)⟩

private theorem tRead_mu :
    Online.readCoins v2EquivF_comp v2Geometry v2Packing_comp tr tRecorded .mu = some tMu.toF := by
  refine readCoins_nonRound_eq v2EquivF_comp v2Geometry v2Packing_comp tr tRecorded .mu
    (by decide) (by decide) (fun _ : Fin 1 => tMu.toF) ?_
  intro k; fin_cases k; rw [tScript_mu_0]; dsimp only
  exact ⟨transDig ⟨47, by decide⟩, tr_probe_47, tRed _ _ (by decide)⟩

private theorem tRead_eta :
    Online.readCoins v2EquivF_comp v2Geometry v2Packing_comp tr tRecorded .eta = some tEta.toF := by
  refine readCoins_nonRound_eq v2EquivF_comp v2Geometry v2Packing_comp tr tRecorded .eta
    (by decide) (by decide) (fun _ : Fin 1 => tEta.toF) ?_
  intro k; fin_cases k; rw [tScript_eta_0]; dsimp only
  exact ⟨transDig ⟨50, by decide⟩, tr_probe_50, tRed _ _ (by decide)⟩

private theorem tRead_kappa :
    Online.readCoins v2EquivF_comp v2Geometry v2Packing_comp tr tRecorded .kappa = some tKappa.toF := by
  refine readCoins_nonRound_eq v2EquivF_comp v2Geometry v2Packing_comp tr tRecorded .kappa
    (by decide) (by decide) (fun _ : Fin 1 => tKappa.toF) ?_
  intro k; fin_cases k; rw [tScript_kappa_0]; dsimp only
  exact ⟨transDig ⟨149, by decide⟩, tr_probe_149, tRed _ _ (by decide)⟩

private theorem tRead_residual :
    Online.readCoins v2EquivF_comp v2Geometry v2Packing_comp tr tRecorded .residual = some tResidual.toF := by
  refine readCoins_nonRound_eq v2EquivF_comp v2Geometry v2Packing_comp tr tRecorded .residual
    (by decide) (by decide) (fun _ : Fin 1 => tResidual.toF) ?_
  intro k; fin_cases k; rw [tScript_residual_0]; dsimp only
  exact ⟨transDig ⟨167, by decide⟩, tr_probe_167, tRed _ _ (by decide)⟩

private theorem tRead_finalBatch :
    Online.readCoins v2EquivF_comp v2Geometry v2Packing_comp tr tRecorded .finalBatch = some tFinalBatch.toF := by
  refine readCoins_nonRound_eq v2EquivF_comp v2Geometry v2Packing_comp tr tRecorded .finalBatch
    (by decide) (by decide) (fun _ : Fin 1 => tFinalBatch.toF) ?_
  intro k; fin_cases k; rw [tScript_finalBatch_0]; dsimp only
  exact ⟨transDig ⟨170, by decide⟩, tr_probe_170, tRed _ _ (by decide)⟩

private theorem tRead_equality :
    Online.readCoins v2EquivF_comp v2Geometry v2Packing_comp tr tRecorded .equality =
      some (fun i : Fin 10 => (tEq i).toF) := by
  refine readCoins_nonRound_eq v2EquivF_comp v2Geometry v2Packing_comp tr tRecorded .equality
    (by decide) (by decide) (fun i : Fin 10 => (tEq i).toF) ?_
  intro ⟨kv, hkv⟩; have hkv' : kv < 10 := hkv; rw [tScript_equality_0]; dsimp only; interval_cases kv
  · exact ⟨transDig ⟨17, by decide⟩, tr_probe_17, tRed ⟨17, by decide⟩ (tEq ⟨0, by decide⟩) (by decide)⟩
  · exact ⟨transDig ⟨20, by decide⟩, tr_probe_20, tRed ⟨20, by decide⟩ (tEq ⟨1, by decide⟩) (by decide)⟩
  · exact ⟨transDig ⟨23, by decide⟩, tr_probe_23, tRed ⟨23, by decide⟩ (tEq ⟨2, by decide⟩) (by decide)⟩
  · exact ⟨transDig ⟨26, by decide⟩, tr_probe_26, tRed ⟨26, by decide⟩ (tEq ⟨3, by decide⟩) (by decide)⟩
  · exact ⟨transDig ⟨29, by decide⟩, tr_probe_29, tRed ⟨29, by decide⟩ (tEq ⟨4, by decide⟩) (by decide)⟩
  · exact ⟨transDig ⟨32, by decide⟩, tr_probe_32, tRed ⟨32, by decide⟩ (tEq ⟨5, by decide⟩) (by decide)⟩
  · exact ⟨transDig ⟨35, by decide⟩, tr_probe_35, tRed ⟨35, by decide⟩ (tEq ⟨6, by decide⟩) (by decide)⟩
  · exact ⟨transDig ⟨38, by decide⟩, tr_probe_38, tRed ⟨38, by decide⟩ (tEq ⟨7, by decide⟩) (by decide)⟩
  · exact ⟨transDig ⟨41, by decide⟩, tr_probe_41, tRed ⟨41, by decide⟩ (tEq ⟨8, by decide⟩) (by decide)⟩
  · exact ⟨transDig ⟨44, by decide⟩, tr_probe_44, tRed ⟨44, by decide⟩ (tEq ⟨9, by decide⟩) (by decide)⟩

private theorem tRead_masked :
    Online.readCoins v2EquivF_comp v2Geometry v2Packing_comp tr tRecorded .masked =
      some (fun i : Fin 10 => (tMasked i).toF) := by
  unfold Online.readCoins; dsimp only
  let ds : Fin 10 → RO.Digest := fun i => match i.val with
    | 0 => transDig ⟨53, by decide⟩
    | 1 => transDig ⟨56, by decide⟩
    | 2 => transDig ⟨59, by decide⟩
    | 3 => transDig ⟨62, by decide⟩
    | 4 => transDig ⟨65, by decide⟩
    | 5 => transDig ⟨68, by decide⟩
    | 6 => transDig ⟨71, by decide⟩
    | 7 => transDig ⟨74, by decide⟩
    | 8 => transDig ⟨77, by decide⟩
    | _ => transDig ⟨80, by decide⟩
  have hcol := collect_eq_some v2EquivF_comp
    (fun j : Fin 10 => probe v2EquivF_comp tr (Run.script tRecorded .masked j.val).pos .masked j (0 : Fin 1)) ds ?_
  · rw [hcol]; congr 1; funext ⟨iv, hiv⟩; dsimp only [ds]; interval_cases iv
    · exact tRed ⟨53, by decide⟩ (tMasked ⟨0, by decide⟩) (by decide)
    · exact tRed ⟨56, by decide⟩ (tMasked ⟨1, by decide⟩) (by decide)
    · exact tRed ⟨59, by decide⟩ (tMasked ⟨2, by decide⟩) (by decide)
    · exact tRed ⟨62, by decide⟩ (tMasked ⟨3, by decide⟩) (by decide)
    · exact tRed ⟨65, by decide⟩ (tMasked ⟨4, by decide⟩) (by decide)
    · exact tRed ⟨68, by decide⟩ (tMasked ⟨5, by decide⟩) (by decide)
    · exact tRed ⟨71, by decide⟩ (tMasked ⟨6, by decide⟩) (by decide)
    · exact tRed ⟨74, by decide⟩ (tMasked ⟨7, by decide⟩) (by decide)
    · exact tRed ⟨77, by decide⟩ (tMasked ⟨8, by decide⟩) (by decide)
    · exact tRed ⟨80, by decide⟩ (tMasked ⟨9, by decide⟩) (by decide)
  · intro ⟨iv, hiv⟩; dsimp only [ds]; interval_cases iv
    · rw [tScript_masked_0]; exact tr_probe_53
    · rw [tScript_masked_1]; exact tr_probe_56
    · rw [tScript_masked_2]; exact tr_probe_59
    · rw [tScript_masked_3]; exact tr_probe_62
    · rw [tScript_masked_4]; exact tr_probe_65
    · rw [tScript_masked_5]; exact tr_probe_68
    · rw [tScript_masked_6]; exact tr_probe_71
    · rw [tScript_masked_7]; exact tr_probe_74
    · rw [tScript_masked_8]; exact tr_probe_77
    · rw [tScript_masked_9]; exact tr_probe_80

private theorem tRead_finalRounds :
    Online.readCoins v2EquivF_comp v2Geometry v2Packing_comp tr tRecorded .finalRounds =
      some (fun i : Fin 6 => (tFinalR i).toF) := by
  unfold Online.readCoins; dsimp only
  let ds : Fin 6 → RO.Digest := fun i => match i.val with
    | 0 => transDig ⟨173, by decide⟩
    | 1 => transDig ⟨176, by decide⟩
    | 2 => transDig ⟨179, by decide⟩
    | 3 => transDig ⟨182, by decide⟩
    | 4 => transDig ⟨185, by decide⟩
    | _ => transDig ⟨188, by decide⟩
  have hcol := collect_eq_some v2EquivF_comp
    (fun j : Fin 6 => probe v2EquivF_comp tr (Run.script tRecorded .finalRounds j.val).pos .finalRounds j (0 : Fin 1)) ds ?_
  · rw [hcol]; congr 1; funext ⟨iv, hiv⟩; dsimp only [ds]; interval_cases iv
    · exact tRed ⟨173, by decide⟩ (tFinalR ⟨0, by decide⟩) (by decide)
    · exact tRed ⟨176, by decide⟩ (tFinalR ⟨1, by decide⟩) (by decide)
    · exact tRed ⟨179, by decide⟩ (tFinalR ⟨2, by decide⟩) (by decide)
    · exact tRed ⟨182, by decide⟩ (tFinalR ⟨3, by decide⟩) (by decide)
    · exact tRed ⟨185, by decide⟩ (tFinalR ⟨4, by decide⟩) (by decide)
    · exact tRed ⟨188, by decide⟩ (tFinalR ⟨5, by decide⟩) (by decide)
  · intro ⟨iv, hiv⟩; dsimp only [ds]; interval_cases iv
    · rw [tScript_finalRounds_0]; exact tr_probe_173
    · rw [tScript_finalRounds_1]; exact tr_probe_176
    · rw [tScript_finalRounds_2]; exact tr_probe_179
    · rw [tScript_finalRounds_3]; exact tr_probe_182
    · rw [tScript_finalRounds_4]; exact tr_probe_185
    · rw [tScript_finalRounds_5]; exact tr_probe_188

private noncomputable def tOodOut (i : Fin 3) : Outside Record.excluded :=
  match i.val with
  | 0 => ⟨tOod_0.toF, not_mem_excluded_of_c1_ne_zero tOod_0 (by decide)⟩
  | 1 => ⟨tOod_1.toF, not_mem_excluded_of_c1_ne_zero tOod_1 (by decide)⟩
  | _ => ⟨tOod_2.toF, not_mem_excluded_of_c1_ne_zero tOod_2 (by decide)⟩

private theorem tRead_ood :
    Online.readCoins v2EquivF_comp v2Geometry v2Packing_comp tr tRecorded .ood =
      some (tOodOut 0, tOodOut 1, tOodOut 2) := by
  refine readCoins_nonRound_eq v2EquivF_comp v2Geometry v2Packing_comp tr tRecorded .ood
    (by decide) (by decide) tOodOut ?_
  intro k; rw [tScript_ood_0]; dsimp only
  fin_cases k
  · exact outside_zero_eq tr_probe_83 (tRed _ _ (by decide)) (by decide)
  · exact outside_zero_eq tr_probe_84 (tRed _ _ (by decide)) (by decide)
  · exact outside_zero_eq tr_probe_85 (tRed _ _ (by decide)) (by decide)

private theorem tRead_affineBatch :
    Online.readCoins v2EquivF_comp v2Geometry v2Packing_comp tr tRecorded .affineBatch =
      some (fun j : Fin 29 => (tAffine j).toG) := by
  let v : Fin 58 → F := fun k =>
    let g := tAffine ⟨k.val / 2, by have := k.isLt; omega⟩
    if k.val % 2 = 0 then g.lo.toF else g.hi.toF
  have hpack : v2Packing_comp .affineBatch v = fun j : Fin 29 => (tAffine j).toG := by
    funext j
    change g10EquivPair (fun b : Fin 2 => v ⟨2 * j.val + b.val, by omega⟩) = (tAffine j).toG
    have hfun : (fun b : Fin 2 => v ⟨2 * j.val + b.val, by omega⟩) =
        fun b : Fin 2 => if b.val = 0 then (tAffine j).lo.toF else (tAffine j).hi.toF := by
      funext b; fin_cases b
      · simp [v]
      · simp [v, show (2 * j.val + 1) / 2 = j.val by omega, show (2 * j.val + 1) % 2 = 1 by omega]
    rw [hfun, g10EquivPair_apply]
  have hv_lo (k : ℕ) (hk : k < 58) (j : Fin 29) (heq : k = 2 * j.val) :
      v ⟨k, hk⟩ = (tAffine j).lo.toF := by
    subst heq; simp [v]
  have hv_hi (k : ℕ) (hk : k < 58) (j : Fin 29) (heq : k = 2 * j.val + 1) :
      v ⟨k, hk⟩ = (tAffine j).hi.toF := by
    subst heq; simp [v, show (2 * j.val + 1) / 2 = j.val by omega, show (2 * j.val + 1) % 2 = 1 by omega]
  rw [← hpack]
  refine readCoins_nonRound_eq v2EquivF_comp v2Geometry v2Packing_comp tr tRecorded .affineBatch
    (by decide) (by decide) v ?_
  intro ⟨kv, hkv⟩; have hkv' : kv < 58 := hkv; rw [tScript_affineBatch_0]; interval_cases kv
  · rw [hv_lo 0 hkv' ⟨0, by decide⟩ rfl]; exact ⟨transDig ⟨89, by decide⟩, tr_probe_89, tRed ⟨89, by decide⟩ (tAffine ⟨0, by decide⟩).lo (by decide)⟩
  · rw [hv_hi 1 hkv' ⟨0, by decide⟩ rfl]; exact ⟨transDig ⟨90, by decide⟩, tr_probe_90, tRed ⟨90, by decide⟩ (tAffine ⟨0, by decide⟩).hi (by decide)⟩
  · rw [hv_lo 2 hkv' ⟨1, by decide⟩ rfl]; exact ⟨transDig ⟨91, by decide⟩, tr_probe_91, tRed ⟨91, by decide⟩ (tAffine ⟨1, by decide⟩).lo (by decide)⟩
  · rw [hv_hi 3 hkv' ⟨1, by decide⟩ rfl]; exact ⟨transDig ⟨92, by decide⟩, tr_probe_92, tRed ⟨92, by decide⟩ (tAffine ⟨1, by decide⟩).hi (by decide)⟩
  · rw [hv_lo 4 hkv' ⟨2, by decide⟩ rfl]; exact ⟨transDig ⟨93, by decide⟩, tr_probe_93, tRed ⟨93, by decide⟩ (tAffine ⟨2, by decide⟩).lo (by decide)⟩
  · rw [hv_hi 5 hkv' ⟨2, by decide⟩ rfl]; exact ⟨transDig ⟨94, by decide⟩, tr_probe_94, tRed ⟨94, by decide⟩ (tAffine ⟨2, by decide⟩).hi (by decide)⟩
  · rw [hv_lo 6 hkv' ⟨3, by decide⟩ rfl]; exact ⟨transDig ⟨95, by decide⟩, tr_probe_95, tRed ⟨95, by decide⟩ (tAffine ⟨3, by decide⟩).lo (by decide)⟩
  · rw [hv_hi 7 hkv' ⟨3, by decide⟩ rfl]; exact ⟨transDig ⟨96, by decide⟩, tr_probe_96, tRed ⟨96, by decide⟩ (tAffine ⟨3, by decide⟩).hi (by decide)⟩
  · rw [hv_lo 8 hkv' ⟨4, by decide⟩ rfl]; exact ⟨transDig ⟨97, by decide⟩, tr_probe_97, tRed ⟨97, by decide⟩ (tAffine ⟨4, by decide⟩).lo (by decide)⟩
  · rw [hv_hi 9 hkv' ⟨4, by decide⟩ rfl]; exact ⟨transDig ⟨98, by decide⟩, tr_probe_98, tRed ⟨98, by decide⟩ (tAffine ⟨4, by decide⟩).hi (by decide)⟩
  · rw [hv_lo 10 hkv' ⟨5, by decide⟩ rfl]; exact ⟨transDig ⟨99, by decide⟩, tr_probe_99, tRed ⟨99, by decide⟩ (tAffine ⟨5, by decide⟩).lo (by decide)⟩
  · rw [hv_hi 11 hkv' ⟨5, by decide⟩ rfl]; exact ⟨transDig ⟨100, by decide⟩, tr_probe_100, tRed ⟨100, by decide⟩ (tAffine ⟨5, by decide⟩).hi (by decide)⟩
  · rw [hv_lo 12 hkv' ⟨6, by decide⟩ rfl]; exact ⟨transDig ⟨101, by decide⟩, tr_probe_101, tRed ⟨101, by decide⟩ (tAffine ⟨6, by decide⟩).lo (by decide)⟩
  · rw [hv_hi 13 hkv' ⟨6, by decide⟩ rfl]; exact ⟨transDig ⟨102, by decide⟩, tr_probe_102, tRed ⟨102, by decide⟩ (tAffine ⟨6, by decide⟩).hi (by decide)⟩
  · rw [hv_lo 14 hkv' ⟨7, by decide⟩ rfl]; exact ⟨transDig ⟨103, by decide⟩, tr_probe_103, tRed ⟨103, by decide⟩ (tAffine ⟨7, by decide⟩).lo (by decide)⟩
  · rw [hv_hi 15 hkv' ⟨7, by decide⟩ rfl]; exact ⟨transDig ⟨104, by decide⟩, tr_probe_104, tRed ⟨104, by decide⟩ (tAffine ⟨7, by decide⟩).hi (by decide)⟩
  · rw [hv_lo 16 hkv' ⟨8, by decide⟩ rfl]; exact ⟨transDig ⟨105, by decide⟩, tr_probe_105, tRed ⟨105, by decide⟩ (tAffine ⟨8, by decide⟩).lo (by decide)⟩
  · rw [hv_hi 17 hkv' ⟨8, by decide⟩ rfl]; exact ⟨transDig ⟨106, by decide⟩, tr_probe_106, tRed ⟨106, by decide⟩ (tAffine ⟨8, by decide⟩).hi (by decide)⟩
  · rw [hv_lo 18 hkv' ⟨9, by decide⟩ rfl]; exact ⟨transDig ⟨107, by decide⟩, tr_probe_107, tRed ⟨107, by decide⟩ (tAffine ⟨9, by decide⟩).lo (by decide)⟩
  · rw [hv_hi 19 hkv' ⟨9, by decide⟩ rfl]; exact ⟨transDig ⟨108, by decide⟩, tr_probe_108, tRed ⟨108, by decide⟩ (tAffine ⟨9, by decide⟩).hi (by decide)⟩
  · rw [hv_lo 20 hkv' ⟨10, by decide⟩ rfl]; exact ⟨transDig ⟨109, by decide⟩, tr_probe_109, tRed ⟨109, by decide⟩ (tAffine ⟨10, by decide⟩).lo (by decide)⟩
  · rw [hv_hi 21 hkv' ⟨10, by decide⟩ rfl]; exact ⟨transDig ⟨110, by decide⟩, tr_probe_110, tRed ⟨110, by decide⟩ (tAffine ⟨10, by decide⟩).hi (by decide)⟩
  · rw [hv_lo 22 hkv' ⟨11, by decide⟩ rfl]; exact ⟨transDig ⟨111, by decide⟩, tr_probe_111, tRed ⟨111, by decide⟩ (tAffine ⟨11, by decide⟩).lo (by decide)⟩
  · rw [hv_hi 23 hkv' ⟨11, by decide⟩ rfl]; exact ⟨transDig ⟨112, by decide⟩, tr_probe_112, tRed ⟨112, by decide⟩ (tAffine ⟨11, by decide⟩).hi (by decide)⟩
  · rw [hv_lo 24 hkv' ⟨12, by decide⟩ rfl]; exact ⟨transDig ⟨113, by decide⟩, tr_probe_113, tRed ⟨113, by decide⟩ (tAffine ⟨12, by decide⟩).lo (by decide)⟩
  · rw [hv_hi 25 hkv' ⟨12, by decide⟩ rfl]; exact ⟨transDig ⟨114, by decide⟩, tr_probe_114, tRed ⟨114, by decide⟩ (tAffine ⟨12, by decide⟩).hi (by decide)⟩
  · rw [hv_lo 26 hkv' ⟨13, by decide⟩ rfl]; exact ⟨transDig ⟨115, by decide⟩, tr_probe_115, tRed ⟨115, by decide⟩ (tAffine ⟨13, by decide⟩).lo (by decide)⟩
  · rw [hv_hi 27 hkv' ⟨13, by decide⟩ rfl]; exact ⟨transDig ⟨116, by decide⟩, tr_probe_116, tRed ⟨116, by decide⟩ (tAffine ⟨13, by decide⟩).hi (by decide)⟩
  · rw [hv_lo 28 hkv' ⟨14, by decide⟩ rfl]; exact ⟨transDig ⟨117, by decide⟩, tr_probe_117, tRed ⟨117, by decide⟩ (tAffine ⟨14, by decide⟩).lo (by decide)⟩
  · rw [hv_hi 29 hkv' ⟨14, by decide⟩ rfl]; exact ⟨transDig ⟨118, by decide⟩, tr_probe_118, tRed ⟨118, by decide⟩ (tAffine ⟨14, by decide⟩).hi (by decide)⟩
  · rw [hv_lo 30 hkv' ⟨15, by decide⟩ rfl]; exact ⟨transDig ⟨119, by decide⟩, tr_probe_119, tRed ⟨119, by decide⟩ (tAffine ⟨15, by decide⟩).lo (by decide)⟩
  · rw [hv_hi 31 hkv' ⟨15, by decide⟩ rfl]; exact ⟨transDig ⟨120, by decide⟩, tr_probe_120, tRed ⟨120, by decide⟩ (tAffine ⟨15, by decide⟩).hi (by decide)⟩
  · rw [hv_lo 32 hkv' ⟨16, by decide⟩ rfl]; exact ⟨transDig ⟨121, by decide⟩, tr_probe_121, tRed ⟨121, by decide⟩ (tAffine ⟨16, by decide⟩).lo (by decide)⟩
  · rw [hv_hi 33 hkv' ⟨16, by decide⟩ rfl]; exact ⟨transDig ⟨122, by decide⟩, tr_probe_122, tRed ⟨122, by decide⟩ (tAffine ⟨16, by decide⟩).hi (by decide)⟩
  · rw [hv_lo 34 hkv' ⟨17, by decide⟩ rfl]; exact ⟨transDig ⟨123, by decide⟩, tr_probe_123, tRed ⟨123, by decide⟩ (tAffine ⟨17, by decide⟩).lo (by decide)⟩
  · rw [hv_hi 35 hkv' ⟨17, by decide⟩ rfl]; exact ⟨transDig ⟨124, by decide⟩, tr_probe_124, tRed ⟨124, by decide⟩ (tAffine ⟨17, by decide⟩).hi (by decide)⟩
  · rw [hv_lo 36 hkv' ⟨18, by decide⟩ rfl]; exact ⟨transDig ⟨125, by decide⟩, tr_probe_125, tRed ⟨125, by decide⟩ (tAffine ⟨18, by decide⟩).lo (by decide)⟩
  · rw [hv_hi 37 hkv' ⟨18, by decide⟩ rfl]; exact ⟨transDig ⟨126, by decide⟩, tr_probe_126, tRed ⟨126, by decide⟩ (tAffine ⟨18, by decide⟩).hi (by decide)⟩
  · rw [hv_lo 38 hkv' ⟨19, by decide⟩ rfl]; exact ⟨transDig ⟨127, by decide⟩, tr_probe_127, tRed ⟨127, by decide⟩ (tAffine ⟨19, by decide⟩).lo (by decide)⟩
  · rw [hv_hi 39 hkv' ⟨19, by decide⟩ rfl]; exact ⟨transDig ⟨128, by decide⟩, tr_probe_128, tRed ⟨128, by decide⟩ (tAffine ⟨19, by decide⟩).hi (by decide)⟩
  · rw [hv_lo 40 hkv' ⟨20, by decide⟩ rfl]; exact ⟨transDig ⟨129, by decide⟩, tr_probe_129, tRed ⟨129, by decide⟩ (tAffine ⟨20, by decide⟩).lo (by decide)⟩
  · rw [hv_hi 41 hkv' ⟨20, by decide⟩ rfl]; exact ⟨transDig ⟨130, by decide⟩, tr_probe_130, tRed ⟨130, by decide⟩ (tAffine ⟨20, by decide⟩).hi (by decide)⟩
  · rw [hv_lo 42 hkv' ⟨21, by decide⟩ rfl]; exact ⟨transDig ⟨131, by decide⟩, tr_probe_131, tRed ⟨131, by decide⟩ (tAffine ⟨21, by decide⟩).lo (by decide)⟩
  · rw [hv_hi 43 hkv' ⟨21, by decide⟩ rfl]; exact ⟨transDig ⟨132, by decide⟩, tr_probe_132, tRed ⟨132, by decide⟩ (tAffine ⟨21, by decide⟩).hi (by decide)⟩
  · rw [hv_lo 44 hkv' ⟨22, by decide⟩ rfl]; exact ⟨transDig ⟨133, by decide⟩, tr_probe_133, tRed ⟨133, by decide⟩ (tAffine ⟨22, by decide⟩).lo (by decide)⟩
  · rw [hv_hi 45 hkv' ⟨22, by decide⟩ rfl]; exact ⟨transDig ⟨134, by decide⟩, tr_probe_134, tRed ⟨134, by decide⟩ (tAffine ⟨22, by decide⟩).hi (by decide)⟩
  · rw [hv_lo 46 hkv' ⟨23, by decide⟩ rfl]; exact ⟨transDig ⟨135, by decide⟩, tr_probe_135, tRed ⟨135, by decide⟩ (tAffine ⟨23, by decide⟩).lo (by decide)⟩
  · rw [hv_hi 47 hkv' ⟨23, by decide⟩ rfl]; exact ⟨transDig ⟨136, by decide⟩, tr_probe_136, tRed ⟨136, by decide⟩ (tAffine ⟨23, by decide⟩).hi (by decide)⟩
  · rw [hv_lo 48 hkv' ⟨24, by decide⟩ rfl]; exact ⟨transDig ⟨137, by decide⟩, tr_probe_137, tRed ⟨137, by decide⟩ (tAffine ⟨24, by decide⟩).lo (by decide)⟩
  · rw [hv_hi 49 hkv' ⟨24, by decide⟩ rfl]; exact ⟨transDig ⟨138, by decide⟩, tr_probe_138, tRed ⟨138, by decide⟩ (tAffine ⟨24, by decide⟩).hi (by decide)⟩
  · rw [hv_lo 50 hkv' ⟨25, by decide⟩ rfl]; exact ⟨transDig ⟨139, by decide⟩, tr_probe_139, tRed ⟨139, by decide⟩ (tAffine ⟨25, by decide⟩).lo (by decide)⟩
  · rw [hv_hi 51 hkv' ⟨25, by decide⟩ rfl]; exact ⟨transDig ⟨140, by decide⟩, tr_probe_140, tRed ⟨140, by decide⟩ (tAffine ⟨25, by decide⟩).hi (by decide)⟩
  · rw [hv_lo 52 hkv' ⟨26, by decide⟩ rfl]; exact ⟨transDig ⟨141, by decide⟩, tr_probe_141, tRed ⟨141, by decide⟩ (tAffine ⟨26, by decide⟩).lo (by decide)⟩
  · rw [hv_hi 53 hkv' ⟨26, by decide⟩ rfl]; exact ⟨transDig ⟨142, by decide⟩, tr_probe_142, tRed ⟨142, by decide⟩ (tAffine ⟨26, by decide⟩).hi (by decide)⟩
  · rw [hv_lo 54 hkv' ⟨27, by decide⟩ rfl]; exact ⟨transDig ⟨143, by decide⟩, tr_probe_143, tRed ⟨143, by decide⟩ (tAffine ⟨27, by decide⟩).lo (by decide)⟩
  · rw [hv_hi 55 hkv' ⟨27, by decide⟩ rfl]; exact ⟨transDig ⟨144, by decide⟩, tr_probe_144, tRed ⟨144, by decide⟩ (tAffine ⟨27, by decide⟩).hi (by decide)⟩
  · rw [hv_lo 56 hkv' ⟨28, by decide⟩ rfl]; exact ⟨transDig ⟨145, by decide⟩, tr_probe_145, tRed ⟨145, by decide⟩ (tAffine ⟨28, by decide⟩).lo (by decide)⟩
  · rw [hv_hi 57 hkv' ⟨28, by decide⟩ rfl]; exact ⟨transDig ⟨146, by decide⟩, tr_probe_146, tRed ⟨146, by decide⟩ (tAffine ⟨28, by decide⟩).hi (by decide)⟩

private theorem tRead_fold₀ :
    Online.readCoins v2EquivF_comp v2Geometry v2Packing_comp tr tRecorded .fold₀ =
      some tFold0.toG := by
  let v : Fin 2 → F := fun b => if b.val = 0 then tFold0.lo.toF else tFold0.hi.toF
  have hpack : v2Packing_comp .fold₀ v = tFold0.toG := g10EquivPair_apply tFold0.lo tFold0.hi
  rw [← hpack]
  refine readCoins_nonRound_eq v2EquivF_comp v2Geometry v2Packing_comp tr tRecorded .fold₀
    (by decide) (by decide) v ?_
  intro b; rw [tScript_fold₀_0]; dsimp only [v]
  fin_cases b
  · exact ⟨transDig ⟨152, by decide⟩, tr_probe_152, tRed _ _ (by decide)⟩
  · exact ⟨transDig ⟨153, by decide⟩, tr_probe_153, tRed _ _ (by decide)⟩


private theorem tRead_fold₁ :
    Online.readCoins v2EquivF_comp v2Geometry v2Packing_comp tr tRecorded .fold₁ =
      some tFold1.toG := by
  let v : Fin 2 → F := fun b => if b.val = 0 then tFold1.lo.toF else tFold1.hi.toF
  have hpack : v2Packing_comp .fold₁ v = tFold1.toG := g10EquivPair_apply tFold1.lo tFold1.hi
  rw [← hpack]
  refine readCoins_nonRound_eq v2EquivF_comp v2Geometry v2Packing_comp tr tRecorded .fold₁
    (by decide) (by decide) v ?_
  intro b; rw [tScript_fold₁_0]; dsimp only [v]
  fin_cases b
  · exact ⟨transDig ⟨156, by decide⟩, tr_probe_156, tRed _ _ (by decide)⟩
  · exact ⟨transDig ⟨157, by decide⟩, tr_probe_157, tRed _ _ (by decide)⟩


private def tScanList : List Line₁ :=
  scanLines3 (transDig ⟨160, by decide⟩) (transDig ⟨162, by decide⟩) (transDig ⟨164, by decide⟩)

private theorem tScanList_len : tScanList.length = 21 := by decide
private theorem tScanList_nodup : tScanList.Nodup := by decide
private theorem tScanList_ofFn : tScanList = List.ofFn transferOrd := by decide

private theorem tScanList_eq_ord (i : Fin 21) :
    tScanList[i.val]'(by rw [tScanList_len]; exact i.isLt) = transferOrd i := by
  simp only [tScanList_ofFn, List.getElem_ofFn]

private theorem tScanCore :
    partialScanOrdered 64 (Partial.unpack (probe v2EquivF_comp tr (Run.script tRecorded .queries 0).pos .queries (0 : Fin 1))) [] =
      some tScanList ∧
    Partial.scan 64 (Partial.unpack (probe v2EquivF_comp tr (Run.script tRecorded .queries 0).pos .queries (0 : Fin 1))) ∅ =
      some tScanList.toFinset ∧
    tScanList.toFinset.card = 21 := by
  rw [tScript_queries_0]; dsimp only
  exact scan_3blocks tr_probe_160 tr_probe_162 tr_probe_164 tScanList_len tScanList_nodup

private noncomputable def tSample : Sample :=
  ⟨_, by rw [Finset.mem_powersetCard_univ]; exact tScanCore.2.2⟩

private theorem tRead_queries :
    Online.readCoins v2EquivF_comp v2Geometry v2Packing_comp tr tRecorded .queries =
      some tSample := by
  refine readCoins_nonRound_eq v2EquivF_comp v2Geometry v2Packing_comp tr tRecorded .queries
    (by decide) (by decide) (fun _ : Fin 1 => tSample) ?_
  exact tScanCore.2.1

theorem tSuccess : ∀ i, (Online.readCoins v2EquivF_comp v2Geometry v2Packing_comp tr tRecorded i).isSome := by
  intro i; cases i
  case copy => rw [tRead_copy]; rfl
  case theta => rw [tRead_theta]; rfl
  case equality => rw [tRead_equality]; rfl
  case mu => rw [tRead_mu]; rfl
  case eta => rw [tRead_eta]; rfl
  case masked => rw [tRead_masked]; rfl
  case ood => rw [tRead_ood]; rfl
  case affineBatch => rw [tRead_affineBatch]; rfl
  case kappa => rw [tRead_kappa]; rfl
  case fold₀ => rw [tRead_fold₀]; rfl
  case fold₁ => rw [tRead_fold₁]; rfl
  case queries => rw [tRead_queries]; rfl
  case residual => rw [tRead_residual]; rfl
  case finalBatch => rw [tRead_finalBatch]; rfl
  case finalRounds => rw [tRead_finalRounds]; rfl

noncomputable def tLeaves : Leaves Bytes := leavesOfOrd tProof transferOrd

noncomputable def tAttempt : Attempt v2Geometry 2517 :=
  Online.attempt v2EquivF_comp v2Geometry v2Packing_comp tr tRecorded tSuccess tLeaves

private theorem tAttempt_w_eq (i : Test) (x : (Game v2Geometry Record.excluded i).coins)
    (h : Online.readCoins v2EquivF_comp v2Geometry v2Packing_comp tr tRecorded i = some x) :
    tAttempt.w i = x :=
  tOption_get_eq h

theorem tW_copy : (tAttempt.w .copy : (F × F) × (F × F)) =
    ((tCopy_0.toF, tCopy_1.toF), (tCopy_2.toF, tCopy_3.toF)) :=
  tAttempt_w_eq .copy _ tRead_copy

theorem tW_theta : (tAttempt.w .theta : F) = tTheta.toF :=
  tAttempt_w_eq .theta _ tRead_theta

theorem tW_equality : (tAttempt.w .equality : Fin 10 → F) = fun i => (tEq i).toF :=
  tAttempt_w_eq .equality _ tRead_equality

theorem tW_mu : (tAttempt.w .mu : F) = tMu.toF :=
  tAttempt_w_eq .mu _ tRead_mu

theorem tW_eta : (tAttempt.w .eta : F) = tEta.toF :=
  tAttempt_w_eq .eta _ tRead_eta

theorem tW_masked : (tAttempt.w .masked : Fin 10 → F) = fun i => (tMasked i).toF :=
  tAttempt_w_eq .masked _ tRead_masked

theorem tW_ood : IOP.points v2Geometry Record.excluded tAttempt.w =
    (tOod_0.toF, tOod_1.toF, tOod_2.toF) := by
  have h : (tAttempt.w .ood : Triple (Outside Record.excluded)) = (tOodOut 0, tOodOut 1, tOodOut 2) :=
    tAttempt_w_eq .ood _ tRead_ood
  unfold IOP.points; rw [h]; rfl

theorem tW_affineBatch : (tAttempt.w .affineBatch : Coeff G) = fun j => (tAffine j).toG :=
  tAttempt_w_eq .affineBatch _ tRead_affineBatch

theorem tW_kappa : (tAttempt.w .kappa : F) = tKappa.toF :=
  tAttempt_w_eq .kappa _ tRead_kappa

theorem tW_fold0 : (tAttempt.w .fold₀ : G) = tFold0.toG :=
  tAttempt_w_eq .fold₀ _ tRead_fold₀

theorem tW_fold1 : (tAttempt.w .fold₁ : G) = tFold1.toG :=
  tAttempt_w_eq .fold₁ _ tRead_fold₁

private theorem tW_queries : tAttempt.w .queries = tSample :=
  tAttempt_w_eq .queries tSample tRead_queries

theorem tW_queries_set : (tAttempt.w .queries : Sample).val = Finset.univ.image transferOrd := by
  rw [tW_queries]
  ext u
  dsimp only [tSample]
  rw [List.mem_toFinset, tScanList_ofFn, List.mem_ofFn]
  simp only [Finset.mem_image, Finset.mem_univ, true_and]

theorem tW_residual : (tAttempt.w .residual : F) = tResidual.toF :=
  tAttempt_w_eq .residual _ tRead_residual

theorem tW_finalBatch : (tAttempt.w .finalBatch : F) = tFinalBatch.toF :=
  tAttempt_w_eq .finalBatch _ tRead_finalBatch

theorem tW_finalRounds : (tAttempt.w .finalRounds : Fin 6 → F) = fun i => (tFinalR i).toF :=
  tAttempt_w_eq .finalRounds _ tRead_finalRounds

theorem tScanTuple :
    traceScanTuple v2EquivF_comp tr (Run.script tRecorded .queries 0).pos = some transferOrd := by
  have h := traceScanTuple_of_partial tScanCore.1 tScanList_len
  rw [h]; congr 1; funext i; exact tScanList_eq_ord i

theorem tDistinct :
    let o := IOP.points v2Geometry Record.excluded tAttempt.w
    o.1 ≠ o.2.1 ∧ o.1 ≠ o.2.2 ∧ o.2.1 ≠ o.2.2 := by
  dsimp only
  rw [tW_ood]
  refine ⟨fun h => absurd (F5.toF_injective h) (by decide),
          fun h => absurd (F5.toF_injective h) (by decide),
          fun h => absurd (F5.toF_injective h) (by decide)⟩

#print axioms tSuccess
#print axioms tScanTuple
#print axioms tDistinct
end V2Model.B3Replay
