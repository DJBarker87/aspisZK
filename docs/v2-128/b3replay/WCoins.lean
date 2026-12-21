import b3replay.WRecord
import b3replay.RouteAll

/-!
# W coin extraction (`readCoins`, `Attempt`, `traceScanTuple`, and `OrderedAccept.distinct`)
-/

namespace V2Model.B3Replay
open V2.Sound V2.Sound.IOP V2.Sound.RO V2.Sound.RO.Exchange
open V2.Sound.RO.Exchange.Strict V2.Sound.RO.Exchange.Strict.Sequential
open V2.Sound.RO.Exchange.Strict.Run V2.Sound.RO.Exchange.Strict.Run.Online
open V2.Sound.Concrete V2.Sound.Geom V2.Sound.GeomDec V2.Cost V2.Cost2 V2.Refine.Fwd8
open scoped Classical V2.Sound.Concrete

set_option autoImplicit false
set_option maxRecDepth 4096

def wCopy_0 : F5 := (⟨76323053, 1933514141, 747168054, 1682884833, 557067165⟩ : F5)
def wCopy_1 : F5 := (⟨1813178390, 823087284, 448637747, 1099639317, 1875210511⟩ : F5)
def wCopy_2 : F5 := (⟨480592752, 725887043, 700586572, 409007441, 2104227884⟩ : F5)
def wCopy_3 : F5 := (⟨935012827, 1056256746, 17626115, 300471869, 918778126⟩ : F5)
def wTheta : F5 := (⟨1967550122, 304231411, 495367061, 1841634447, 1956512809⟩ : F5)
def wEq (i : Fin 10) : F5 := match i.val with
  | 0 => (⟨655930703, 446278425, 1248200533, 1762038180, 106612523⟩ : F5)
  | 1 => (⟨1140468595, 1937076964, 1007169578, 1554026260, 61172783⟩ : F5)
  | 2 => (⟨1027406975, 1800024650, 1739704343, 1925327310, 1841922821⟩ : F5)
  | 3 => (⟨469592997, 1886062044, 532850959, 1900163327, 1123965342⟩ : F5)
  | 4 => (⟨275429856, 1311908028, 1804663265, 4352120, 1396325069⟩ : F5)
  | 5 => (⟨1989326022, 957485385, 567017063, 496261963, 1385654847⟩ : F5)
  | 6 => (⟨1221742682, 604149668, 684424451, 1981423376, 668148822⟩ : F5)
  | 7 => (⟨680326740, 858420985, 161363560, 573394268, 1907843378⟩ : F5)
  | 8 => (⟨228339378, 1142365572, 1101640585, 1869999831, 1943794981⟩ : F5)
  | _ => (⟨1707955702, 1817774285, 238723673, 1813627795, 1210457469⟩ : F5)
def wMu : F5 := (⟨94993752, 912634130, 1641402464, 1568336865, 1652704646⟩ : F5)
def wEta : F5 := (⟨1412896305, 112037222, 1618040858, 1225138198, 1926363403⟩ : F5)
def wMasked (i : Fin 10) : F5 := match i.val with
  | 0 => (⟨333137015, 1036857982, 457569470, 1022962428, 496740689⟩ : F5)
  | 1 => (⟨1463550212, 1850228699, 1544817925, 721592895, 150429368⟩ : F5)
  | 2 => (⟨1682197509, 1815664678, 912422079, 836621357, 1667722044⟩ : F5)
  | 3 => (⟨62420082, 619740732, 1068703615, 1411639271, 1946509173⟩ : F5)
  | 4 => (⟨1723110431, 1318803907, 1803891908, 1838994938, 188557175⟩ : F5)
  | 5 => (⟨1897496562, 1876134458, 319680744, 458847783, 905309001⟩ : F5)
  | 6 => (⟨784242949, 1750240291, 658171905, 1798124616, 1832473097⟩ : F5)
  | 7 => (⟨1954409233, 538791423, 1354343722, 1280077666, 1156294220⟩ : F5)
  | 8 => (⟨1674113257, 1919150092, 1981580728, 1910199631, 588610631⟩ : F5)
  | _ => (⟨1104674579, 2087634493, 2009143721, 1972432495, 1901217078⟩ : F5)
def wOod_0 : F5 := (⟨383338625, 525796037, 1797402456, 1409157333, 527803495⟩ : F5)
def wOod_1 : F5 := (⟨2069470668, 295749441, 2009351193, 663954367, 1050753888⟩ : F5)
def wOod_2 : F5 := (⟨302673777, 1796578525, 1041874577, 73553712, 179348725⟩ : F5)
def wAffine (i : Fin 29) : G10 := match i.val with
  | 0 => (⟨(⟨1667224494, 1933194397, 1515250649, 1665562489, 1273664637⟩ : F5), (⟨2032124100, 508879563, 1680088560, 1495881896, 1849981290⟩ : F5)⟩ : G10)
  | 1 => (⟨(⟨609585, 148779478, 1816360036, 1403264400, 244575303⟩ : F5), (⟨1878601659, 970459141, 544860403, 555852779, 468396158⟩ : F5)⟩ : G10)
  | 2 => (⟨(⟨1568730029, 2126727957, 94389346, 403086261, 1347837139⟩ : F5), (⟨171848616, 1401865778, 252509723, 1735544683, 735860267⟩ : F5)⟩ : G10)
  | 3 => (⟨(⟨1275735433, 2112085867, 1567327969, 964987040, 1290068561⟩ : F5), (⟨1183414898, 2064890880, 1575829713, 847097844, 86166892⟩ : F5)⟩ : G10)
  | 4 => (⟨(⟨1116003977, 237038450, 178296207, 910835648, 1002529617⟩ : F5), (⟨705145124, 538278272, 533987078, 1793345403, 226726946⟩ : F5)⟩ : G10)
  | 5 => (⟨(⟨160242662, 1299096446, 1080365903, 261575814, 1581672323⟩ : F5), (⟨1052108048, 1393811649, 2032456961, 1080959700, 1271779695⟩ : F5)⟩ : G10)
  | 6 => (⟨(⟨1788124938, 617590977, 1409753157, 2091166416, 1879679967⟩ : F5), (⟨847070287, 1492778921, 223873848, 541566488, 1652869485⟩ : F5)⟩ : G10)
  | 7 => (⟨(⟨1110547023, 174021672, 1466974004, 1055687376, 1988958883⟩ : F5), (⟨890587242, 918008171, 60612696, 515364950, 1632253593⟩ : F5)⟩ : G10)
  | 8 => (⟨(⟨1682261413, 920981144, 1011100109, 1571930486, 1673670632⟩ : F5), (⟨1367248218, 966853791, 57585879, 271362032, 326031866⟩ : F5)⟩ : G10)
  | 9 => (⟨(⟨342372466, 549357192, 1782565695, 573347365, 326239280⟩ : F5), (⟨1650567190, 802344854, 207290471, 1764400238, 154654465⟩ : F5)⟩ : G10)
  | 10 => (⟨(⟨1268605868, 959875780, 1978394616, 1928919643, 209303212⟩ : F5), (⟨364256615, 1783493438, 2073230352, 636431778, 1342025753⟩ : F5)⟩ : G10)
  | 11 => (⟨(⟨990435480, 1863401968, 1843147053, 1349729628, 590908103⟩ : F5), (⟨830501158, 171071399, 1455322316, 1925602491, 1833563077⟩ : F5)⟩ : G10)
  | 12 => (⟨(⟨733187603, 661246286, 273724329, 1113532471, 1685687926⟩ : F5), (⟨323694680, 599992868, 1361719375, 1804034909, 654846898⟩ : F5)⟩ : G10)
  | 13 => (⟨(⟨1744512686, 1012092126, 1240331645, 761787947, 920881130⟩ : F5), (⟨1239570012, 1771594549, 1934151815, 122362589, 1675787625⟩ : F5)⟩ : G10)
  | 14 => (⟨(⟨532615861, 1470291310, 741248758, 191585722, 967406351⟩ : F5), (⟨460914721, 974980755, 307663404, 836104991, 1491727876⟩ : F5)⟩ : G10)
  | 15 => (⟨(⟨1265462119, 1129398404, 2018236739, 83109571, 1162945488⟩ : F5), (⟨1881065721, 1289020231, 1435614331, 1573216596, 1100336597⟩ : F5)⟩ : G10)
  | 16 => (⟨(⟨1197273873, 1581788555, 182016967, 155634073, 618925536⟩ : F5), (⟨1081103728, 887333506, 1150932862, 790970132, 1375717539⟩ : F5)⟩ : G10)
  | 17 => (⟨(⟨1286070376, 1976308864, 1712610738, 1188014643, 1067536654⟩ : F5), (⟨132123944, 1208852232, 674993332, 1947001420, 366845169⟩ : F5)⟩ : G10)
  | 18 => (⟨(⟨238421406, 1760467532, 1953957152, 126075685, 1013435431⟩ : F5), (⟨923925189, 534451721, 221593689, 1750198496, 610449641⟩ : F5)⟩ : G10)
  | 19 => (⟨(⟨1686848506, 2133717049, 1372694745, 494284939, 1567599695⟩ : F5), (⟨1038725175, 983996887, 1375194137, 580753207, 689737470⟩ : F5)⟩ : G10)
  | 20 => (⟨(⟨17205729, 202943402, 1371850026, 122801316, 278598629⟩ : F5), (⟨826070799, 659948393, 1058542100, 151650289, 680815703⟩ : F5)⟩ : G10)
  | 21 => (⟨(⟨1824037810, 66750852, 533599609, 517846074, 241670562⟩ : F5), (⟨1487806629, 1321431952, 2003517826, 8044181, 1116045485⟩ : F5)⟩ : G10)
  | 22 => (⟨(⟨897035791, 2142872425, 901956091, 763240902, 1052729144⟩ : F5), (⟨1434922917, 548880990, 597044944, 1312276156, 1537161936⟩ : F5)⟩ : G10)
  | 23 => (⟨(⟨1827229365, 948609728, 653232631, 1964218969, 1966136851⟩ : F5), (⟨415034421, 22083382, 925127764, 354074461, 351037827⟩ : F5)⟩ : G10)
  | 24 => (⟨(⟨1666174350, 1911770876, 798856938, 704301127, 1597361303⟩ : F5), (⟨499915146, 68625636, 1773480190, 121825329, 641492502⟩ : F5)⟩ : G10)
  | 25 => (⟨(⟨739375111, 1285133534, 18685297, 157470369, 688409085⟩ : F5), (⟨197880804, 703690893, 1489174655, 1052040437, 1549102005⟩ : F5)⟩ : G10)
  | 26 => (⟨(⟨416184626, 390262750, 2027085346, 704527830, 1915753804⟩ : F5), (⟨1970208810, 1170949855, 1099497363, 1153145524, 135254130⟩ : F5)⟩ : G10)
  | 27 => (⟨(⟨979935321, 2097325277, 1717904512, 1545238143, 678860693⟩ : F5), (⟨689394204, 1389668358, 936935639, 1068315080, 1928481623⟩ : F5)⟩ : G10)
  | _ => (⟨(⟨1190461664, 572966935, 1897413974, 19008437, 1200218657⟩ : F5), (⟨508634856, 557925847, 723011354, 340587054, 758632331⟩ : F5)⟩ : G10)
def wKappa : F5 := (⟨1795015387, 17911428, 1496911944, 20305259, 1188363664⟩ : F5)
def wFold0 : G10 := (⟨(⟨2142097891, 336816028, 1792582438, 1611320261, 2022081001⟩ : F5), (⟨373273620, 558692578, 1793614579, 1819078204, 1977572624⟩ : F5)⟩ : G10)
def wFold1 : G10 := (⟨(⟨1623271330, 2146230370, 1157962552, 642031985, 1784163083⟩ : F5), (⟨911919444, 405399895, 254217337, 1747493359, 121610887⟩ : F5)⟩ : G10)
def wResidual : F5 := (⟨186095636, 1452298500, 1880426473, 2000895964, 1276156483⟩ : F5)
def wFinalBatch : F5 := (⟨691732026, 999471659, 274898363, 1033417009, 1031690031⟩ : F5)
def wFinalR (i : Fin 6) : F5 := match i.val with
  | 0 => (⟨2101111332, 2041974750, 620254158, 1755422971, 1397391128⟩ : F5)
  | 1 => (⟨334141461, 1629965385, 1166181665, 377522840, 700805686⟩ : F5)
  | 2 => (⟨1625886014, 2142847173, 1301472849, 1030017702, 1434607464⟩ : F5)
  | 3 => (⟨596744409, 1251971792, 634663086, 1258354029, 619304151⟩ : F5)
  | 4 => (⟨11225945, 182981174, 1884588019, 1287566121, 43675415⟩ : F5)
  | _ => (⟨1741763294, 1466546194, 493139820, 586067539, 107003283⟩ : F5)

private theorem wRed (i : Fin 380) (a : F5)
    (h : f5OfBaseP ((transDig i).val % p ^ 5) = a) :
    RO.reduce v2EquivF_comp (transDig i) = a.toF := by
  rw [reduce_v2EquivF_comp, h]

private theorem wOption_get_eq {α : Type} {o : Option α} {h : o.isSome} {a : α}
    (heq : o = some a) : o.get h = a := by
  subst heq; rfl

private theorem wRead_copy :
    Online.readCoins v2EquivF_comp v2Geometry v2Packing_comp tr wRecorded .copy =
      some (((wCopy_0.toF, wCopy_1.toF), (wCopy_2.toF, wCopy_3.toF))) := by
  refine readCoins_nonRound_eq v2EquivF_comp v2Geometry v2Packing_comp tr wRecorded .copy
    (by decide) (by decide)
    (fun k : Fin 4 => match k.val with | 0 => wCopy_0.toF | 1 => wCopy_1.toF | 2 => wCopy_2.toF | _ => wCopy_3.toF) ?_
  intro k; rw [wScript_copy_0]; dsimp only
  fin_cases k
  · exact ⟨transDig ⟨192, by decide⟩, tr_probe_192, wRed _ _ (by decide)⟩
  · exact ⟨transDig ⟨195, by decide⟩, tr_probe_195, wRed _ _ (by decide)⟩
  · exact ⟨transDig ⟨198, by decide⟩, tr_probe_198, wRed _ _ (by decide)⟩
  · exact ⟨transDig ⟨201, by decide⟩, tr_probe_201, wRed _ _ (by decide)⟩

private theorem wRead_theta :
    Online.readCoins v2EquivF_comp v2Geometry v2Packing_comp tr wRecorded .theta = some wTheta.toF := by
  refine readCoins_nonRound_eq v2EquivF_comp v2Geometry v2Packing_comp tr wRecorded .theta
    (by decide) (by decide) (fun _ : Fin 1 => wTheta.toF) ?_
  intro k; fin_cases k; rw [wScript_theta_0]; dsimp only
  exact ⟨transDig ⟨204, by decide⟩, tr_probe_204, wRed _ _ (by decide)⟩

private theorem wRead_mu :
    Online.readCoins v2EquivF_comp v2Geometry v2Packing_comp tr wRecorded .mu = some wMu.toF := by
  refine readCoins_nonRound_eq v2EquivF_comp v2Geometry v2Packing_comp tr wRecorded .mu
    (by decide) (by decide) (fun _ : Fin 1 => wMu.toF) ?_
  intro k; fin_cases k; rw [wScript_mu_0]; dsimp only
  exact ⟨transDig ⟨237, by decide⟩, tr_probe_237, wRed _ _ (by decide)⟩

private theorem wRead_eta :
    Online.readCoins v2EquivF_comp v2Geometry v2Packing_comp tr wRecorded .eta = some wEta.toF := by
  refine readCoins_nonRound_eq v2EquivF_comp v2Geometry v2Packing_comp tr wRecorded .eta
    (by decide) (by decide) (fun _ : Fin 1 => wEta.toF) ?_
  intro k; fin_cases k; rw [wScript_eta_0]; dsimp only
  exact ⟨transDig ⟨240, by decide⟩, tr_probe_240, wRed _ _ (by decide)⟩

private theorem wRead_kappa :
    Online.readCoins v2EquivF_comp v2Geometry v2Packing_comp tr wRecorded .kappa = some wKappa.toF := by
  refine readCoins_nonRound_eq v2EquivF_comp v2Geometry v2Packing_comp tr wRecorded .kappa
    (by decide) (by decide) (fun _ : Fin 1 => wKappa.toF) ?_
  intro k; fin_cases k; rw [wScript_kappa_0]; dsimp only
  exact ⟨transDig ⟨339, by decide⟩, tr_probe_339, wRed _ _ (by decide)⟩

private theorem wRead_residual :
    Online.readCoins v2EquivF_comp v2Geometry v2Packing_comp tr wRecorded .residual = some wResidual.toF := by
  refine readCoins_nonRound_eq v2EquivF_comp v2Geometry v2Packing_comp tr wRecorded .residual
    (by decide) (by decide) (fun _ : Fin 1 => wResidual.toF) ?_
  intro k; fin_cases k; rw [wScript_residual_0]; dsimp only
  exact ⟨transDig ⟨357, by decide⟩, tr_probe_357, wRed _ _ (by decide)⟩

private theorem wRead_finalBatch :
    Online.readCoins v2EquivF_comp v2Geometry v2Packing_comp tr wRecorded .finalBatch = some wFinalBatch.toF := by
  refine readCoins_nonRound_eq v2EquivF_comp v2Geometry v2Packing_comp tr wRecorded .finalBatch
    (by decide) (by decide) (fun _ : Fin 1 => wFinalBatch.toF) ?_
  intro k; fin_cases k; rw [wScript_finalBatch_0]; dsimp only
  exact ⟨transDig ⟨360, by decide⟩, tr_probe_360, wRed _ _ (by decide)⟩

private theorem wRead_equality :
    Online.readCoins v2EquivF_comp v2Geometry v2Packing_comp tr wRecorded .equality =
      some (fun i : Fin 10 => (wEq i).toF) := by
  refine readCoins_nonRound_eq v2EquivF_comp v2Geometry v2Packing_comp tr wRecorded .equality
    (by decide) (by decide) (fun i : Fin 10 => (wEq i).toF) ?_
  intro ⟨kv, hkv⟩; have hkv' : kv < 10 := hkv; rw [wScript_equality_0]; dsimp only; interval_cases kv
  · exact ⟨transDig ⟨207, by decide⟩, tr_probe_207, wRed ⟨207, by decide⟩ (wEq ⟨0, by decide⟩) (by decide)⟩
  · exact ⟨transDig ⟨210, by decide⟩, tr_probe_210, wRed ⟨210, by decide⟩ (wEq ⟨1, by decide⟩) (by decide)⟩
  · exact ⟨transDig ⟨213, by decide⟩, tr_probe_213, wRed ⟨213, by decide⟩ (wEq ⟨2, by decide⟩) (by decide)⟩
  · exact ⟨transDig ⟨216, by decide⟩, tr_probe_216, wRed ⟨216, by decide⟩ (wEq ⟨3, by decide⟩) (by decide)⟩
  · exact ⟨transDig ⟨219, by decide⟩, tr_probe_219, wRed ⟨219, by decide⟩ (wEq ⟨4, by decide⟩) (by decide)⟩
  · exact ⟨transDig ⟨222, by decide⟩, tr_probe_222, wRed ⟨222, by decide⟩ (wEq ⟨5, by decide⟩) (by decide)⟩
  · exact ⟨transDig ⟨225, by decide⟩, tr_probe_225, wRed ⟨225, by decide⟩ (wEq ⟨6, by decide⟩) (by decide)⟩
  · exact ⟨transDig ⟨228, by decide⟩, tr_probe_228, wRed ⟨228, by decide⟩ (wEq ⟨7, by decide⟩) (by decide)⟩
  · exact ⟨transDig ⟨231, by decide⟩, tr_probe_231, wRed ⟨231, by decide⟩ (wEq ⟨8, by decide⟩) (by decide)⟩
  · exact ⟨transDig ⟨234, by decide⟩, tr_probe_234, wRed ⟨234, by decide⟩ (wEq ⟨9, by decide⟩) (by decide)⟩

private theorem wRead_masked :
    Online.readCoins v2EquivF_comp v2Geometry v2Packing_comp tr wRecorded .masked =
      some (fun i : Fin 10 => (wMasked i).toF) := by
  unfold Online.readCoins; dsimp only
  let ds : Fin 10 → RO.Digest := fun i => match i.val with
    | 0 => transDig ⟨243, by decide⟩
    | 1 => transDig ⟨246, by decide⟩
    | 2 => transDig ⟨249, by decide⟩
    | 3 => transDig ⟨252, by decide⟩
    | 4 => transDig ⟨255, by decide⟩
    | 5 => transDig ⟨258, by decide⟩
    | 6 => transDig ⟨261, by decide⟩
    | 7 => transDig ⟨264, by decide⟩
    | 8 => transDig ⟨267, by decide⟩
    | _ => transDig ⟨270, by decide⟩
  have hcol := collect_eq_some v2EquivF_comp
    (fun j : Fin 10 => probe v2EquivF_comp tr (Run.script wRecorded .masked j.val).pos .masked j (0 : Fin 1)) ds ?_
  · rw [hcol]; congr 1; funext ⟨iv, hiv⟩; dsimp only [ds]; interval_cases iv
    · exact wRed ⟨243, by decide⟩ (wMasked ⟨0, by decide⟩) (by decide)
    · exact wRed ⟨246, by decide⟩ (wMasked ⟨1, by decide⟩) (by decide)
    · exact wRed ⟨249, by decide⟩ (wMasked ⟨2, by decide⟩) (by decide)
    · exact wRed ⟨252, by decide⟩ (wMasked ⟨3, by decide⟩) (by decide)
    · exact wRed ⟨255, by decide⟩ (wMasked ⟨4, by decide⟩) (by decide)
    · exact wRed ⟨258, by decide⟩ (wMasked ⟨5, by decide⟩) (by decide)
    · exact wRed ⟨261, by decide⟩ (wMasked ⟨6, by decide⟩) (by decide)
    · exact wRed ⟨264, by decide⟩ (wMasked ⟨7, by decide⟩) (by decide)
    · exact wRed ⟨267, by decide⟩ (wMasked ⟨8, by decide⟩) (by decide)
    · exact wRed ⟨270, by decide⟩ (wMasked ⟨9, by decide⟩) (by decide)
  · intro ⟨iv, hiv⟩; dsimp only [ds]; interval_cases iv
    · rw [wScript_masked_0]; exact tr_probe_243
    · rw [wScript_masked_1]; exact tr_probe_246
    · rw [wScript_masked_2]; exact tr_probe_249
    · rw [wScript_masked_3]; exact tr_probe_252
    · rw [wScript_masked_4]; exact tr_probe_255
    · rw [wScript_masked_5]; exact tr_probe_258
    · rw [wScript_masked_6]; exact tr_probe_261
    · rw [wScript_masked_7]; exact tr_probe_264
    · rw [wScript_masked_8]; exact tr_probe_267
    · rw [wScript_masked_9]; exact tr_probe_270

private theorem wRead_finalRounds :
    Online.readCoins v2EquivF_comp v2Geometry v2Packing_comp tr wRecorded .finalRounds =
      some (fun i : Fin 6 => (wFinalR i).toF) := by
  unfold Online.readCoins; dsimp only
  let ds : Fin 6 → RO.Digest := fun i => match i.val with
    | 0 => transDig ⟨363, by decide⟩
    | 1 => transDig ⟨366, by decide⟩
    | 2 => transDig ⟨369, by decide⟩
    | 3 => transDig ⟨372, by decide⟩
    | 4 => transDig ⟨375, by decide⟩
    | _ => transDig ⟨378, by decide⟩
  have hcol := collect_eq_some v2EquivF_comp
    (fun j : Fin 6 => probe v2EquivF_comp tr (Run.script wRecorded .finalRounds j.val).pos .finalRounds j (0 : Fin 1)) ds ?_
  · rw [hcol]; congr 1; funext ⟨iv, hiv⟩; dsimp only [ds]; interval_cases iv
    · exact wRed ⟨363, by decide⟩ (wFinalR ⟨0, by decide⟩) (by decide)
    · exact wRed ⟨366, by decide⟩ (wFinalR ⟨1, by decide⟩) (by decide)
    · exact wRed ⟨369, by decide⟩ (wFinalR ⟨2, by decide⟩) (by decide)
    · exact wRed ⟨372, by decide⟩ (wFinalR ⟨3, by decide⟩) (by decide)
    · exact wRed ⟨375, by decide⟩ (wFinalR ⟨4, by decide⟩) (by decide)
    · exact wRed ⟨378, by decide⟩ (wFinalR ⟨5, by decide⟩) (by decide)
  · intro ⟨iv, hiv⟩; dsimp only [ds]; interval_cases iv
    · rw [wScript_finalRounds_0]; exact tr_probe_363
    · rw [wScript_finalRounds_1]; exact tr_probe_366
    · rw [wScript_finalRounds_2]; exact tr_probe_369
    · rw [wScript_finalRounds_3]; exact tr_probe_372
    · rw [wScript_finalRounds_4]; exact tr_probe_375
    · rw [wScript_finalRounds_5]; exact tr_probe_378

private noncomputable def wOodOut (i : Fin 3) : Outside Record.excluded :=
  match i.val with
  | 0 => ⟨wOod_0.toF, not_mem_excluded_of_c1_ne_zero wOod_0 (by decide)⟩
  | 1 => ⟨wOod_1.toF, not_mem_excluded_of_c1_ne_zero wOod_1 (by decide)⟩
  | _ => ⟨wOod_2.toF, not_mem_excluded_of_c1_ne_zero wOod_2 (by decide)⟩

private theorem wRead_ood :
    Online.readCoins v2EquivF_comp v2Geometry v2Packing_comp tr wRecorded .ood =
      some (wOodOut 0, wOodOut 1, wOodOut 2) := by
  refine readCoins_nonRound_eq v2EquivF_comp v2Geometry v2Packing_comp tr wRecorded .ood
    (by decide) (by decide) wOodOut ?_
  intro k; rw [wScript_ood_0]; dsimp only
  fin_cases k
  · exact outside_zero_eq tr_probe_273 (wRed _ _ (by decide)) (by decide)
  · exact outside_zero_eq tr_probe_274 (wRed _ _ (by decide)) (by decide)
  · exact outside_zero_eq tr_probe_275 (wRed _ _ (by decide)) (by decide)

private theorem wRead_affineBatch :
    Online.readCoins v2EquivF_comp v2Geometry v2Packing_comp tr wRecorded .affineBatch =
      some (fun j : Fin 29 => (wAffine j).toG) := by
  let v : Fin 58 → F := fun k =>
    let g := wAffine ⟨k.val / 2, by have := k.isLt; omega⟩
    if k.val % 2 = 0 then g.lo.toF else g.hi.toF
  have hpack : v2Packing_comp .affineBatch v = fun j : Fin 29 => (wAffine j).toG := by
    funext j
    change g10EquivPair (fun b : Fin 2 => v ⟨2 * j.val + b.val, by omega⟩) = (wAffine j).toG
    have hfun : (fun b : Fin 2 => v ⟨2 * j.val + b.val, by omega⟩) =
        fun b : Fin 2 => if b.val = 0 then (wAffine j).lo.toF else (wAffine j).hi.toF := by
      funext b; fin_cases b
      · simp [v]
      · simp [v, show (2 * j.val + 1) / 2 = j.val by omega, show (2 * j.val + 1) % 2 = 1 by omega]
    rw [hfun, g10EquivPair_apply]
  have hv_lo (k : ℕ) (hk : k < 58) (j : Fin 29) (heq : k = 2 * j.val) :
      v ⟨k, hk⟩ = (wAffine j).lo.toF := by
    subst heq; simp [v]
  have hv_hi (k : ℕ) (hk : k < 58) (j : Fin 29) (heq : k = 2 * j.val + 1) :
      v ⟨k, hk⟩ = (wAffine j).hi.toF := by
    subst heq; simp [v, show (2 * j.val + 1) / 2 = j.val by omega, show (2 * j.val + 1) % 2 = 1 by omega]
  rw [← hpack]
  refine readCoins_nonRound_eq v2EquivF_comp v2Geometry v2Packing_comp tr wRecorded .affineBatch
    (by decide) (by decide) v ?_
  intro ⟨kv, hkv⟩; have hkv' : kv < 58 := hkv; rw [wScript_affineBatch_0]; interval_cases kv
  · rw [hv_lo 0 hkv' ⟨0, by decide⟩ rfl]; exact ⟨transDig ⟨279, by decide⟩, tr_probe_279, wRed ⟨279, by decide⟩ (wAffine ⟨0, by decide⟩).lo (by decide)⟩
  · rw [hv_hi 1 hkv' ⟨0, by decide⟩ rfl]; exact ⟨transDig ⟨280, by decide⟩, tr_probe_280, wRed ⟨280, by decide⟩ (wAffine ⟨0, by decide⟩).hi (by decide)⟩
  · rw [hv_lo 2 hkv' ⟨1, by decide⟩ rfl]; exact ⟨transDig ⟨281, by decide⟩, tr_probe_281, wRed ⟨281, by decide⟩ (wAffine ⟨1, by decide⟩).lo (by decide)⟩
  · rw [hv_hi 3 hkv' ⟨1, by decide⟩ rfl]; exact ⟨transDig ⟨282, by decide⟩, tr_probe_282, wRed ⟨282, by decide⟩ (wAffine ⟨1, by decide⟩).hi (by decide)⟩
  · rw [hv_lo 4 hkv' ⟨2, by decide⟩ rfl]; exact ⟨transDig ⟨283, by decide⟩, tr_probe_283, wRed ⟨283, by decide⟩ (wAffine ⟨2, by decide⟩).lo (by decide)⟩
  · rw [hv_hi 5 hkv' ⟨2, by decide⟩ rfl]; exact ⟨transDig ⟨284, by decide⟩, tr_probe_284, wRed ⟨284, by decide⟩ (wAffine ⟨2, by decide⟩).hi (by decide)⟩
  · rw [hv_lo 6 hkv' ⟨3, by decide⟩ rfl]; exact ⟨transDig ⟨285, by decide⟩, tr_probe_285, wRed ⟨285, by decide⟩ (wAffine ⟨3, by decide⟩).lo (by decide)⟩
  · rw [hv_hi 7 hkv' ⟨3, by decide⟩ rfl]; exact ⟨transDig ⟨286, by decide⟩, tr_probe_286, wRed ⟨286, by decide⟩ (wAffine ⟨3, by decide⟩).hi (by decide)⟩
  · rw [hv_lo 8 hkv' ⟨4, by decide⟩ rfl]; exact ⟨transDig ⟨287, by decide⟩, tr_probe_287, wRed ⟨287, by decide⟩ (wAffine ⟨4, by decide⟩).lo (by decide)⟩
  · rw [hv_hi 9 hkv' ⟨4, by decide⟩ rfl]; exact ⟨transDig ⟨288, by decide⟩, tr_probe_288, wRed ⟨288, by decide⟩ (wAffine ⟨4, by decide⟩).hi (by decide)⟩
  · rw [hv_lo 10 hkv' ⟨5, by decide⟩ rfl]; exact ⟨transDig ⟨289, by decide⟩, tr_probe_289, wRed ⟨289, by decide⟩ (wAffine ⟨5, by decide⟩).lo (by decide)⟩
  · rw [hv_hi 11 hkv' ⟨5, by decide⟩ rfl]; exact ⟨transDig ⟨290, by decide⟩, tr_probe_290, wRed ⟨290, by decide⟩ (wAffine ⟨5, by decide⟩).hi (by decide)⟩
  · rw [hv_lo 12 hkv' ⟨6, by decide⟩ rfl]; exact ⟨transDig ⟨291, by decide⟩, tr_probe_291, wRed ⟨291, by decide⟩ (wAffine ⟨6, by decide⟩).lo (by decide)⟩
  · rw [hv_hi 13 hkv' ⟨6, by decide⟩ rfl]; exact ⟨transDig ⟨292, by decide⟩, tr_probe_292, wRed ⟨292, by decide⟩ (wAffine ⟨6, by decide⟩).hi (by decide)⟩
  · rw [hv_lo 14 hkv' ⟨7, by decide⟩ rfl]; exact ⟨transDig ⟨293, by decide⟩, tr_probe_293, wRed ⟨293, by decide⟩ (wAffine ⟨7, by decide⟩).lo (by decide)⟩
  · rw [hv_hi 15 hkv' ⟨7, by decide⟩ rfl]; exact ⟨transDig ⟨294, by decide⟩, tr_probe_294, wRed ⟨294, by decide⟩ (wAffine ⟨7, by decide⟩).hi (by decide)⟩
  · rw [hv_lo 16 hkv' ⟨8, by decide⟩ rfl]; exact ⟨transDig ⟨295, by decide⟩, tr_probe_295, wRed ⟨295, by decide⟩ (wAffine ⟨8, by decide⟩).lo (by decide)⟩
  · rw [hv_hi 17 hkv' ⟨8, by decide⟩ rfl]; exact ⟨transDig ⟨296, by decide⟩, tr_probe_296, wRed ⟨296, by decide⟩ (wAffine ⟨8, by decide⟩).hi (by decide)⟩
  · rw [hv_lo 18 hkv' ⟨9, by decide⟩ rfl]; exact ⟨transDig ⟨297, by decide⟩, tr_probe_297, wRed ⟨297, by decide⟩ (wAffine ⟨9, by decide⟩).lo (by decide)⟩
  · rw [hv_hi 19 hkv' ⟨9, by decide⟩ rfl]; exact ⟨transDig ⟨298, by decide⟩, tr_probe_298, wRed ⟨298, by decide⟩ (wAffine ⟨9, by decide⟩).hi (by decide)⟩
  · rw [hv_lo 20 hkv' ⟨10, by decide⟩ rfl]; exact ⟨transDig ⟨299, by decide⟩, tr_probe_299, wRed ⟨299, by decide⟩ (wAffine ⟨10, by decide⟩).lo (by decide)⟩
  · rw [hv_hi 21 hkv' ⟨10, by decide⟩ rfl]; exact ⟨transDig ⟨300, by decide⟩, tr_probe_300, wRed ⟨300, by decide⟩ (wAffine ⟨10, by decide⟩).hi (by decide)⟩
  · rw [hv_lo 22 hkv' ⟨11, by decide⟩ rfl]; exact ⟨transDig ⟨301, by decide⟩, tr_probe_301, wRed ⟨301, by decide⟩ (wAffine ⟨11, by decide⟩).lo (by decide)⟩
  · rw [hv_hi 23 hkv' ⟨11, by decide⟩ rfl]; exact ⟨transDig ⟨302, by decide⟩, tr_probe_302, wRed ⟨302, by decide⟩ (wAffine ⟨11, by decide⟩).hi (by decide)⟩
  · rw [hv_lo 24 hkv' ⟨12, by decide⟩ rfl]; exact ⟨transDig ⟨303, by decide⟩, tr_probe_303, wRed ⟨303, by decide⟩ (wAffine ⟨12, by decide⟩).lo (by decide)⟩
  · rw [hv_hi 25 hkv' ⟨12, by decide⟩ rfl]; exact ⟨transDig ⟨304, by decide⟩, tr_probe_304, wRed ⟨304, by decide⟩ (wAffine ⟨12, by decide⟩).hi (by decide)⟩
  · rw [hv_lo 26 hkv' ⟨13, by decide⟩ rfl]; exact ⟨transDig ⟨305, by decide⟩, tr_probe_305, wRed ⟨305, by decide⟩ (wAffine ⟨13, by decide⟩).lo (by decide)⟩
  · rw [hv_hi 27 hkv' ⟨13, by decide⟩ rfl]; exact ⟨transDig ⟨306, by decide⟩, tr_probe_306, wRed ⟨306, by decide⟩ (wAffine ⟨13, by decide⟩).hi (by decide)⟩
  · rw [hv_lo 28 hkv' ⟨14, by decide⟩ rfl]; exact ⟨transDig ⟨307, by decide⟩, tr_probe_307, wRed ⟨307, by decide⟩ (wAffine ⟨14, by decide⟩).lo (by decide)⟩
  · rw [hv_hi 29 hkv' ⟨14, by decide⟩ rfl]; exact ⟨transDig ⟨308, by decide⟩, tr_probe_308, wRed ⟨308, by decide⟩ (wAffine ⟨14, by decide⟩).hi (by decide)⟩
  · rw [hv_lo 30 hkv' ⟨15, by decide⟩ rfl]; exact ⟨transDig ⟨309, by decide⟩, tr_probe_309, wRed ⟨309, by decide⟩ (wAffine ⟨15, by decide⟩).lo (by decide)⟩
  · rw [hv_hi 31 hkv' ⟨15, by decide⟩ rfl]; exact ⟨transDig ⟨310, by decide⟩, tr_probe_310, wRed ⟨310, by decide⟩ (wAffine ⟨15, by decide⟩).hi (by decide)⟩
  · rw [hv_lo 32 hkv' ⟨16, by decide⟩ rfl]; exact ⟨transDig ⟨311, by decide⟩, tr_probe_311, wRed ⟨311, by decide⟩ (wAffine ⟨16, by decide⟩).lo (by decide)⟩
  · rw [hv_hi 33 hkv' ⟨16, by decide⟩ rfl]; exact ⟨transDig ⟨312, by decide⟩, tr_probe_312, wRed ⟨312, by decide⟩ (wAffine ⟨16, by decide⟩).hi (by decide)⟩
  · rw [hv_lo 34 hkv' ⟨17, by decide⟩ rfl]; exact ⟨transDig ⟨313, by decide⟩, tr_probe_313, wRed ⟨313, by decide⟩ (wAffine ⟨17, by decide⟩).lo (by decide)⟩
  · rw [hv_hi 35 hkv' ⟨17, by decide⟩ rfl]; exact ⟨transDig ⟨314, by decide⟩, tr_probe_314, wRed ⟨314, by decide⟩ (wAffine ⟨17, by decide⟩).hi (by decide)⟩
  · rw [hv_lo 36 hkv' ⟨18, by decide⟩ rfl]; exact ⟨transDig ⟨315, by decide⟩, tr_probe_315, wRed ⟨315, by decide⟩ (wAffine ⟨18, by decide⟩).lo (by decide)⟩
  · rw [hv_hi 37 hkv' ⟨18, by decide⟩ rfl]; exact ⟨transDig ⟨316, by decide⟩, tr_probe_316, wRed ⟨316, by decide⟩ (wAffine ⟨18, by decide⟩).hi (by decide)⟩
  · rw [hv_lo 38 hkv' ⟨19, by decide⟩ rfl]; exact ⟨transDig ⟨317, by decide⟩, tr_probe_317, wRed ⟨317, by decide⟩ (wAffine ⟨19, by decide⟩).lo (by decide)⟩
  · rw [hv_hi 39 hkv' ⟨19, by decide⟩ rfl]; exact ⟨transDig ⟨318, by decide⟩, tr_probe_318, wRed ⟨318, by decide⟩ (wAffine ⟨19, by decide⟩).hi (by decide)⟩
  · rw [hv_lo 40 hkv' ⟨20, by decide⟩ rfl]; exact ⟨transDig ⟨319, by decide⟩, tr_probe_319, wRed ⟨319, by decide⟩ (wAffine ⟨20, by decide⟩).lo (by decide)⟩
  · rw [hv_hi 41 hkv' ⟨20, by decide⟩ rfl]; exact ⟨transDig ⟨320, by decide⟩, tr_probe_320, wRed ⟨320, by decide⟩ (wAffine ⟨20, by decide⟩).hi (by decide)⟩
  · rw [hv_lo 42 hkv' ⟨21, by decide⟩ rfl]; exact ⟨transDig ⟨321, by decide⟩, tr_probe_321, wRed ⟨321, by decide⟩ (wAffine ⟨21, by decide⟩).lo (by decide)⟩
  · rw [hv_hi 43 hkv' ⟨21, by decide⟩ rfl]; exact ⟨transDig ⟨322, by decide⟩, tr_probe_322, wRed ⟨322, by decide⟩ (wAffine ⟨21, by decide⟩).hi (by decide)⟩
  · rw [hv_lo 44 hkv' ⟨22, by decide⟩ rfl]; exact ⟨transDig ⟨323, by decide⟩, tr_probe_323, wRed ⟨323, by decide⟩ (wAffine ⟨22, by decide⟩).lo (by decide)⟩
  · rw [hv_hi 45 hkv' ⟨22, by decide⟩ rfl]; exact ⟨transDig ⟨324, by decide⟩, tr_probe_324, wRed ⟨324, by decide⟩ (wAffine ⟨22, by decide⟩).hi (by decide)⟩
  · rw [hv_lo 46 hkv' ⟨23, by decide⟩ rfl]; exact ⟨transDig ⟨325, by decide⟩, tr_probe_325, wRed ⟨325, by decide⟩ (wAffine ⟨23, by decide⟩).lo (by decide)⟩
  · rw [hv_hi 47 hkv' ⟨23, by decide⟩ rfl]; exact ⟨transDig ⟨326, by decide⟩, tr_probe_326, wRed ⟨326, by decide⟩ (wAffine ⟨23, by decide⟩).hi (by decide)⟩
  · rw [hv_lo 48 hkv' ⟨24, by decide⟩ rfl]; exact ⟨transDig ⟨327, by decide⟩, tr_probe_327, wRed ⟨327, by decide⟩ (wAffine ⟨24, by decide⟩).lo (by decide)⟩
  · rw [hv_hi 49 hkv' ⟨24, by decide⟩ rfl]; exact ⟨transDig ⟨328, by decide⟩, tr_probe_328, wRed ⟨328, by decide⟩ (wAffine ⟨24, by decide⟩).hi (by decide)⟩
  · rw [hv_lo 50 hkv' ⟨25, by decide⟩ rfl]; exact ⟨transDig ⟨329, by decide⟩, tr_probe_329, wRed ⟨329, by decide⟩ (wAffine ⟨25, by decide⟩).lo (by decide)⟩
  · rw [hv_hi 51 hkv' ⟨25, by decide⟩ rfl]; exact ⟨transDig ⟨330, by decide⟩, tr_probe_330, wRed ⟨330, by decide⟩ (wAffine ⟨25, by decide⟩).hi (by decide)⟩
  · rw [hv_lo 52 hkv' ⟨26, by decide⟩ rfl]; exact ⟨transDig ⟨331, by decide⟩, tr_probe_331, wRed ⟨331, by decide⟩ (wAffine ⟨26, by decide⟩).lo (by decide)⟩
  · rw [hv_hi 53 hkv' ⟨26, by decide⟩ rfl]; exact ⟨transDig ⟨332, by decide⟩, tr_probe_332, wRed ⟨332, by decide⟩ (wAffine ⟨26, by decide⟩).hi (by decide)⟩
  · rw [hv_lo 54 hkv' ⟨27, by decide⟩ rfl]; exact ⟨transDig ⟨333, by decide⟩, tr_probe_333, wRed ⟨333, by decide⟩ (wAffine ⟨27, by decide⟩).lo (by decide)⟩
  · rw [hv_hi 55 hkv' ⟨27, by decide⟩ rfl]; exact ⟨transDig ⟨334, by decide⟩, tr_probe_334, wRed ⟨334, by decide⟩ (wAffine ⟨27, by decide⟩).hi (by decide)⟩
  · rw [hv_lo 56 hkv' ⟨28, by decide⟩ rfl]; exact ⟨transDig ⟨335, by decide⟩, tr_probe_335, wRed ⟨335, by decide⟩ (wAffine ⟨28, by decide⟩).lo (by decide)⟩
  · rw [hv_hi 57 hkv' ⟨28, by decide⟩ rfl]; exact ⟨transDig ⟨336, by decide⟩, tr_probe_336, wRed ⟨336, by decide⟩ (wAffine ⟨28, by decide⟩).hi (by decide)⟩

private theorem wRead_fold₀ :
    Online.readCoins v2EquivF_comp v2Geometry v2Packing_comp tr wRecorded .fold₀ =
      some wFold0.toG := by
  let v : Fin 2 → F := fun b => if b.val = 0 then wFold0.lo.toF else wFold0.hi.toF
  have hpack : v2Packing_comp .fold₀ v = wFold0.toG := g10EquivPair_apply wFold0.lo wFold0.hi
  rw [← hpack]
  refine readCoins_nonRound_eq v2EquivF_comp v2Geometry v2Packing_comp tr wRecorded .fold₀
    (by decide) (by decide) v ?_
  intro b; rw [wScript_fold₀_0]; dsimp only [v]
  fin_cases b
  · exact ⟨transDig ⟨342, by decide⟩, tr_probe_342, wRed _ _ (by decide)⟩
  · exact ⟨transDig ⟨343, by decide⟩, tr_probe_343, wRed _ _ (by decide)⟩


private theorem wRead_fold₁ :
    Online.readCoins v2EquivF_comp v2Geometry v2Packing_comp tr wRecorded .fold₁ =
      some wFold1.toG := by
  let v : Fin 2 → F := fun b => if b.val = 0 then wFold1.lo.toF else wFold1.hi.toF
  have hpack : v2Packing_comp .fold₁ v = wFold1.toG := g10EquivPair_apply wFold1.lo wFold1.hi
  rw [← hpack]
  refine readCoins_nonRound_eq v2EquivF_comp v2Geometry v2Packing_comp tr wRecorded .fold₁
    (by decide) (by decide) v ?_
  intro b; rw [wScript_fold₁_0]; dsimp only [v]
  fin_cases b
  · exact ⟨transDig ⟨346, by decide⟩, tr_probe_346, wRed _ _ (by decide)⟩
  · exact ⟨transDig ⟨347, by decide⟩, tr_probe_347, wRed _ _ (by decide)⟩


private def wScanList : List Line₁ :=
  scanLines3 (transDig ⟨350, by decide⟩) (transDig ⟨352, by decide⟩) (transDig ⟨354, by decide⟩)

private theorem wScanList_len : wScanList.length = 21 := by decide
private theorem wScanList_nodup : wScanList.Nodup := by decide
private theorem wScanList_ofFn : wScanList = List.ofFn withdrawalOrd := by decide

private theorem wScanList_eq_ord (i : Fin 21) :
    wScanList[i.val]'(by rw [wScanList_len]; exact i.isLt) = withdrawalOrd i := by
  simp only [wScanList_ofFn, List.getElem_ofFn]

private theorem wScanCore :
    partialScanOrdered 64 (Partial.unpack (probe v2EquivF_comp tr (Run.script wRecorded .queries 0).pos .queries (0 : Fin 1))) [] =
      some wScanList ∧
    Partial.scan 64 (Partial.unpack (probe v2EquivF_comp tr (Run.script wRecorded .queries 0).pos .queries (0 : Fin 1))) ∅ =
      some wScanList.toFinset ∧
    wScanList.toFinset.card = 21 := by
  rw [wScript_queries_0]; dsimp only
  exact scan_3blocks tr_probe_350 tr_probe_352 tr_probe_354 wScanList_len wScanList_nodup

private noncomputable def wSample : Sample :=
  ⟨_, by rw [Finset.mem_powersetCard_univ]; exact wScanCore.2.2⟩

private theorem wRead_queries :
    Online.readCoins v2EquivF_comp v2Geometry v2Packing_comp tr wRecorded .queries =
      some wSample := by
  refine readCoins_nonRound_eq v2EquivF_comp v2Geometry v2Packing_comp tr wRecorded .queries
    (by decide) (by decide) (fun _ : Fin 1 => wSample) ?_
  exact wScanCore.2.1

theorem wSuccess : ∀ i, (Online.readCoins v2EquivF_comp v2Geometry v2Packing_comp tr wRecorded i).isSome := by
  intro i; cases i
  case copy => rw [wRead_copy]; rfl
  case theta => rw [wRead_theta]; rfl
  case equality => rw [wRead_equality]; rfl
  case mu => rw [wRead_mu]; rfl
  case eta => rw [wRead_eta]; rfl
  case masked => rw [wRead_masked]; rfl
  case ood => rw [wRead_ood]; rfl
  case affineBatch => rw [wRead_affineBatch]; rfl
  case kappa => rw [wRead_kappa]; rfl
  case fold₀ => rw [wRead_fold₀]; rfl
  case fold₁ => rw [wRead_fold₁]; rfl
  case queries => rw [wRead_queries]; rfl
  case residual => rw [wRead_residual]; rfl
  case finalBatch => rw [wRead_finalBatch]; rfl
  case finalRounds => rw [wRead_finalRounds]; rfl

noncomputable def wLeaves : Leaves Bytes := leavesOfOrd wProof withdrawalOrd

noncomputable def wAttempt : Attempt v2Geometry 2517 :=
  Online.attempt v2EquivF_comp v2Geometry v2Packing_comp tr wRecorded wSuccess wLeaves

private theorem wAttempt_w_eq (i : Test) (x : (Game v2Geometry Record.excluded i).coins)
    (h : Online.readCoins v2EquivF_comp v2Geometry v2Packing_comp tr wRecorded i = some x) :
    wAttempt.w i = x :=
  wOption_get_eq h

theorem wW_copy : (wAttempt.w .copy : (F × F) × (F × F)) =
    ((wCopy_0.toF, wCopy_1.toF), (wCopy_2.toF, wCopy_3.toF)) :=
  wAttempt_w_eq .copy _ wRead_copy

theorem wW_theta : (wAttempt.w .theta : F) = wTheta.toF :=
  wAttempt_w_eq .theta _ wRead_theta

theorem wW_equality : (wAttempt.w .equality : Fin 10 → F) = fun i => (wEq i).toF :=
  wAttempt_w_eq .equality _ wRead_equality

theorem wW_mu : (wAttempt.w .mu : F) = wMu.toF :=
  wAttempt_w_eq .mu _ wRead_mu

theorem wW_eta : (wAttempt.w .eta : F) = wEta.toF :=
  wAttempt_w_eq .eta _ wRead_eta

theorem wW_masked : (wAttempt.w .masked : Fin 10 → F) = fun i => (wMasked i).toF :=
  wAttempt_w_eq .masked _ wRead_masked

theorem wW_ood : IOP.points v2Geometry Record.excluded wAttempt.w =
    (wOod_0.toF, wOod_1.toF, wOod_2.toF) := by
  have h : (wAttempt.w .ood : Triple (Outside Record.excluded)) = (wOodOut 0, wOodOut 1, wOodOut 2) :=
    wAttempt_w_eq .ood _ wRead_ood
  unfold IOP.points; rw [h]; rfl

theorem wW_affineBatch : (wAttempt.w .affineBatch : Coeff G) = fun j => (wAffine j).toG :=
  wAttempt_w_eq .affineBatch _ wRead_affineBatch

theorem wW_kappa : (wAttempt.w .kappa : F) = wKappa.toF :=
  wAttempt_w_eq .kappa _ wRead_kappa

theorem wW_fold0 : (wAttempt.w .fold₀ : G) = wFold0.toG :=
  wAttempt_w_eq .fold₀ _ wRead_fold₀

theorem wW_fold1 : (wAttempt.w .fold₁ : G) = wFold1.toG :=
  wAttempt_w_eq .fold₁ _ wRead_fold₁

private theorem wW_queries : wAttempt.w .queries = wSample :=
  wAttempt_w_eq .queries wSample wRead_queries

theorem wW_queries_set : (wAttempt.w .queries : Sample).val = Finset.univ.image withdrawalOrd := by
  rw [wW_queries]
  ext u
  dsimp only [wSample]
  rw [List.mem_toFinset, wScanList_ofFn, List.mem_ofFn]
  simp only [Finset.mem_image, Finset.mem_univ, true_and]

theorem wW_residual : (wAttempt.w .residual : F) = wResidual.toF :=
  wAttempt_w_eq .residual _ wRead_residual

theorem wW_finalBatch : (wAttempt.w .finalBatch : F) = wFinalBatch.toF :=
  wAttempt_w_eq .finalBatch _ wRead_finalBatch

theorem wW_finalRounds : (wAttempt.w .finalRounds : Fin 6 → F) = fun i => (wFinalR i).toF :=
  wAttempt_w_eq .finalRounds _ wRead_finalRounds

theorem wScanTuple :
    traceScanTuple v2EquivF_comp tr (Run.script wRecorded .queries 0).pos = some withdrawalOrd := by
  have h := traceScanTuple_of_partial wScanCore.1 wScanList_len
  rw [h]; congr 1; funext i; exact wScanList_eq_ord i

theorem wDistinct :
    let o := IOP.points v2Geometry Record.excluded wAttempt.w
    o.1 ≠ o.2.1 ∧ o.1 ≠ o.2.2 ∧ o.2.1 ≠ o.2.2 := by
  dsimp only
  rw [wW_ood]
  refine ⟨fun h => absurd (F5.toF_injective h) (by decide),
          fun h => absurd (F5.toF_injective h) (by decide),
          fun h => absurd (F5.toF_injective h) (by decide)⟩

#print axioms wSuccess
#print axioms wScanTuple
#print axioms wDistinct
end V2Model.B3Replay
