import d1replay.TRecord
import d1replay.RouteAll

/-!
# T coin extraction (`readCoins`, `Attempt`, `traceScanTuple`, and `OrderedAccept.distinct`)
-/

namespace V2Model.D1Replay
open V2.Sound V2.Sound.IOP V2.Sound.RO V2.Sound.RO.Exchange
open V2.Sound.RO.Exchange.Strict V2.Sound.RO.Exchange.Strict.Sequential
open V2.Sound.RO.Exchange.Strict.Run V2.Sound.RO.Exchange.Strict.Run.Online
open V2.Sound.Concrete V2.Sound.Geom V2.Sound.GeomDec V2.Cost V2.Cost2 V2.Refine.Fwd8
open scoped Classical V2.Sound.Concrete

set_option autoImplicit false
set_option maxRecDepth 4096

def tCopy_0 : F5 := (⟨223750063, 892426034, 736226478, 1776627697, 771987050⟩ : F5)
def tCopy_1 : F5 := (⟨456026876, 456462883, 2087727636, 486780224, 1608508726⟩ : F5)
def tCopy_2 : F5 := (⟨1341001157, 938731029, 1192550262, 1075440349, 581491145⟩ : F5)
def tCopy_3 : F5 := (⟨137647115, 280828469, 1401645585, 1742558596, 164782598⟩ : F5)
def tTheta : F5 := (⟨1687702491, 53977926, 1560604172, 1062458552, 1090917452⟩ : F5)
def tEq (i : Fin 10) : F5 := match i.val with
  | 0 => (⟨1298619145, 1342805681, 1543544726, 987400706, 1023038065⟩ : F5)
  | 1 => (⟨1533349916, 1953394132, 349251291, 916246887, 1770191810⟩ : F5)
  | 2 => (⟨861525011, 345662149, 579912489, 1457538980, 275906016⟩ : F5)
  | 3 => (⟨1392708474, 1042543051, 2019637124, 934913715, 413217540⟩ : F5)
  | 4 => (⟨1242449053, 1582730149, 31395868, 1737038312, 1490910915⟩ : F5)
  | 5 => (⟨1676412092, 495028857, 1948655375, 19164548, 768454652⟩ : F5)
  | 6 => (⟨19293135, 1475908536, 266882774, 200145209, 1604907635⟩ : F5)
  | 7 => (⟨1415877473, 1046487823, 625395811, 1019330074, 157552041⟩ : F5)
  | 8 => (⟨865792110, 1344351563, 1998349603, 978161427, 1100902078⟩ : F5)
  | _ => (⟨258817507, 1409089142, 504509334, 98174955, 279866768⟩ : F5)
def tMu : F5 := (⟨1493818470, 894146050, 1380899970, 1723370016, 930185336⟩ : F5)
def tEta : F5 := (⟨77374672, 635877539, 1372099461, 155958153, 1178080805⟩ : F5)
def tMasked (i : Fin 10) : F5 := match i.val with
  | 0 => (⟨2135795015, 660012621, 361134603, 592450849, 1418204836⟩ : F5)
  | 1 => (⟨1725349636, 199035870, 1200499397, 548253356, 144073174⟩ : F5)
  | 2 => (⟨856642610, 116420444, 1294249471, 1625979582, 121194599⟩ : F5)
  | 3 => (⟨526568262, 152030156, 1584257312, 206064879, 835337813⟩ : F5)
  | 4 => (⟨440464531, 1384025252, 1274791940, 2114970856, 1451495075⟩ : F5)
  | 5 => (⟨1877337940, 612643954, 1385084764, 209162082, 408017002⟩ : F5)
  | 6 => (⟨1653201313, 2071724943, 1375518842, 950661858, 930468249⟩ : F5)
  | 7 => (⟨1252434421, 736491972, 993986222, 231906015, 1714755051⟩ : F5)
  | 8 => (⟨1754241327, 755407838, 1393430128, 1450876140, 451024813⟩ : F5)
  | _ => (⟨1023814036, 1868413911, 725679444, 732713823, 640577565⟩ : F5)
def tOod_0 : F5 := (⟨1466967154, 1261260552, 234112015, 701382527, 557375990⟩ : F5)
def tOod_1 : F5 := (⟨1849290090, 1183018435, 1224478196, 1187320842, 1887983829⟩ : F5)
def tOod_2 : F5 := (⟨1545632242, 675381791, 1250254208, 604598442, 2056421577⟩ : F5)
def tAffine (i : Fin 29) : G10 := match i.val with
  | 0 => (⟨(⟨292884154, 445821033, 1966953892, 1387695603, 1403741477⟩ : F5), (⟨19366296, 145316791, 481728546, 2047569105, 1113755285⟩ : F5)⟩ : G10)
  | 1 => (⟨(⟨1097510885, 1666167258, 1589935607, 995391438, 99762711⟩ : F5), (⟨1051834643, 947021805, 1046552237, 1334116149, 179553486⟩ : F5)⟩ : G10)
  | 2 => (⟨(⟨1853173769, 528799744, 519560978, 819443129, 897343931⟩ : F5), (⟨1844561360, 713252413, 934027352, 219053134, 1745335473⟩ : F5)⟩ : G10)
  | 3 => (⟨(⟨1158215898, 187408917, 1851427402, 1610985439, 626438972⟩ : F5), (⟨444050793, 101529848, 1005522673, 204593792, 1876051335⟩ : F5)⟩ : G10)
  | 4 => (⟨(⟨17230137, 1686453964, 680259247, 1820259703, 1786600715⟩ : F5), (⟨1071708208, 1018947291, 286180545, 1456883529, 1046100576⟩ : F5)⟩ : G10)
  | 5 => (⟨(⟨756200425, 638345378, 970078825, 1466968037, 913307624⟩ : F5), (⟨671526382, 458383814, 951341453, 17668143, 1599293993⟩ : F5)⟩ : G10)
  | 6 => (⟨(⟨797760590, 1698736055, 327049241, 1887698874, 807270330⟩ : F5), (⟨2022656635, 933469775, 1771542108, 1532470797, 1978638426⟩ : F5)⟩ : G10)
  | 7 => (⟨(⟨1701358742, 618613624, 1434424770, 1264074310, 898581249⟩ : F5), (⟨13487293, 856933188, 1754228425, 1452433745, 1689751036⟩ : F5)⟩ : G10)
  | 8 => (⟨(⟨2098248034, 553227772, 505389844, 894331483, 914722286⟩ : F5), (⟨1585804193, 829121333, 588225281, 288287243, 2054964061⟩ : F5)⟩ : G10)
  | 9 => (⟨(⟨1199232905, 237371578, 1292867647, 1735953655, 1403772692⟩ : F5), (⟨1319484861, 718447990, 1786005612, 1106077001, 118833732⟩ : F5)⟩ : G10)
  | 10 => (⟨(⟨1167159192, 1053982793, 31314916, 48863185, 523162365⟩ : F5), (⟨1552767457, 2021107652, 852670914, 1893918240, 577568446⟩ : F5)⟩ : G10)
  | 11 => (⟨(⟨1467888230, 2024536706, 1894305264, 170401204, 1642015631⟩ : F5), (⟨406455934, 512217168, 1757067672, 789931747, 917929602⟩ : F5)⟩ : G10)
  | 12 => (⟨(⟨1386329319, 491264850, 328608681, 670039719, 1865374923⟩ : F5), (⟨121588784, 1403360769, 221821580, 1852119891, 2022228518⟩ : F5)⟩ : G10)
  | 13 => (⟨(⟨1617421968, 1592486608, 1841694607, 1004599517, 73478160⟩ : F5), (⟨1280642580, 1206502259, 1229508912, 313378496, 169920754⟩ : F5)⟩ : G10)
  | 14 => (⟨(⟨1338727832, 600993560, 146509048, 2018045433, 57808394⟩ : F5), (⟨1754754136, 1171793081, 485935275, 1923585618, 1933540054⟩ : F5)⟩ : G10)
  | 15 => (⟨(⟨197313797, 950300384, 1400941728, 1979290609, 834127851⟩ : F5), (⟨1880414970, 1266855227, 2041216969, 1113343417, 459419003⟩ : F5)⟩ : G10)
  | 16 => (⟨(⟨981104140, 951438182, 1627054630, 408720664, 1055997962⟩ : F5), (⟨623412236, 337406877, 1327791072, 1304145111, 233518119⟩ : F5)⟩ : G10)
  | 17 => (⟨(⟨112251886, 68921476, 991612368, 1822767912, 590748354⟩ : F5), (⟨1158468749, 1965287799, 1960624297, 1734597918, 489904749⟩ : F5)⟩ : G10)
  | 18 => (⟨(⟨1971693177, 2003011376, 122225988, 1702491792, 2010027827⟩ : F5), (⟨1793950485, 743828785, 2139082140, 1591036104, 1207330491⟩ : F5)⟩ : G10)
  | 19 => (⟨(⟨181749430, 1396631674, 1035252234, 382241363, 1682596678⟩ : F5), (⟨318342808, 1147417637, 373701900, 1054641743, 413230542⟩ : F5)⟩ : G10)
  | 20 => (⟨(⟨1825744588, 585132390, 1561880317, 1283385160, 503880101⟩ : F5), (⟨1961891159, 209123945, 185215393, 1861157533, 39319079⟩ : F5)⟩ : G10)
  | 21 => (⟨(⟨33970107, 364172261, 1923614384, 962484187, 411174266⟩ : F5), (⟨93111397, 321294594, 360891402, 769024753, 1994895106⟩ : F5)⟩ : G10)
  | 22 => (⟨(⟨586210296, 979948427, 1974705644, 785406327, 1368697942⟩ : F5), (⟨2131526417, 702912358, 1410204736, 1893822295, 641739927⟩ : F5)⟩ : G10)
  | 23 => (⟨(⟨885092574, 967503960, 812333399, 1700238769, 859331897⟩ : F5), (⟨94766130, 1003761515, 144981879, 1683000997, 1905754411⟩ : F5)⟩ : G10)
  | 24 => (⟨(⟨1793376683, 543688580, 1043633438, 2086805347, 512766620⟩ : F5), (⟨1843916135, 624695353, 194275171, 72480012, 1059516908⟩ : F5)⟩ : G10)
  | 25 => (⟨(⟨796680646, 616365993, 1906198450, 1126015000, 193217985⟩ : F5), (⟨993348481, 1286256574, 1057760081, 1030050612, 587705408⟩ : F5)⟩ : G10)
  | 26 => (⟨(⟨359742508, 1063707831, 2085019922, 2111590729, 1112211845⟩ : F5), (⟨1799272534, 332463812, 182301487, 212579870, 1866885372⟩ : F5)⟩ : G10)
  | 27 => (⟨(⟨344887519, 802724819, 2061515365, 1605897253, 1547085032⟩ : F5), (⟨763899102, 607617998, 1394183585, 700660556, 260034324⟩ : F5)⟩ : G10)
  | _ => (⟨(⟨81063421, 181690203, 1683966946, 1589843199, 254281574⟩ : F5), (⟨18409528, 2146700350, 1959269611, 943849031, 1582013761⟩ : F5)⟩ : G10)
def tKappa : F5 := (⟨56404196, 1319407276, 800451036, 839567449, 1363424623⟩ : F5)
def tFold0 : G10 := (⟨(⟨334074330, 583518279, 1402026277, 1218985932, 2025171494⟩ : F5), (⟨595787961, 1193184529, 2142885830, 408916118, 1207060301⟩ : F5)⟩ : G10)
def tFold1 : G10 := (⟨(⟨918511691, 63149760, 669752889, 539294409, 1402151674⟩ : F5), (⟨601602472, 647114794, 922014207, 259600307, 1300710167⟩ : F5)⟩ : G10)
def tResidual : F5 := (⟨782984130, 496629268, 2126032084, 653902796, 1931869106⟩ : F5)
def tFinalBatch : F5 := (⟨748921761, 1412094325, 1104134364, 1042404270, 1555068193⟩ : F5)
def tFinalR (i : Fin 6) : F5 := match i.val with
  | 0 => (⟨1313582712, 2078156070, 67401247, 497205376, 1558290399⟩ : F5)
  | 1 => (⟨1633443543, 1489033867, 1671734454, 1062954648, 1031767033⟩ : F5)
  | 2 => (⟨387776071, 1198681379, 493264298, 617078300, 1060694126⟩ : F5)
  | 3 => (⟨1464026030, 1674235193, 415814489, 574451040, 411291288⟩ : F5)
  | 4 => (⟨166827318, 1680554025, 492599128, 1408787863, 737834101⟩ : F5)
  | _ => (⟨2061529769, 321470110, 86902993, 1312859267, 463416011⟩ : F5)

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

noncomputable def tAttempt : Attempt v2Geometry 2535 :=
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
end V2Model.D1Replay
