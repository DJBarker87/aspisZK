import d1replay.WRecord
import d1replay.RouteAll

/-!
# W coin extraction (`readCoins`, `Attempt`, `traceScanTuple`, and `OrderedAccept.distinct`)
-/

namespace V2Model.D1Replay
open V2.Sound V2.Sound.IOP V2.Sound.RO V2.Sound.RO.Exchange
open V2.Sound.RO.Exchange.Strict V2.Sound.RO.Exchange.Strict.Sequential
open V2.Sound.RO.Exchange.Strict.Run V2.Sound.RO.Exchange.Strict.Run.Online
open V2.Sound.Concrete V2.Sound.Geom V2.Sound.GeomDec V2.Cost V2.Cost2 V2.Refine.Fwd8
open scoped Classical V2.Sound.Concrete

set_option autoImplicit false
set_option maxRecDepth 4096

def wCopy_0 : F5 := (⟨844762057, 2032554037, 157339574, 1633526836, 51997854⟩ : F5)
def wCopy_1 : F5 := (⟨608669570, 2003769026, 1735731211, 837472802, 2142254268⟩ : F5)
def wCopy_2 : F5 := (⟨1070844526, 820479686, 652198227, 820559738, 1015387421⟩ : F5)
def wCopy_3 : F5 := (⟨339828777, 1498973499, 2049405596, 426945791, 1129777368⟩ : F5)
def wTheta : F5 := (⟨1403305405, 941011357, 587114933, 1301586595, 2031491487⟩ : F5)
def wEq (i : Fin 10) : F5 := match i.val with
  | 0 => (⟨107802813, 1310154849, 1922163655, 824468484, 1148437633⟩ : F5)
  | 1 => (⟨1557988569, 1760426426, 2083380597, 1119640209, 1579435420⟩ : F5)
  | 2 => (⟨1150948867, 611303007, 1274883700, 547424814, 362625114⟩ : F5)
  | 3 => (⟨1065377962, 1544910086, 485771402, 1731340329, 1070280908⟩ : F5)
  | 4 => (⟨508009104, 1695512404, 144438201, 126068048, 1057156021⟩ : F5)
  | 5 => (⟨630802649, 504363862, 1249313206, 2129303888, 2098698713⟩ : F5)
  | 6 => (⟨52908036, 1800538884, 1878265915, 828554449, 839415379⟩ : F5)
  | 7 => (⟨712125297, 1471803298, 183987306, 1994839609, 1803687007⟩ : F5)
  | 8 => (⟨261324136, 1049777484, 259325561, 2042230321, 623671839⟩ : F5)
  | _ => (⟨2001130912, 1922569618, 1186973231, 1736657187, 1145010281⟩ : F5)
def wMu : F5 := (⟨1462097147, 59608870, 1140622772, 1583936913, 1392695849⟩ : F5)
def wEta : F5 := (⟨1899935166, 1268009059, 973160417, 347305578, 1956028985⟩ : F5)
def wMasked (i : Fin 10) : F5 := match i.val with
  | 0 => (⟨133788425, 835543252, 1920975155, 1559066850, 1874705733⟩ : F5)
  | 1 => (⟨959093837, 1027381812, 1763392540, 2083176486, 626679544⟩ : F5)
  | 2 => (⟨157438046, 1782650885, 1676287087, 1048938021, 177724608⟩ : F5)
  | 3 => (⟨1674504079, 1416869286, 1150272324, 1652359798, 1325487009⟩ : F5)
  | 4 => (⟨1523299142, 1246042382, 759917448, 615327650, 667100607⟩ : F5)
  | 5 => (⟨278599615, 34013372, 42956468, 329728957, 1204151304⟩ : F5)
  | 6 => (⟨1960973820, 60749929, 892369686, 1668999217, 1157507464⟩ : F5)
  | 7 => (⟨1120691650, 320661118, 211256016, 148175103, 739967574⟩ : F5)
  | 8 => (⟨115253037, 1313247814, 962731795, 2049582353, 268095293⟩ : F5)
  | _ => (⟨834276052, 1462223525, 354567896, 611362933, 350355071⟩ : F5)
def wOod_0 : F5 := (⟨1242064838, 2016249378, 482031570, 1510650521, 1422766693⟩ : F5)
def wOod_1 : F5 := (⟨415609915, 632888978, 1457581213, 1916938274, 217166156⟩ : F5)
def wOod_2 : F5 := (⟨1078265958, 1054992370, 147582534, 807293453, 1730589670⟩ : F5)
def wAffine (i : Fin 29) : G10 := match i.val with
  | 0 => (⟨(⟨1227281877, 1824590976, 143315516, 109138796, 809172922⟩ : F5), (⟨1658958899, 2010314067, 1266098296, 1567237040, 851777086⟩ : F5)⟩ : G10)
  | 1 => (⟨(⟨642891872, 1626529907, 535828142, 1198035793, 2014354065⟩ : F5), (⟨1336188463, 66874283, 1283267682, 2088934721, 1992584968⟩ : F5)⟩ : G10)
  | 2 => (⟨(⟨2005844355, 780648841, 162478786, 311470092, 360434812⟩ : F5), (⟨562089879, 2056313310, 915729836, 144316328, 2030879324⟩ : F5)⟩ : G10)
  | 3 => (⟨(⟨782552057, 922982483, 464633927, 874774414, 813281991⟩ : F5), (⟨2008503231, 1322594841, 1316972317, 1478046864, 403189225⟩ : F5)⟩ : G10)
  | 4 => (⟨(⟨466250463, 1179996177, 1830221018, 1900209545, 1601462411⟩ : F5), (⟨961804782, 320677060, 1079226290, 794913799, 846297480⟩ : F5)⟩ : G10)
  | 5 => (⟨(⟨1905812493, 1784697159, 1807638056, 2138325481, 1465907654⟩ : F5), (⟨1236700581, 390267049, 15922592, 674381618, 761626396⟩ : F5)⟩ : G10)
  | 6 => (⟨(⟨1887534519, 1679585323, 1578385056, 1344739552, 1815083138⟩ : F5), (⟨1047558761, 778243603, 1977966052, 817361608, 748911055⟩ : F5)⟩ : G10)
  | 7 => (⟨(⟨694617302, 252382485, 1061120096, 1882051362, 792509410⟩ : F5), (⟨1189576547, 1216013161, 2055847092, 703035409, 317985636⟩ : F5)⟩ : G10)
  | 8 => (⟨(⟨1882119040, 929245718, 1433077718, 1097346389, 407735573⟩ : F5), (⟨479112424, 632064394, 257120578, 978678191, 1152485208⟩ : F5)⟩ : G10)
  | 9 => (⟨(⟨1786026094, 1871602304, 9851710, 1653289702, 1646352404⟩ : F5), (⟨2111608499, 2137232294, 304576366, 1678625635, 301613846⟩ : F5)⟩ : G10)
  | 10 => (⟨(⟨136750868, 1230437975, 235358198, 797306529, 9773649⟩ : F5), (⟨1150729628, 859105225, 868803079, 1593534396, 983994188⟩ : F5)⟩ : G10)
  | 11 => (⟨(⟨859921294, 1278512688, 483459874, 1610971315, 796129475⟩ : F5), (⟨13121642, 1558765902, 1319641738, 922555973, 351475287⟩ : F5)⟩ : G10)
  | 12 => (⟨(⟨1103714997, 626497864, 1426359025, 613102725, 1361074229⟩ : F5), (⟨1360530517, 2146177915, 1433267630, 1054075865, 2114236042⟩ : F5)⟩ : G10)
  | 13 => (⟨(⟨915454542, 83780214, 353279906, 42956676, 328702328⟩ : F5), (⟨1092577677, 254177367, 1234066394, 540954025, 1337660720⟩ : F5)⟩ : G10)
  | 14 => (⟨(⟨1614471077, 86322248, 1774343567, 231465933, 471315189⟩ : F5), (⟨366434716, 1598152180, 637912731, 1960960110, 1067467031⟩ : F5)⟩ : G10)
  | 15 => (⟨(⟨1414351772, 1371461348, 2106532002, 1072147410, 1935873536⟩ : F5), (⟨515350517, 1986275576, 112182077, 1300846976, 1070227632⟩ : F5)⟩ : G10)
  | 16 => (⟨(⟨722307489, 1256665867, 504039994, 344724896, 552293843⟩ : F5), (⟨1926447458, 2005414969, 1372308127, 216751492, 1020772022⟩ : F5)⟩ : G10)
  | 17 => (⟨(⟨1113646161, 1922634332, 1185545275, 1846626443, 1988934887⟩ : F5), (⟨298310169, 1917650333, 428428948, 114297457, 69983156⟩ : F5)⟩ : G10)
  | 18 => (⟨(⟨1352546489, 278965769, 1690388209, 624740007, 33750591⟩ : F5), (⟨1008262466, 551678673, 1079161059, 76574083, 1175128599⟩ : F5)⟩ : G10)
  | 19 => (⟨(⟨358281819, 1348466589, 36399853, 1788922844, 412622465⟩ : F5), (⟨410015892, 930251818, 1222053300, 1302716466, 2107292220⟩ : F5)⟩ : G10)
  | 20 => (⟨(⟨2040221525, 10178416, 1870095504, 1713243516, 881848799⟩ : F5), (⟨1565269118, 1643679017, 824575345, 1668013950, 1613099351⟩ : F5)⟩ : G10)
  | 21 => (⟨(⟨640190687, 272009186, 1701207853, 273122034, 1440458243⟩ : F5), (⟨815898466, 1667126121, 1108947186, 583133376, 2001089803⟩ : F5)⟩ : G10)
  | 22 => (⟨(⟨1657680799, 2091805363, 1776447681, 2076599448, 1670988713⟩ : F5), (⟨981110125, 755137158, 1898282207, 273456402, 531269088⟩ : F5)⟩ : G10)
  | 23 => (⟨(⟨1289920511, 990568136, 183397364, 535171446, 5543044⟩ : F5), (⟨63445261, 790930574, 1495701527, 134475209, 613508875⟩ : F5)⟩ : G10)
  | 24 => (⟨(⟨1287815918, 156276550, 934164200, 609887213, 391404164⟩ : F5), (⟨1668740284, 1970808453, 679351358, 452140218, 807902067⟩ : F5)⟩ : G10)
  | 25 => (⟨(⟨372813736, 328840789, 1092634582, 304789435, 72319906⟩ : F5), (⟨1667546742, 979508704, 265939075, 1348563693, 1402354419⟩ : F5)⟩ : G10)
  | 26 => (⟨(⟨1665988026, 592631779, 1797177328, 115012235, 2118923692⟩ : F5), (⟨159801192, 1307768222, 935729686, 848716477, 2096624532⟩ : F5)⟩ : G10)
  | 27 => (⟨(⟨866242567, 955077467, 554552307, 240480614, 1825497535⟩ : F5), (⟨438491081, 874179629, 830837368, 793737426, 2000113765⟩ : F5)⟩ : G10)
  | _ => (⟨(⟨1976775325, 638705470, 1447645632, 786523850, 531441368⟩ : F5), (⟨1306921636, 1637043776, 913669064, 563134790, 746231813⟩ : F5)⟩ : G10)
def wKappa : F5 := (⟨1882489046, 432873452, 1472456289, 1318585363, 792489238⟩ : F5)
def wFold0 : G10 := (⟨(⟨156328722, 2027160389, 1828502326, 1407559844, 1240664487⟩ : F5), (⟨1282125682, 1116845828, 1250526262, 1453571857, 941042629⟩ : F5)⟩ : G10)
def wFold1 : G10 := (⟨(⟨1176802435, 346312976, 257537637, 1132054435, 647217540⟩ : F5), (⟨1415066392, 1886771714, 136137877, 57590545, 1279690074⟩ : F5)⟩ : G10)
def wResidual : F5 := (⟨1082479548, 720211886, 222396681, 293193560, 1032840422⟩ : F5)
def wFinalBatch : F5 := (⟨1172775353, 669043354, 2048268826, 1569602778, 1317541932⟩ : F5)
def wFinalR (i : Fin 6) : F5 := match i.val with
  | 0 => (⟨1968079915, 1480678322, 1645736245, 358752619, 1849110185⟩ : F5)
  | 1 => (⟨454758534, 2081030938, 1111028283, 884577663, 509856797⟩ : F5)
  | 2 => (⟨954973321, 2026218269, 904778848, 2052190973, 1632094630⟩ : F5)
  | 3 => (⟨692895348, 255844496, 909710790, 1305402998, 1848744270⟩ : F5)
  | 4 => (⟨147427083, 1776724425, 564828878, 706929051, 1665143962⟩ : F5)
  | _ => (⟨412091407, 1064437925, 1996722995, 688903787, 732746093⟩ : F5)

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

noncomputable def wAttempt : Attempt v2Geometry 2535 :=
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
end V2Model.D1Replay
