import AspisPinnedFirstGeometry14
import AspisPinnedFirstGeometryCertificates
set_option autoImplicit false
noncomputable section
namespace AspisRefine.PinnedArithmetic
open AspisWideTower AspisV8R15.ExactTowerBase
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
open AspisR1 OraclePortCompactDraft OraclePortSelectedDraft OraclePortStoredDecisionDraftC4
open AspisRefine.Pinned AspisRefine.PinnedCertificates
attribute [local irreducible] proofBytes words
open AspisCircleGroupOrder
theorem CirclePower675 : (g^(675:Nat)).val = (407098725,511062820) := by
  exact circle_power_odd 674 1234979028 1183882368 407098725 511062820 CirclePower674 (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (-1501176837195278808) 407098725 2147483647).mpr (by norm_num)) (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (1565968011028812780) 511062820 2147483647).mpr (by norm_num))
theorem CirclePower1350 : (g^(1350:Nat)).val = (850500514,1254285028) := by
  exact circle_power_even 675 407098725 511062820 850500514 1254285028 CirclePower675 (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (-95455834089726775) 850500514 2147483647).mpr (by norm_num)) (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (416106044833809000) 1254285028 2147483647).mpr (by norm_num))
theorem CirclePower1351 : (g^(1351:Nat)).val = (694390503,120432134) := by
  exact circle_power_odd 1350 850500514 1254285028 694390503 120432134 CirclePower1350 (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (-1590448243214885016) 694390503 2147483647).mpr (by norm_num)) (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (1078444709728147078) 120432134 2147483647).mpr (by norm_num))
theorem CirclePower2702 : (g^(2702:Nat)).val = (1134711512,1910026195) := by
  exact circle_power_even 1351 694390503 120432134 1134711512 1910026195 CirclePower1351 (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (467674271756799053) 1134711512 2147483647).mpr (by norm_num)) (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (167253860211246804) 1910026195 2147483647).mpr (by norm_num))
theorem CirclePower2703 : (g^(2703:Nat)).val = (625348966,1143609726) := by
  exact circle_power_odd 2702 1134711512 1910026195 625348966 1143609726 CirclePower2702 (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (-2421935795230280461) 625348966 2147483647).mpr (by norm_num)) (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (1438827616730258766) 1143609726 2147483647).mpr (by norm_num))
theorem CirclePower5406 : (g^(5406:Nat)).val = (396540443,1837761464) := by
  exact circle_power_even 2703 625348966 1143609726 396540443 1837761464 CirclePower2703 (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (-916781876124525920) 396540443 2147483647).mpr (by norm_num)) (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (1430310319323286632) 1837761464 2147483647).mpr (by norm_num))
theorem CirclePower10812 : (g^(10812:Nat)).val = (1604915508,366495239) := by
  exact circle_power_even 5406 396540443 1837761464 1604915508 366495239 CirclePower5406 (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (-3220122875628787047) 1604915508 2147483647).mpr (by norm_num)) (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (1457493490125777104) 366495239 2147483647).mpr (by norm_num))
theorem CirclePower10813 : (g^(10813:Nat)).val = (133626069,1926920789) := by
  exact circle_power_odd 10812 1604915508 366495239 133626069 1926920789 CirclePower10812 (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (-464720292915379681) 133626069 2147483647).mpr (by norm_num)) (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (2035051839793041562) 1926920789 2147483647).mpr (by norm_num))
theorem CirclePower21626 : (g^(21626:Nat)).val = (594575852,1010523430) := by
  exact circle_power_even 10813 133626069 1926920789 594575852 1010523430 CirclePower10813 (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (-3695167800763989760) 594575852 2147483647).mpr (by norm_num)) (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (514973700616896882) 1010523430 2147483647).mpr (by norm_num))
theorem CirclePower43252 : (g^(43252:Nat)).val = (75446017,1743676201) := by
  exact circle_power_even 21626 594575852 1010523430 75446017 1743676201 CirclePower21626 (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (-667637158797438996) 75446017 2147483647).mpr (by norm_num)) (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (1201665658716424720) 1743676201 2147483647).mpr (by norm_num))
theorem CirclePower43253 : (g^(43253:Nat)).val = (369217843,2085155520) := by
  exact circle_power_odd 43252 75446017 1743676201 369217843 2085155520 CirclePower43252 (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (-2211002038200832389) 369217843 2147483647).mpr (by norm_num)) (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (95666445041611393) 2085155520 2147483647).mpr (by norm_num))
theorem CirclePower86506 : (g^(86506:Nat)).val = (709222449,833278807) := by
  exact circle_power_even 43253 369217843 2085155520 709222449 833278807 CirclePower43253 (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (-4211551726996897751) 709222449 2147483647).mpr (by norm_num)) (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (1539753246827886720) 833278807 2147483647).mpr (by norm_num))
theorem CirclePower173012 : (g^(173012:Nat)).val = (23827788,250706983) := by
  exact circle_power_even 86506 709222449 833278807 23827788 250706983 CirclePower86506 (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (-191357088029785648) 23827788 2147483647).mpr (by norm_num)) (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (1181960072400676686) 250706983 2147483647).mpr (by norm_num))
theorem CirclePower173013 : (g^(173013:Nat)).val = (1021438658,1456583693) := by
  exact circle_power_odd 173012 23827788 250706983 1021438658 1456583693 CirclePower173012 (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (-317899418505004433) 1021438658 2147483647).mpr (by norm_num)) (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (30213917401351490) 1456583693 2147483647).mpr (by norm_num))
theorem CirclePower346026 : (g^(346026:Nat)).val = (444672941,1550694451) := by
  exact circle_power_even 173013 1021438658 1456583693 444672941 1550694451 CirclePower173013 (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (-1078299122656677285) 444672941 2147483647).mpr (by norm_num)) (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (2975621785285207988) 1550694451 2147483647).mpr (by norm_num))
theorem CirclePower692052 : (g^(692052:Nat)).val = (1788157441,1842951677) := by
  exact circle_power_even 346026 444672941 1550694451 1788157441 1842951677 CirclePower346026 (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (-2206919255904601920) 1788157441 2147483647).mpr (by norm_num)) (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (1379103724237100782) 1842951677 2147483647).mpr (by norm_num))
theorem CirclePower692053 : (g^(692053:Nat)).val = (665303908,676340334) := by
  exact circle_power_odd 692052 1788157441 1842951677 665303908 676340334 CirclePower692052 (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (-2336884512077362289) 665303908 2147483647).mpr (by norm_num)) (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (2267404780259328297) 676340334 2147483647).mpr (by norm_num))
theorem CirclePower1384106 : (g^(1384106:Nat)).val = (332964377,426120718) := by
  exact circle_power_even 692053 665303908 676340334 332964377 426120718 CirclePower692053 (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (-14806957395159092) 332964377 2147483647).mpr (by norm_num)) (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (899943734696450544) 426120718 2147483647).mpr (by norm_num))
theorem CirclePower2768212 : (g^(2768212:Nat)).val = (1406061159,2103070246) := by
  exact circle_power_even 1384106 332964377 426120718 1406061159 2103070246 CirclePower1384106 (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (-70713589957837395) 1406061159 2147483647).mpr (by norm_num)) (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (283766038791325372) 2103070246 2147483647).mpr (by norm_num))
theorem CirclePower5536424 : (g^(5536424:Nat)).val = (1028940806,1867317000) := by
  exact circle_power_even 2768212 1406061159 2103070246 1028940806 1867317000 CirclePower2768212 (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (-2445896476762077235) 1028940806 2147483647).mpr (by norm_num)) (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (5914090775098350228) 1867317000 2147483647).mpr (by norm_num))
theorem CirclePower11072848 : (g^(11072848:Nat)).val = (147762746,1992448629) := by
  exact circle_power_even 5536424 1028940806 1867317000 147762746 1992448629 CirclePower5536424 (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (-2428153596237070364) 147762746 2147483647).mpr (by norm_num)) (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (3842717318075004000) 1992448629 2147483647).mpr (by norm_num))
theorem CirclePower22145696 : (g^(22145696:Nat)).val = (2030833992,2007750961) := by
  exact circle_power_even 11072848 147762746 1992448629 2030833992 2007750961 CirclePower11072848 (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (-3948017710098519125) 2030833992 2147483647).mpr (by norm_num)) (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (588819361369950468) 2007750961 2147483647).mpr (by norm_num))
theorem CirclePower44291392 : (g^(44291392:Nat)).val = (1153887263,879895739) := by
  exact circle_power_even 22145696 2030833992 2007750961 1153887263 879895739 CirclePower22145696 (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (93222781666232543) 1153887263 2147483647).mpr (by norm_num)) (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (8154817798138932624) 879895739 2147483647).mpr (by norm_num))
theorem CirclePower88582784 : (g^(88582784:Nat)).val = (1835235211,150861553) := by
  exact circle_power_even 44291392 1153887263 879895739 1835235211 150861553 CirclePower44291392 (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (557239304203275048) 1835235211 2147483647).mpr (by norm_num)) (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (2030600972000144714) 150861553 2147483647).mpr (by norm_num))
theorem CirclePower177165568 : (g^(177165568:Nat)).val = (1369470138,656587246) := by
  exact circle_power_even 88582784 1835235211 150861553 1369470138 656587246 CirclePower88582784 (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (3345329071520642712) 1369470138 2147483647).mpr (by norm_num)) (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (553732868103485366) 656587246 2147483647).mpr (by norm_num))
theorem CirclePower354331136 : (g^(354331136:Nat)).val = (193849351,241168219) := by
  exact circle_power_even 177165568 1369470138 656587246 193849351 241168219 CirclePower177165568 (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (1444341647263874528) 193849351 2147483647).mpr (by norm_num)) (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (1798353252777319896) 241168219 2147483647).mpr (by norm_num))
theorem CirclePower708662272 : (g^(708662272:Nat)).val = (169566921,703226774) := by
  exact circle_power_even 354331136 193849351 241168219 169566921 703226774 CirclePower354331136 (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (-20584538972510760) 169566921 2147483647).mpr (by norm_num)) (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (93500605469951738) 703226774 2147483647).mpr (by norm_num))
theorem FirstGeometry15X : AspisWide.FinalEncoder.exactCircleX (K := WideExact) ⟨175893,by omega⟩ = (word 169566921 0 0 0 0 0 0 0) := by
  unfold AspisWide.FinalEncoder.exactCircleX
  change algebraMap (ZMod AspisCircleGroupOrder.P) WideExact ((g^(708662272:Int)).val.1) = _
  rw [congrArg Prod.fst (first_circle_coordinates 708662272 169566921 703226774 CirclePower708662272)]
  rfl
#print axioms FirstGeometry15X
theorem FirstGeometry15Y : AspisWide.FinalEncoder.exactCircleY (K := WideExact) ⟨175893,by omega⟩ = (word 703226774 0 0 0 0 0 0 0) := by
  unfold AspisWide.FinalEncoder.exactCircleY
  change algebraMap (ZMod AspisCircleGroupOrder.P) WideExact ((g^(708662272:Int)).val.2) = _
  rw [congrArg Prod.snd (first_circle_coordinates 708662272 169566921 703226774 CirclePower708662272)]
  rfl
#print axioms FirstGeometry15Y
end AspisRefine.PinnedArithmetic
