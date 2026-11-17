import AspisPinnedFirstGeometry06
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
theorem CirclePower944 : (g^(944:Nat)).val = (144926793,2141311607) := by
  exact circle_power_even 472 1631040737 1802692420 144926793 2141311607 CirclePower472 (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (-589406075371953231) 144926793 2147483647).mpr (by norm_num)) (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (5880529546602227080) 2141311607 2147483647).mpr (by norm_num))
theorem CirclePower1888 : (g^(1888:Nat)).val = (269305067,1242485321) := by
  exact circle_power_even 944 144926793 2141311607 269305067 1242485321 CirclePower944 (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (-4564211622943657600) 269305067 2147483647).mpr (by norm_num)) (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (620666848032372702) 1242485321 2147483647).mpr (by norm_num))
theorem CirclePower3776 : (g^(3776:Nat)).val = (1759380646,1693051226) := by
  exact circle_power_even 1888 269305067 1242485321 1759380646 1693051226 CirclePower1888 (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (-1471244553788598552) 1759380646 2147483647).mpr (by norm_num)) (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (669215185236843014) 1693051226 2147483647).mpr (by norm_num))
theorem CirclePower3777 : (g^(3777:Nat)).val = (1921254657,368843461) := by
  exact circle_power_odd 3776 1759380646 1693051226 1921254657 368843461 CirclePower3776 (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (-2146808967993883706) 1921254657 2147483647).mpr (by norm_num)) (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (2230915463671480110) 368843461 2147483647).mpr (by norm_num))
theorem CirclePower7554 : (g^(7554:Nat)).val = (1730770474,998396136) := by
  exact circle_power_even 3777 1921254657 368843461 1730770474 998396136 CirclePower3777 (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (3555173958321729128) 1730770474 2147483647).mpr (by norm_num)) (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (1417284434300495754) 998396136 2147483647).mpr (by norm_num))
theorem CirclePower7555 : (g^(7555:Nat)).val = (1072138491,874694591) := by
  exact circle_power_odd 7554 1730770474 998396136 1072138491 874694591 CirclePower7554 (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (-1265978101023974980) 1072138491 2147483647).mpr (by norm_num)) (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (2194637425928106374) 874694591 2147483647).mpr (by norm_num))
theorem CirclePower15110 : (g^(15110:Nat)).val = (1348102017,1630501449) := by
  exact circle_power_even 7555 1072138491 874694591 1348102017 1630501449 CirclePower7555 (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (384390316359099800) 1348102017 2147483647).mpr (by norm_num)) (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (1875587477761204362) 1630501449 2147483647).mpr (by norm_num))
theorem CirclePower30220 : (g^(30220:Nat)).val = (100442232,999857246) := by
  exact circle_power_even 15110 1348102017 1630501449 100442232 999857246 CirclePower15110 (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (-841155926951631312) 100442232 2147483647).mpr (by norm_num)) (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (4396164584236645266) 999857246 2147483647).mpr (by norm_num))
theorem CirclePower60440 : (g^(60440:Nat)).val = (37473987,757809836) := by
  exact circle_power_even 30220 100442232 999857246 37473987 757809836 CirclePower30220 (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (-989625870409562692) 37473987 2147483647).mpr (by norm_num)) (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (200855786939226144) 757809836 2147483647).mpr (by norm_num))
theorem CirclePower120880 : (g^(120880:Nat)).val = (30721505,1544548843) := by
  exact circle_power_even 60440 37473987 757809836 30721505 1544548843 CirclePower60440 (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (-572871447836670727) 30721505 2147483647).mpr (by norm_num)) (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (56796311885472264) 1544548843 2147483647).mpr (by norm_num))
theorem CirclePower120881 : (g^(120881:Nat)).val = (102034073,1551955533) := by
  exact circle_power_odd 120880 30721505 1544548843 102034073 1551955533 CirclePower120880 (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (-1958506194063527779) 102034073 2147483647).mpr (by norm_num)) (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (38955234649451301) 1551955533 2147483647).mpr (by norm_num))
theorem CirclePower241762 : (g^(241762:Nat)).val = (1448874419,1966964354) := by
  exact circle_power_even 120881 102034073 1551955533 1448874419 1966964354 CirclePower120881 (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (-2398155024356344760) 1448874419 2147483647).mpr (by norm_num)) (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (316704688293751818) 1966964354 2147483647).mpr (by norm_num))
theorem CirclePower241763 : (g^(241763:Nat)).val = (940040221,2123975381) := by
  exact circle_power_odd 241762 1448874419 1966964354 940040221 2123975381 CirclePower241762 (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (-2494134053393808504) 940040221 2147483647).mpr (by norm_num)) (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (1837189897268184545) 2123975381 2147483647).mpr (by norm_num))
theorem CirclePower483526 : (g^(483526:Nat)).val = (480202684,673933779) := by
  exact circle_power_even 241763 940040221 2123975381 480202684 673933779 CirclePower241763 (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (-3627595801996366320) 480202684 2147483647).mpr (by norm_num)) (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (3993244573107598402) 673933779 2147483647).mpr (by norm_num))
theorem CirclePower967052 : (g^(967052:Nat)).val = (361240180,2032444442) := by
  exact circle_power_even 483526 480202684 673933779 361240180 2032444442 CirclePower483526 (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (-223592120756416985) 361240180 2147483647).mpr (by norm_num)) (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (647249619028125672) 2032444442 2147483647).mpr (by norm_num))
theorem CirclePower967053 : (g^(967053:Nat)).val = (1200735458,156480514) := by
  exact circle_power_odd 967052 361240180 2032444442 1200735458 156480514 CirclePower967052 (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (-2577163581324157406) 1200735458 2147483647).mpr (by norm_num)) (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (458056823247537024) 156480514 2147483647).mpr (by norm_num))
theorem CirclePower1934106 : (g^(1934106:Nat)).val = (1189504991,874446223) := by
  exact circle_power_even 967053 1200735458 156480514 1189504991 874446223 CirclePower967053 (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (1417279488836765568) 1189504991 2147483647).mpr (by norm_num)) (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (375783403291730824) 874446223 2147483647).mpr (by norm_num))
theorem CirclePower3868212 : (g^(3868212:Nat)).val = (1413327156,1220041325) := by
  exact circle_power_even 1934106 1189504991 874446223 1413327156 1220041325 CirclePower1934106 (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (650265926694944352) 1413327156 2147483647).mpr (by norm_num)) (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (2080316293239197986) 1220041325 2147483647).mpr (by norm_num))
theorem CirclePower7736424 : (g^(7736424:Nat)).val = (1411218608,1911729391) := by
  exact circle_power_even 3868212 1413327156 1220041325 1411218608 1911729391 CirclePower3868212 (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (508992815179292711) 1411218608 2147483647).mpr (by norm_num)) (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (3448635072129443400) 1911729391 2147483647).mpr (by norm_num))
theorem CirclePower15472848 : (g^(15472848:Nat)).val = (1740859107,1629377424) := by
  exact circle_power_even 7736424 1411218608 1911729391 1740859107 1629377424 CirclePower7736424 (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (-1663171304847773217) 1740859107 2147483647).mpr (by norm_num)) (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (5395736180079415456) 1629377424 2147483647).mpr (by norm_num))
theorem CirclePower30945696 : (g^(30945696:Nat)).val = (1251123796,825508964) := by
  exact circle_power_even 15472848 1740859107 1629377424 1251123796 825508964 CirclePower15472848 (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (375719640583961673) 1251123796 2147483647).mpr (by norm_num)) (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (5673033054621200736) 825508964 2147483647).mpr (by norm_num))
theorem CirclePower61891392 : (g^(61891392:Nat)).val = (341917304,2084609212) := by
  exact circle_power_even 30945696 1251123796 825508964 341917304 2084609212 CirclePower30945696 (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (883845703273096320) 341917304 2147483647).mpr (by norm_num)) (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (2065627817343414688) 2084609212 2147483647).mpr (by norm_num))
theorem CirclePower123782784 : (g^(123782784:Nat)).val = (1390021451,377945200) := by
  exact circle_power_even 61891392 341917304 2084609212 1390021451 377945200 CirclePower61891392 (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (-4228688123980632528) 1390021451 2147483647).mpr (by norm_num)) (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (1425527923321208896) 377945200 2147483647).mpr (by norm_num))
theorem CirclePower247565568 : (g^(247565568:Nat)).val = (2075702206,414399701) := by
  exact circle_power_even 123782784 1390021451 377945200 2075702206 414399701 CirclePower123782784 (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (1789317060037105401) 2075702206 2147483647).mpr (by norm_num)) (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (1050703870604970400) 414399701 2147483647).mpr (by norm_num))
theorem CirclePower495131136 : (g^(495131136:Nat)).val = (1439861238,554691523) := by
  exact circle_power_even 247565568 2075702206 414399701 1439861238 554691523 CirclePower247565568 (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (4136812535804377035) 1439861238 2147483647).mpr (by norm_num)) (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (1720340747062880812) 554691523 2147483647).mpr (by norm_num))
theorem CirclePower990262272 : (g^(990262272:Nat)).val = (1861772247,187808102) := by
  exact circle_power_even 495131136 1439861238 554691523 1861772247 187808102 CirclePower495131136 (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (1765517699006833115) 1861772247 2147483647).mpr (by norm_num)) (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (1597357646029770948) 187808102 2147483647).mpr (by norm_num))
theorem FirstGeometry07X : AspisWide.FinalEncoder.exactCircleX (K := WideExact) ⟨202807,by omega⟩ = (word 1861772247 0 0 0 0 0 0 0) := by
  unfold AspisWide.FinalEncoder.exactCircleX
  change algebraMap (ZMod AspisCircleGroupOrder.P) WideExact ((g^(990262272:Int)).val.1) = _
  rw [congrArg Prod.fst (first_circle_coordinates 990262272 1861772247 187808102 CirclePower990262272)]
  rfl
#print axioms FirstGeometry07X
theorem FirstGeometry07Y : AspisWide.FinalEncoder.exactCircleY (K := WideExact) ⟨202807,by omega⟩ = (word 187808102 0 0 0 0 0 0 0) := by
  unfold AspisWide.FinalEncoder.exactCircleY
  change algebraMap (ZMod AspisCircleGroupOrder.P) WideExact ((g^(990262272:Int)).val.2) = _
  rw [congrArg Prod.snd (first_circle_coordinates 990262272 1861772247 187808102 CirclePower990262272)]
  rfl
#print axioms FirstGeometry07Y
end AspisRefine.PinnedArithmetic
