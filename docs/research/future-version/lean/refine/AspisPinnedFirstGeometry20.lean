import AspisPinnedFirstGeometry19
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
theorem CirclePower947 : (g^(947:Nat)).val = (1778680860,1697312536) := by
  exact circle_power_odd 946 1342970141 165874054 1778680860 1697312536 CirclePower946 (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (-210330258915000160) 1778680860 2147483647).mpr (by norm_num)) (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (1702902017055725151) 1697312536 2147483647).mpr (by norm_num))
theorem CirclePower1894 : (g^(1894:Nat)).val = (1505278990,1749765316) := by
  exact circle_power_even 947 1778680860 1697312536 1505278990 1749765316 CirclePower947 (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (282835756867588304) 1505278990 2147483647).mpr (by norm_num)) (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (6037954642442521920) 1749765316 2147483647).mpr (by norm_num))
theorem CirclePower1895 : (g^(1895:Nat)).val = (416668238,898359348) := by
  exact circle_power_odd 1894 1505278990 1749765316 416668238 898359348 CirclePower1894 (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (-2218723105152773088) 416668238 2147483647).mpr (by norm_num)) (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (1908711559733029402) 898359348 2147483647).mpr (by norm_num))
theorem CirclePower3790 : (g^(3790:Nat)).val = (1233980885,1180995567) := by
  exact circle_power_even 1895 416668238 898359348 1233980885 1180995567 CirclePower1895 (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (-633437097580960460) 1233980885 2147483647).mpr (by norm_num)) (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (748635613243977648) 1180995567 2147483647).mpr (by norm_num))
theorem CirclePower7580 : (g^(7580:Nat)).val = (1128899808,102867623) := by
  exact circle_power_even 3790 1233980885 1180995567 1128899808 102867623 CirclePower3790 (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (127958295271731736) 1128899808 2147483647).mpr (by norm_num)) (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (2914651909895473590) 102867623 2147483647).mpr (by norm_num))
theorem CirclePower7581 : (g^(7581:Nat)).val = (92239850,1618495978) := by
  exact circle_power_odd 7580 1128899808 102867623 92239850 1618495978 CirclePower7580 (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (-130437359910107113) 92239850 2147483647).mpr (by norm_num)) (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (1431458303732165230) 1618495978 2147483647).mpr (by norm_num))
theorem CirclePower15162 : (g^(15162:Nat)).val = (757574756,856962305) := by
  exact circle_power_even 7581 92239850 1618495978 757574756 856962305 CirclePower7581 (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (-2611021040874153984) 757574756 2147483647).mpr (by norm_num)) (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (298579652472646600) 856962305 2147483647).mpr (by norm_num))
theorem CirclePower30324 : (g^(30324:Nat)).val = (1694036259,861577203) := by
  exact circle_power_even 15162 757574756 856962305 1694036259 861577203 CirclePower15162 (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (-160464881262453489) 1694036259 2147483647).mpr (by norm_num)) (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (1298426018223145160) 861577203 2147483647).mpr (by norm_num))
theorem CirclePower60648 : (g^(60648:Nat)).val = (2100531055,1002740999) := by
  exact circle_power_even 30324 1694036259 861577203 2100531055 1002740999 CirclePower30324 (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (2127443570077411872) 2100531055 2147483647).mpr (by norm_num)) (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (2919086043619607154) 1002740999 2147483647).mpr (by norm_num))
theorem CirclePower121296 : (g^(121296:Nat)).val = (773584406,1470375780) := by
  exact circle_power_even 60648 2100531055 1002740999 773584406 1470375780 CirclePower60648 (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (3406741201943895024) 773584406 2147483647).mpr (by norm_num)) (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (4212577217042447890) 1470375780 2147483647).mpr (by norm_num))
theorem CirclePower121297 : (g^(121297:Nat)).val = (1186957049,153448272) := by
  exact circle_power_odd 121296 773584406 1470375780 1186957049 153448272 CirclePower121296 (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (-1864453871745678128) 1186957049 2147483647).mpr (by norm_num)) (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (980914175837183698) 153448272 2147483647).mpr (by norm_num))
theorem CirclePower242594 : (g^(242594:Nat)).val = (61108429,1591122529) := by
  exact circle_power_even 121297 1186957049 153448272 61108429 1591122529 CirclePower121297 (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (1385320663991002417) 61108429 2147483647).mpr (by norm_num)) (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (364273016214538656) 1591122529 2147483647).mpr (by norm_num))
theorem CirclePower485188 : (g^(485188:Nat)).val = (216865127,1115020201) := by
  exact circle_power_even 242594 61108429 1591122529 216865127 1115020201 CirclePower242594 (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (-2527936662196507800) 216865127 2147483647).mpr (by norm_num)) (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (194461996187393882) 1115020201 2147483647).mpr (by norm_num))
theorem CirclePower970376 : (g^(970376:Nat)).val = (1762846407,471077888) := by
  exact circle_power_even 485188 216865127 1115020201 1762846407 471077888 CirclePower485188 (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (-1196239565329354272) 1762846407 2147483647).mpr (by norm_num)) (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (483617994994861054) 471077888 2147483647).mpr (by norm_num))
theorem CirclePower970377 : (g^(970377:Nat)).val = (124114017,428466406) := by
  exact circle_power_odd 970376 1762846407 471077888 124114017 428466406 CirclePower970376 (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (-597332328012177010) 124114017 2147483647).mpr (by norm_num)) (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (2235310087151225737) 428466406 2147483647).mpr (by norm_num))
theorem CirclePower1940754 : (g^(1940754:Nat)).val = (642810363,1130960187) := by
  exact circle_power_even 970377 124114017 428466406 642810363 1130960187 CirclePower970377 (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (-168179171854680547) 642810363 2147483647).mpr (by norm_num)) (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (106357373596425804) 1130960187 2147483647).mpr (by norm_num))
theorem CirclePower3881508 : (g^(3881508:Nat)).val = (481155025,145770640) := by
  exact circle_power_even 1940754 642810363 1130960187 481155025 145770640 CirclePower1940754 (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (-865865781798883200) 481155025 2147483647).mpr (by norm_num)) (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (1453985856688035762) 145770640 2147483647).mpr (by norm_num))
theorem CirclePower7763016 : (g^(7763016:Nat)).val = (1236231757,1614615727) := by
  exact circle_power_even 3881508 481155025 145770640 1236231757 1614615727 CirclePower3881508 (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (210261078596741025) 1236231757 2147483647).mpr (by norm_num)) (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (140276551866932000) 1614615727 2147483647).mpr (by norm_num))
theorem CirclePower15526032 : (g^(15526032:Nat)).val = (891611237,357126584) := by
  exact circle_power_even 7763016 1236231757 1614615727 891611237 357126584 CirclePower7763016 (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (-1078714988860431480) 891611237 2147483647).mpr (by norm_num)) (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (3992078474138084678) 357126584 2147483647).mpr (by norm_num))
theorem CirclePower31052064 : (g^(31052064:Nat)).val = (786408929,1835333989) := by
  exact circle_power_even 15526032 891611237 357126584 786408929 1835333989 CirclePower15526032 (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (667431200945161113) 786408929 2147483647).mpr (by norm_num)) (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (636836150651648816) 1835333989 2147483647).mpr (by norm_num))
theorem CirclePower62104128 : (g^(62104128:Nat)).val = (759704446,252669993) := by
  exact circle_power_even 31052064 786408929 1835333989 759704446 252669993 CirclePower31052064 (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (-2750011847567725080) 759704446 2147483647).mpr (by norm_num)) (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (2886646073293575562) 252669993 2147483647).mpr (by norm_num))
theorem CirclePower124208256 : (g^(124208256:Nat)).val = (881914514,244843731) := by
  exact circle_power_even 62104128 759704446 252669993 881914514 244843731 CirclePower62104128 (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (513308719909546867) 881914514 2147483647).mpr (by norm_num)) (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (383909034105777756) 244843731 2147483647).mpr (by norm_num))
theorem CirclePower248416512 : (g^(248416512:Nat)).val = (1599965435,1071709682) := by
  exact circle_power_even 124208256 881914514 244843731 1599965435 1071709682 CirclePower124208256 (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (717824757393855835) 1599965435 2147483647).mpr (by norm_num)) (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (431862480061623468) 1071709682 2147483647).mpr (by norm_num))
theorem CirclePower496833024 : (g^(496833024:Nat)).val = (1097696142,1309044009) := by
  exact circle_power_even 248416512 1599965435 1071709682 1097696142 1309044009 CirclePower248416512 (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (1411327750702198101) 1097696142 2147483647).mpr (by norm_num)) (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (3429396895109683340) 1309044009 2147483647).mpr (by norm_num))
theorem CirclePower993666048 : (g^(993666048:Nat)).val = (267416613,965155246) := by
  exact circle_power_even 496833024 1097696142 1309044009 267416613 965155246 CirclePower496833024 (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (-508659397337107917) 267416613 2147483647).mpr (by norm_num)) (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (2873865116775026556) 965155246 2147483647).mpr (by norm_num))
theorem FirstGeometry20X : AspisWide.FinalEncoder.exactCircleX (K := WideExact) ⟨71479,by omega⟩ = (word 267416613 0 0 0 0 0 0 0) := by
  unfold AspisWide.FinalEncoder.exactCircleX
  change algebraMap (ZMod AspisCircleGroupOrder.P) WideExact ((g^(993666048:Int)).val.1) = _
  rw [congrArg Prod.fst (first_circle_coordinates 993666048 267416613 965155246 CirclePower993666048)]
  rfl
#print axioms FirstGeometry20X
theorem FirstGeometry20Y : AspisWide.FinalEncoder.exactCircleY (K := WideExact) ⟨71479,by omega⟩ = (word 965155246 0 0 0 0 0 0 0) := by
  unfold AspisWide.FinalEncoder.exactCircleY
  change algebraMap (ZMod AspisCircleGroupOrder.P) WideExact ((g^(993666048:Int)).val.2) = _
  rw [congrArg Prod.snd (first_circle_coordinates 993666048 267416613 965155246 CirclePower993666048)]
  rfl
#print axioms FirstGeometry20Y
end AspisRefine.PinnedArithmetic
