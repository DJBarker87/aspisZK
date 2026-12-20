import LeadingPowers
namespace V2.Refine
open Aeneas Aeneas.Std AspisV2 V2.Sound V2.Sound.RO.Exchange
open AspisV2.aspis_r1_cost_probe aspis_core.field.quintic aspis_core.field.decic
open f5w24_one_tx f5w24_verify f5w24_format
open V2.Sound.RO V2.Sound.RO.Exchange.Strict V2.Sound.RO.Exchange.Strict.Sequential
noncomputable section

end
end V2.Refine

-- Excerpts from P6/Parameters, P6/Poseidon and P8/Poseidon.
namespace V2.Sound.IOP.Payment
noncomputable section
def fullConstants : List (List ℕ) :=
  [[535476833, 1394754644, 1808710114, 1343879604, 1215456658, 723701928, 1632746489, 793201441, 783676215, 996433287, 155373296, 1696762962, 2030023439, 1294481352, 236432463, 89417350, 74188492, 189907894, 1452128099, 951268580, 1475718384, 433268241, 2010132299, 1820518840],
    [1900593590, 134642805, 1188161737, 815217415, 543248187, 1547696209, 810562345, 1232267212, 47306940, 165003174, 158401728, 2074384948, 1242022652, 616689257, 682011457, 1569786016, 980963783, 500471289, 313827316, 2074957664, 1609393346, 1727383916, 2125446402, 968055099],
    [1248148297, 1963531713, 1457817824, 386179925, 1952337907, 959377774, 836976607, 46304358, 918751290, 822399482, 1526975907, 1715593647, 930433878, 963599097, 437929498, 1754146546, 1870829444, 465116521, 1534623766, 1883940293, 25265820, 1092689494, 216531872, 599782304],
    [402354276, 1194422816, 1989233491, 563878149, 375739688, 1307792708, 1619035237, 860944435, 62705095, 176625674, 24812021, 1855215398, 356799748, 2013606833, 999407416, 1070038705, 1263375886, 1020869934, 245688694, 491980492, 981123716, 247605556, 1301780243, 1369709669],
    [476455577, 92050778, 2058797298, 631680266, 1971653464, 1224554387, 188966577, 266145097, 2108955129, 1236913167, 1217697558, 700668048, 1984189573, 472371980, 279607867, 821252022, 1876976693, 34823885, 1823128214, 1051889872, 587042107, 1988826405, 1542019092, 1379762153],
    [1441352940, 1204039199, 447036254, 802291326, 1495469713, 1953684070, 1682174687, 765321629, 1870621316, 2004878384, 251743176, 2079576213, 649057048, 1478844919, 1591941516, 1791754240, 791764518, 667598912, 630523934, 1499707354, 2114401637, 1827927537, 167289764, 229166334],
    [1623073637, 2128036597, 1720418353, 1269838996, 1493275443, 1879976056, 482629718, 487987191, 2073595302, 1320457068, 2026502270, 1674460820, 1903703067, 1169960838, 95909308, 1883963972, 703517304, 1207185458, 556249829, 429363263, 615763459, 204614028, 2099998522, 402434689],
    [1928560623, 807987113, 1591561622, 529946683, 1289130378, 344461070, 1763115865, 389856563, 157935604, 1853825963, 1635969671, 1305157468, 1482662163, 1922872246, 28549754, 463565799, 1261681898, 1675180987, 1799339929, 1863838161, 205379770, 197261736, 1691612016, 1180330520]]

abbrev State := ℕ → F

def pack (f : State) (g : ℕ) : F :=
  ∑ i : Fin 4, (AdjoinRoot.root quintic)^i.val * f (4*g+i.val)

/-- External layer in six groups of four lanes. -/
def external (z : State) : State :=
  let mixed := fun i =>
    let j := 4*(i/4)
    let a := z j
    let b := z (j+1)
    let c := z (j+2)
    let d := z (j+3)
    match i%4 with
    | 0 => 2*a+3*b+c+d
    | 1 => a+2*b+3*c+d
    | 2 => a+b+2*c+3*d
    | _ => 3*a+b+c+2*d
  fun i => mixed i + ∑ g : Fin 6, mixed (4*g.val+i%4)

def full (r : ℕ) (z : State) : State :=
  external fun i => (z i + (((fullConstants[r]?.getD [])[i]?.getD 0 : ℕ) : F))^5

def extRC (r i : ℕ) : F := ((fullConstants[r]?.getD [])[i]?.getD 0 : ℕ)
variable (l : State)

def fullRC (d : ℕ) : State := fun i =>
  l 1 * extRC (2+d) i + l 9 * extRC (4+d) i + l 10 * extRC (6+d) i

def externalRound (c z : State) : State := external fun i => (z i + c i)^5

end
end V2.Sound.IOP.Payment
namespace V2.Refine
open Aeneas Aeneas.Std AspisV2 V2.Sound V2.Sound.RO.Exchange
open AspisV2.aspis_r1_cost_probe aspis_core.field.quintic aspis_core.field.decic
open f5w24_one_tx f5w24_verify f5w24_format
open V2.Sound.RO V2.Sound.RO.Exchange.Strict V2.Sound.RO.Exchange.Strict.Sequential
noncomputable section

open aspis_statement.pool_v1.f5w24_poseidon aspis_statement.poseidon24


open V2.Sound.IOP.Payment

def ConstantRow (s : Lanes U32) (n : ℕ) :=
  s.val.map (fun x => x.val) = fullConstants[n]?.getD []

theorem initial_table :
    ConstantRow initial0 0 ∧ ConstantRow initial1 1 ∧
    ConstantRow initial2 2 ∧ ConstantRow initial3 3 := by
  simp only [ConstantRow,initial0,initial1,initial2,initial3,fullConstants,EXTERNAL_INITIAL_24,
    Array.make_val,List.getElem_cons_succ,List.getElem_cons_zero,List.map_cons,List.map_nil,
    UScalar.ofNatCore_val_eq,List.getElem?_cons_succ,List.getElem?_cons_zero,Option.getD_some,
    and_self]

theorem final_table :
    ConstantRow final0 4 ∧ ConstantRow final1 5 ∧
    ConstantRow final2 6 ∧ ConstantRow final3 7 := by
  simp only [ConstantRow,final0,final1,final2,final3,fullConstants,EXTERNAL_FINAL_24,
    Array.make_val,List.getElem_cons_succ,List.getElem_cons_zero,List.map_cons,List.map_nil,
    UScalar.ofNatCore_val_eq,List.getElem?_cons_succ,List.getElem?_cons_zero,Option.getD_some,
    and_self]

theorem constant_value {s n} (h : ConstantRow s n) (i : Fin 24) :
    algebraMap M F (absM31 (laneAt s i)) = extRC n i.val := by
  have hi : i.val < s.val.length := by rw [s.property]; exact i.isLt
  unfold ConstantRow at h
  simp only [extRC,← h,List.getElem?_map,List.getElem?_eq_getElem hi,Option.map_some,
    Option.getD_some,absM31,laneAt,map_natCast]

#print axioms initial_table
#print axioms final_table
#print axioms constant_value
end
end V2.Refine
