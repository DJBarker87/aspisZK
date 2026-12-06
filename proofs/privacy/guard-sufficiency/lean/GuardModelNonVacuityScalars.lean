import GuardModelDefs

/-! Generated small scalar candidate data; generator:
evidence/guardmodel-20261125/tools/nonvacuity-scalars.py.
No matrix, rank, recurrence, or native routine is evaluated here. -/
namespace PTOP.GuardModel
open FieldInstance54

def candidateX (i : Fin 22) : M31 :=
  (![858993458,505290269,1486719447,812561379,1460288879,1453681237,733287098,63786642,1443390647,1836468773,50529026,948381102,304068480,33423869,918234386,720232976,1815276231,1799387793,845389489,2120916838,2082653951,617820251] : Fin 22 → M31) i

def candidateY (i : Fin 22) : M31 :=
  (![429496730,2021161080,991146299,580400986,1632087572,892031669,157132950,637866430,844911599,562788818,656877351,392433560,266059921,534781920,577599050,79291704,130510056,1628017528,573310114,1563013871,656400662,1942784166] : Fin 22 → M31) i

def candidateLX (i : Fin 22) : M31 :=
  (![1632087572,1255794936,1385063418,261964770,288621803,684145087,245280703,874276992,1103463783,509778402,1011769459,2014127066,1848796910,1479526464,975330386,1330392805,553963076,639166221,775303110,287587980,1839053316,1131991034] : Fin 22 → M31) i

def candidateLY (i : Fin 22) : M31 :=
  (![1460288879,475567312,317675095,585106939,989560464,814773085,374308571,1428568182,943022918,800467507,1581855774,1065358619,346786066,1119667131,555945469,483333763,48900302,1006973927,248116341,863028692,661354629,988582066] : Fin 22 → M31) i

def candidateCheb (i : Fin 22) : M31 :=
  (![1858861844,678408496,1531231556,641163594,1874865237,569159003,472667994,935245419,195819381,1501355827,1571306532,1938027628,175272972,1103866460,1391750734,1331601446,1370224945,345934177,1380101332,31952608,1809999476,1171150793] : Fin 22 → M31) i

def candidateCheb2 (i : Fin 22) : M31 :=
  (![1874865237,1578316391,1648539693,1817986618,1031504707,676575927,904102510,909026118,690151955,1629751483,1406169892,4940181,4870673,1915804744,1140080569,1251816077,541447073,294554645,766918517,1342769730,1098739864,1263533616] : Fin 22 → M31) i

theorem candidate_scalar_geometry (i : Fin 22) :
    candidateX i * candidateX i + candidateY i * candidateY i = 1 ∧
    candidateLX i = 2*candidateX i*candidateX i-1 ∧
    candidateLY i = 2*candidateX i*candidateY i ∧
    candidateLX i*candidateLX i+candidateLY i*candidateLY i = 1 ∧
    candidateCheb i = 2*candidateLX i*candidateLX i-1 ∧
    candidateCheb2 i = 2*candidateCheb i*candidateCheb i-1 ∧
    candidateX i ≠ 0 ∧ candidateY i ≠ 0 ∧ candidateLX i ≠ 0 ∧
    candidateLY i ≠ 0 ∧ candidateCheb i ≠ 0 := by
  fin_cases i <;> decide

theorem candidate_LX_injective : Function.Injective candidateLX := by decide
theorem candidate_Cheb2_injective : Function.Injective candidateCheb2 := by decide

theorem candidate_scalar_geometry_map {E : Type*} [Field E]
    (f : M31 →+* E) (i : Fin 22) :
    f (candidateLX i)*f (candidateLX i)+f (candidateLY i)*f (candidateLY i)=1 ∧
    f (candidateLX i)=2*f (candidateX i)*f (candidateX i)-1 ∧
    f (candidateLY i)=2*f (candidateX i)*f (candidateY i) ∧
    f (candidateX i) ≠ 0 ∧ f (candidateY i) ≠ 0 ∧
    f (candidateLX i) ≠ 0 ∧ f (candidateLY i) ≠ 0 ∧
    2*f (candidateLX i)*f (candidateLX i)-1 ≠ 0 := by
  rcases candidate_scalar_geometry i with
    ⟨_,hlx,hly,hcircle,hcheb,_,hx,hy,hlx0,hly0,hcheb0⟩
  refine ⟨?_,?_,?_,(map_ne_zero f).mpr hx,(map_ne_zero f).mpr hy,
    (map_ne_zero f).mpr hlx0,(map_ne_zero f).mpr hly0,?_⟩
  · simpa only [map_add,map_mul,map_one] using congrArg f hcircle
  · simpa only [map_sub,map_mul,map_ofNat,map_one] using congrArg f hlx
  · simpa only [map_mul,map_ofNat] using congrArg f hly
  · have h := (map_ne_zero f).mpr hcheb0
    rw [hcheb] at h
    simpa only [map_sub,map_mul,map_ofNat,map_one] using h

#print axioms candidate_scalar_geometry
#print axioms candidate_LX_injective
#print axioms candidate_Cheb2_injective
#print axioms candidate_scalar_geometry_map
end PTOP.GuardModel
