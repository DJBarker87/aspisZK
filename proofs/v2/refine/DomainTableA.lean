import DomainTableB

namespace V2.Refine.OnlineProof
open V2.Sound V2.Sound.RO V2.Sound.RO.Exchange
open V2.ZK.Honest.Trial
open scoped Classical V2.Sound.Concrete
set_option autoImplicit false

open Aeneas Aeneas.Std AspisV2
open AspisV2.aspis_r1_cost_probe.fast_domain

def rowsAList0 : List PNat := [
  (212706801, 1223819887), (1993279917, 1922007123), (1607923274, 1825935004), (45527540, 305103502),
  (1814011191, 2023235829), (517013818, 1419850896), (176300780, 1979519110), (644402256, 482973198),
  (667326951, 1610985534), (1536778656, 60102860), (284596754, 447864018), (1764907825, 455771636),
  (546930332, 1505165579), (130625086, 1392003839), (1353636408, 2105549725), (1472515367, 1407001491)
]

def rowsAList1 : List PNat := [
  (199040872, 1126113092), (739557941, 281137576), (1049861288, 826580816), (57379685, 1213083068),
  (1961142172, 317130913), (1442994695, 282953238), (471175289, 595459865), (1997346058, 506211542),
  (1813265317, 565314330), (158332735, 781423213), (1122413527, 1181424704), (488715237, 940608935),
  (1079036469, 1507584477), (1609372335, 1453133362), (361929347, 1283979307), (1165591509, 9239680)
]

def colsAList : List PNat := [
  (1, 0), (0, 2147483646), (32768, 2147450879), (2147450879, 2147450879),
  (590768354, 978592373), (978592373, 1556715293), (1168891274, 1556715293), (1556715293, 978592373),
  (1179735656, 1241207368), (1241207368, 967747991), (1415090252, 2112881577), (2112881577, 732393395),
  (34602070, 732393395), (732393395, 2112881577), (906276279, 967747991), (967747991, 1241207368),
  (579625837, 1690787918), (1690787918, 1567857810), (1641940819, 2121318970), (2121318970, 505542828),
  (1952787376, 1580223790), (1580223790, 194696271), (1013961365, 280947147), (280947147, 1133522282),
  (1866536500, 1133522282), (1133522282, 280947147), (567259857, 194696271), (194696271, 1580223790),
  (26164677, 505542828), (505542828, 2121318970), (456695729, 1567857810), (1567857810, 1690787918),
  (838195206, 1774253895), (1774253895, 1309288441), (1739004854, 262191051), (262191051, 408478793),
  (206059115, 212443077), (212443077, 1941424532), (1796741361, 883753057), (883753057, 350742286),
  (2140339328, 404685994), (404685994, 7144319), (9803698, 68458636), (68458636, 2137679949),
  (14530030, 228509164), (228509164, 2132953617), (1038945916, 134155457), (134155457, 1108537731),
  (2013328190, 1108537731), (1108537731, 134155457), (1918974483, 2132953617), (2132953617, 228509164),
  (2079025011, 2137679949), (2137679949, 68458636), (1742797653, 7144319), (7144319, 404685994),
  (1263730590, 350742286), (350742286, 883753057), (1935040570, 1941424532), (1941424532, 212443077),
  (1885292596, 408478793), (408478793, 262191051), (373229752, 1309288441), (1309288441, 1774253895)
]

theorem rowsA0_check : checkList rowA 0 rowsAList0 = true := by decide
theorem rowsA1_check : checkList rowA 16 rowsAList1 = true := by decide
theorem colsA_check : checkList colA 0 colsAList = true := by decide

theorem tableA0_check : checkRows colsAList rowsAList0 (TABLE_A.val.take 16) = true := by
  unfold TABLE_A
  decide

theorem tableA1_check : checkRows colsAList rowsAList1 (TABLE_A.val.drop 16) = true := by
  unfold TABLE_A
  decide

theorem tableA_refines (r c : Usize) (hr : r.val < 32) (hc : c.val < 64) :
    ∃ row x, Array.index_usize TABLE_A r = Result.ok row ∧
      Array.index_usize row c = Result.ok x ∧
      CanonM31 x.1 ∧ CanonM31 x.2 ∧
      (absM31 x.1, absM31 x.2) =
        Domain.power (128 + 512 * (Domain.rev 11 (64 * r.val + c.val) * 1024)) := by
  have hlen : TABLE_A.val.length = 32 := TABLE_A.property
  have hca' := checkList_ok colA 0 colsAList colsA_check c.val (by simpa [colsAList] using hc)
  simp only [Nat.zero_add] at hca'
  have hlt := mulNat_lt (rowA r.val) (colA c.val)
  by_cases hlow : r.val < 16
  · have htl : r.val < (TABLE_A.val.take 16).length := by simp [hlen]; omega
    obtain ⟨ra, row, x, ca, hra, hrow, hx, hca, e1, e2⟩ :=
      checkRows_ok colsAList rowsAList0 (TABLE_A.val.take 16) tableA0_check r.val c.val htl hc
    have hra' := checkList_ok rowA 0 rowsAList0 rowsA0_check r.val (by simpa [rowsAList0] using hlow)
    simp only [Nat.zero_add] at hra'
    rw [hra', Option.some.injEq] at hra
    rw [hca', Option.some.injEq] at hca
    subst ra ca
    rw [List.getElem?_take_of_lt hlow] at hrow
    have c1 : CanonM31 x.1 := by unfold CanonM31; omega
    have c2 : CanonM31 x.2 := by unfold CanonM31; omega
    refine ⟨row, x, ?_, ?_, c1, c2, ?_⟩
    · simp [Array.index_usize, hrow]
    · simp [Array.index_usize, hx]
    · have pt : (absM31 x.1, absM31 x.2) = toPoint (mulNat (rowA r.val) (colA c.val)) := by
        unfold absM31 toPoint
        rw [e1, e2]
      exact pt.trans (entryA_sound r.val c.val hc)
  · have hdl : r.val - 16 < (TABLE_A.val.drop 16).length := by simp [hlen]; omega
    obtain ⟨ra, row, x, ca, hra, hrow, hx, hca, e1, e2⟩ :=
      checkRows_ok colsAList rowsAList1 (TABLE_A.val.drop 16) tableA1_check (r.val - 16) c.val hdl hc
    have hra' := checkList_ok rowA 16 rowsAList1 rowsA1_check (r.val - 16)
      (by simpa [rowsAList1] using (show r.val - 16 < 16 by omega))
    rw [show 16 + (r.val - 16) = r.val by omega] at hra'
    rw [hra', Option.some.injEq] at hra
    rw [hca', Option.some.injEq] at hca
    subst ra ca
    rw [List.getElem?_drop, show 16 + (r.val - 16) = r.val by omega] at hrow
    have c1 : CanonM31 x.1 := by unfold CanonM31; omega
    have c2 : CanonM31 x.2 := by unfold CanonM31; omega
    refine ⟨row, x, ?_, ?_, c1, c2, ?_⟩
    · simp [Array.index_usize, hrow]
    · simp [Array.index_usize, hx]
    · have pt : (absM31 x.1, absM31 x.2) = toPoint (mulNat (rowA r.val) (colA c.val)) := by
        unfold absM31 toPoint
        rw [e1, e2]
      exact pt.trans (entryA_sound r.val c.val hc)

#print axioms rowsA0_check
#print axioms rowsA1_check
#print axioms colsA_check
#print axioms tableA0_check
#print axioms tableA1_check
#print axioms tableA_refines
end V2.Refine.OnlineProof
