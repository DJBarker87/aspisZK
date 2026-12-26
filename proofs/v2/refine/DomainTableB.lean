import DomainMul

namespace V2.Refine.OnlineProof
open V2.Sound V2.Sound.RO V2.Sound.RO.Exchange
open V2.ZK.Honest.Trial
open scoped Classical V2.Sound.Concrete
set_option autoImplicit false

open Aeneas Aeneas.Std AspisV2
open AspisV2.aspis_r1_cost_probe.fast_domain

def checkList (fn : ℕ → PNat) : ℕ → List PNat → Bool
  | _, [] => true
  | i, a :: rest => (a == fn i) && checkList fn (i + 1) rest

theorem checkList_ok (fn : ℕ → PNat) (i0 : ℕ) (xs : List PNat)
    (ok : checkList fn i0 xs = true) (k : ℕ) (hk : k < xs.length) :
    xs[k]? = some (fn (i0 + k)) := by
  induction xs generalizing i0 k with
  | nil => simp at hk
  | cons a xs ih =>
    simp only [checkList, Bool.and_eq_true, beq_iff_eq] at ok
    cases k with
    | zero => simpa using ok.1
    | succ k =>
      simp only [List.length_cons] at hk
      simpa [Nat.add_assoc, Nat.add_comm 1 k] using ih (i0 + 1) ok.2 k (by omega)

def checkRows (cols : List PNat) :
    List PNat → List (Array (U32 × U32) 64#usize) → Bool
  | [], [] => true
  | r :: rs, row :: rows => checkPairs r row.val cols && checkRows cols rs rows
  | _, _ => false

theorem checkRows_ok (cols : List PNat) (rs : List PNat)
    (rows : List (Array (U32 × U32) 64#usize))
    (ok : checkRows cols rs rows = true)
    (i c : ℕ) (hi : i < rows.length) (hc : c < 64) :
    ∃ r row x col, rs[i]? = some r ∧ rows[i]? = some row ∧ row.val[c]? = some x ∧
      cols[c]? = some col ∧
      x.1.val = (mulNat r col).1 ∧ x.2.val = (mulNat r col).2 := by
  induction rows generalizing rs i with
  | nil => simp at hi
  | cons row rows ih =>
    cases rs with
    | nil => simp [checkRows] at ok
    | cons r rs =>
      simp only [checkRows, Bool.and_eq_true] at ok
      cases i with
      | zero =>
        have hc' : c < row.val.length := by rw [row.property]; exact hc
        obtain ⟨x, col, hx, hcol, e1, e2⟩ := checkPairs_ok r row.val cols ok.1 c hc'
        exact ⟨r, row, x, col, rfl, rfl, hx, hcol, e1, e2⟩
      | succ i =>
        simp only [List.length_cons] at hi
        exact ih rs ok.2 i (by omega)

def rowsBList : List PNat := [
  (1, 0), (595037635, 2111542451), (1633461177, 574296567), (1121167, 714917308),
  (1022251061, 788094511), (235158087, 2112924242), (2054061671, 949045631), (1883166840, 347102028),
  (6346213, 905523693), (1781794005, 336873408), (1743980363, 345791924), (1510720600, 1956487951),
  (999230472, 1852479283), (1739299167, 1982296282), (1309393381, 53742718), (1699022782, 2146531477)
]

def colsBList : List PNat := [
  (1, 0), (1420207432, 2023238517), (1330239767, 1446369578), (113986326, 1659849761),
  (1543902459, 1632329423), (837291277, 535367851), (1338697498, 1881711368), (1128628559, 487113817),
  (1389168750, 838891026), (240698073, 476721530), (296310565, 109983397), (472230981, 1127178204),
  (13191618, 303576968), (1363572456, 1209117074), (1577483195, 846841358), (389608651, 1555639321),
  (438833264, 1327019128), (694768587, 1335510377), (1384581133, 347627210), (1971845238, 153904061),
  (1635360495, 1075839836), (2128165408, 1866558246), (1004021208, 1870425365), (1461783988, 258760706),
  (377761958, 572545120), (2051626085, 490550043), (324121113, 147452506), (1174950059, 1819822737),
  (1825664712, 501661179), (1466126871, 410615561), (640220223, 1154724018), (1581002989, 970103636),
  (1799120754, 343598868), (844712212, 1454882131), (521340221, 1824173925), (245650224, 1174726897),
  (124482577, 226221110), (530115096, 90442098), (607954189, 1091734815), (1055871441, 345775465),
  (263253631, 1948074535), (1479292912, 403634516), (735504938, 198004457), (386684296, 1363813538),
  (1488671228, 939868393), (1362074261, 2047718881), (474711937, 1020011657), (836848068, 529120781),
  (503318431, 730224775), (795729789, 119644040), (940196297, 1361581394), (1755458239, 1807540371),
  (338018326, 944583937), (2049933380, 1834113202), (1212070390, 338345678), (1776630073, 603111274),
  (347749121, 1576860820), (1565145988, 1765289675), (1213375404, 771547637), (818224288, 1972399941),
  (1829052821, 673049321), (914918274, 1369105915), (44588143, 2058311453), (1444319707, 1095294811)
]

theorem rowsB_check : checkList rowB 0 rowsBList = true := by decide
theorem colsB_check : checkList colB 0 colsBList = true := by decide

theorem tableB_check : checkRows colsBList rowsBList TABLE_B.val = true := by
  unfold TABLE_B
  decide

theorem tableB_refines (r c : Usize) (hr : r.val < 16) (hc : c.val < 64) :
    ∃ row x, Array.index_usize TABLE_B r = Result.ok row ∧
      Array.index_usize row c = Result.ok x ∧
      CanonM31 x.1 ∧ CanonM31 x.2 ∧
      (absM31 x.1, absM31 x.2) = Domain.power (512 * Domain.rev 10 (64 * r.val + c.val)) := by
  have hr' : r.val < TABLE_B.val.length := by rw [TABLE_B.property]; exact hr
  obtain ⟨rb, row, x, cb, hrb, hrow, hx, hcb, e1, e2⟩ :=
    checkRows_ok colsBList rowsBList TABLE_B.val tableB_check r.val c.val hr' hc
  have hrb' := checkList_ok rowB 0 rowsBList rowsB_check r.val (by simpa [rowsBList] using hr)
  have hcb' := checkList_ok colB 0 colsBList colsB_check c.val (by simpa [colsBList] using hc)
  simp only [Nat.zero_add] at hrb' hcb'
  rw [hrb', Option.some.injEq] at hrb
  rw [hcb', Option.some.injEq] at hcb
  subst rb cb
  have hlt := mulNat_lt (rowB r.val) (colB c.val)
  have c1 : CanonM31 x.1 := by unfold CanonM31; omega
  have c2 : CanonM31 x.2 := by unfold CanonM31; omega
  refine ⟨row, x, ?_, ?_, c1, c2, ?_⟩
  · simp [Array.index_usize, hrow]
  · simp [Array.index_usize, hx]
  · have pt : (absM31 x.1, absM31 x.2) = toPoint (mulNat (rowB r.val) (colB c.val)) := by
      unfold absM31 toPoint
      rw [e1, e2]
    exact pt.trans (entryB_sound r.val c.val hc)

#print axioms checkList_ok
#print axioms checkRows_ok
#print axioms rowsB_check
#print axioms colsB_check
#print axioms tableB_check
#print axioms tableB_refines
end V2.Refine.OnlineProof
