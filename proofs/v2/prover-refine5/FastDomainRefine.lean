import Prover4Base
import MerkleTreeRefine
import CircleOrderAndSimd

/-!
# Fast Domain Table and Fibre-Point Refinement (Pass 4, Helper Module)

Ports the kernel-verified `fast_domain.{TABLE_A, TABLE_B, fibre_point, line_node}`
refinement from verifier-side `docs/v2-128/refine/Domain{Mul,TableB,TableA,Point}.lean`
to `AspisV2Prover/Funs.lean` (`4dced9af`), and additionally refines
`aspis_core.r0.domain.{FibreIndex.new, fibre_point}` against `V2.ZK3.Honest.Trial.Domain`.
-/

set_option maxHeartbeats 400000
set_option maxRecDepth 4096

namespace V2.ProverRefine4

open Aeneas Aeneas.Std AspisV2Prover V2.Sound V2.Sound.RO V2.Sound.RO.Exchange
open V2.ZK3.Honest.Trial
open V2.ProverRefine2 V2.ProverRefine3
open AspisV2Prover.fast_domain
open AspisV2Prover.aspis_core.r0.domain
open scoped Classical V2.Sound.Concrete

noncomputable section

private abbrev PNat := ℕ × ℕ
private def pNat : ℕ := 2147483647

private def mulNat (a b : PNat) : PNat :=
  let re := (a.1 * b.1 + (pNat - a.2 % pNat) * b.2) % pNat
  let im := (a.1 * b.2 + a.2 * b.1) % pNat
  (re, im)

private def toPoint (a : PNat) : Domain.Point := ((a.1 : M), (a.2 : M))

private theorem mulNat_lt (a b : PNat) : (mulNat a b).1 < p ∧ (mulNat a b).2 < p :=
  ⟨Nat.mod_lt _ (by decide), Nat.mod_lt _ (by decide)⟩

private theorem mulNat_sound (a b : PNat) :
    toPoint (mulNat a b) = Domain.mul (toPoint a) (toPoint b) := by
  have hp : (pNat : M) = 0 := by
    change ((p : ℕ) : ZMod p) = 0; exact ZMod.natCast_self p
  have hmod : ∀ n : ℕ, ((n % pNat : ℕ) : M) = (n : M) := fun n => ZMod.natCast_mod n p
  have hsub : ((pNat - a.2 % pNat : ℕ) : M) = -(a.2 : M) := by
    have hle : a.2 % pNat ≤ pNat := le_of_lt (Nat.mod_lt _ (by decide))
    rw [Nat.cast_sub hle, hp, zero_sub, hmod]
  unfold toPoint mulNat Domain.mul
  ext
  · dsimp only; rw [hmod]; push_cast; rw [hsub]; ring
  · dsimp only; rw [hmod]; push_cast; ring

private def pow2Nat : ℕ → PNat
  | 0 => (2, 1268011823)
  | k + 1 => mulNat (pow2Nat k) (pow2Nat k)

private theorem pow2Nat_sound (k : ℕ) : toPoint (pow2Nat k) = Domain.power (2 ^ k) := by
  induction k with
  | zero =>
    change toPoint (2, 1268011823) = Domain.mul (1, 0) Domain.g
    simp [toPoint, Domain.mul, Domain.g]
  | succ k ih =>
    rw [pow2Nat, mulNat_sound, ih, pow_succ, mul_two, Domain.powerAdd]

private def powNatAux : ℕ → ℕ → PNat → PNat
  | 0, _, _ => (1, 0)
  | fuel + 1, n, base =>
    if n = 0 then (1, 0)
    else
      let half := powNatAux fuel (n / 2) (mulNat base base)
      if n % 2 = 1 then mulNat base half else half

private theorem powNatAux_sound (fuel n k : ℕ) (h : n < 2 ^ fuel) :
    toPoint (powNatAux fuel n (pow2Nat k)) = Domain.power (n * 2 ^ k) := by
  induction fuel generalizing n k with
  | zero =>
    have hn : n = 0 := by simp at h; exact h
    subst hn; simp [powNatAux, toPoint, Domain.power]
  | succ fuel ih =>
    unfold powNatAux
    by_cases hn : n = 0
    · subst hn; simp [toPoint, Domain.power]
    · simp only [hn, ↓reduceIte]
      have hhalf : n / 2 < 2 ^ fuel := by rw [pow_succ'] at h; omega
      have step := ih (n / 2) (k + 1) hhalf
      rw [pow2Nat] at step
      by_cases hodd : n % 2 = 1
      · simp only [hodd, ↓reduceIte]
        rw [mulNat_sound, pow2Nat_sound, step, ← Domain.powerAdd]
        apply congrArg Domain.power
        rw [pow_succ']
        have hdiv : n = 2 * (n / 2) + 1 := by omega
        conv_rhs => rw [hdiv]
        ring
      · simp only [hodd, ↓reduceIte]
        rw [step]
        apply congrArg Domain.power
        rw [pow_succ']
        have hdiv : n = 2 * (n / 2) := by omega
        conv_rhs => rw [hdiv]
        ring

private def powNat (n : ℕ) : PNat := powNatAux 32 n (pow2Nat 0)

private theorem powNat_sound (n : ℕ) (hn : n < 2 ^ 32) : toPoint (powNat n) = Domain.power n := by
  simpa [powNat] using powNatAux_sound 32 n 0 hn

private def revNat : ℕ → ℕ → ℕ
  | 0, _ => 0
  | n + 1, u => u % 2 * 2 ^ n + revNat n (u / 2)

private theorem revNat_eq (n u : ℕ) : revNat n u = Domain.rev n u := by
  induction n generalizing u with
  | zero => rfl
  | succ n ih => unfold revNat Domain.rev; rw [ih]

private theorem revNat_lt (n u : ℕ) : revNat n u < 2 ^ n := by
  rw [revNat_eq]; exact domain_rev_lt n u

private def rowA (r : ℕ) : PNat := powNat (128 + 524288 * revNat 5 r)
private def colA (c : ℕ) : PNat := powNat (16777216 * revNat 6 c)
private def rowB (r : ℕ) : PNat := powNat (512 * revNat 4 r)
private def colB (c : ℕ) : PNat := powNat (8192 * revNat 6 c)

private theorem entryA_sound (r c : ℕ) (hc : c < 64) :
    toPoint (mulNat (rowA r) (colA c)) =
      Domain.power (128 + 512 * (Domain.rev 11 (64 * r + c) * 1024)) := by
  have hr : 128 + 524288 * revNat 5 r < 2 ^ 32 := by have := revNat_lt 5 r; omega
  have hcc : 16777216 * revNat 6 c < 2 ^ 32 := by have := revNat_lt 6 c; omega
  rw [mulNat_sound, rowA, colA, powNat_sound _ hr, powNat_sound _ hcc, ← Domain.powerAdd]
  have hrev := Domain.revAdd 6 5 (64 * r + c)
  have hdiv : (64 * r + c) / 2 ^ 6 = r := by omega
  have hmod : Domain.rev 6 (64 * r + c) = Domain.rev 6 c := by
    rw [← Domain.revMod 6 (64 * r + c), ← Domain.revMod 6 c]
    apply congrArg (Domain.rev 6); omega
  rw [hdiv, hmod] at hrev
  rw [show (11 : ℕ) = 6 + 5 by decide, hrev, revNat_eq, revNat_eq]
  apply congrArg Domain.power; ring

private theorem entryB_sound (r c : ℕ) (hc : c < 64) :
    toPoint (mulNat (rowB r) (colB c)) =
      Domain.power (512 * Domain.rev 10 (64 * r + c)) := by
  have hr : 512 * revNat 4 r < 2 ^ 32 := by have := revNat_lt 4 r; omega
  have hcc : 8192 * revNat 6 c < 2 ^ 32 := by have := revNat_lt 6 c; omega
  rw [mulNat_sound, rowB, colB, powNat_sound _ hr, powNat_sound _ hcc, ← Domain.powerAdd]
  have hrev := Domain.revAdd 6 4 (64 * r + c)
  have hdiv : (64 * r + c) / 2 ^ 6 = r := by omega
  have hmod : Domain.rev 6 (64 * r + c) = Domain.rev 6 c := by
    rw [← Domain.revMod 6 (64 * r + c), ← Domain.revMod 6 c]
    apply congrArg (Domain.rev 6); omega
  rw [hdiv, hmod] at hrev
  rw [show (10 : ℕ) = 6 + 4 by decide, hrev, revNat_eq, revNat_eq]
  apply congrArg Domain.power; ring

private def checkPairs (base : PNat) : List (U32 × U32) → List PNat → Bool
  | [], [] => true
  | x :: xs, c :: cs =>
    let e := mulNat base c
    (x.1.val == e.1 && x.2.val == e.2) && checkPairs base xs cs
  | _, _ => false

private theorem checkPairs_ok (base : PNat) (xs : List (U32 × U32)) (cs : List PNat)
    (ok : checkPairs base xs cs = true) (i : ℕ) (hi : i < xs.length) :
    ∃ x c, xs[i]? = some x ∧ cs[i]? = some c ∧
      x.1.val = (mulNat base c).1 ∧ x.2.val = (mulNat base c).2 := by
  induction xs generalizing cs i with
  | nil => simp at hi
  | cons x xs ih =>
    cases cs with
    | nil => simp [checkPairs] at ok
    | cons c cs =>
      simp only [checkPairs, Bool.and_eq_true, beq_iff_eq] at ok
      cases i with
      | zero => exact ⟨x, c, rfl, rfl, ok.1.1, ok.1.2⟩
      | succ i => simp only [List.length_cons] at hi; exact ih cs ok.2 i (by omega)

private def checkList (fn : ℕ → PNat) : ℕ → List PNat → Bool
  | _, [] => true
  | i, a :: rest => (a == fn i) && checkList fn (i + 1) rest

private theorem checkList_ok (fn : ℕ → PNat) (i0 : ℕ) (xs : List PNat)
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

private def checkRows (cols : List PNat) :
    List PNat → List (Array (U32 × U32) 64#usize) → Bool
  | [], [] => true
  | r :: rs, row :: rows => checkPairs r row.val cols && checkRows cols rs rows
  | _, _ => false

private theorem checkRows_ok (cols : List PNat) (rs : List PNat)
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

private def rowsBList : List PNat := [
  (1, 0), (595037635, 2111542451), (1633461177, 574296567), (1121167, 714917308),
  (1022251061, 788094511), (235158087, 2112924242), (2054061671, 949045631), (1883166840, 347102028),
  (6346213, 905523693), (1781794005, 336873408), (1743980363, 345791924), (1510720600, 1956487951),
  (999230472, 1852479283), (1739299167, 1982296282), (1309393381, 53742718), (1699022782, 2146531477)
]

private def colsBList : List PNat := [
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

private def rowsAList0 : List PNat := [
  (212706801, 1223819887), (1993279917, 1922007123), (1607923274, 1825935004), (45527540, 305103502),
  (1814011191, 2023235829), (517013818, 1419850896), (176300780, 1979519110), (644402256, 482973198),
  (667326951, 1610985534), (1536778656, 60102860), (284596754, 447864018), (1764907825, 455771636),
  (546930332, 1505165579), (130625086, 1392003839), (1353636408, 2105549725), (1472515367, 1407001491)
]

private def rowsAList1 : List PNat := [
  (199040872, 1126113092), (739557941, 281137576), (1049861288, 826580816), (57379685, 1213083068),
  (1961142172, 317130913), (1442994695, 282953238), (471175289, 595459865), (1997346058, 506211542),
  (1813265317, 565314330), (158332735, 781423213), (1122413527, 1181424704), (488715237, 940608935),
  (1079036469, 1507584477), (1609372335, 1453133362), (361929347, 1283979307), (1165591509, 9239680)
]

private def colsAList : List PNat := [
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

private theorem rowsB_check : checkList rowB 0 rowsBList = true := by decide
private theorem colsB_check : checkList colB 0 colsBList = true := by decide
private theorem tableB_check : checkRows colsBList rowsBList TABLE_B.val = true := by
  unfold TABLE_B; decide

private theorem rowsA0_check : checkList rowA 0 rowsAList0 = true := by decide
private theorem rowsA1_check : checkList rowA 16 rowsAList1 = true := by decide
private theorem colsA_check : checkList colA 0 colsAList = true := by decide
private theorem tableA0_check : checkRows colsAList rowsAList0 (TABLE_A.val.take 16) = true := by
  unfold TABLE_A; decide
private theorem tableA1_check : checkRows colsAList rowsAList1 (TABLE_A.val.drop 16) = true := by
  unfold TABLE_A; decide

private theorem tableB_refines (r c : Usize) (hr : r.val < 16) (hc : c.val < 64) :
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
  refine ⟨row, x, by simp [Array.index_usize, hrow], by simp [Array.index_usize, hx],
    by unfold CanonM31; omega, by unfold CanonM31; omega, ?_⟩
  have pt : (absM31 x.1, absM31 x.2) = toPoint (mulNat (rowB r.val) (colB c.val)) := by
    unfold absM31 toPoint; rw [e1, e2]
  exact pt.trans (entryB_sound r.val c.val hc)

private theorem tableA_refines (r c : Usize) (hr : r.val < 32) (hc : c.val < 64) :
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
    rw [hra', Option.some.injEq] at hra; rw [hca', Option.some.injEq] at hca
    subst ra ca; rw [List.getElem?_take_of_lt hlow] at hrow
    refine ⟨row, x, by simp [Array.index_usize, hrow], by simp [Array.index_usize, hx],
      by unfold CanonM31; omega, by unfold CanonM31; omega, ?_⟩
    have pt : (absM31 x.1, absM31 x.2) = toPoint (mulNat (rowA r.val) (colA c.val)) := by
      unfold absM31 toPoint; rw [e1, e2]
    exact pt.trans (entryA_sound r.val c.val hc)
  · have hdl : r.val - 16 < (TABLE_A.val.drop 16).length := by simp [hlen]; omega
    obtain ⟨ra, row, x, ca, hra, hrow, hx, hca, e1, e2⟩ :=
      checkRows_ok colsAList rowsAList1 (TABLE_A.val.drop 16) tableA1_check (r.val - 16) c.val hdl hc
    have hra' := checkList_ok rowA 16 rowsAList1 rowsA1_check (r.val - 16)
      (by simpa [rowsAList1] using (show r.val - 16 < 16 by omega))
    rw [show 16 + (r.val - 16) = r.val by omega] at hra'
    rw [hra', Option.some.injEq] at hra; rw [hca', Option.some.injEq] at hca
    subst ra ca; rw [List.getElem?_drop, show 16 + (r.val - 16) = r.val by omega] at hrow
    refine ⟨row, x, by simp [Array.index_usize, hrow], by simp [Array.index_usize, hx],
      by unfold CanonM31; omega, by unfold CanonM31; omega, ?_⟩
    have pt : (absM31 x.1, absM31 x.2) = toPoint (mulNat (rowA r.val) (colA c.val)) := by
      unfold absM31 toPoint; rw [e1, e2]
    exact pt.trans (entryA_sound r.val c.val hc)

theorem usize_mask2047 (u : Usize) : (u &&& 2047#usize).val = u.val % 2048 := by
  rw [UScalar.val_and]
  change u.val &&& (2 ^ 11 - 1) = u.val % 2 ^ 11
  exact Nat.and_two_pow_sub_one_eq_mod _ _

theorem usize_shr11 (u : Usize) : (Usize.wrapping_shr u 11#u32).val = u.val / 2048 := by
  have hb : 11 < UScalarTy.Usize.numBits := by
    cases System.Platform.numBits_eq <;> simp_all [UScalarTy.numBits]
  change (u.bv.ushiftRight (11 % UScalarTy.Usize.numBits)).toNat = _
  rw [Nat.mod_eq_of_lt hb, BitVec.ushiftRight_eq, BitVec.toNat_ushiftRight,
    Nat.shiftRight_eq_div_pow]
  rfl

theorem usize_div_ok (x y : Usize) (hy : y.val ≠ 0) :
    ∃ q, (x / y : Result Usize) = Result.ok q ∧ q.val = x.val / y.val := by
  have hbv : y.bv ≠ 0 := fun h => hy (by change y.bv.toNat = 0; rw [h]; rfl)
  refine ⟨⟨x.bv / y.bv⟩, ?_, ?_⟩
  · change UScalar.div x y = _
    unfold UScalar.div
    simp only [bne_iff_ne, ne_eq, hbv, not_false_eq_true, ↓reduceIte, BitVec.udiv_eq]
  · change (x.bv / y.bv).toNat = x.bv.toNat / y.bv.toNat
    exact BitVec.toNat_udiv

theorem usize_mod_ok (x y : Usize) (hy : y.val ≠ 0) :
    ∃ r, (x % y : Result Usize) = Result.ok r ∧ r.val = x.val % y.val := by
  refine ⟨⟨x.bv % y.bv⟩, ?_, ?_⟩
  · change UScalar.rem x y = _
    unfold UScalar.rem
    simp only [bne_iff_ne, ne_eq, hy, not_false_eq_true, ↓reduceIte, BitVec.umod_eq]
  · change (x.bv % y.bv).toNat = x.bv.toNat % y.bv.toNat
    exact BitVec.toNat_umod

theorem fibre_index_new_ok (u : Usize) (hu : u.val < 2097152) :
    FibreIndex.new u = Result.ok (.Ok u) := by
  simp only [FibreIndex.new, fibre_count_eq, bind_ok]
  have hlt : u < 2097152#usize := by rw [UScalar.lt_equiv]; exact hu
  simp only [hlt, ↓reduceIte]

theorem fast_domain_fibre_point_refines (u : FibreIndex) (hu : u.val < 2097152) :
    ∃ pt, fast_domain.fibre_point u = Result.ok pt ∧
      CanonM31 pt.x ∧ CanonM31 pt.y ∧
      (absM31 pt.x, absM31 pt.y) = Domain.factored u.val := by
  have hlo_val : (u &&& 2047#usize).val = u.val % 2048 := usize_mask2047 u
  have hhi_val : (Usize.wrapping_shr u 11#u32).val = u.val / 2048 := usize_shr11 u
  obtain ⟨rA, erA, vrA⟩ := usize_div_ok (u &&& 2047#usize) 64#usize (by decide)
  obtain ⟨cA, ecA, vcA⟩ := usize_mod_ok (u &&& 2047#usize) 64#usize (by decide)
  obtain ⟨rB, erB, vrB⟩ := usize_div_ok (Usize.wrapping_shr u 11#u32) 64#usize (by decide)
  obtain ⟨cB, ecB, vcB⟩ := usize_mod_ok (Usize.wrapping_shr u 11#u32) 64#usize (by decide)
  have hrA : rA.val < 32 := by rw [vrA, hlo_val]; change (u.val % 2048) / 64 < 32; omega
  have hcA : cA.val < 64 := by rw [vcA, hlo_val]; change (u.val % 2048) % 64 < 64; omega
  have hrB : rB.val < 16 := by rw [vrB, hhi_val]; change (u.val / 2048) / 64 < 16; omega
  have hcB : cB.val < 64 := by rw [vcB, hhi_val]; change (u.val / 2048) % 64 < 64; omega
  obtain ⟨rowA', pA, erowA, epA, cpA1, cpA2, vpA⟩ := tableA_refines rA cA hrA hcA
  obtain ⟨rowB', pB, erowB, epB, cpB1, cpB2, vpB⟩ := tableB_refines rB cB hrB hcB
  rcases pA with ⟨a0, a1⟩
  rcases pB with ⟨b0, b1⟩
  obtain ⟨z, ez, cz, vz⟩ := cm31_mul_refines ⟨a0, a1⟩ ⟨b0, b1⟩ ⟨cpA1, cpA2⟩ ⟨cpB1, cpB2⟩
  have eqA : 64 * rA.val + cA.val = u.val % 2048 := by
    rw [vrA, vcA, hlo_val]; change 64 * ((u.val % 2048) / 64) + (u.val % 2048) % 64 = _; omega
  have eqB : 64 * rB.val + cB.val = u.val / 2048 := by
    rw [vrB, vcB, hhi_val]; change 64 * ((u.val / 2048) / 64) + (u.val / 2048) % 64 = _; omega
  have tv : ∀ x y : U32, table_value (x, y) = Result.ok { a := x, b := y } := fun _ _ => rfl
  refine ⟨⟨z.a, z.b⟩, ?_, cz.1, cz.2, ?_⟩
  · simp only [fast_domain.fibre_point, FibreIndex.get, bind_ok, bind_lift,
      erA, ecA, erowA, epA, tv, erB, ecB, erowB, epB, ez]
  · change absCM31 z = _
    rw [vz]
    change Domain.mul (absM31 a0, absM31 a1) (absM31 b0, absM31 b1) = _
    rw [vpA, vpB, eqA, eqB, Domain.factored]

theorem fast_domain_line_node_refines (u : FibreIndex) (hu : u.val < 2097152) :
    ∃ x, fast_domain.line_node u = Result.ok x ∧ CanonM31 x ∧
      absM31 x = 2 * (Domain.factored u.val).1 ^ 2 - 1 := by
  obtain ⟨pt, ept, cpx, _, vpt⟩ := fast_domain_fibre_point_refines u hu
  obtain ⟨sq, esq, csq, vsq⟩ := m31_mul_refines pt.x pt.x cpx cpx
  obtain ⟨dbl, edbl, cdbl, vdbl⟩ := m31_double_refines sq csq
  have h1c : CanonM31 aspis_core.field.M31.ONE := by unfold CanonM31 aspis_core.field.M31.ONE p; decide
  have h1a : absM31 aspis_core.field.M31.ONE = 1 := by simp [absM31, aspis_core.field.M31.ONE]
  obtain ⟨res, eres, cres, vres⟩ := m31_sub_refines dbl aspis_core.field.M31.ONE cdbl h1c
  refine ⟨res, ?_, cres, ?_⟩
  · simp only [fast_domain.line_node, ept, esq, edbl, eres, bind_ok]
  · have hx : absM31 pt.x = (Domain.factored u.val).1 := congrArg Prod.fst vpt
    rw [vres, vdbl, vsq, h1a, hx]; ring

theorem fast_domain_line_node_line1 (u : FibreIndex) (i : Line₁) (heq : u.val = (Exchange.line i).val) :
    ∃ x, fast_domain.line_node u = Result.ok x ∧ CanonM31 x ∧ absM31 x = Domain.node i := by
  have hu : u.val < 2097152 := by rw [heq]; exact (Exchange.line i).isLt
  obtain ⟨x, hx, hxc, hxa⟩ := fast_domain_line_node_refines u hu
  exact ⟨x, hx, hxc, by rw [hxa, heq, Domain.node]⟩

/-- Refinement of `aspis_core.r0.domain.fibre_point` at `M31` (`open_fibre_f5` uses this). -/
theorem r0_fibre_point_m31_refines (hrev : U32ReverseBitsExactSpec) (u : FibreIndex) (hu : u.val < 2097152) :
    ∃ pt, aspis_core.r0.domain.fibre_point aspis_core.field.M31.Insts.Aspis_coreR0ScalarCodeField u =
        Result.ok pt ∧
      CanonM31 pt.x ∧ CanonM31 pt.y ∧
      (absM31 pt.x, absM31 pt.y) = Domain.factored u.val := by
  let g : aspis_core.field.CM31 := { a := 2#u32, b := 1268011823#u32 }
  have hgn : aspis_core.field.CM31.new 2#u32 1268011823#u32 = Result.ok g := rfl
  have hg_c : CanonCM31 g := ⟨by unfold CanonM31 p; decide, by unfold CanonM31 p; decide⟩
  have hg_a : absCM31 g = Domain.g := rfl
  have hu32 : (UScalar.cast .U32 u).val = u.val :=
    UScalar.cast_val_mod_pow_of_inBounds_eq _ _ (by change u.val < 2 ^ 32; omega)
  have hrb := hrev (UScalar.cast .U32 u)
  let rb_u32 : U32 := UScalar.ofNatCore (bitRev32 (UScalar.cast .U32 u).val) (bitRev32_lt _)
  have hrb_cast : (UScalar.cast .Usize rb_u32).val = bitRev32 u.val := by
    have hlt32 : rb_u32.val < 2 ^ 32 := bitRev32_lt _
    have hlt_usize : rb_u32.val < 2 ^ UScalarTy.Usize.numBits := by
      cases System.Platform.numBits_eq with
      | inl h => simp [UScalarTy.numBits, h]; omega
      | inr h => simp [UScalarTy.numBits, h]; omega
    rw [UScalar.cast_val_mod_pow_of_inBounds_eq _ _ hlt_usize]
    change bitRev32 (UScalar.cast .U32 u).val = bitRev32 u.val
    rw [hu32]
  have hrev18_ok : aspis_core.r0.domain.rev18 u =
      Result.ok (Usize.wrapping_shr (UScalar.cast .Usize rb_u32) 11#u32) := by
    unfold aspis_core.r0.domain.rev18
    simp only [bind_ok, bind_lift, hrb]; rfl
  let rev_u := Usize.wrapping_shr (UScalar.cast .Usize rb_u32) 11#u32
  have hrev_u : rev_u.val = Domain.rev 21 u.val := by
    rw [usize_shr11, hrb_cast]
    exact bitRev32_shr11_rev21 u.val hu
  have hrev_lt : rev_u.val < 2 ^ 21 := by rw [hrev_u]; exact domain_rev_lt 21 u.val
  let e64 := U64.wrapping_add 128#u64 (U64.wrapping_mul 512#u64 (UScalar.cast .U64 rev_u))
  have he64 : e64.val = 128 + 512 * Domain.rev 21 u.val := by
    have hc64 : (UScalar.cast .U64 rev_u).val = Domain.rev 21 u.val := by
      rw [UScalar.cast_val_mod_pow_of_inBounds_eq _ _ (by change rev_u.val < 2 ^ 64; omega)]
      exact hrev_u
    have hm : (U64.wrapping_mul 512#u64 (UScalar.cast .U64 rev_u)).val = 512 * Domain.rev 21 u.val := by
      rw [U64.wrapping_mul_val_eq, UScalar.size_def, hc64]
      change (512 * Domain.rev 21 u.val) % 2 ^ 64 = _
      exact Nat.mod_eq_of_lt (by have := domain_rev_lt 21 u.val; omega)
    rw [U64.wrapping_add_val_eq, UScalar.size_def, hm]
    change (128 + 512 * Domain.rev 21 u.val) % 2 ^ 64 = _
    exact Nat.mod_eq_of_lt (by have := domain_rev_lt 21 u.val; omega)
  obtain ⟨val, hpow, hval_c, hval_a⟩ := cm31_pow_refines g hg_c e64
  refine ⟨{ x := val.a, y := val.b }, ?_, hval_c.1, hval_c.2, ?_⟩
  · unfold aspis_core.r0.domain.fibre_point
    simp only [hgn, hrev18_ok, bind_ok, bind_lift]
    rw [show U64.wrapping_add 128#u64 (U64.wrapping_mul 512#u64
          (UScalar.cast .U64 (Usize.wrapping_shr (UScalar.cast .Usize rb_u32) 11#u32))) = e64 from rfl,
        hpow]
    have hrem : ∀ a : U32, CanonM31 a → a % aspis_core.field.P = Result.ok a := by
      intro a ha
      have hP_val : aspis_core.field.P.val = p := by unfold aspis_core.field.P p; rfl
      have hne : aspis_core.field.P.val ≠ 0 := by rw [hP_val]; unfold p; omega
      have hlt : a.val < aspis_core.field.P.val := by rw [hP_val]; exact ha
      change UScalar.rem a aspis_core.field.P = Result.ok a
      unfold UScalar.rem
      simp only [bne_iff_ne, ne_eq, hne, not_false_eq_true, ↓reduceIte]
      congr 1
      apply UScalar.eq_of_val_eq
      change a.val % aspis_core.field.P.val = a.val
      exact Nat.mod_eq_of_lt hlt
    simp only [bind_ok, aspis_core.field.M31.Insts.Aspis_coreR0ScalarCodeField.from_m31,
      hrem val.a hval_c.1, hrem val.b hval_c.2]
  · change absCM31 val = Domain.factored u.val
    rw [hval_a, hg_a, ptPow_g_eq_power, he64]
    unfold Domain.factored
    rw [← Domain.powerAdd]
    apply congrArg Domain.power
    have hr := Domain.revAdd 11 10 u.val
    have hmod : Domain.rev 11 u.val = Domain.rev 11 (u.val % 2048) := by
      rw [← Domain.revMod 11 u.val, ← Domain.revMod 11 (u.val % 2048)]
      apply congrArg (Domain.rev 11); omega
    rw [show (21 : ℕ) = 11 + 10 by decide, hr, hmod]
    change 128 + 512 * (Domain.rev 11 (u.val % 2048) * 1024 + Domain.rev 10 (u.val / 2048)) = _
    ring

#print axioms fast_domain_fibre_point_refines
#print axioms fast_domain_line_node_refines
#print axioms fast_domain_line_node_line1
#print axioms r0_fibre_point_m31_refines

end
end V2.ProverRefine4
