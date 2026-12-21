import fgred.Ledger
import P7.Spend
import P8.PaymentDegree
import Priv.P16.Binding

noncomputable section
open scoped Classical V2.Sound.Concrete
namespace V2.Sound.IOP.Payment
variable (s : Statement)

def fixedD1 (b : ℕ) :=
  b = 3 ∨ (s.transfer = false ∧ (b = 27 ∨ b = 28 ∨ b = 32))

def initialD1 (b : ℕ) (z : State) (i : ℕ) : F :=
  if node b then
    if b = 4 then
      if 10 ≤ i ∧ i < 20 then 0
      else if i = 22 then 0
      else z i - (if i = 23 then 0x41531006 else 0)
    else if b = 33 then
      if 10 ≤ i ∧ i < 20 then if s.transfer = true then 0 else z i
      else if i = 22 then z i - (if s.transfer = true then 1 else 0)
      else z i - (if i = 23 then 0x41531006 else 0)
    else if 10 ≤ i ∧ i < 20 then 0 else z i - (if i = 23 then 0x41531005 else 0)
  else if fixedD1 s b ∨ note s b ∨ b = 0 ∨ b = 25 then
    let dom : F := if b = 0 then 0x41530001 else if b = 25 then 0x41530002 else
      if note s b then 0x41530003 else 0
    let len : F := if b = 0 then 10 else if b = 25 then 20 else if note s b then 22 else 0
    z i - (if i = 14 then dom else if i = 15 then len else 0)
  else 0

/-- Both squeeze blocks retain a padding threshold of zero. On withdrawal
the entire absorb vector of block 32 is zero. -/
def domainWord (b i : ℕ) : M :=
  if b = 29 then if i = 0 then V2Model.FG.domain false else 0
  else if b = 32 ∧ s.transfer = true then if i = 0 then V2Model.FG.domain true else 0
  else 0

/-- Option B3 (V2-PIN-5) input occupancy constraint on row 1017 only:
`z 0 * (z 0 - 1) = 0` (`second_occupied ∈ {0, 1}`) and
`z 1 * (1 - z 0) = 0` (`selected_second = 1 → second_occupied = 1`).
Rows 1018 and 1019 are inactive. -/
def occupancyB3 (z : State) (i : ℕ) : F :=
  if i = 0 then z 0 * (z 0 - 1)
  else if i = 1 then z 1 * (1 - z 0)
  else 0

def paymentD1 (r : ℕ) (z y x : State) (i : ℕ) : F :=
  if i < 24 then
    if r = 1017 then occupancyB3 z i
    else if r%16 = 0 then initialD1 s (r/16) z i else 0
  else if i < 48 then
    if r/16 < 57 ∧ r%16 = 12 ∧ chunk s (r/16) ≤ i-24 then
      z (i-24) - algebraMap M F (domainWord s (r/16) (i-24))
    else if 57 ≤ r/16 ∧ r/16 < 63 ∧ r%4 = 1 then path z y (i-24) else 0
  else if i < 84 then
    if r = 1008 ∨ r = 1010 ∨ r = 1012 then amount z y x (i-48)
    else if r = 1014 then conservation s z y (i-48) else 0
  else if h : i < 94 then digests s r z ⟨i-84,by omega⟩
  else scalar s r z i

def lanesD1 (a : BaseTrace) (i : Row) (j : Fin 31) :=
  let r := (number i).val
  let z := cell a r
  let y := cell a (r+1)
  let x := cell a (r ^^^ 12)
  if j.val < 7 then poseidon r z y x j.val else pack (paymentD1 s r z y x) (j.val-7)

abbrev LinkD1 := Fin 138

def edgesD1 : List Edge :=
  [⟨0,0,⟨27,0,0,24⟩,⟨32,0,0,24⟩⟩,
   ⟨0,0,⟨411,0,0,24⟩,⟨416,0,0,24⟩⟩,
   ⟨1,0,⟨443,0,0,24⟩,⟨448,0,0,24⟩⟩,
   ⟨0,0,⟨491,0,0,24⟩,⟨496,0,0,24⟩⟩,
   ⟨0,0,⟨11,0,0,10⟩,⟨28,0,0,10⟩⟩,
   ⟨0,0,⟨12,0,0,10⟩,⟨412,0,0,10⟩⟩,
   ⟨0,0,⟨28,0,10,4⟩,⟨412,1,10,4⟩⟩,
   ⟨0,0,⟨44,0,0,6⟩,⟨428,0,0,6⟩⟩,
   ⟨0,0,⟨44,1,6,1⟩,⟨1008,0,10,1⟩⟩,
   ⟨1,0,⟨460,0,6,1⟩,⟨1010,0,10,1⟩⟩,
   ⟨0,0,⟨508,0,6,1⟩,⟨1012,0,10,1⟩⟩,
   ⟨0,0,⟨1008,0,10,1⟩,⟨1014,0,0,1⟩⟩,
   ⟨0,0,⟨1010,0,10,1⟩,⟨1014,1,1,1⟩⟩,
   ⟨0,0,⟨1012,0,10,1⟩,⟨1015,0,1,1⟩⟩,
   ⟨0,0,⟨1014,0,2,1⟩,⟨1015,1,0,1⟩⟩,
   ⟨0,0,⟨64,0,22,1⟩,⟨1017,0,0,1⟩⟩,
   ⟨0,0,⟨913,0,0,1⟩,⟨1017,1,1,1⟩⟩,
   ⟨1,0,⟨459,0,0,10⟩,⟨540,0,0,10⟩⟩,
   ⟨2,0,⟨507,0,0,10⟩,⟨540,1,0,10⟩⟩,
   ⟨1,0,⟨507,1,0,10⟩,⟨528,0,10,10⟩⟩,
   ⟨3,0,⟨539,0,0,10⟩,⟨556,0,0,10⟩⟩,
   ⟨4,0,⟨539,1,0,10⟩,⟨544,0,10,10⟩⟩,
   ⟨3,1,⟨555,0,0,10⟩,⟨572,0,0,10⟩⟩,
   ⟨4,1,⟨555,1,0,10⟩,⟨560,0,10,10⟩⟩,
   ⟨3,2,⟨571,0,0,10⟩,⟨588,0,0,10⟩⟩,
   ⟨4,2,⟨571,1,0,10⟩,⟨576,0,10,10⟩⟩,
   ⟨3,3,⟨587,0,0,10⟩,⟨604,0,0,10⟩⟩,
   ⟨4,3,⟨587,1,0,10⟩,⟨592,0,10,10⟩⟩,
   ⟨3,4,⟨603,0,0,10⟩,⟨620,0,0,10⟩⟩,
   ⟨4,4,⟨603,1,0,10⟩,⟨608,0,10,10⟩⟩,
   ⟨3,5,⟨619,0,0,10⟩,⟨636,0,0,10⟩⟩,
   ⟨4,5,⟨619,1,0,10⟩,⟨624,0,10,10⟩⟩,
   ⟨3,6,⟨635,0,0,10⟩,⟨652,0,0,10⟩⟩,
   ⟨4,6,⟨635,1,0,10⟩,⟨640,0,10,10⟩⟩,
   ⟨3,7,⟨651,0,0,10⟩,⟨668,0,0,10⟩⟩,
   ⟨4,7,⟨651,1,0,10⟩,⟨656,0,10,10⟩⟩,
   ⟨3,8,⟨667,0,0,10⟩,⟨684,0,0,10⟩⟩,
   ⟨4,8,⟨667,1,0,10⟩,⟨672,0,10,10⟩⟩,
   ⟨3,9,⟨683,0,0,10⟩,⟨700,0,0,10⟩⟩,
   ⟨4,9,⟨683,1,0,10⟩,⟨688,0,10,10⟩⟩,
   ⟨3,10,⟨699,0,0,10⟩,⟨716,0,0,10⟩⟩,
   ⟨4,10,⟨699,1,0,10⟩,⟨704,0,10,10⟩⟩,
   ⟨3,11,⟨715,0,0,10⟩,⟨732,0,0,10⟩⟩,
   ⟨4,11,⟨715,1,0,10⟩,⟨720,0,10,10⟩⟩,
   ⟨3,12,⟨731,0,0,10⟩,⟨748,0,0,10⟩⟩,
   ⟨4,12,⟨731,1,0,10⟩,⟨736,0,10,10⟩⟩,
   ⟨3,13,⟨747,0,0,10⟩,⟨764,0,0,10⟩⟩,
   ⟨4,13,⟨747,1,0,10⟩,⟨752,0,10,10⟩⟩,
   ⟨3,14,⟨763,0,0,10⟩,⟨780,0,0,10⟩⟩,
   ⟨4,14,⟨763,1,0,10⟩,⟨768,0,10,10⟩⟩,
   ⟨3,15,⟨779,0,0,10⟩,⟨796,0,0,10⟩⟩,
   ⟨4,15,⟨779,1,0,10⟩,⟨784,0,10,10⟩⟩,
   ⟨3,16,⟨795,0,0,10⟩,⟨812,0,0,10⟩⟩,
   ⟨4,16,⟨795,1,0,10⟩,⟨800,0,10,10⟩⟩,
   ⟨3,17,⟨811,0,0,10⟩,⟨828,0,0,10⟩⟩,
   ⟨4,17,⟨811,1,0,10⟩,⟨816,0,10,10⟩⟩,
   ⟨3,18,⟨827,0,0,10⟩,⟨844,0,0,10⟩⟩,
   ⟨4,18,⟨827,1,0,10⟩,⟨832,0,10,10⟩⟩,
   ⟨3,19,⟨843,0,0,10⟩,⟨860,0,0,10⟩⟩,
   ⟨4,19,⟨843,1,0,10⟩,⟨848,0,10,10⟩⟩,
   ⟨0,0,⟨43,0,0,10⟩,⟨913,0,1,10⟩⟩,
   ⟨0,0,⟨914,0,0,10⟩,⟨76,0,0,10⟩⟩,
   ⟨0,0,⟨914,1,10,10⟩,⟨64,0,10,10⟩⟩,
   ⟨0,0,⟨75,0,0,10⟩,⟨917,0,1,10⟩⟩,
   ⟨0,0,⟨918,0,0,10⟩,⟨92,0,0,10⟩⟩,
   ⟨0,0,⟨918,1,10,10⟩,⟨80,0,10,10⟩⟩,
   ⟨0,0,⟨91,0,0,10⟩,⟨921,0,1,10⟩⟩,
   ⟨0,0,⟨922,0,0,10⟩,⟨108,0,0,10⟩⟩,
   ⟨0,0,⟨922,1,10,10⟩,⟨96,0,10,10⟩⟩,
   ⟨0,0,⟨107,0,0,10⟩,⟨925,0,1,10⟩⟩,
   ⟨0,0,⟨926,0,0,10⟩,⟨124,0,0,10⟩⟩,
   ⟨0,0,⟨926,1,10,10⟩,⟨112,0,10,10⟩⟩,
   ⟨0,0,⟨123,0,0,10⟩,⟨929,0,1,10⟩⟩,
   ⟨0,0,⟨930,0,0,10⟩,⟨140,0,0,10⟩⟩,
   ⟨0,0,⟨930,1,10,10⟩,⟨128,0,10,10⟩⟩,
   ⟨0,0,⟨139,0,0,10⟩,⟨933,0,1,10⟩⟩,
   ⟨0,0,⟨934,0,0,10⟩,⟨156,0,0,10⟩⟩,
   ⟨0,0,⟨934,1,10,10⟩,⟨144,0,10,10⟩⟩,
   ⟨0,0,⟨155,0,0,10⟩,⟨937,0,1,10⟩⟩,
   ⟨0,0,⟨938,0,0,10⟩,⟨172,0,0,10⟩⟩,
   ⟨0,0,⟨938,1,10,10⟩,⟨160,0,10,10⟩⟩,
   ⟨0,0,⟨171,0,0,10⟩,⟨941,0,1,10⟩⟩,
   ⟨0,0,⟨942,0,0,10⟩,⟨188,0,0,10⟩⟩,
   ⟨0,0,⟨942,1,10,10⟩,⟨176,0,10,10⟩⟩,
   ⟨0,0,⟨187,0,0,10⟩,⟨945,0,1,10⟩⟩,
   ⟨0,0,⟨946,0,0,10⟩,⟨204,0,0,10⟩⟩,
   ⟨0,0,⟨946,1,10,10⟩,⟨192,0,10,10⟩⟩,
   ⟨0,0,⟨203,0,0,10⟩,⟨949,0,1,10⟩⟩,
   ⟨0,0,⟨950,0,0,10⟩,⟨220,0,0,10⟩⟩,
   ⟨0,0,⟨950,1,10,10⟩,⟨208,0,10,10⟩⟩,
   ⟨0,0,⟨219,0,0,10⟩,⟨953,0,1,10⟩⟩,
   ⟨0,0,⟨954,0,0,10⟩,⟨236,0,0,10⟩⟩,
   ⟨0,0,⟨954,1,10,10⟩,⟨224,0,10,10⟩⟩,
   ⟨0,0,⟨235,0,0,10⟩,⟨957,0,1,10⟩⟩,
   ⟨0,0,⟨958,0,0,10⟩,⟨252,0,0,10⟩⟩,
   ⟨0,0,⟨958,1,10,10⟩,⟨240,0,10,10⟩⟩,
   ⟨0,0,⟨251,0,0,10⟩,⟨961,0,1,10⟩⟩,
   ⟨0,0,⟨962,0,0,10⟩,⟨268,0,0,10⟩⟩,
   ⟨0,0,⟨962,1,10,10⟩,⟨256,0,10,10⟩⟩,
   ⟨0,0,⟨267,0,0,10⟩,⟨965,0,1,10⟩⟩,
   ⟨0,0,⟨966,0,0,10⟩,⟨284,0,0,10⟩⟩,
   ⟨0,0,⟨966,1,10,10⟩,⟨272,0,10,10⟩⟩,
   ⟨0,0,⟨283,0,0,10⟩,⟨969,0,1,10⟩⟩,
   ⟨0,0,⟨970,0,0,10⟩,⟨300,0,0,10⟩⟩,
   ⟨0,0,⟨970,1,10,10⟩,⟨288,0,10,10⟩⟩,
   ⟨0,0,⟨299,0,0,10⟩,⟨973,0,1,10⟩⟩,
   ⟨0,0,⟨974,0,0,10⟩,⟨316,0,0,10⟩⟩,
   ⟨0,0,⟨974,1,10,10⟩,⟨304,0,10,10⟩⟩,
   ⟨0,0,⟨315,0,0,10⟩,⟨977,0,1,10⟩⟩,
   ⟨0,0,⟨978,0,0,10⟩,⟨332,0,0,10⟩⟩,
   ⟨0,0,⟨978,1,10,10⟩,⟨320,0,10,10⟩⟩,
   ⟨0,0,⟨331,0,0,10⟩,⟨981,0,1,10⟩⟩,
   ⟨0,0,⟨982,0,0,10⟩,⟨348,0,0,10⟩⟩,
   ⟨0,0,⟨982,1,10,10⟩,⟨336,0,10,10⟩⟩,
   ⟨0,0,⟨347,0,0,10⟩,⟨985,0,1,10⟩⟩,
   ⟨0,0,⟨986,0,0,10⟩,⟨364,0,0,10⟩⟩,
   ⟨0,0,⟨986,1,10,10⟩,⟨352,0,10,10⟩⟩,
   ⟨0,0,⟨363,0,0,10⟩,⟨989,0,1,10⟩⟩,
   ⟨0,0,⟨990,0,0,10⟩,⟨380,0,0,10⟩⟩,
   ⟨0,0,⟨990,1,10,10⟩,⟨368,0,10,10⟩⟩,
   ⟨0,0,⟨379,0,0,10⟩,⟨993,0,1,10⟩⟩,
   ⟨0,0,⟨994,0,0,10⟩,⟨396,0,0,10⟩⟩,
   ⟨0,0,⟨994,1,10,10⟩,⟨384,0,10,10⟩⟩,
   ⟨0,0,⟨395,0,0,10⟩,⟨997,0,1,10⟩⟩,
   ⟨0,0,⟨998,0,0,10⟩,⟨876,0,0,10⟩⟩,
   ⟨0,0,⟨998,1,10,10⟩,⟨864,0,10,10⟩⟩,
   ⟨0,0,⟨875,0,0,10⟩,⟨1001,0,1,10⟩⟩,
   ⟨0,0,⟨1002,0,0,10⟩,⟨892,0,0,10⟩⟩,
   ⟨0,0,⟨1002,1,10,10⟩,⟨880,0,10,10⟩⟩,
   ⟨0,0,⟨891,0,0,10⟩,⟨1005,0,1,10⟩⟩,
   ⟨0,0,⟨1006,0,0,10⟩,⟨908,0,0,10⟩⟩,
   ⟨0,0,⟨1006,1,10,10⟩,⟨896,0,10,10⟩⟩,
   ⟨0,0,⟨427,0,0,24⟩,⟨464,0,0,24⟩⟩,
   ⟨1,0,⟨427,1,0,24⟩,⟨512,0,0,24⟩⟩,
   ⟨0,0,⟨475,0,10,4⟩,⟨492,0,10,4⟩⟩,
   ⟨0,0,⟨475,1,0,6⟩,⟨508,0,0,6⟩⟩,
   ⟨1,0,⟨523,0,10,4⟩,⟨444,0,10,4⟩⟩,
   ⟨1,0,⟨523,1,0,6⟩,⟨460,0,0,6⟩⟩]

theorem length_edgesD1 : edgesD1.length = 138 := by decide +kernel

def edgeD1 (i : LinkD1) : Edge := edgesD1[i.val]'(by rw [length_edgesD1]; exact i.isLt)

def enabledD1 (s : Statement) (i : LinkD1) : Bool :=
  let a := edgeD1 i
  match a.kind with
  | 0 => true
  | 1 => s.transfer
  | 2 => !s.transfer
  | 3 => !(s.appendIndex.testBit a.level)
  | _ => s.appendIndex.testBit a.level

def tagD1 (i : LinkD1) : F := algebraMap M F ((0x44000000 + i.val : ℕ) : M)

open Polynomial Finset in
def patternD1 (a : BaseTrace) (i : LinkD1) (e : Endpoint) : F[X] :=
  C (tagD1 i) + X * ∑ k ∈ Finset.range e.width, C (cell a e.r (e.start+k)) * X^k

attribute [-instance] Fintype.decidablePiFintype in
open Polynomial in
def allZeroD1 (s : Statement) (a : BaseTrace) (_ : Link) : F[X] :=
  if ∀ i : LinkD1, enabledD1 s i = true →
      patternD1 a i (edgeD1 i).src = patternD1 a i (edgeD1 i).dst
  then 0 else 1

open Polynomial Finset in
theorem coeff_patternD1 (a : BaseTrace) (i : LinkD1) (e : Endpoint) (k : ℕ) (hk : k < e.width) :
    (patternD1 a i e).coeff (k+1) = cell a e.r (e.start+k) := by
  rw [patternD1, coeff_add, coeff_C_succ, zero_add, coeff_X_mul, finsetSum_coeff, sum_eq_single k]
  · rw [coeff_C_mul_X_pow]; simp
  · intro j _ ne
    rw [coeff_C_mul_X_pow]; simp [Ne.symm ne]
  · exact fun hn => (hn (mem_range.mpr hk)).elim

theorem connectedD1 (s : Statement) (a : BaseTrace) (i : LinkD1)
    (h : allZeroD1 s a 0 = 0) (on : enabledD1 s i = true)
    (k : ℕ) (hs : k < (edgeD1 i).src.width) (hd : k < (edgeD1 i).dst.width) :
    cell a (edgeD1 i).src.r ((edgeD1 i).src.start+k) =
    cell a (edgeD1 i).dst.r ((edgeD1 i).dst.start+k) := by
  unfold allZeroD1 at h
  have hall : ∀ j : LinkD1, enabledD1 s j = true →
      patternD1 a j (edgeD1 j).src = patternD1 a j (edgeD1 j).dst := by
    by_contra hn
    rw [ite_eq_right hn] at h
    exact one_ne_zero h
  have e := congrArg (fun q : Polynomial F => q.coeff (k+1)) (hall i on)
  rwa [coeff_patternD1 _ _ _ _ hs, coeff_patternD1 _ _ _ _ hd] at e

def baseD1 (D : Geometry M F G) : Relation M F where
  lanes a := lanesD1 s (ordered D a)
  copies a := allZeroD1 s (ordered D a)

open V2.SimSound
theorem normPayment (r : ℕ) (z y x : State) (i : ℕ) :
    paymentD1 (normStmt s) r z y x i = paymentD1 s r z y x i := by
  unfold paymentD1
  split
  · rfl
  split
  · rfl
  split
  · rfl
  split
  · exact digests_normStmt s r z _
  · exact scalar_normStmt s r z i

theorem normBase (D : Geometry M F G) : baseD1 (normStmt s) D = baseD1 s D := by
  have e : lanesD1 (normStmt s) = lanesD1 s := by
    funext a i j
    simp only [lanesD1, show paymentD1 (normStmt s) = paymentD1 s from
      funext fun r => funext fun z => funext fun y => funext fun x => funext (normPayment s r z y x)]
  unfold baseD1
  have ec : allZeroD1 (normStmt s) = allZeroD1 s := by
    funext a l
    unfold allZeroD1
    have he : enabledD1 (normStmt s) = enabledD1 s := by
      funext i
      unfold enabledD1
      cases (edgeD1 i).kind <;> rfl
    simp only [he]
  rw [e, ec]

#print axioms normBase
end V2.Sound.IOP.Payment

namespace V2Model
open V2.Sound V2.Sound.IOP
structure D1TraceExtra (s : Payment.Statement) (w : Witness M) : Prop where
  changeCarry : ∀ k : Fin 24, traceCellM w 427 k = traceCellM w 464 k
  recipientCarry : s.transfer = true → ∀ k : Fin 24, traceCellM w 427 k = traceCellM w 512 k
  changeHead : ∀ k : Fin 4, traceCellM w 475 (10+k.val) = traceCellM w 492 (10+k.val)
  changeTail : ∀ k : Fin 6, traceCellM w 475 k = traceCellM w 508 k
  recipientHead : s.transfer = true → ∀ k : Fin 4,
    traceCellM w 523 (10+k.val) = traceCellM w 444 (10+k.val)
  recipientTail : s.transfer = true → ∀ k : Fin 6, traceCellM w 523 k = traceCellM w 460 k
  inputOcc : traceCellM w 64 22 = traceCellM w 1017 0
  selectedSecond : traceCellM w 913 0 = traceCellM w 1017 1
  occBool : traceCellM w 1017 0 * (traceCellM w 1017 0 - 1) = 0
  occImplies : traceCellM w 1017 1 * (1 - traceCellM w 1017 0) = 0

def D1AirRelation (s : Payment.Statement) (D : Geometry M F G) (w : Witness M) : Prop :=
  Valid (Payment.baseD1 s D) w ∧ D1TraceExtra s w

theorem d1Occupancy {s : Payment.Statement} {w : Witness M} (h : D1TraceExtra s w) :
    (traceCellM w 1017 0 = 0 ∨ traceCellM w 1017 0 = 1) ∧
    (traceCellM w 913 0 = 1 → traceCellM w 64 22 = 1) := by
  refine ⟨(mul_eq_zero.mp h.occBool).imp_right sub_eq_zero.mp, fun hsel => ?_⟩
  have h1 := h.occImplies
  rw [← h.selectedSecond, hsel, one_mul] at h1
  exact h.inputOcc.trans (sub_eq_zero.mp h1).symm

#print axioms d1Occupancy
end V2Model
