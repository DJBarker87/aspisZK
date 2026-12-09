import SearchRankIsLinearRank
import GuardModelDTransport
import AspisRefusalRealG34
import AspisRefusalRankGenericG34
import AspisRefusalG4aCertG34

/-! # G34 Step 4a & 4b: Closing `early16` (`0` cost, subsumed by `traceGuard`) and `G4a` (`≤ 21 / 1000`)

1. `traceGuard_imp_early16`: proves deterministically for every `c : Public Ch` that
   `traceGuard c → early16 c` (projecting the equal 112-coordinate row spans onto the first 16
   coordinates). This eliminates `early16` from the refusal union bound with ZERO probability loss.
2. `g4a_real_failFrac_le`: closes `G4aAt 0 (matricesFixed (issuedOf fallback x))` unconditionally
   on `AttemptChallenge` with bound `≤ 21 / 1000` (`0.0205`), via:
   - `leftPhi94` block-upper-triangular reduction into `B0` (`28×28` over `QM31`) and three
     identical copies of `V1` (`22×22` over `M31` in `v_q = cheb2 (nativeLineNode (4 * (Q_q / 4)))`),
   - degree `≤ 577` for `det(V1)` in `v_0..v_21` + kernel-checked `22×22` inverse certificate
     `AspisG34.G4aCert.g4aV1_ok`,
   - two-block degree `(≤ 763 in v_0..v_21, ≤ 2043 in alpha_0..9, t0, t1)` for `det(B0)` +
     kernel-checked `28×28` inverse certificate `AspisG34.G4aCert.g4aB0_ok` + `schwartz_zippel_two_block`,
   - 4-coset embedding-to-product bound `coset4_emb_card_le` + `emb_prod_ratio_262144_22`.
3. `real_perAttempt_refusal_bound_of_five_open_guards`: real-event union bound with
   **10 guards closed** (`≤ 24 / 1000`) and ONLY **5 open guards** remaining
   (`earlySearch`, `traceGuard`, `G4b`, `G4d`, `G4eTailPass`). -/

set_option autoImplicit false
set_option linter.constructorNameAsVariable false

/-! ## Computable `Nat` mod `P = 2^31 - 1` witness evaluators (for fast kernel `decide`) -/

namespace AspisG34.G4aNat

open AspisG34.G4aCert

def modP (a : ℕ) : ℕ := a % 2147483647

def addP (a b : ℕ) : ℕ := (a + b) % 2147483647
def subP (a b : ℕ) : ℕ := (a + (2147483647 - b % 2147483647)) % 2147483647
def mulP (a b : ℕ) : ℕ := (a * b) % 2147483647

def powP (a : ℕ) : ℕ → ℕ
  | 0 => 1
  | n + 1 => mulP (powP a n) a

def lineBasisNatAux : ℕ → ℕ → ℕ → ℕ
  | 0, _, _ => 1
  | fuel + 1, n, x =>
    if n = 0 then 1
    else
      let recVal := lineBasisNatAux fuel (n / 2) (subP (mulP 2 (mulP x x)) 1)
      if n % 2 = 0 then recVal else mulP x recVal

def lineBasisNat (n x : ℕ) : ℕ := lineBasisNatAux 10 n x

def witAlphaNat : Fin 10 → ℕ := ![2, 3, 5, 7, 11, 13, 17, 19, 23, 29]

def succCarryNat : ℕ → ℕ
  | 0 => 1
  | k + 1 => mulP (if h : k < 10 then witAlphaNat ⟨9 - k, by omega⟩ else 0) (succCarryNat k)

def succPointNat (c : Fin 10) : ℕ :=
  let a := witAlphaNat c
  let carry := succCarryNat (9 - c.val)
  subP (addP a carry) (addP (mulP a carry) (mulP a carry))

def xor12PointNat (c : Fin 10) : ℕ :=
  if c.val = 7 ∨ c.val = 6 then subP 1 (witAlphaNat c) else witAlphaNat c

def eqNat (row : ℕ) (pts : Fin 10 → ℕ) : ℕ :=
  (List.finRange 10).foldl (fun acc c =>
    mulP acc (if row.testBit (9 - c.val) then pts c else subP 1 (pts c))) 1

/-- `x0 = (1 - 2^2)/(1 + 2^2) = -3/5 = 1717986917`, `x1 = (1 - 4^2)/(1 + 4^2) = -15/17 = 505290269` mod `2147483647`. -/
def witX0Nat : ℕ := 1717986917
def witX1Nat : ℕ := 505290269

theorem witX0Nat_mul : mulP witX0Nat 5 = subP 1 4 := by decide
theorem witX1Nat_mul : mulP witX1Nat 17 = subP 1 16 := by decide

def witB0EntryNat (i j : Fin 28) : ℕ :=
  let m := g4aS0M.getD j.val 0
  let r := g4aS0Row.getD j.val 0
  if i.val = 0 then subP (eqNat r witAlphaNat) (eqNat 0 witAlphaNat)
  else if i.val = 1 then subP (eqNat r succPointNat) (eqNat 0 succPointNat)
  else if i.val = 2 then subP (eqNat r xor12PointNat) (eqNat 0 xor12PointNat)
  else if i.val = 3 then
    subP (if 16 * m < 28 then powP (witAlphaNat ⟨8, by omega⟩) (16 * m) else 0) 1
  else if i.val = 4 then
    subP (lineBasisNat (4 * m) (subP (mulP 2 (mulP witX0Nat witX0Nat)) 1)) 1
  else if i.val = 5 then
    subP (lineBasisNat (4 * m) (subP (mulP 2 (mulP witX1Nat witX1Nat)) 1)) 1
  else
    subP (lineBasisNat m (2 + (i.val - 6))) 1

def checkV1Row (q : ℕ) : Bool :=
  (List.range 22).all fun j =>
    (g4aV1A.getD q []).getD j 0 == lineBasisNat (g4aV1M.getD j 0) (2 + q)

theorem g4aV1A_nat_ok : (List.range 22).all checkV1Row = true := by decide

theorem g4aV1A_nat_match (q j : Fin 22) :
    (g4aV1A.getD q.val []).getD j.val 0 = lineBasisNat (g4aV1M.getD j.val 0) (2 + q.val) := by
  have h1 := (List.all_eq_true.mp g4aV1A_nat_ok) q.val (List.mem_range.mpr q.isLt)
  have h2 := (List.all_eq_true.mp h1) j.val (List.mem_range.mpr j.isLt)
  exact beq_iff_eq.mp h2

def checkB0Row (i : ℕ) : Bool :=
  if hi : i < 28 then
    (List.finRange 28).all fun j =>
      (g4aB0A.getD i []).getD j.val 0 == witB0EntryNat ⟨i, hi⟩ j
  else true

theorem g4aB0A_nat_ok0 : (List.range' 0 7).all checkB0Row = true := by decide
theorem g4aB0A_nat_ok1 : (List.range' 7 7).all checkB0Row = true := by decide
theorem g4aB0A_nat_ok2 : (List.range' 14 7).all checkB0Row = true := by decide
theorem g4aB0A_nat_ok3 : (List.range' 21 7).all checkB0Row = true := by decide

theorem g4aB0A_nat_match (i j : Fin 28) :
    (g4aB0A.getD i.val []).getD j.val 0 = witB0EntryNat i j := by
  have hrow : checkB0Row i.val = true := by
    by_cases h0 : i.val < 7
    · exact (List.all_eq_true.mp g4aB0A_nat_ok0) i.val (by rw [List.mem_range']; exact ⟨i.val, h0, by omega⟩)
    · by_cases h1 : i.val < 14
      · exact (List.all_eq_true.mp g4aB0A_nat_ok1) i.val (by rw [List.mem_range']; exact ⟨i.val - 7, by omega, by omega⟩)
      · by_cases h2 : i.val < 21
        · exact (List.all_eq_true.mp g4aB0A_nat_ok2) i.val (by rw [List.mem_range']; exact ⟨i.val - 14, by omega, by omega⟩)
        · exact (List.all_eq_true.mp g4aB0A_nat_ok3) i.val (by rw [List.mem_range']; exact ⟨i.val - 21, by omega, by omega⟩)
  unfold checkB0Row at hrow
  rw [dite_eq_left i.isLt] at hrow
  have hj := (List.all_eq_true.mp hrow) j (List.mem_finRange j)
  exact beq_iff_eq.mp hj

theorem g4aV1_dims :
    (∀ i : Fin 22, (g4aV1A.getD i.val []).length = 22) ∧
    (∀ j : Fin 22, (g4aV1BT.getD j.val []).length = 22) := by
  decide

theorem g4aB0_dims :
    (∀ i : Fin 28, (g4aB0A.getD i.val []).length = 28) ∧
    (∀ j : Fin 28, (g4aB0BT.getD j.val []).length = 28) := by
  decide

def cm31SqNat (z : ℕ × ℕ) : ℕ × ℕ :=
  (subP (mulP z.1 z.1) (mulP z.2 z.2), mulP 2 (mulP z.1 z.2))

def sqIterNat : ℕ → ℕ × ℕ → ℕ × ℕ
  | 0, z => z
  | k + 1, z => sqIterNat k (cm31SqNat z)

theorem circleGen_sq31_nat : sqIterNat 31 (2, 1268011823) = (1, 0) := by decide

end AspisG34.G4aNat

noncomputable section
open scoped BigOperators
open Finset MvPolynomial Matrix

namespace AspisG34.G4a

open FieldInstance54
open PTOP.GuardModel PTOP.EndLink PTOP.EndLinkPivot PTOP.QuickObligations PTOP.Satisfier
open ManySpend.Quick
open AspisG33.Generic AspisG33.Pin3
open AspisG34.Generic AspisG34.RankGeneric AspisG34.Pin3 AspisG34.G4aCert AspisG34.G4aNat

attribute [local instance] Classical.propDecidable
attribute [local instance] FieldInstance54.m31PrimeFact FieldInstance54.cm31Rootless FieldInstance54.qm31Rootless

theorem issuedOf_shift (fallback : QM31 × QM31) (x : AttemptChallenge) :
    (issuedOf fallback x).shift = PTOP.Satisfier.Native.shift := rfl

attribute [local irreducible] PTOP.R2L.Compile.unissuedPublic PTOP.R2L.CompileB.sourceTerminal

/-! ## 0. Ring-homomorphism and `Nat`-to-`M31` bridges for `lineBasis` -/

theorem lineBasis_map {F E : Type*} [Field F] [Field E] (f : F →+* E) :
    ∀ (n : ℕ) (u : F), PTOP.ProtocolRecords.lineBasis n (f u) = f (PTOP.ProtocolRecords.lineBasis n u) := by
  intro n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    intro u
    conv_lhs => rw [PTOP.ProtocolRecords.lineBasis]
    conv_rhs => rw [PTOP.ProtocolRecords.lineBasis]
    by_cases hn : n = 0
    · simp [hn]
    · simp only [hn, ↓reduceIte]
      have hnext : 2 * f u * f u - 1 = f (2 * u * u - 1) := by
        simp only [map_sub, map_mul, map_ofNat, map_one]
      rw [hnext, ih (n / 2) (Nat.div_lt_self (Nat.pos_of_ne_zero hn) (by decide))]
      by_cases hm : n % 2 = 0 <;> simp [hm]

theorem addP_cast (a b : ℕ) : (addP a b : M31) = (a : M31) + (b : M31) := by
  unfold addP; rw [ZMod.natCast_mod, Nat.cast_add]

theorem mulP_cast (a b : ℕ) : (mulP a b : M31) = (a : M31) * (b : M31) := by
  unfold mulP; rw [ZMod.natCast_mod, Nat.cast_mul]

theorem subP_cast (a b : ℕ) : (subP a b : M31) = (a : M31) - (b : M31) := by
  unfold subP
  rw [ZMod.natCast_mod, Nat.cast_add]
  have hle : b % 2147483647 ≤ 2147483647 := le_of_lt (Nat.mod_lt b (by decide))
  rw [Nat.cast_sub hle]
  have hP0 : ((2147483647 : ℕ) : M31) = 0 := by decide
  rw [hP0, ZMod.natCast_mod, zero_sub, sub_eq_add_neg]

theorem powP_cast (a : ℕ) : ∀ n : ℕ, (powP a n : M31) = (a : M31) ^ n
  | 0 => by simp [powP]
  | n + 1 => by rw [powP, mulP_cast, powP_cast a n, pow_succ]

theorem lineBasisNatAux_cast : ∀ (fuel n x : ℕ), n < 2 ^ fuel →
    (lineBasisNatAux fuel n x : M31) = PTOP.ProtocolRecords.lineBasis n (x : M31)
  | 0, n, x, hlt => by
    have hn : n = 0 := by omega
    subst hn
    simp [lineBasisNatAux, PTOP.ProtocolRecords.lineBasis]
  | fuel + 1, n, x, hlt => by
    unfold lineBasisNatAux
    conv_rhs => rw [PTOP.ProtocolRecords.lineBasis]
    by_cases hn : n = 0
    · simp [hn]
    · simp only [hn, ↓reduceIte]
      have hdiv_lt : n / 2 < 2 ^ fuel := by
        have hp : 2 ^ (fuel + 1) = 2 * 2 ^ fuel := by rw [pow_succ']
        omega
      have harg : (subP (mulP 2 (mulP x x)) 1 : M31) = 2 * (x : M31) * (x : M31) - 1 := by
        rw [subP_cast, mulP_cast, mulP_cast]; simp [mul_assoc]
      have hrec := lineBasisNatAux_cast fuel (n / 2) (subP (mulP 2 (mulP x x)) 1) hdiv_lt
      rw [harg] at hrec
      by_cases hm : n % 2 = 0
      · simp only [hm, ↓reduceIte, one_mul]; exact hrec
      · simp only [hm, ↓reduceIte]; rw [mulP_cast, hrec]

theorem lineBasisNat_cast (n x : ℕ) (hn : n < 1024) :
    (lineBasisNat n x : M31) = PTOP.ProtocolRecords.lineBasis n (x : M31) :=
  lineBasisNatAux_cast 10 n x hn

theorem map_det_eq {R S : Type*} [CommRing R] [CommRing S] {n : ℕ}
    (f : R →+* S) (M : Matrix (Fin n) (Fin n) R) :
    (M.map f).det = f M.det := by
  simpa only [RingHom.mapMatrix_apply] using (RingHom.map_det f M).symm

/-! ## 1. Deterministic elimination of `early16`: `traceGuard c → early16 c` -/

theorem traceGuard_imp_early16 {Ch : Type} (c : PTOP.GuardModel.Public Ch)
    (h : PTOP.GuardModel.traceGuard c) : PTOP.GuardModel.early16 c := by
  intro lane
  right
  have h112 := h lane
  dsimp only at h112 ⊢
  rw [PTOP.SearchRank.searchColumns_rank_eq, PTOP.SearchRank.searchColumns_rank_eq] at h112 ⊢
  set Wl := Submodule.span M31 {v | v ∈ (eligibleRows lane).map
    (fun r (k : Fin 112) => balancedRaw c 1023 r (Fin.castLE le_rfl k))}
  set Wp := Submodule.span M31 {v | v ∈ privateRows.map
    (fun r (k : Fin 112) => balancedRaw c 1023 r (Fin.castLE le_rfl k))}
  have hle : Wl ≤ Wp := by
    apply Submodule.span_mono
    rintro v hv
    rcases List.mem_map.mp hv with ⟨r, hr, rfl⟩
    exact List.mem_map.mpr ⟨r, (List.mem_filter.mp hr).1, rfl⟩
  have hfin_eq : Module.finrank M31 Wl = Module.finrank M31 Wp := by
    rcases h112 with hfull | heq
    · have h1 := Submodule.finrank_mono hle
      have h2 : Module.finrank M31 Wp ≤ 112 := by
        simpa [Module.finrank_pi, Fintype.card_fin] using Submodule.finrank_le Wp
      omega
    · exact heq
  have hWeq : Wl = Wp := Submodule.eq_of_le_of_finrank_eq hle hfin_eq
  let π : (Fin 112 → M31) →ₗ[M31] (Fin 16 → M31) :=
    LinearMap.funLeft M31 M31 (Fin.castLE (by omega))
  have hmapL : Wl.map π = Submodule.span M31 {v | v ∈ (eligibleRows lane).map
      (fun r (k : Fin 16) => balancedRaw c 1023 r (Fin.castLE (by omega) k))} := by
    rw [Submodule.map_span]
    congr 1
    ext v
    simp only [Set.mem_image, Set.mem_setOf_eq, List.mem_map]
    constructor
    · rintro ⟨_, ⟨r, hr, rfl⟩, rfl⟩
      exact ⟨r, hr, rfl⟩
    · rintro ⟨r, hr, rfl⟩
      exact ⟨_, ⟨r, hr, rfl⟩, rfl⟩
  have hmapP : Wp.map π = Submodule.span M31 {v | v ∈ privateRows.map
      (fun r (k : Fin 16) => balancedRaw c 1023 r (Fin.castLE (by omega) k))} := by
    rw [Submodule.map_span]
    congr 1
    ext v
    simp only [Set.mem_image, Set.mem_setOf_eq, List.mem_map]
    constructor
    · rintro ⟨_, ⟨r, hr, rfl⟩, rfl⟩
      exact ⟨r, hr, rfl⟩
    · rintro ⟨r, hr, rfl⟩
      exact ⟨_, ⟨r, hr, rfl⟩, rfl⟩
  rw [← hmapL, ← hmapP, hWeq]

/-! ## 2. 4-Coset node invariance and `issuedOf` field projections -/

def cheb2 (u : M31) : M31 :=
  2 * (2 * u * u - 1) * (2 * u * u - 1) - 1

def cosetNode (k : Fin 65536) : M31 :=
  cheb2 (nativeLineNode (4 * k.val))

theorem cosetNode_injective : Function.Injective cosetNode :=
  cheb2_nativeLineNode_injective_fin65536

private theorem cm31SqNat_cast (z : ℕ × ℕ) :
    (⟨(cm31SqNat z).1, (cm31SqNat z).2⟩ : CM31) = (⟨z.1, z.2⟩ : CM31) * ⟨z.1, z.2⟩ := by
  apply QuadraticAlgebra.ext
  · change (subP (mulP z.1 z.1) (mulP z.2 z.2) : M31) = ((⟨z.1, z.2⟩ : CM31) * ⟨z.1, z.2⟩).re
    rw [subP_cast, mulP_cast, mulP_cast, cm31_re_mul]
  · change (mulP 2 (mulP z.1 z.2) : M31) = ((⟨z.1, z.2⟩ : CM31) * ⟨z.1, z.2⟩).im
    rw [mulP_cast, mulP_cast, cm31_im_mul]
    simp only [Nat.cast_ofNat]
    ring

private theorem sqIterNat_cast : ∀ (k : ℕ) (z : ℕ × ℕ),
    (⟨(sqIterNat k z).1, (sqIterNat k z).2⟩ : CM31) = (⟨z.1, z.2⟩ : CM31) ^ (2 ^ k)
  | 0, z => by simp [sqIterNat]
  | k + 1, z => by
    rw [sqIterNat, sqIterNat_cast k (cm31SqNat z), cm31SqNat_cast z, ← sq, ← pow_mul, ← pow_succ']

theorem circleGen_pow_2_31 : circleGen ^ (2 ^ 31) = 1 := by
  have hgen : circleGen = (⟨((2 : ℕ) : M31), ((1268011823 : ℕ) : M31)⟩ : CM31) := by
    apply QuadraticAlgebra.ext <;> decide
  rw [hgen, ← sqIterNat_cast 31 (2, 1268011823), circleGen_sq31_nat]
  simp only [Nat.cast_one, Nat.cast_zero]
  apply QuadraticAlgebra.ext <;> rfl

private theorem rev18_eq_coset_add (n : ℕ) :
    ∃ c : ℕ, Native.rev18 n = Native.rev18 (4 * (n / 4)) + 2 ^ 16 * c := by
  refine ⟨(if n.testBit 1 then 1 else 0) + 2 * (if n.testBit 0 then 1 else 0), ?_⟩
  rw [rev18_eq_binSum, rev18_eq_binSum]
  unfold binSum
  change (∑ i : Fin (16 + 2), if n.testBit (17 - i.val) then 2 ^ i.val else 0) =
    (∑ i : Fin (16 + 2), if (4 * (n / 4)).testBit (17 - i.val) then 2 ^ i.val else 0) + _
  rw [Fin.sum_univ_add, Fin.sum_univ_add]
  have hlow : ∀ i : Fin 16,
      n.testBit (17 - i.val) = (4 * (n / 4)).testBit (17 - i.val) := by
    intro i
    rw [Nat.testBit_eq_decide_div_mod_eq, Nat.testBit_eq_decide_div_mod_eq]
    have hsub : 17 - i.val = 2 + (15 - i.val) := by omega
    rw [hsub, pow_add, show (2 : ℕ) ^ 2 = 4 from rfl, ← Nat.div_div_eq_div_mul,
        ← Nat.div_div_eq_div_mul, Nat.mul_div_cancel_left _ (by omega : 0 < 4)]
  have hhi0 : ∑ i : Fin 2, (if (4 * (n / 4)).testBit (17 - (16 + i.val)) then 2 ^ (16 + i.val) else 0) = 0 := by
    refine Finset.sum_eq_zero fun i _ => ?_
    have htb : (4 * (n / 4)).testBit (17 - (16 + i.val)) = false := by
      fin_cases i <;> (simp [Nat.testBit_eq_decide_div_mod_eq]; omega)
    simp [htb]
  have hhi1 : ∑ i : Fin 2, (if n.testBit (17 - (16 + i.val)) then 2 ^ (16 + i.val) else 0) =
      2 ^ 16 * ((if n.testBit 1 then 1 else 0) + 2 * (if n.testBit 0 then 1 else 0)) := by
    rw [Fin.sum_univ_two]
    simp only [Fin.val_zero, Fin.val_one, add_zero, show 17 - 16 = 1 from rfl, show 17 - 17 = 0 from rfl,
      show 2 ^ (16 + 1) = 2 ^ 16 * 2 from by ring]
    split_ifs <;> ring
  simp only [Fin.val_castAdd, Fin.val_natAdd]
  rw [hhi0, add_zero, hhi1]
  apply congrArg (· + 2 ^ 16 * ((if n.testBit 1 then 1 else 0) + 2 * (if n.testBit 0 then 1 else 0)))
  refine Finset.sum_congr rfl fun i _ => by rw [hlow i]

theorem cheb2_nativeLineNode_eq_coset (n : ℕ) :
    cheb2 (nativeLineNode n) = cheb2 (nativeLineNode (4 * (n / 4))) := by
  unfold cheb2
  rw [cheb2_nativeLineNode_eq_circleGen_re n, cheb2_nativeLineNode_eq_circleGen_re (4 * (n / 4))]
  rcases rev18_eq_coset_add n with ⟨c, hc⟩
  rw [hc]
  have hexp : 8192 + 32768 * (Native.rev18 (4 * (n / 4)) + 2 ^ 16 * c) =
      (8192 + 32768 * Native.rev18 (4 * (n / 4))) + (2 ^ 31) * c := by ring
  rw [hexp, pow_add, pow_mul, circleGen_pow_2_31, one_pow, mul_one]

private def checkTauBlock (b : ℕ) : Bool :=
  (List.range 128).all (fun r => tau (tau (128 * b + r)) == 128 * b + r)

private theorem tau_invol_ok :
    (List.range 8).all checkTauBlock = true := by decide

theorem tau_inj_fin1024 (a b : Fin 1024) (h : tau a.val = tau b.val) : a = b := by
  have hinv : ∀ k : Fin 1024, tau (tau k.val) = k.val := by
    intro k
    have hb : checkTauBlock (k.val / 128) = true :=
      (List.all_eq_true.mp tau_invol_ok) (k.val / 128) (List.mem_range.mpr (by omega))
    have hr := (List.all_eq_true.mp hb) (k.val % 128) (List.mem_range.mpr (Nat.mod_lt _ (by omega)))
    have hsplit : 128 * (k.val / 128) + k.val % 128 = k.val := Nat.div_add_mod k.val 128
    simpa [hsplit] using beq_iff_eq.mp hr
  exact Fin.ext (by rw [← hinv a, ← hinv b, h])

theorem issuedOf_cx (fallback : QM31 × QM31) (x : AttemptChallenge) (q : Fin 22) :
    (issuedOf fallback x).cx q =
      algebraMap M31 QM31 (Native.circlePower (x.queries q).val).re := by
  have hq := issuedOf_queries fallback x q
  unfold issuedOf
  change (Native.queryPoint ((issuedOf fallback x).queries q)).1 = _
  rw [hq]
  rfl

theorem issuedOf_cy (fallback : QM31 × QM31) (x : AttemptChallenge) (q : Fin 22) :
    (issuedOf fallback x).cy q =
      algebraMap M31 QM31 (Native.circlePower (x.queries q).val).im := by
  have hq := issuedOf_queries fallback x q
  unfold issuedOf
  change (Native.queryPoint ((issuedOf fallback x).queries q)).2 = _
  rw [hq]
  rfl

theorem issuedOf_zx (fallback : QM31 × QM31) (x : AttemptChallenge) (p : Fin 2) :
    (issuedOf fallback x).zx p = if p = 0 then (circleOf fallback x.t0).1 else (circleOf fallback x.t1).1 := by
  fin_cases p
  · unfold issuedOf
    change realRep (realRep.symm (circleOf fallback x.t0).1) = (circleOf fallback x.t0).1
    exact realRep.apply_symm_apply _
  · unfold issuedOf
    change realRep (realRep.symm (circleOf fallback x.t1).1) = (circleOf fallback x.t1).1
    exact realRep.apply_symm_apply _

theorem issuedOf_zy (fallback : QM31 × QM31) (x : AttemptChallenge) (p : Fin 2) :
    (issuedOf fallback x).zy p = if p = 0 then (circleOf fallback x.t0).2 else (circleOf fallback x.t1).2 := by
  fin_cases p
  · unfold issuedOf
    change realRep (realRep.symm (circleOf fallback x.t0).2) = (circleOf fallback x.t0).2
    exact realRep.apply_symm_apply _
  · unfold issuedOf
    change realRep (realRep.symm (circleOf fallback x.t1).2) = (circleOf fallback x.t1).2
    exact realRep.apply_symm_apply _

theorem issuedOf_order (fallback : QM31 × QM31) (x : AttemptChallenge) (j : Fin 1024) :
    (issuedOf fallback x).order j = physicalRow (PTOP.ProtocolRecords.s2Row j) := by
  unfold issuedOf
  exact source_issued_order _ _ _ _ _ _ j

theorem issuedOf_inactive_iff (fallback : QM31 × QM31) (x : AttemptChallenge) (r : Fin 1024) :
    PTOP.GuardModel.inactive (issuedOf fallback x) r ↔ r ∈ R0P.copyInactiveRows := by
  change physicalRow r ∈ insert (physicalRow 0)
    ((R0P.copyInactiveRows.image physicalRow).erase (physicalRow 0)) ↔ _
  rw [Finset.insert_erase PTOP.TraceLayoutFixtureP.zero_image]
  constructor
  · intro h
    rcases Finset.mem_image.mp h with ⟨r', hr', heq⟩
    have hrr : r' = r := PTOP.TracePhysP.physEquiv.injective heq
    rwa [← hrr]
  · intro h
    exact Finset.mem_image.mpr ⟨r, h, rfl⟩

theorem issuedOf_padding_layout (fallback : QM31 × QM31) (x : AttemptChallenge) (j : Fin 94) :
    paddingRows j ≠ 0 ∧ PTOP.GuardModel.inactive (issuedOf fallback x) (paddingRows j) :=
  ⟨candidate_padding_index_nonzero j,
    (issuedOf_inactive_iff fallback x (paddingRows j)).mpr (candidate_padding_index_inactive j)⟩

theorem limb_ofLimb (z : QM31) :
    (⟨⟨PTOP.GuardModel.limb z 0, PTOP.GuardModel.limb z 1⟩,
      ⟨PTOP.GuardModel.limb z 2, PTOP.GuardModel.limb z 3⟩⟩ : QM31) = z := by
  rcases z with ⟨⟨_, _⟩, ⟨_, _⟩⟩; rfl

theorem limb_sub (a b : QM31) (i : Fin 4) :
    PTOP.GuardModel.limb (a - b) i = PTOP.GuardModel.limb a i - PTOP.GuardModel.limb b i := by
  fin_cases i <;> rfl

theorem limb_algebraMap (a : M31) : PTOP.GuardModel.limb (algebraMap M31 QM31 a) 0 = a := rfl

theorem algebraMap_m31_qm31_injective : Function.Injective (algebraMap M31 QM31) :=
  RingHom.injective (algebraMap M31 QM31)

/-! ## 3. `phi`-reduction of `G4a` into `B0` (`28×28`) and `V1` (`22×22`, ×3) -/

def phiMatrix (x y : QM31) : Matrix (Fin 4) (Fin 4) QM31 :=
  Matrix.of ![
    ![1 / 4, 1 / 4, 1 / 4, 1 / 4],
    ![1 / 4 / y, -(1 / 4) / y, -(1 / 4) / y, 1 / 4 / y],
    ![1 / 4 / x, 1 / 4 / x, -(1 / 4) / x, -(1 / 4) / x],
    ![1 / 4 / x / y, -(1 / 4) / x / y, 1 / 4 / x / y, -(1 / 4) / x / y]
  ]

theorem phiMatrix_mulVec (x y : QM31) (v : Fin 4 → QM31) :
    (phiMatrix x y).mulVec v = PTOP.ProtocolRecords.phi x y v := by
  funext i
  fin_cases i <;>
    simp [phiMatrix, PTOP.ProtocolRecords.phi, Matrix.mulVec, dotProduct, Fin.sum_univ_four] <;>
    ring

def leftPhi94 (cx cy : Fin 22 → QM31) : Matrix (Fin 94) (Fin 94) QM31 :=
  Matrix.of fun i k =>
    if i.val < 6 then (if i = k then 1 else 0)
    else if k.val < 6 then 0
    else if (i.val - 6) / 4 = (k.val - 6) / 4 then
      let q : Fin 22 := ⟨(i.val - 6) / 4, by omega⟩
      phiMatrix (cx q) (cy q) ⟨(i.val - 6) % 4, by omega⟩ ⟨(k.val - 6) % 4, by omega⟩
    else 0

theorem leftPhi94_mul_weight (cx cy : Fin 22 → QM31) (M : Matrix (Fin 94) (Fin 94) QM31)
    (i : Fin 6) (j : Fin 94) :
    (leftPhi94 cx cy * M) ⟨i.val, by omega⟩ j = M ⟨i.val, by omega⟩ j := by
  rw [Matrix.mul_apply]
  rw [Finset.sum_eq_single (⟨i.val, by omega⟩ : Fin 94)]
  · simp [leftPhi94, i.isLt]
  · intro k _ hne
    simp [leftPhi94, i.isLt, hne.symm]
  · intro hm; exact absurd (Finset.mem_univ _) hm

theorem leftPhi94_mul_query (cx cy : Fin 22 → QM31) (M : Matrix (Fin 94) (Fin 94) QM31)
    (q : Fin 22) (s : Fin 4) (j : Fin 94) :
    (leftPhi94 cx cy * M) ⟨6 + 4 * q.val + s.val, by omega⟩ j =
      PTOP.ProtocolRecords.phi (cx q) (cy q)
        (fun t : Fin 4 => M ⟨6 + 4 * q.val + t.val, by omega⟩ j) s := by
  rw [← phiMatrix_mulVec, Matrix.mul_apply, Matrix.mulVec, dotProduct]
  have hs_lt := s.isLt
  have hsplit : ∑ k : Fin 94, leftPhi94 cx cy ⟨6 + 4 * q.val + s.val, by omega⟩ k * M k j =
      ∑ k ∈ Finset.univ.filter (fun k : Fin 94 => 6 ≤ k.val ∧ (k.val - 6) / 4 = q.val),
        leftPhi94 cx cy ⟨6 + 4 * q.val + s.val, by omega⟩ k * M k j := by
    symm
    refine Finset.sum_subset (Finset.filter_subset _ _) fun k _ hk => ?_
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, not_and] at hk
    unfold leftPhi94
    simp only [Matrix.of_apply]
    have hi6 : ¬ (6 + 4 * q.val + s.val < 6) := by omega
    rw [ite_eq_right hi6]
    by_cases hk6 : k.val < 6
    · rw [ite_eq_left hk6, zero_mul]
    · rw [ite_eq_right hk6]
      have hqne : (6 + 4 * q.val + s.val - 6) / 4 ≠ (k.val - 6) / 4 := by
        have h1 : (6 + 4 * q.val + s.val - 6) / 4 = q.val := by omega
        rw [h1]
        exact Ne.symm (hk (by omega))
      rw [ite_eq_right hqne, zero_mul]
  rw [hsplit]
  symm
  refine Finset.sum_bij (fun (t : Fin 4) _ => (⟨6 + 4 * q.val + t.val, by omega⟩ : Fin 94))
    ?_ ?_ ?_ ?_
  · intro t _
    have ht_lt := t.isLt
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    omega
  · intro t₁ _ t₂ _ h
    exact Fin.ext (by have hv := congrArg Fin.val h; dsimp at hv; omega)
  · intro k hk
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hk
    refine ⟨⟨(k.val - 6) % 4, by omega⟩, Finset.mem_univ _, Fin.ext (by dsimp only; omega)⟩
  · intro t _
    have ht_lt := t.isLt
    unfold leftPhi94
    simp only [Matrix.of_apply]
    have hi6 : ¬ (6 + 4 * q.val + s.val < 6) := by omega
    have hk6 : ¬ (6 + 4 * q.val + t.val < 6) := by omega
    have hqeq : (6 + 4 * q.val + s.val - 6) / 4 = (6 + 4 * q.val + t.val - 6) / 4 := by omega
    rw [ite_eq_right hi6, ite_eq_right hk6, ite_eq_left hqeq]
    have hq1 : (⟨(6 + 4 * q.val + s.val - 6) / 4, by omega⟩ : Fin 22) = q := Fin.ext (by dsimp; omega)
    have hs1 : (⟨(6 + 4 * q.val + s.val - 6) % 4, by omega⟩ : Fin 4) = s := Fin.ext (by dsimp; omega)
    have ht1 : (⟨(6 + 4 * q.val + t.val - 6) % 4, by omega⟩ : Fin 4) = t := Fin.ext (by dsimp; omega)
    rw [hq1, hs1, ht1]

/-- For a unit column at physical row `r = tau d`, `circleChannels` picks out `d % 4` with
value `lineBasis (d / 4) (2*x*x - 1)`. -/
theorem circleChannels_coeff_single {Ch : Type} (c : PTOP.GuardModel.Public Ch)
    (hord : ∀ j : Fin 1024, c.order j = physicalRow (PTOP.ProtocolRecords.s2Row j))
    (d : Fin 1024) (r : Fin 1024) (hr : tau d.val = r.val) (x : QM31) (s : Fin 4) :
    PTOP.ProtocolRecords.circleChannels
      (PTOP.LateRows.coefficient c.order (Pi.single (physicalRow r) (1 : QM31))) x s =
    if d.val % 4 = s.val then PTOP.ProtocolRecords.lineBasis (d.val / 4) (2 * x * x - 1) else 0 := by
  unfold PTOP.ProtocolRecords.circleChannels PTOP.ProtocolRecords.lineEval
  have hcoeff : ∀ j : Fin 1024,
      PTOP.LateRows.coefficient c.order (Pi.single (physicalRow r) (1 : QM31)) j =
      if j = d then 1 else 0 := by
    intro j
    change (Pi.single (physicalRow r) (1 : QM31) : (Fin 10 → Bool) → QM31) (c.order j) = _
    rw [Pi.single_apply, hord j]
    have hiff : physicalRow (PTOP.ProtocolRecords.s2Row j) = physicalRow r ↔ j = d := by
      change PTOP.TracePhysP.physEquiv (PTOP.ProtocolRecords.s2Row j) =
        PTOP.TracePhysP.physEquiv r ↔ j = d
      rw [Equiv.apply_eq_iff_eq, Fin.ext_iff, source_tau]
      constructor
      · intro h
        exact tau_inj_fin1024 j d (h.trans hr.symm)
      · rintro rfl; exact hr
    simp only [hiff]
  by_cases hs : d.val % 4 = s.val
  · rw [ite_eq_left hs]
    rw [Finset.sum_eq_single (⟨d.val / 4, by omega⟩ : Fin 256)]
    · dsimp only
      have hw : PTOP.ProtocolRecords.wire (⟨d.val / 4, by omega⟩ : Fin 256) s = d :=
        Fin.ext (by unfold PTOP.ProtocolRecords.wire; dsimp only; omega)
      rw [hcoeff, hw, ite_eq_left rfl, one_mul]
    · intro k _ hne
      dsimp only
      have hw : PTOP.ProtocolRecords.wire k s ≠ d := by
        intro heq
        apply hne
        apply Fin.ext
        have := congrArg Fin.val heq
        unfold PTOP.ProtocolRecords.wire at this
        dsimp only at this ⊢
        omega
      rw [hcoeff, ite_eq_right hw, zero_mul]
    · intro hm; exact absurd (Finset.mem_univ _) hm
  · rw [ite_eq_right hs]
    refine Finset.sum_eq_zero fun k _ => ?_
    dsimp only
    have hw : PTOP.ProtocolRecords.wire k s ≠ d := by
      intro heq
      apply hs
      have := congrArg Fin.val heq
      unfold PTOP.ProtocolRecords.wire at this
      dsimp only at this ⊢
      omega
    rw [hcoeff, ite_eq_right hw, zero_mul]

private theorem circleFibre_map_m31 (order : _root_.Equiv (Fin (4 * 256)) (Fin 10 → Bool)) (row : Fin 1024)
    (xm ym : M31) (t : Fin 4) :
    PTOP.ProtocolRecords.circleFibre
      (PTOP.LateRows.coefficient order (Pi.single (physicalRow row) (1 : QM31)))
      (algebraMap M31 QM31 xm) (algebraMap M31 QM31 ym) t =
    algebraMap M31 QM31 (PTOP.ProtocolRecords.circleFibre
      (PTOP.LateRows.coefficient order (Pi.single (physicalRow row) (1 : M31))) xm ym t) := by
  have hch : ∀ s' : Fin 4,
      PTOP.ProtocolRecords.circleChannels
        (PTOP.LateRows.coefficient order (Pi.single (physicalRow row) (1 : QM31)))
        (algebraMap M31 QM31 xm) s' =
      algebraMap M31 QM31 (PTOP.ProtocolRecords.circleChannels
        (PTOP.LateRows.coefficient order (Pi.single (physicalRow row) (1 : M31))) xm s') := by
    intro s'
    unfold PTOP.ProtocolRecords.circleChannels PTOP.ProtocolRecords.lineEval
    rw [map_sum]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [map_mul]
    congr 1
    · change (Pi.single (physicalRow row) (1 : QM31) : (Fin 10 → Bool) → QM31) _ =
        algebraMap M31 QM31 ((Pi.single (physicalRow row) (1 : M31) : (Fin 10 → Bool) → M31) _)
      simp only [Pi.single_apply]
      split_ifs <;> simp
    · have h2x : 2 * algebraMap M31 QM31 xm * algebraMap M31 QM31 xm - 1 =
          algebraMap M31 QM31 (2 * xm * xm - 1) := by
        simp only [map_sub, map_mul, map_ofNat, map_one]
      rw [h2x]
      exact lineBasis_map (algebraMap M31 QM31) k.val (2 * xm * xm - 1)
  fin_cases t <;>
    simp [PTOP.ProtocolRecords.circleFibre, PTOP.ProtocolRecords.phiInverse, hch]

private theorem g4a_padding_query_vec (fallback : QM31 × QM31) (x : AttemptChallenge)
    (q : Fin 22) (j : Fin 94) :
    (fun t : Fin 4 =>
      (Matrix.of (fun (k j : Fin 94) => (matricesFixed (issuedOf fallback x)).padding j k))
        ⟨6 + 4 * q.val + t.val, by omega⟩ j) =
    PTOP.ProtocolRecords.circleFibre
      (PTOP.LateRows.coefficient (issuedOf fallback x).order (Pi.single (physicalRow (paddingRows j)) 1))
      ((issuedOf fallback x).cx q) ((issuedOf fallback x).cy q) -
    PTOP.ProtocolRecords.circleFibre
      (PTOP.LateRows.coefficient (issuedOf fallback x).order (Pi.single (physicalRow 0) 1))
      ((issuedOf fallback x).cx q) ((issuedOf fallback x).cy q) := by
  set c := issuedOf fallback x
  funext t
  change ownK c (paddingRows j) ⟨6 + 4 * q.val + t.val, by omega⟩ = _
  unfold ownK balancedRaw
  rw [ite_eq_left (issuedOf_padding_layout fallback x j).2,
      dite_eq_right (by omega : ¬ 6 + 4 * q.val + t.val < 6)]
  simp only [Pi.sub_apply]
  unfold raw
  have hge : ¬ (6 + 4 * q.val + t.val + 18 < 24) := by omega
  rw [dite_eq_right hge, dite_eq_right hge]
  have hq_eq : (⟨(6 + 4 * q.val + t.val + 18 - 24) / 4, by omega⟩ : Fin 22) = q :=
    Fin.ext (by dsimp; have := t.isLt; omega)
  have ht_eq : (⟨(6 + 4 * q.val + t.val + 18 - 24) % 4, by omega⟩ : Fin 4) = t :=
    Fin.ext (by dsimp; have := t.isLt; omega)
  rw [hq_eq, ht_eq]
  have hbase : ∀ (row : Fin 1024),
      algebraMap M31 QM31 (PTOP.GuardModel.limb
        (PTOP.LateRows.fibreL (c.cx q) (c.cy q)
          (PTOP.LateRows.coefficient c.order (Pi.single (physicalRow row) 1)) t) 0) =
      PTOP.ProtocolRecords.circleFibre
        (PTOP.LateRows.coefficient c.order (Pi.single (physicalRow row) 1)) (c.cx q) (c.cy q) t := by
    intro row
    change algebraMap M31 QM31 (PTOP.GuardModel.limb
      (PTOP.ProtocolRecords.circleFibre
        (PTOP.LateRows.coefficient c.order (Pi.single (physicalRow row) 1)) (c.cx q) (c.cy q) t) 0) = _
    rw [issuedOf_cx fallback x q, issuedOf_cy fallback x q,
        circleFibre_map_m31 c.order row _ _ t, limb_algebraMap]
  rw [map_sub, hbase (paddingRows j), hbase 0]

/-- Entry `(6 + 4*q + s, j)` of `leftPhi94 * M_G4a` for a padding row with `tau (16*m + s0) = paddingRows j`. -/
theorem g4a_phi_query_entry (fallback : QM31 × QM31) (x : AttemptChallenge)
    (q : Fin 22) (s : Fin 4) (j : Fin 94) (m : ℕ) (s0 : Fin 4)
    (hm : 16 * m + s0.val < 1024)
    (htau : tau (16 * m + s0.val) = (paddingRows j).val) :
    (leftPhi94 (issuedOf fallback x).cx (issuedOf fallback x).cy *
      Matrix.of (fun (k j : Fin 94) => (matricesFixed (issuedOf fallback x)).padding j k))
      ⟨6 + 4 * q.val + s.val, by omega⟩ j =
    algebraMap M31 QM31
      ((if s0 = s then PTOP.ProtocolRecords.lineBasis m (cosetNode (coset4Tuple x.queries q)) else 0) -
       (if s = 0 then 1 else 0)) := by
  set c := issuedOf fallback x
  rw [leftPhi94_mul_query, g4a_padding_query_vec fallback x q j]
  have hcx_ne : c.cx q ≠ 0 := by
    rw [issuedOf_cx]
    intro h0
    exact circlePower_re_ne_zero (x.queries q).val
      (algebraMap_m31_qm31_injective (by simpa using h0))
  have hcy_ne : c.cy q ≠ 0 := by
    rw [issuedOf_cy]
    intro h0
    exact circlePower_im_ne_zero (x.queries q).val
      (algebraMap_m31_qm31_injective (by simpa using h0))
  have h4_ne : (4 : QM31) ≠ 0 := by
    intro h0
    have h1 : (4 : M31) = 0 := algebraMap_m31_qm31_injective (by
      rw [map_ofNat, map_zero]; exact h0)
    exact absurd h1 (by decide)
  have hphi_sub : ∀ v₁ v₂ : Fin 4 → QM31,
      PTOP.ProtocolRecords.phi (c.cx q) (c.cy q) (v₁ - v₂) s =
        PTOP.ProtocolRecords.phi (c.cx q) (c.cy q) v₁ s -
        PTOP.ProtocolRecords.phi (c.cx q) (c.cy q) v₂ s := by
    intro v₁ v₂
    rw [← phiMatrix_mulVec, ← phiMatrix_mulVec, ← phiMatrix_mulVec, Matrix.mulVec_sub, Pi.sub_apply]
  rw [hphi_sub]
  have hinv1 := congrFun (PTOP.ProtocolRecords.phi_inverse_identity (c.cx q) (c.cy q)
    (PTOP.ProtocolRecords.circleChannels
      (PTOP.LateRows.coefficient c.order (Pi.single (physicalRow (paddingRows j)) 1)) (c.cx q))
    hcx_ne hcy_ne h4_ne) s
  have hinv0 := congrFun (PTOP.ProtocolRecords.phi_inverse_identity (c.cx q) (c.cy q)
    (PTOP.ProtocolRecords.circleChannels
      (PTOP.LateRows.coefficient c.order (Pi.single (physicalRow 0) 1)) (c.cx q))
    hcx_ne hcy_ne h4_ne) s
  change PTOP.ProtocolRecords.phi (c.cx q) (c.cy q) (PTOP.ProtocolRecords.phiInverse _ _ _) s -
    PTOP.ProtocolRecords.phi (c.cx q) (c.cy q) (PTOP.ProtocolRecords.phiInverse _ _ _) s = _
  rw [hinv1, hinv0]
  have htau0 : tau (0 : Fin 1024).val = (0 : Fin 1024).val := by decide
  rw [circleChannels_coeff_single c (issuedOf_order fallback x) ⟨16 * m + s0.val, hm⟩ (paddingRows j) htau]
  rw [circleChannels_coeff_single c (issuedOf_order fallback x) 0 0 htau0]
  have h2x : 2 * c.cx q * c.cx q - 1 = algebraMap M31 QM31 (nativeLineNode (x.queries q).val) := by
    rw [issuedOf_cx]
    unfold nativeLineNode
    simp only [map_sub, map_mul, map_ofNat, map_one]
  rw [h2x]
  have hlb0 : PTOP.ProtocolRecords.lineBasis 0 (algebraMap M31 QM31 (nativeLineNode (x.queries q).val)) = 1 := by
    rw [PTOP.ProtocolRecords.lineBasis, ite_eq_left rfl]
  have hlb4 : PTOP.ProtocolRecords.lineBasis ((16 * m + s0.val) / 4)
      (algebraMap M31 QM31 (nativeLineNode (x.queries q).val)) =
      algebraMap M31 QM31 (PTOP.ProtocolRecords.lineBasis m (cosetNode (coset4Tuple x.queries q))) := by
    have hdiv : (16 * m + s0.val) / 4 = 4 * m := by have := s0.isLt; omega
    rw [hdiv, lineBasis_four_mul]
    have hch2 : 2 * (2 * algebraMap M31 QM31 (nativeLineNode (x.queries q).val) *
          algebraMap M31 QM31 (nativeLineNode (x.queries q).val) - 1) *
        (2 * algebraMap M31 QM31 (nativeLineNode (x.queries q).val) *
          algebraMap M31 QM31 (nativeLineNode (x.queries q).val) - 1) - 1 =
        algebraMap M31 QM31 (cosetNode (coset4Tuple x.queries q)) := by
      unfold cosetNode coset4Tuple
      rw [← cheb2_nativeLineNode_eq_coset (x.queries q).val]
      unfold cheb2
      simp only [map_sub, map_mul, map_ofNat, map_one]
    rw [hch2]
    exact lineBasis_map (algebraMap M31 QM31) m _
  have hmod : (16 * m + s0.val) % 4 = s0.val := by have := s0.isLt; omega
  have hmod0 : (0 : Fin 1024).val % 4 = 0 := rfl
  have hdiv0 : (0 : Fin 1024).val / 4 = 0 := rfl
  simp only [hmod, hmod0, hdiv0, hlb0, hlb4, map_sub]
  have hs0_iff : s0.val = s.val ↔ s0 = s := Fin.ext_iff.symm
  have hs_iff : 0 = s.val ↔ s = 0 := by
    constructor
    · intro h; exact Fin.ext h.symm
    · intro h; rw [h]; rfl
  simp only [hs0_iff, hs_iff]
  split_ifs <;> simp

/-! ## 4. Explicit row & column equivalences `eR94`, `eC94` and block reduction -/

def eR94 : _root_.Equiv (Fin 28 ⊕ Fin 3 × Fin 22) (Fin 94) where
  toFun
    | Sum.inl i =>
      if h : i.val < 6 then ⟨i.val, by omega⟩
      else ⟨6 + 4 * (i.val - 6), by omega⟩
    | Sum.inr (s, q) => ⟨6 + 4 * q.val + (s.val + 1), by omega⟩
  invFun k :=
    if h : k.val < 6 then Sum.inl ⟨k.val, by omega⟩
    else if h0 : (k.val - 6) % 4 = 0 then Sum.inl ⟨6 + (k.val - 6) / 4, by omega⟩
    else Sum.inr (⟨(k.val - 6) % 4 - 1, by omega⟩, ⟨(k.val - 6) / 4, by omega⟩)
  left_inv x := by
    rcases x with i | ⟨s, q⟩
    · by_cases h : i.val < 6
      · simp [h]
      · simp only [h, ↓reduceDIte]
        have h1 : ¬ (6 + 4 * (i.val - 6) < 6) := by omega
        have h2 : (6 + 4 * (i.val - 6) - 6) % 4 = 0 := by omega
        simp only [h1, h2, ↓reduceDIte, Sum.inl.injEq]
        exact Fin.ext (by dsimp; omega)
    · have h1 : ¬ (6 + 4 * q.val + (s.val + 1) < 6) := by omega
      have h2 : ¬ ((6 + 4 * q.val + (s.val + 1) - 6) % 4 = 0) := by have := s.isLt; omega
      simp only [h1, h2, ↓reduceDIte, Sum.inr.injEq, Prod.mk.injEq]
      constructor <;> exact Fin.ext (by dsimp; have := s.isLt; omega)
  right_inv k := by
    by_cases h : k.val < 6
    · simp [h]
    · by_cases h0 : (k.val - 6) % 4 = 0
      · simp only [h, h0, ↓reduceDIte]
        have h1 : ¬ (6 + (k.val - 6) / 4 < 6) := by omega
        simp only [h1, ↓reduceDIte]
        exact Fin.ext (by dsimp; omega)
      · simp only [h, h0, ↓reduceDIte]
        exact Fin.ext (by dsimp; omega)

def g4aColOfBlock : Fin 28 ⊕ Fin 3 × Fin 22 → Fin 94
  | Sum.inl i => ⟨g4aS0Idx.getD i.val 0 % 94, Nat.mod_lt _ (by decide)⟩
  | Sum.inr (s, q) =>
    let lst := if s.val = 0 then g4aS1Idx else if s.val = 1 then g4aS2Idx else g4aS3Idx
    ⟨lst.getD q.val 0 % 94, Nat.mod_lt _ (by decide)⟩

def g4aBlockOfCol (j : Fin 94) : Fin 28 ⊕ Fin 3 × Fin 22 :=
  let b := g4aInvBlock.getD j.val 0
  let p := g4aInvPos.getD j.val 0
  if b = 0 then Sum.inl ⟨p % 28, Nat.mod_lt _ (by decide)⟩
  else Sum.inr (⟨(b - 1) % 3, Nat.mod_lt _ (by decide)⟩, ⟨p % 22, Nat.mod_lt _ (by decide)⟩)

theorem g4aCol_left_inv : ∀ x : Fin 28 ⊕ Fin 3 × Fin 22, g4aBlockOfCol (g4aColOfBlock x) = x := by
  decide

theorem g4aCol_right_inv : ∀ j : Fin 94, g4aColOfBlock (g4aBlockOfCol j) = j := by
  decide

def eC94 : _root_.Equiv (Fin 28 ⊕ Fin 3 × Fin 22) (Fin 94) where
  toFun := g4aColOfBlock
  invFun := g4aBlockOfCol
  left_inv := g4aCol_left_inv
  right_inv := g4aCol_right_inv

theorem g4aS0_tau_match :
    ∀ j : Fin 28,
      16 * g4aS0M.getD j.val 0 < 1024 ∧
      tau (16 * g4aS0M.getD j.val 0) = (paddingRows (eC94 (Sum.inl j))).val ∧
      g4aS0Row.getD j.val 0 = (paddingRows (eC94 (Sum.inl j))).val := by
  decide

theorem g4aS123_tau_match :
    ∀ (s : Fin 3) (j : Fin 22),
      16 * g4aV1M.getD j.val 0 + (s.val + 1) < 1024 ∧
      tau (16 * g4aV1M.getD j.val 0 + (s.val + 1)) = (paddingRows (eC94 (Sum.inr (s, j)))).val := by
  decide

/-! ## 5. Concrete `V1Mat` (`22×22` over `M31`) and `B0Mat` (`28×28` over `QM31`) -/

def g4aV1Mat (v : Fin 22 → M31) : Matrix (Fin 22) (Fin 22) M31 :=
  Matrix.of fun q j => PTOP.ProtocolRecords.lineBasis (g4aV1M.getD j.val 0) (v q)

def g4aB0Mat (fallback : QM31 × QM31) (x : AttemptChallenge) : Matrix (Fin 28) (Fin 28) QM31 :=
  Matrix.of fun i j =>
    let r := paddingRows (eC94 (Sum.inl j))
    if h : i.val < 6 then
      rawWeight (issuedOf fallback x) ⟨1 + i.val, by omega⟩ r -
        rawWeight (issuedOf fallback x) ⟨1 + i.val, by omega⟩ 0
    else
      algebraMap M31 QM31
        (PTOP.ProtocolRecords.lineBasis (g4aS0M.getD j.val 0)
          (cosetNode (coset4Tuple x.queries ⟨i.val - 6, by omega⟩)) - 1)

theorem g4a_of_v1_b0_det_ne_zero (fallback : QM31 × QM31) (x : AttemptChallenge)
    (hV1 : (g4aV1Mat (fun q => cosetNode (coset4Tuple x.queries q))).det ≠ 0)
    (hB0 : (g4aB0Mat fallback x).det ≠ 0) :
    PTOP.EndLinkPivot.G4aAt 0 (matricesFixed (issuedOf fallback x)) := by
  rw [PTOP.SearchRank.G4aAt_iff_linear]
  refine ⟨fun j => ⟨(issuedOf_padding_layout fallback x j).1,
      decide_eq_true (issuedOf_padding_layout fallback x j).2⟩, ?_⟩
  set c := issuedOf fallback x
  set M := Matrix.of fun (k j : Fin 94) => (matricesFixed c).padding j k
  set L := leftPhi94 c.cx c.cy
  apply rank_eq_of_left_mul_submatrix_det_ne_zero L M eR94 eC94
  apply block_upper4_det_ne_zero
  · intro s q j
    simp only [Matrix.submatrix_apply, eR94, Equiv.coe_fn_mk]
    have htm := g4aS0_tau_match j
    have he := g4a_phi_query_entry fallback x q ⟨s.val + 1, by omega⟩ (eC94 (Sum.inl j))
      (g4aS0M.getD j.val 0) ⟨0, by omega⟩ (by simpa using htm.1) (by simpa using htm.2.1)
    rw [he]
    have h1 : (⟨0, by omega⟩ : Fin 4) ≠ ⟨s.val + 1, by omega⟩ := by
      intro h; have := congrArg Fin.val h; dsimp at this; omega
    have h2 : (⟨s.val + 1, by omega⟩ : Fin 4) ≠ 0 := by
      intro h; have := congrArg Fin.val h; dsimp at this; omega
    simp [h1, h2]
  · intro s t q j hst
    simp only [Matrix.submatrix_apply, eR94, Equiv.coe_fn_mk]
    have htm := g4aS123_tau_match t j
    have he := g4a_phi_query_entry fallback x q ⟨s.val + 1, by omega⟩ (eC94 (Sum.inr (t, j)))
      (g4aV1M.getD j.val 0) ⟨t.val + 1, by omega⟩ htm.1 htm.2
    rw [he]
    have h1 : (⟨t.val + 1, by omega⟩ : Fin 4) ≠ ⟨s.val + 1, by omega⟩ := by
      intro h
      apply hst
      have hv := congrArg Fin.val h
      dsimp at hv
      exact (Fin.ext (by omega)).symm
    have h2 : (⟨s.val + 1, by omega⟩ : Fin 4) ≠ 0 := by
      intro h; have := congrArg Fin.val h; dsimp at this; omega
    simp [h1, h2]
  · have hEq : (Matrix.of fun i j : Fin 28 => ((L * M).submatrix eR94 eC94) (Sum.inl i) (Sum.inl j)) =
        g4aB0Mat fallback x := by
      apply Matrix.ext; intro i j
      simp only [Matrix.of_apply, Matrix.submatrix_apply, g4aB0Mat]
      by_cases hi : i.val < 6
      · rw [dite_eq_left hi]
        have heR : eR94 (Sum.inl i) = ⟨i.val, by omega⟩ := by simp [eR94, hi]
        rw [heR, leftPhi94_mul_weight c.cx c.cy M ⟨i.val, hi⟩ (eC94 (Sum.inl j))]
        change ownK c (paddingRows (eC94 (Sum.inl j))) ⟨i.val, by omega⟩ = _
        unfold ownK balancedRaw
        rw [ite_eq_left (issuedOf_padding_layout fallback x _).2, dite_eq_left hi]
        simp only [Pi.sub_apply]
        unfold raw
        have hlt0 : 4 * i.val < 24 := by omega
        have hlt1 : 4 * i.val + 1 < 24 := by omega
        have hlt2 : 4 * i.val + 2 < 24 := by omega
        have hlt3 : 4 * i.val + 3 < 24 := by omega
        simp only [dite_eq_left hlt0, dite_eq_left hlt1, dite_eq_left hlt2, dite_eq_left hlt3]
        have hd0 : (⟨1 + 4 * i.val / 4, by omega⟩ : Fin 7) = ⟨1 + i.val, by omega⟩ := Fin.ext (by dsimp; omega)
        have hd1 : (⟨1 + (4 * i.val + 1) / 4, by omega⟩ : Fin 7) = ⟨1 + i.val, by omega⟩ := Fin.ext (by dsimp; omega)
        have hd2 : (⟨1 + (4 * i.val + 2) / 4, by omega⟩ : Fin 7) = ⟨1 + i.val, by omega⟩ := Fin.ext (by dsimp; omega)
        have hd3 : (⟨1 + (4 * i.val + 3) / 4, by omega⟩ : Fin 7) = ⟨1 + i.val, by omega⟩ := Fin.ext (by dsimp; omega)
        have hm0 : (⟨4 * i.val % 4, by omega⟩ : Fin 4) = 0 := Fin.ext (by dsimp; omega)
        have hm1 : (⟨(4 * i.val + 1) % 4, by omega⟩ : Fin 4) = 1 := Fin.ext (by dsimp; omega)
        have hm2 : (⟨(4 * i.val + 2) % 4, by omega⟩ : Fin 4) = 2 := Fin.ext (by dsimp; omega)
        have hm3 : (⟨(4 * i.val + 3) % 4, by omega⟩ : Fin 4) = 3 := Fin.ext (by dsimp; omega)
        simp only [hd0, hd1, hd2, hd3, hm0, hm1, hm2, hm3, ← limb_sub]
        exact limb_ofLimb _
      · rw [dite_eq_right hi]
        have heR : eR94 (Sum.inl i) = ⟨6 + 4 * (i.val - 6) + (0 : Fin 4).val, by omega⟩ := by
          simp [eR94, hi]
        rw [heR]
        have htm := g4aS0_tau_match j
        have he := g4a_phi_query_entry fallback x ⟨i.val - 6, by omega⟩ 0 (eC94 (Sum.inl j))
          (g4aS0M.getD j.val 0) ⟨0, by omega⟩ (by simpa using htm.1) (by simpa using htm.2.1)
        simpa [L, M, c] using he
    rw [hEq]
    exact hB0
  · intro s
    have hEq : (Matrix.of fun q j : Fin 22 => ((L * M).submatrix eR94 eC94) (Sum.inr (s, q)) (Sum.inr (s, j))) =
        (g4aV1Mat (fun q => cosetNode (coset4Tuple x.queries q))).map (algebraMap M31 QM31) := by
      apply Matrix.ext; intro q j
      simp only [Matrix.of_apply, Matrix.submatrix_apply, Matrix.map_apply, g4aV1Mat]
      have heR : eR94 (Sum.inr (s, q)) = ⟨6 + 4 * q.val + (s.val + 1), by omega⟩ := rfl
      rw [heR]
      have htm := g4aS123_tau_match s j
      have he := g4a_phi_query_entry fallback x q ⟨s.val + 1, by omega⟩ (eC94 (Sum.inr (s, j)))
        (g4aV1M.getD j.val 0) ⟨s.val + 1, by omega⟩ htm.1 htm.2
      rw [he]
      have hne0 : (⟨s.val + 1, by omega⟩ : Fin 4) ≠ 0 := by
        intro h; have := congrArg Fin.val h; dsimp at this; omega
      simp [hne0]
    rw [hEq, map_det_eq]
    intro h0
    exact hV1 (algebraMap_m31_qm31_injective (by simpa using h0))

/-! ## 6. Closing `V1` (`≤ (1001/1000) * (577 / 65536)`) -/

def linePolyMv {R : Type*} [CommRing R] {σ : Type*} : ℕ → MvPolynomial σ R → MvPolynomial σ R
  | n, x =>
    if _hn : n = 0 then 1
    else (if n % 2 = 0 then 1 else x) *
      linePolyMv (n / 2) (2 * x * x - 1)
termination_by n => n

theorem linePolyMv_eval {R S : Type*} [CommRing R] [Field S] {σ : Type*}
    (f : R →+* S) (w : σ → S) : ∀ (n : ℕ) (p : MvPolynomial σ R),
    MvPolynomial.eval₂ f w (linePolyMv n p) =
      PTOP.ProtocolRecords.lineBasis n (MvPolynomial.eval₂ f w p) := by
  intro n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    intro p
    conv_lhs => rw [linePolyMv]
    conv_rhs => rw [PTOP.ProtocolRecords.lineBasis]
    by_cases hn : n = 0
    · simp [hn]
    · simp only [hn, ↓reduceDIte, ↓reduceIte]
      rw [MvPolynomial.eval₂_mul, ih (n / 2) (Nat.div_lt_self (Nat.pos_of_ne_zero hn) (by decide))]
      have harg : MvPolynomial.eval₂ f w (2 * p * p - 1) =
          2 * MvPolynomial.eval₂ f w p * MvPolynomial.eval₂ f w p - 1 := by
        simp [MvPolynomial.eval₂_sub, MvPolynomial.eval₂_mul, MvPolynomial.eval₂_one]
      rw [harg]
      by_cases hm : n % 2 = 0 <;> simp [hm]

theorem linePolyMv_totalDegree {R : Type*} [CommRing R] {σ : Type*} :
    ∀ (n : ℕ) (p : MvPolynomial σ R),
      (linePolyMv n p).totalDegree ≤ n * p.totalDegree := by
  intro n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    intro p
    conv_lhs => rw [linePolyMv]
    by_cases hn : n = 0
    · simp [hn]
    · rw [dite_eq_right hn]
      have hsq : (2 * p * p - 1).totalDegree ≤ 2 * p.totalDegree := by
        have hsub : (2 * p * p - 1).totalDegree ≤ max (2 * p * p).totalDegree 0 := by
          rw [sub_eq_add_neg]
          refine (MvPolynomial.totalDegree_add _ _).trans (max_le_max le_rfl ?_)
          have hneg1 : (-1 : MvPolynomial σ R) = C (-1) := by rw [map_neg, map_one]
          rw [hneg1, MvPolynomial.totalDegree_C]
        have h2p : (2 * p * p).totalDegree ≤ p.totalDegree + p.totalDegree := by
          have h2 : (2 : MvPolynomial σ R) = C 2 := (map_ofNat C 2).symm
          calc (2 * p * p).totalDegree ≤ (2 * p).totalDegree + p.totalDegree := MvPolynomial.totalDegree_mul _ _
            _ ≤ ((2 : MvPolynomial σ R).totalDegree + p.totalDegree) + p.totalDegree :=
                Nat.add_le_add_right (MvPolynomial.totalDegree_mul _ _) _
            _ = p.totalDegree + p.totalDegree := by rw [h2, MvPolynomial.totalDegree_C, zero_add]
        omega
      have hrec := (ih (n / 2) (Nat.div_lt_self (Nat.pos_of_ne_zero hn) (by decide)) (2 * p * p - 1)).trans
        (Nat.mul_le_mul_left (n / 2) hsq)
      refine (MvPolynomial.totalDegree_mul _ _).trans ?_
      by_cases hm : n % 2 = 0
      · rw [ite_eq_left hm, MvPolynomial.totalDegree_one, zero_add]
        have : n / 2 * (2 * p.totalDegree) = n * p.totalDegree := by
          have hd : 2 * (n / 2) = n := by omega
          calc n / 2 * (2 * p.totalDegree) = (2 * (n / 2)) * p.totalDegree := by ring
            _ = n * p.totalDegree := by rw [hd]
        omega
      · rw [ite_eq_right hm]
        have : p.totalDegree + n / 2 * (2 * p.totalDegree) = n * p.totalDegree := by
          have hd : 1 + 2 * (n / 2) = n := by omega
          calc p.totalDegree + n / 2 * (2 * p.totalDegree) = (1 + 2 * (n / 2)) * p.totalDegree := by ring
            _ = n * p.totalDegree := by rw [hd]
        omega

theorem linePolyMv_coeffDeg_zero {K : Type*} [CommRing K] {σ τ : Type*} :
    ∀ (n : ℕ) (p : MvPolynomial σ (MvPolynomial τ K)),
      coeffDeg p = 0 → coeffDeg (linePolyMv n p) = 0 := by
  intro n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    intro p hp
    apply Nat.eq_zero_of_le_zero
    conv_lhs => rw [linePolyMv]
    by_cases hn : n = 0
    · rw [dite_eq_left hn]
      have : (1 : MvPolynomial σ (MvPolynomial τ K)) = C 1 := rfl
      rw [this]; exact (coeffDeg_C 1).trans (by simp)
    · rw [dite_eq_right hn]
      have h10 : coeffDeg (1 : MvPolynomial σ (MvPolynomial τ K)) = 0 :=
        Nat.eq_zero_of_le_zero ((coeffDeg_C (1 : MvPolynomial τ K)).trans (by simp))
      have h20 : coeffDeg (2 : MvPolynomial σ (MvPolynomial τ K)) = 0 := by
        have h2c : (2 : MvPolynomial σ (MvPolynomial τ K)) = C (C 2) := by
          calc (2 : MvPolynomial σ (MvPolynomial τ K))
              = 1 + 1 := (one_add_one_eq_two).symm
            _ = C (C (1 + 1)) := by simp only [map_add, map_one]
            _ = C (C 2) := by rw [one_add_one_eq_two]
        rw [h2c]
        exact Nat.eq_zero_of_le_zero ((coeffDeg_C (C (2 : K))).trans (by rw [MvPolynomial.totalDegree_C]))
      have harg : coeffDeg (2 * p * p - 1) = 0 := by
        apply Nat.eq_zero_of_le_zero
        refine (coeffDeg_sub _ _).trans (max_le ?_ (le_of_eq h10))
        refine (coeffDeg_mul _ _).trans ?_
        have h2p : coeffDeg (2 * p) ≤ 0 := (coeffDeg_mul (2 : MvPolynomial σ (MvPolynomial τ K)) p).trans (by rw [h20, hp])
        omega
      have hrec := ih (n / 2) (Nat.div_lt_self (Nat.pos_of_ne_zero hn) (by decide)) (2 * p * p - 1) harg
      refine (coeffDeg_mul _ _).trans ?_
      rw [hrec, add_zero]
      by_cases hm : n % 2 = 0
      · rw [ite_eq_left hm, h10]
      · rw [ite_eq_right hm, hp]

def g4aV1Poly : Matrix (Fin 22) (Fin 22) (MvPolynomial (Fin 22) M31) :=
  Matrix.of fun q j => linePolyMv (g4aV1M.getD j.val 0) (MvPolynomial.X q)

theorem g4aV1Poly_eval (v : Fin 22 → M31) :
    g4aV1Poly.map (MvPolynomial.eval v) = g4aV1Mat v := by
  apply Matrix.ext; intro q j
  simp only [Matrix.map_apply, g4aV1Poly, g4aV1Mat, Matrix.of_apply]
  change MvPolynomial.eval₂ (RingHom.id M31) v (linePolyMv (g4aV1M.getD j.val 0) (MvPolynomial.X q)) = _
  rw [linePolyMv_eval (RingHom.id M31) v (g4aV1M.getD j.val 0) (MvPolynomial.X q), MvPolynomial.eval₂_X]

theorem g4aV1Poly_det_deg : g4aV1Poly.det.totalDegree ≤ 577 := by
  have hcol : ∀ q j : Fin 22, (g4aV1Poly q j).totalDegree ≤ g4aV1M.getD j.val 0 := by
    intro q j
    simp only [g4aV1Poly, Matrix.of_apply]
    have hx : (MvPolynomial.X q : MvPolynomial (Fin 22) M31).totalDegree ≤ 1 := by
      rw [MvPolynomial.totalDegree_X]
    exact (linePolyMv_totalDegree _ _).trans (by
      have hmul := Nat.mul_le_mul_left (g4aV1M.getD j.val 0) hx
      omega)
  have hsum : (∑ j : Fin 22, g4aV1M.getD j.val 0) = 577 := by decide
  rw [← hsum]
  exact totalDegree_det_le_columns g4aV1Poly (fun j => g4aV1M.getD j.val 0) hcol

theorem g4aV1A_matches_witness (q j : Fin 22) :
    (((g4aV1A.getD q.val []).getD j.val 0 : ℕ) : M31) =
      PTOP.ProtocolRecords.lineBasis (g4aV1M.getD j.val 0) ((2 + q.val : ℕ) : M31) := by
  have hlt : g4aV1M.getD j.val 0 < 1024 := by fin_cases j <;> decide
  rw [g4aV1A_nat_match q j, lineBasisNat_cast _ _ hlt]

theorem g4aV1Poly_det_ne_zero : g4aV1Poly.det ≠ 0 := by
  intro h0
  let v0 : Fin 22 → M31 := fun q => ((2 + q.val : ℕ) : M31)
  have hev : (g4aV1Mat v0).det = 0 := by
    rw [← g4aV1Poly_eval v0, map_det_eq, h0, map_zero]
  have hmat : g4aV1Mat v0 =
      Matrix.of (fun q j : Fin 22 => (((g4aV1A.getD q.val []).getD j.val 0 : ℕ) : M31)) := by
    apply Matrix.ext; intro q j
    simp only [g4aV1Mat, Matrix.of_apply, v0, g4aV1A_matches_witness q j]
  rw [hmat] at hev
  exact det_ne_zero_of_list_inv g4aV1A g4aV1BT g4aV1_dims.1 g4aV1_dims.2 g4aV1_ok hev

private theorem card_filter_dec_irrel {α : Type*} (s : Finset α) (p : α → Prop)
    (d₁ d₂ : DecidablePred p) :
    (@Finset.filter α p d₁ s).card = (@Finset.filter α p d₂ s).card := by
  congr 1; apply Finset.ext; intro x; simp only [Finset.mem_filter]

private theorem card_filter_comp_le_piFinset_image {K : Type*} {n N : ℕ} [DecidableEq K]
    (f : Fin N → K) (hf : Function.Injective f)
    (Q : (Fin n → K) → Prop) [DecidablePred Q] [DecidablePred (fun c : Fin n → Fin N => Q (fun i => f (c i)))] :
    (Finset.univ.filter (fun c : Fin n → Fin N => Q (fun i => f (c i)))).card ≤
      ((Fintype.piFinset (fun _ : Fin n => Finset.univ.image f)).filter Q).card := by
  let g : (Fin n → Fin N) → (Fin n → K) := fun c i => f (c i)
  have hg_inj : Function.Injective g := fun c₁ c₂ h => funext fun i => hf (congrFun h i)
  refine Finset.card_le_card_of_injOn g ?_ (fun _ _ _ _ h => hg_inj h)
  intro c hc
  rw [Finset.mem_coe, Finset.mem_filter] at hc ⊢
  exact ⟨Fintype.mem_piFinset.mpr fun i => Finset.mem_image_of_mem f (Finset.mem_univ (c i)), hc.2⟩

private theorem failFrac_coset4_sz_le (f : Fin 65536 → M31) (hf : Function.Injective f)
    (P : MvPolynomial (Fin 22) M31) (d : ℕ)
    (hdeg : P.totalDegree ≤ d) (hne : P ≠ 0) :
    failFrac (fun q : Fin 22 ↪ Fin (4 * 65536) =>
      MvPolynomial.eval (fun i => f (coset4Tuple q i)) P = 0) ≤
      ((1001 : NNRat) / 1000) * ((d : NNRat) / 65536) := by
  set S4 : Finset M31 := Finset.univ.image f
  have hS4_card : S4.card = 65536 := by
    rw [Finset.card_image_of_injective _ hf, Finset.card_univ, Fintype.card_fin]
  have hE_card : (Finset.univ.filter (fun c : Fin 22 → Fin 65536 =>
      MvPolynomial.eval (fun i => f (c i)) P = 0)).card ≤
      ((Fintype.piFinset (fun _ : Fin 22 => S4)).filter (fun v => MvPolynomial.eval v P = 0)).card :=
    card_filter_comp_le_piFinset_image f hf (fun v => MvPolynomial.eval v P = 0)
  have hsz := MvPolynomial.schwartz_zippel_totalDegree hne S4
  have hsz2 : (((Fintype.piFinset (fun _ : Fin 22 => S4)).filter
      (fun v => MvPolynomial.eval v P = 0)).card : NNRat) / ((65536 : NNRat) ^ 22) ≤
      (d : NNRat) / 65536 := by
    rw [hS4_card] at hsz
    rw [card_filter_dec_irrel (Fintype.piFinset (fun _ : Fin 22 => S4)) (fun v => MvPolynomial.eval v P = 0) _ _]
    exact hsz.trans (div_le_div_of_nonneg_right (by exact_mod_cast hdeg) (by positivity))
  have hE_bound : ((Finset.univ.filter (fun c : Fin 22 → Fin 65536 =>
      MvPolynomial.eval (fun i => f (c i)) P = 0)).card : NNRat) ≤
      ((d : NNRat) / 65536) * ((65536 : NNRat) ^ 22) := by
    have h1 : ((Finset.univ.filter (fun c : Fin 22 → Fin 65536 =>
        MvPolynomial.eval (fun i => f (c i)) P = 0)).card : NNRat) / ((65536 : NNRat) ^ 22) ≤
        (d : NNRat) / 65536 :=
      (div_le_div_of_nonneg_right (by exact_mod_cast hE_card) (by positivity)).trans hsz2
    exact (div_le_iff₀ (pow_pos (by norm_num) 22)).mp h1
  unfold failFrac
  have hdesc_eq : Fintype.card (Fin 22 ↪ Fin (4 * 65536)) = Nat.descFactorial 262144 22 := by
    rw [Fintype.card_embedding_eq, Fintype.card_fin, Fintype.card_fin]
  rw [hdesc_eq]
  have hdesc_pos : (0 : NNRat) < (Nat.descFactorial 262144 22 : NNRat) := by
    exact_mod_cast Nat.descFactorial_pos.mpr (by omega : 22 ≤ 262144)
  have hcard_emb_raw := coset4_emb_card_le (fun c : Fin 22 → Fin 65536 =>
    MvPolynomial.eval (fun i => f (c i)) P = 0)
  have hcard_emb : (Finset.univ.filter (fun q : Fin 22 ↪ Fin (4 * 65536) =>
      MvPolynomial.eval (fun i => f (coset4Tuple q i)) P = 0)).card ≤
      4 ^ 22 * (Finset.univ.filter (fun c : Fin 22 → Fin 65536 =>
        MvPolynomial.eval (fun i => f (c i)) P = 0)).card := by
    rw [card_filter_dec_irrel Finset.univ (fun q : Fin 22 ↪ Fin (4 * 65536) =>
          MvPolynomial.eval (fun i => f (coset4Tuple q i)) P = 0) _ _]
    refine hcard_emb_raw.trans (Nat.mul_le_mul_left (4 ^ 22) ?_)
    rw [card_filter_dec_irrel Finset.univ (fun c : Fin 22 → Fin 65536 =>
          MvPolynomial.eval (fun i => f (c i)) P = 0) _ _]
  have hnum_le : ((Finset.univ.filter (fun q : Fin 22 ↪ Fin (4 * 65536) =>
      MvPolynomial.eval (fun i => f (coset4Tuple q i)) P = 0)).card : NNRat) ≤
      ((d : NNRat) / 65536) * ((262144 : NNRat) ^ 22) := by
    calc ((Finset.univ.filter (fun q : Fin 22 ↪ Fin (4 * 65536) =>
          MvPolynomial.eval (fun i => f (coset4Tuple q i)) P = 0)).card : NNRat)
        ≤ (4 : NNRat) ^ 22 * ((Finset.univ.filter (fun c : Fin 22 → Fin 65536 =>
          MvPolynomial.eval (fun i => f (c i)) P = 0)).card : NNRat) := by
          exact_mod_cast hcard_emb
      _ ≤ (4 : NNRat) ^ 22 * (((d : NNRat) / 65536) * ((65536 : NNRat) ^ 22)) :=
          mul_le_mul_of_nonneg_left hE_bound (by positivity)
      _ = ((d : NNRat) / 65536) * ((262144 : NNRat) ^ 22) := by
          have h4 : (4 : NNRat) ^ 22 * (65536 : NNRat) ^ 22 = (262144 : NNRat) ^ 22 := by
            rw [← mul_pow]; norm_num
          rw [mul_left_comm, h4]
  have hstep : ((Finset.univ.filter (fun q : Fin 22 ↪ Fin (4 * 65536) =>
      MvPolynomial.eval (fun i => f (coset4Tuple q i)) P = 0)).card : NNRat) /
      (Nat.descFactorial 262144 22 : NNRat) ≤
      (((d : NNRat) / 65536) * ((262144 : NNRat) ^ 22)) / (Nat.descFactorial 262144 22 : NNRat) :=
    div_le_div_of_nonneg_right hnum_le (le_of_lt hdesc_pos)
  refine hstep.trans ?_
  rw [mul_div_assoc, mul_comm ((1001 : NNRat) / 1000)]
  exact mul_le_mul_of_nonneg_left emb_prod_ratio_262144_22 (by positivity)

/-- Exact failure fraction of `V1` over `AttemptChallenge`: at most `(1001/1000) * (577/65536)`. -/
theorem g4a_v1_real_failFrac_le :
    failFrac (fun x : AttemptChallenge =>
      (g4aV1Mat (fun q => cosetNode (coset4Tuple x.queries q))).det = 0) ≤
      ((1001 : NNRat) / 1000) * ((577 : NNRat) / 65536) := by
  rw [failFrac_of_queries (fun q => (g4aV1Mat (fun i => cosetNode (coset4Tuple q i))).det = 0)]
  rw [failFrac_congr _ (fun q : Fin 22 ↪ Fin (4 * 65536) =>
    MvPolynomial.eval (fun i => cosetNode (coset4Tuple q i)) g4aV1Poly.det = 0) fun q => by
      rw [← map_det_eq (MvPolynomial.eval (fun i => cosetNode (coset4Tuple q i))) g4aV1Poly,
          g4aV1Poly_eval]]
  exact (failFrac_dec_irrel _ _ _).trans_le
    (failFrac_coset4_sz_le cosetNode cosetNode_injective g4aV1Poly.det 577
      g4aV1Poly_det_deg g4aV1Poly_det_ne_zero)

/-! ## 7. Closing `B0` (`≤ 4 / P^4 + (1001/1000) * (763/65536 + 2043/P^4)`) -/

abbrev ChalPoly := MvPolynomial (Fin 12) QM31

def aVar (i : Fin 10) : ChalPoly := MvPolynomial.X ⟨i.val, by omega⟩
def t0Var : ChalPoly := MvPolynomial.X ⟨10, by omega⟩
def t1Var : ChalPoly := MvPolynomial.X ⟨11, by omega⟩

def succCarryPoly : ℕ → ChalPoly
  | 0 => 1
  | k + 1 => (if h : k < 10 then aVar ⟨9 - k, by omega⟩ else 0) * succCarryPoly k

def succPointPoly (c : Fin 10) : ChalPoly :=
  let carry := succCarryPoly (9 - c.val)
  aVar c + carry - (aVar c * carry + aVar c * carry)

def xor12PointPoly (c : Fin 10) : ChalPoly :=
  if c.val = 7 ∨ c.val = 6 then 1 - aVar c else aVar c

def eqPoly (r : ℕ) (pts : Fin 10 → ChalPoly) : ChalPoly :=
  ∏ i : Fin 10, if r.testBit (9 - i.val) then pts i else 1 - pts i

def extraPoly (d : ℕ) : ChalPoly :=
  if d < 28 then aVar ⟨8, by omega⟩ ^ d
  else if d < 56 then aVar ⟨9, by omega⟩ ^ (d - 28)
  else 0

def linePolyUni {R : Type*} [CommRing R] : ℕ → Polynomial R
  | n =>
    if hn : n = 0 then 1
    else
      have : n / 2 < n := Nat.div_lt_self (Nat.pos_of_ne_zero hn) (by decide)
      (if n % 2 = 0 then 1 else Polynomial.X) *
        (linePolyUni (n / 2)).comp (Polynomial.C (2 : R) * Polynomial.X ^ 2 - 1)

def clearedLinePoly (k D : ℕ) (t : ChalPoly) : ChalPoly :=
  let f : Polynomial QM31 := linePolyUni (R := QM31) k - 1
  let num : ChalPoly := 1 - 6 * t ^ 2 + t ^ 4
  let den : ChalPoly := (1 + t ^ 2) ^ 2
  ∑ i ∈ Finset.range (D + 1), MvPolynomial.C (f.coeff i) * num ^ i * den ^ (D - i)

theorem succCarryPoly_deg : ∀ k : ℕ, (succCarryPoly k).totalDegree ≤ k
  | 0 => by simp [succCarryPoly]
  | k + 1 => by
    rw [succCarryPoly]
    refine (MvPolynomial.totalDegree_mul _ _).trans ?_
    have h1 : (if h : k < 10 then aVar ⟨9 - k, by omega⟩ else 0).totalDegree ≤ 1 := by
      split_ifs
      · unfold aVar; rw [MvPolynomial.totalDegree_X]
      · simp
    have ih := succCarryPoly_deg k
    omega

theorem succPointPoly_deg (c : Fin 10) : (succPointPoly c).totalDegree ≤ 10 - c.val := by
  unfold succPointPoly
  have hc := succCarryPoly_deg (9 - c.val)
  have ha : (aVar c).totalDegree ≤ 1 := by unfold aVar; rw [MvPolynomial.totalDegree_X]
  have hmul : (aVar c * succCarryPoly (9 - c.val)).totalDegree ≤ 10 - c.val := by
    refine (MvPolynomial.totalDegree_mul _ _).trans ?_; omega
  have hadd : (aVar c + succCarryPoly (9 - c.val)).totalDegree ≤ 10 - c.val := by
    refine (MvPolynomial.totalDegree_add _ _).trans (max_le ?_ ?_) <;> omega
  have h2 : (aVar c * succCarryPoly (9 - c.val) + aVar c * succCarryPoly (9 - c.val)).totalDegree ≤ 10 - c.val :=
    (MvPolynomial.totalDegree_add _ _).trans (max_le hmul hmul)
  rw [sub_eq_add_neg]
  refine (MvPolynomial.totalDegree_add _ _).trans (max_le hadd ?_)
  have hneg : (-(aVar c * succCarryPoly (9 - c.val) + aVar c * succCarryPoly (9 - c.val))).totalDegree ≤
      (aVar c * succCarryPoly (9 - c.val) + aVar c * succCarryPoly (9 - c.val)).totalDegree := by
    rw [show -(aVar c * succCarryPoly (9 - c.val) + aVar c * succCarryPoly (9 - c.val)) =
      (-1 : ℤ) • (aVar c * succCarryPoly (9 - c.val) + aVar c * succCarryPoly (9 - c.val)) by simp]
    exact MvPolynomial.totalDegree_smul_le _ _
  exact hneg.trans h2

theorem eqPoly_deg (r : ℕ) (pts : Fin 10 → ChalPoly) (d : Fin 10 → ℕ)
    (hd : ∀ i, (pts i).totalDegree ≤ d i) :
    (eqPoly r pts).totalDegree ≤ ∑ i : Fin 10, d i := by
  unfold eqPoly
  refine totalDegree_finset_prod_le' _ _ d fun i _ => ?_
  split_ifs
  · exact hd i
  · rw [sub_eq_add_neg]
    refine (MvPolynomial.totalDegree_add _ _).trans (max_le (by simp) ?_)
    have hneg : (-pts i).totalDegree ≤ (pts i).totalDegree := by
      rw [show -pts i = (-1 : ℤ) • pts i by simp]; exact MvPolynomial.totalDegree_smul_le _ _
    exact hneg.trans (hd i)

theorem clearedLinePoly_deg (k D : ℕ) (t : ChalPoly) (ht : t.totalDegree ≤ 1) :
    (clearedLinePoly k D t).totalDegree ≤ 4 * D := by
  unfold clearedLinePoly
  refine totalDegree_finset_sum_le' _ _ (4 * D) fun i hi => ?_
  have hi_le : i ≤ D := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
  have ht2 : (t ^ 2).totalDegree ≤ 2 := (MvPolynomial.totalDegree_pow t 2).trans (by omega)
  have ht4 : (t ^ 4).totalDegree ≤ 4 := (MvPolynomial.totalDegree_pow t 4).trans (by omega)
  have h10 : (1 : ChalPoly).totalDegree = 0 := MvPolynomial.totalDegree_one
  have hnum : (1 - 6 * t ^ 2 + t ^ 4).totalDegree ≤ 4 := by
    refine (MvPolynomial.totalDegree_add _ _).trans (max_le ?_ ht4)
    rw [sub_eq_add_neg]
    refine (MvPolynomial.totalDegree_add _ _).trans (max_le (by rw [h10]; omega) ?_)
    have h6 : (-(6 * t ^ 2)).totalDegree ≤ (6 * t ^ 2).totalDegree := by
      rw [show -(6 * t ^ 2) = (-1 : ℤ) • (6 * t ^ 2) by simp]; exact MvPolynomial.totalDegree_smul_le _ _
    refine h6.trans ((MvPolynomial.totalDegree_mul _ _).trans ?_)
    have h6c : (6 : ChalPoly).totalDegree = 0 := by
      rw [show (6 : ChalPoly) = C 6 from (map_ofNat C 6).symm]; exact MvPolynomial.totalDegree_C _
    omega
  have hden : ((1 + t ^ 2) ^ 2).totalDegree ≤ 4 := by
    have h1 : (1 + t ^ 2).totalDegree ≤ 2 :=
      (MvPolynomial.totalDegree_add _ _).trans (max_le (by rw [h10]; omega) ht2)
    exact (MvPolynomial.totalDegree_pow _ 2).trans (by omega)
  refine (MvPolynomial.totalDegree_mul _ _).trans ?_
  have hleft : (C ((linePolyUni (R := QM31) k - 1).coeff i) * (1 - 6 * t ^ 2 + t ^ 4) ^ i).totalDegree ≤ 4 * i := by
    refine (MvPolynomial.totalDegree_mul _ _).trans ?_
    rw [MvPolynomial.totalDegree_C, zero_add]
    have hpow := (MvPolynomial.totalDegree_pow _ i).trans (Nat.mul_le_mul_left i hnum)
    omega
  have hright : (((1 + t ^ 2) ^ 2) ^ (D - i)).totalDegree ≤ 4 * (D - i) := by
    have hpow := (MvPolynomial.totalDegree_pow _ (D - i)).trans (Nat.mul_le_mul_left (D - i) hden)
    omega
  omega

private theorem linePolyUni_natDegree_le {R : Type*} [CommRing R] :
    ∀ n : ℕ, (linePolyUni (R := R) n).natDegree ≤ n := by
  intro n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    conv_lhs => rw [linePolyUni]
    by_cases hn : n = 0
    · simp [hn]
    · rw [dite_eq_right hn]
      have hcomp_deg : (Polynomial.C (2 : R) * Polynomial.X ^ 2 - 1).natDegree ≤ 2 := by
        refine (Polynomial.natDegree_sub_le _ _).trans (max_le ?_ (by simp))
        refine (Polynomial.natDegree_mul_le).trans ?_
        have h1 : (Polynomial.C (2 : R)).natDegree ≤ 0 := by simp
        have h2 : (Polynomial.X ^ 2 : Polynomial R).natDegree ≤ 2 := Polynomial.natDegree_X_pow_le 2
        omega
      have hrec := ih (n / 2) (Nat.div_lt_self (Nat.pos_of_ne_zero hn) (by decide))
      have hcomp := (Polynomial.natDegree_comp_le (p := linePolyUni (R := R) (n / 2))
        (q := Polynomial.C (2 : R) * Polynomial.X ^ 2 - 1)).trans (Nat.mul_le_mul hrec hcomp_deg)
      refine (Polynomial.natDegree_mul_le).trans ?_
      have hodd : (if n % 2 = 0 then (1 : Polynomial R) else Polynomial.X).natDegree ≤ n % 2 := by
        split_ifs with hm
        · simp
        · exact (Polynomial.natDegree_X_le).trans (by omega)
      omega

private theorem cleared_poly_sum_ring {R : Type*} [CommRing R] (k D : ℕ) (hk : k ≤ D) (tv xv : R)
    (hxv : xv * (1 + tv ^ 2) = 1 - tv ^ 2) :
    ∑ i ∈ Finset.range (D + 1),
      (linePolyUni (R := R) k - 1).coeff i *
        (1 - 6 * tv ^ 2 + tv ^ 4) ^ i * ((1 + tv ^ 2) ^ 2) ^ (D - i) =
      (1 + tv ^ 2) ^ (2 * D) * ((linePolyUni (R := R) k).eval (2 * xv * xv - 1) - 1) := by
  set f : Polynomial R := linePolyUni k - 1
  have hdeg : f.natDegree ≤ D :=
    (Polynomial.natDegree_sub_le _ _).trans
      (max_le ((linePolyUni_natDegree_le k).trans hk) (by simp))
  set uv : R := 2 * xv * xv - 1
  have huv : uv * (1 + tv ^ 2) ^ 2 = 1 - 6 * tv ^ 2 + tv ^ 4 := by
    calc (2 * xv * xv - 1) * (1 + tv ^ 2) ^ 2
        = 2 * (xv * (1 + tv ^ 2)) * (xv * (1 + tv ^ 2)) - (1 + tv ^ 2) ^ 2 := by ring
      _ = 2 * (1 - tv ^ 2) * (1 - tv ^ 2) - (1 + tv ^ 2) ^ 2 := by rw [hxv]
      _ = 1 - 6 * tv ^ 2 + tv ^ 4 := by ring
  have hf_eval : f.eval uv = (linePolyUni (R := R) k).eval uv - 1 := by
    simp [f]
  rw [← hf_eval, Polynomial.eval_eq_sum_range' (Nat.lt_succ_of_le hdeg), Finset.mul_sum]
  refine Finset.sum_congr rfl fun i hi => ?_
  have hi_le : i ≤ D := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
  have hpow : ((1 + tv ^ 2) ^ 2) ^ D = (1 + tv ^ 2) ^ (2 * D) := by rw [← pow_mul]
  have hsplit : D = i + (D - i) := (Nat.add_sub_of_le hi_le).symm
  have hpow_split : (1 + tv ^ 2) ^ (2 * D) =
      ((1 + tv ^ 2) ^ 2) ^ i * ((1 + tv ^ 2) ^ 2) ^ (D - i) := by
    rw [← hpow, ← pow_add, ← hsplit]
  rw [← huv, mul_pow, hpow_split]
  ring

private theorem linePolyUni_eval_qm31 :
    ∀ (n : ℕ) (u : QM31), (linePolyUni (R := QM31) n).eval u = PTOP.ProtocolRecords.lineBasis n u := by
  intro n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    intro u
    conv_lhs => rw [linePolyUni]
    conv_rhs => rw [PTOP.ProtocolRecords.lineBasis]
    by_cases hn : n = 0
    · simp [hn]
    · rw [dite_eq_right hn, ite_eq_right hn, Polynomial.eval_mul, Polynomial.eval_comp]
      have harg : (Polynomial.C (2 : QM31) * Polynomial.X ^ 2 - 1).eval u = 2 * u * u - 1 := by
        simp only [Polynomial.eval_sub, Polynomial.eval_mul, Polynomial.eval_C,
          Polynomial.eval_pow, Polynomial.eval_X, Polynomial.eval_one]
        ring
      rw [harg, ih (n / 2) (Nat.div_lt_self (Nat.pos_of_ne_zero hn) (by decide))]
      by_cases hm : n % 2 = 0 <;> simp [hm]

theorem clearedLinePoly_eval (k D : ℕ) (hk : k ≤ D) (t : ChalPoly) (y : Fin 12 → QM31)
    (htne : 1 + MvPolynomial.eval y t ^ 2 ≠ 0) :
    MvPolynomial.eval y (clearedLinePoly k D t) =
      (1 + MvPolynomial.eval y t ^ 2) ^ (2 * D) *
        (PTOP.ProtocolRecords.lineBasis k
          (2 * ((1 - MvPolynomial.eval y t ^ 2) / (1 + MvPolynomial.eval y t ^ 2)) *
               ((1 - MvPolynomial.eval y t ^ 2) / (1 + MvPolynomial.eval y t ^ 2)) - 1) - 1) := by
  unfold clearedLinePoly
  simp only [map_sum, map_mul, map_pow, map_add, map_sub, map_one, map_ofNat, MvPolynomial.eval_C]
  rw [cleared_poly_sum_ring k D hk (MvPolynomial.eval y t)
    ((1 - MvPolynomial.eval y t ^ 2) / (1 + MvPolynomial.eval y t ^ 2)) (div_mul_cancel₀ _ htne),
    linePolyUni_eval_qm31]

def g4aB0Poly : Matrix (Fin 28) (Fin 28) (MvPolynomial (Fin 22) ChalPoly) :=
  Matrix.of fun i j =>
    let m := g4aS0M.getD j.val 0
    let r := g4aS0Row.getD j.val 0
    if i.val = 0 then MvPolynomial.C (eqPoly r aVar - eqPoly 0 aVar)
    else if i.val = 1 then MvPolynomial.C (eqPoly r succPointPoly - eqPoly 0 succPointPoly)
    else if i.val = 2 then MvPolynomial.C (eqPoly r xor12PointPoly - eqPoly 0 xor12PointPoly)
    else if i.val = 3 then MvPolynomial.C (extraPoly (16 * m) - extraPoly 0)
    else if i.val = 4 then MvPolynomial.C (clearedLinePoly (4 * m) 244 t0Var)
    else if i.val = 5 then MvPolynomial.C (clearedLinePoly (4 * m) 244 t1Var)
    else linePolyMv m (MvPolynomial.X ⟨i.val - 6, by omega⟩) - 1

def chalVecOf (x : AttemptChallenge) : Fin 12 → QM31 :=
  fun k => if h : k.val < 10 then x.alpha ⟨k.val, h⟩
           else if k.val = 10 then x.t0 else x.t1

theorem g4aB0Poly_totalDegree : g4aB0Poly.det.totalDegree ≤ 763 := by
  let rowActive : Fin 28 → Bool := fun i => decide (6 ≤ i.val)
  let colDeg : Fin 28 → ℕ := fun j => g4aS0M.getD j.val 0
  let B : Finset (Fin 28) := Finset.univ.filter (fun j : Fin 28 => j.val < 6)
  have hact : (Finset.univ.filter (fun i : Fin 28 => rowActive i = true)).card = 28 - B.card := by decide
  have hlo : ∀ j ∈ B, colDeg j ≤ 9 := by decide
  have hhi : ∀ j ∉ B, 9 ≤ colDeg j := by decide
  have hsum : (∑ j ∈ Bᶜ, colDeg j) = 763 := by decide
  rw [← hsum]
  refine det_totalDegree_le_topK g4aB0Poly rowActive colDeg B 9 hact hlo hhi ?_ ?_
  · intro i j hi
    have hlt : i.val < 6 := by simp [rowActive] at hi; omega
    have hcases : i.val = 0 ∨ i.val = 1 ∨ i.val = 2 ∨ i.val = 3 ∨ i.val = 4 ∨ i.val = 5 := by omega
    simp only [g4aB0Poly, Matrix.of_apply]
    rcases hcases with h | h | h | h | h | h
    · simp only [h, ↓reduceIte]; exact MvPolynomial.totalDegree_C _
    · simp only [h, show (1 : ℕ) ≠ 0 by decide, ↓reduceIte]; exact MvPolynomial.totalDegree_C _
    · simp only [h, show (2 : ℕ) ≠ 0 by decide, show (2 : ℕ) ≠ 1 by decide, ↓reduceIte]; exact MvPolynomial.totalDegree_C _
    · simp only [h, show (3 : ℕ) ≠ 0 by decide, show (3 : ℕ) ≠ 1 by decide, show (3 : ℕ) ≠ 2 by decide, ↓reduceIte]; exact MvPolynomial.totalDegree_C _
    · simp only [h, show (4 : ℕ) ≠ 0 by decide, show (4 : ℕ) ≠ 1 by decide, show (4 : ℕ) ≠ 2 by decide, show (4 : ℕ) ≠ 3 by decide, ↓reduceIte]; exact MvPolynomial.totalDegree_C _
    · simp only [h, show (5 : ℕ) ≠ 0 by decide, show (5 : ℕ) ≠ 1 by decide, show (5 : ℕ) ≠ 2 by decide, show (5 : ℕ) ≠ 3 by decide, show (5 : ℕ) ≠ 4 by decide, ↓reduceIte]; exact MvPolynomial.totalDegree_C _
  · intro i j hi
    have hge : 6 ≤ i.val := by simpa [rowActive] using hi
    have hne0 : i.val ≠ 0 := by omega
    have hne1 : i.val ≠ 1 := by omega
    have hne2 : i.val ≠ 2 := by omega
    have hne3 : i.val ≠ 3 := by omega
    have hne4 : i.val ≠ 4 := by omega
    have hne5 : i.val ≠ 5 := by omega
    simp only [g4aB0Poly, Matrix.of_apply, hne0, hne1, hne2, hne3, hne4, hne5, ↓reduceIte]
    rw [sub_eq_add_neg]
    refine (MvPolynomial.totalDegree_add _ _).trans (max_le ?_ ?_)
    · have hx : (MvPolynomial.X ⟨i.val - 6, by omega⟩ : MvPolynomial (Fin 22) ChalPoly).totalDegree ≤ 1 := by
        rw [MvPolynomial.totalDegree_X]
      exact (linePolyMv_totalDegree _ _).trans (by simpa [colDeg] using Nat.mul_le_mul_left _ hx)
    · have : (-1 : MvPolynomial (Fin 22) ChalPoly) = C (-1) := by simp
      rw [this, MvPolynomial.totalDegree_C]; exact Nat.zero_le _

theorem g4aB0Poly_coeffDeg : coeffDeg g4aB0Poly.det ≤ 2043 := by
  let rowDeg : Fin 28 → ℕ := fun i =>
    if i.val = 0 then 10
    else if i.val = 1 then 55
    else if i.val = 2 then 10
    else if i.val = 3 then 16
    else if i.val = 4 then 976
    else if i.val = 5 then 976
    else 0
  have hsum : (∑ i : Fin 28, rowDeg i) = 2043 := by decide
  rw [← hsum]
  refine det_coeffDeg_le_rows g4aB0Poly rowDeg fun i j => ?_
  have hsub_deg : ∀ (p q : ChalPoly) (d : ℕ), p.totalDegree ≤ d → q.totalDegree ≤ d →
      (p - q).totalDegree ≤ d := fun p q d hp hq => by
    rw [sub_eq_add_neg]
    refine (MvPolynomial.totalDegree_add _ _).trans (max_le hp ?_)
    have hn : (-q).totalDegree ≤ q.totalDegree := by
      rw [show -q = (-1 : ℤ) • q by simp]; exact MvPolynomial.totalDegree_smul_le _ _
    exact hn.trans hq
  by_cases h0 : i.val = 0
  · simp only [g4aB0Poly, Matrix.of_apply, rowDeg, h0, ↓reduceIte]
    refine (coeffDeg_C _).trans (hsub_deg _ _ 10 ?_ ?_)
    · exact (eqPoly_deg _ aVar (fun _ => 1) (fun k => by unfold aVar; rw [MvPolynomial.totalDegree_X])).trans (by decide)
    · exact (eqPoly_deg _ aVar (fun _ => 1) (fun k => by unfold aVar; rw [MvPolynomial.totalDegree_X])).trans (by decide)
  · by_cases h1 : i.val = 1
    · simp only [g4aB0Poly, Matrix.of_apply, rowDeg, h0, h1, ↓reduceIte]
      refine (coeffDeg_C _).trans (hsub_deg _ _ 55 ?_ ?_)
      · exact (eqPoly_deg _ succPointPoly (fun c => 10 - c.val) succPointPoly_deg).trans (by decide)
      · exact (eqPoly_deg _ succPointPoly (fun c => 10 - c.val) succPointPoly_deg).trans (by decide)
    · by_cases h2 : i.val = 2
      · simp only [g4aB0Poly, Matrix.of_apply, rowDeg, h0, h1, h2, ↓reduceIte]
        have hxor : ∀ c : Fin 10, (xor12PointPoly c).totalDegree ≤ 1 := fun c => by
          unfold xor12PointPoly; split_ifs
          · exact hsub_deg 1 (aVar c) 1 (by simp) (by unfold aVar; rw [MvPolynomial.totalDegree_X])
          · unfold aVar; rw [MvPolynomial.totalDegree_X]
        refine (coeffDeg_C _).trans (hsub_deg _ _ 10 ?_ ?_)
        · exact (eqPoly_deg _ xor12PointPoly (fun _ => 1) hxor).trans (by decide)
        · exact (eqPoly_deg _ xor12PointPoly (fun _ => 1) hxor).trans (by decide)
      · by_cases h3 : i.val = 3
        · simp only [g4aB0Poly, Matrix.of_apply, rowDeg, h0, h1, h2, h3, ↓reduceIte]
          refine (coeffDeg_C _).trans (hsub_deg _ _ 16 ?_ ?_)
          · have hm_cases : g4aS0M.getD j.val 0 = 1 ∨ 4 ≤ g4aS0M.getD j.val 0 := by
              fin_cases j <;> decide
            rcases hm_cases with hm1 | hm4
            · rw [hm1]; unfold extraPoly; simp only [show 16 * 1 < 28 by omega, ↓reduceIte]
              have hx : (aVar ⟨8, by omega⟩).totalDegree ≤ 1 := by unfold aVar; rw [MvPolynomial.totalDegree_X]
              exact (MvPolynomial.totalDegree_pow _ 16).trans (by omega)
            · unfold extraPoly
              rw [ite_eq_right (by omega), ite_eq_right (by omega), MvPolynomial.totalDegree_zero]
              exact Nat.zero_le _
          · unfold extraPoly; simp
        · by_cases h4 : i.val = 4
          · simp only [g4aB0Poly, Matrix.of_apply, rowDeg, h0, h1, h2, h3, h4, ↓reduceIte]
            refine (coeffDeg_C _).trans ?_
            have ht0 : t0Var.totalDegree ≤ 1 := by unfold t0Var; rw [MvPolynomial.totalDegree_X]
            exact clearedLinePoly_deg _ 244 t0Var ht0
          · by_cases h5 : i.val = 5
            · simp only [g4aB0Poly, Matrix.of_apply, rowDeg, h0, h1, h2, h3, h4, h5, ↓reduceIte]
              refine (coeffDeg_C _).trans ?_
              have ht1 : t1Var.totalDegree ≤ 1 := by unfold t1Var; rw [MvPolynomial.totalDegree_X]
              exact clearedLinePoly_deg _ 244 t1Var ht1
            · simp only [g4aB0Poly, Matrix.of_apply, rowDeg, h0, h1, h2, h3, h4, h5, ↓reduceIte]
              refine (coeffDeg_sub _ _).trans (max_le ?_ ?_)
              · rw [linePolyMv_coeffDeg_zero _ _ (coeffDeg_X _)]
              · have : (1 : MvPolynomial (Fin 22) ChalPoly) = C 1 := rfl
                rw [this]; exact (coeffDeg_C 1).trans (by simp)

/-! ### Evaluation of `g4aB0Poly` at `AttemptChallenge` and at the concrete M31 witness -/

theorem succCarryPoly_eval (y : Fin 12 → QM31) : ∀ k : ℕ,
    MvPolynomial.eval y (succCarryPoly k) =
      R0P.SemSource.succCarry (fun i : Fin 10 => y ⟨i.val, by omega⟩) k
  | 0 => by simp [succCarryPoly, R0P.SemSource.succCarry]
  | k + 1 => by
    rw [succCarryPoly, R0P.SemSource.succCarry, map_mul, succCarryPoly_eval y k]
    split_ifs <;> simp [aVar]

theorem succPointPoly_eval (y : Fin 12 → QM31) (c : Fin 10) :
    MvPolynomial.eval y (succPointPoly c) =
      R0P.SemSource.successorPoint (fun i : Fin 10 => y ⟨i.val, by omega⟩) c := by
  simp [succPointPoly, R0P.SemSource.successorPoint, succCarryPoly_eval, aVar]

theorem xor12PointPoly_eval (y : Fin 12 → QM31) (c : Fin 10) :
    MvPolynomial.eval y (xor12PointPoly c) =
      R0P.SemSource.xor12Point (fun i : Fin 10 => y ⟨i.val, by omega⟩) c := by
  unfold xor12PointPoly R0P.SemSource.xor12Point
  split_ifs <;> simp [aVar]

theorem eqPoly_eval_mle (r : Fin 1024) (pts : Fin 10 → ChalPoly) (y : Fin 12 → QM31) :
    MvPolynomial.eval y (eqPoly r.val pts) =
      PTOP.EarlyRows.mle (Pi.single (physicalRow r) (1 : QM31))
        (List.ofFn (fun i : Fin 10 => MvPolynomial.eval y (pts i))) := by
  unfold eqPoly PTOP.EarlyRows.mle
  rw [Finset.sum_eq_single (physicalRow r)]
  · rw [Pi.single_eq_same, mul_one, map_prod]
    refine Finset.prod_congr rfl fun i _ => ?_
    have hget : (List.ofFn (fun k : Fin 10 => MvPolynomial.eval y (pts k))).getD i.val 0 =
        MvPolynomial.eval y (pts i) := by
      rw [List.getD_eq_getElem?_getD, List.getElem?_ofFn]; simp
    have hbit : physicalRow r i = r.val.testBit (9 - i.val) := rfl
    rw [hget, hbit]
    cases r.val.testBit (9 - i.val) <;> simp
  · intro b _ hne
    rw [Pi.single_eq_of_ne hne, mul_zero]
  · intro hm; exact absurd (Finset.mem_univ _) hm

theorem linePolyMv_map_eval {σ : Type*} (y : Fin 12 → QM31) :
    ∀ (n : ℕ) (p : MvPolynomial σ ChalPoly),
      MvPolynomial.map (MvPolynomial.eval y) (linePolyMv n p) =
        linePolyMv n (MvPolynomial.map (MvPolynomial.eval y) p) := by
  intro n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    intro p
    conv_lhs => rw [linePolyMv]
    conv_rhs => rw [linePolyMv]
    by_cases hn : n = 0
    · simp [hn]
    · simp only [hn, ↓reduceDIte, map_mul]
      rw [ih (n / 2) (Nat.div_lt_self (Nat.pos_of_ne_zero hn) (by decide))]
      simp only [map_sub, map_mul, map_ofNat, map_one]
      by_cases hm' : n % 2 = 0 <;> simp [hm']

theorem evalTwo_C {σ : Type*} (v : σ → QM31) (y : Fin 12 → QM31) (p : ChalPoly) :
    evalTwo v y (MvPolynomial.C p) = MvPolynomial.eval y p := by
  unfold evalTwo
  rw [MvPolynomial.map_C, MvPolynomial.eval_C]

private theorem pi_single_decEq_irrel {α β : Type*} [Zero β] (d₁ d₂ : DecidableEq α) (a : α) (b : β) :
    @Pi.single α (fun _ => β) _ d₁ a b = @Pi.single α (fun _ => β) _ d₂ a b := by
  funext x
  simp only [Pi.single_apply]
  by_cases h : x = a <;> simp [h]

private theorem mleL_apply {n : ℕ} (x : List QM31) (v : (Fin n → Bool) → QM31) :
    PTOP.EarlyRows.mleL x v = PTOP.EarlyRows.mle v x := rfl

private theorem claimPoints_0 (s : Fin 2 → List QM31 → List QM31) (x : List QM31) :
    PTOP.EarlyRows.claimPoints s x 0 = x := rfl

private theorem claimPoints_1 (s : Fin 2 → List QM31 → List QM31) (x : List QM31) :
    PTOP.EarlyRows.claimPoints s x 1 = s 0 x := rfl

private theorem claimPoints_2 (s : Fin 2 → List QM31 → List QM31) (x : List QM31) :
    PTOP.EarlyRows.claimPoints s x 2 = s 1 x := rfl

private theorem circleL_comp_apply {n r : ℕ} (order : _root_.Equiv (Fin (4 * r)) (Fin n → Bool))
    (x y : QM31) (v : (Fin n → Bool) → QM31) :
    ((PTOP.LateRows.circleL x y).comp (PTOP.LateRows.coefficient order).toLinearMap) v =
      PTOP.ProtocolRecords.circleEval (PTOP.LateRows.coefficient order v) x y := rfl

private theorem rawWeight_row1 {Ch : Type} (c : PTOP.GuardModel.Public Ch) (row : Fin 1024) :
    rawWeight c ⟨1, by omega⟩ row =
      PTOP.EarlyRows.mle (Pi.single (physicalRow row) 1) (List.ofFn c.alpha) := by
  unfold rawWeight weightAt PTOP.LateRows.functionals
  rw [show (⟨1, by omega⟩ : Fin 7) = Fin.succ 0 from rfl, Matrix.cons_val_succ, Matrix.cons_val_zero,
      mleL_apply, claimPoints_0]

private theorem rawWeight_row2 {Ch : Type} (c : PTOP.GuardModel.Public Ch) (row : Fin 1024) :
    rawWeight c ⟨2, by omega⟩ row =
      PTOP.EarlyRows.mle (Pi.single (physicalRow row) 1) (c.shift 0 (List.ofFn c.alpha)) := by
  unfold rawWeight weightAt PTOP.LateRows.functionals
  rw [show (⟨2, by omega⟩ : Fin 7) = Fin.succ (Fin.succ 0) from rfl,
      Matrix.cons_val_succ, Matrix.cons_val_succ, Matrix.cons_val_zero,
      mleL_apply, claimPoints_1]

private theorem rawWeight_row3 {Ch : Type} (c : PTOP.GuardModel.Public Ch) (row : Fin 1024) :
    rawWeight c ⟨3, by omega⟩ row =
      PTOP.EarlyRows.mle (Pi.single (physicalRow row) 1) (c.shift 1 (List.ofFn c.alpha)) := by
  unfold rawWeight weightAt PTOP.LateRows.functionals
  rw [show (⟨3, by omega⟩ : Fin 7) = Fin.succ (Fin.succ (Fin.succ 0)) from rfl,
      Matrix.cons_val_succ, Matrix.cons_val_succ, Matrix.cons_val_succ, Matrix.cons_val_zero,
      mleL_apply, claimPoints_2]

private theorem rawWeight_row4 {Ch : Type} (c : PTOP.GuardModel.Public Ch) (row : Fin 1024) :
    rawWeight c ⟨4, by omega⟩ row =
      PTOP.EarlyRows.extraL (PTOP.LateRows.extraCoefficients c.order c.first)
        ((List.ofFn c.alpha).getD 8 0) ((List.ofFn c.alpha).getD 9 0)
        (Pi.single (physicalRow row) 1) := by
  unfold rawWeight weightAt PTOP.LateRows.functionals
  rw [show (⟨4, by omega⟩ : Fin 7) = Fin.succ (Fin.succ (Fin.succ (Fin.succ 0))) from rfl,
      Matrix.cons_val_succ, Matrix.cons_val_succ, Matrix.cons_val_succ,
      Matrix.cons_val_succ, Matrix.cons_val_zero]

private theorem rawWeight_row5 {Ch : Type} (c : PTOP.GuardModel.Public Ch) (row : Fin 1024) :
    rawWeight c ⟨5, by omega⟩ row =
      PTOP.ProtocolRecords.circleEval
        (PTOP.LateRows.coefficient c.order (Pi.single (physicalRow row) 1))
        (c.zx 0) (c.zy 0) := by
  unfold rawWeight weightAt PTOP.LateRows.functionals
  rw [show (⟨5, by omega⟩ : Fin 7) = Fin.succ (Fin.succ (Fin.succ (Fin.succ (Fin.succ 0)))) from rfl,
      Matrix.cons_val_succ, Matrix.cons_val_succ, Matrix.cons_val_succ,
      Matrix.cons_val_succ, Matrix.cons_val_succ, Matrix.cons_val_zero, circleL_comp_apply]

private theorem rawWeight_row6 {Ch : Type} (c : PTOP.GuardModel.Public Ch) (row : Fin 1024) :
    rawWeight c ⟨6, by omega⟩ row =
      PTOP.ProtocolRecords.circleEval
        (PTOP.LateRows.coefficient c.order (Pi.single (physicalRow row) 1))
        (c.zx 1) (c.zy 1) := by
  unfold rawWeight weightAt PTOP.LateRows.functionals
  rw [show (⟨6, by omega⟩ : Fin 7) = Fin.succ (Fin.succ (Fin.succ (Fin.succ (Fin.succ (Fin.succ 0))))) from rfl,
      Matrix.cons_val_succ, Matrix.cons_val_succ, Matrix.cons_val_succ,
      Matrix.cons_val_succ, Matrix.cons_val_succ, Matrix.cons_val_succ, Matrix.cons_val_zero,
      circleL_comp_apply]

private theorem extraCoefficients_apply {Ch : Type} (c : PTOP.GuardModel.Public Ch)
    (row : Fin 1024) (idx : Fin 56) :
    PTOP.LateRows.extraCoefficients c.order c.first
      (Pi.single (physicalRow row) (1 : QM31)) idx =
    (Pi.single (physicalRow row) (1 : QM31) : (Fin 10 → Bool) → QM31) (c.order (c.first idx)) := rfl

private theorem issuedOf_alpha_list (fallback : QM31 × QM31) (x : AttemptChallenge) :
    List.ofFn (issuedOf fallback x).alpha = List.ofFn x.alpha :=
  congrArg List.ofFn (funext (issuedOf_alpha fallback x))

private theorem g4aB0_eval_extra_row (fallback : QM31 × QM31) (x : AttemptChallenge)
    (d row : Fin 1024) (htd : tau d.val = row.val) :
    rawWeight (issuedOf fallback x) ⟨4, by omega⟩ row = MvPolynomial.eval (chalVecOf x) (extraPoly d.val) := by
  set yx := chalVecOf x
  rw [rawWeight_row4, issuedOf_alpha_list]
  unfold PTOP.EarlyRows.extraL
  simp only [LinearMap.coe_mk, AddHom.coe_mk]
  have ha8 : (List.ofFn x.alpha).getD 8 0 = x.alpha ⟨8, by omega⟩ := by
    rw [List.getD_eq_getElem?_getD, List.getElem?_ofFn]; simp
  have ha9 : (List.ofFn x.alpha).getD 9 0 = x.alpha ⟨9, by omega⟩ := by
    rw [List.getD_eq_getElem?_getD, List.getElem?_ofFn]; simp
  rw [ha8, ha9]
  have hcoeff56 : ∀ (idx : Fin 56),
      PTOP.LateRows.extraCoefficients (issuedOf fallback x).order (issuedOf fallback x).first
        (Pi.single (physicalRow row) (1 : QM31)) idx =
      if idx.val = d.val then 1 else 0 := by
    intro idx
    rw [extraCoefficients_apply, Pi.single_apply, issuedOf_order]
    have hiff : physicalRow (PTOP.ProtocolRecords.s2Row ((issuedOf fallback x).first idx)) =
        physicalRow row ↔ idx.val = d.val := by
      change PTOP.TracePhysP.physEquiv (PTOP.ProtocolRecords.s2Row ((issuedOf fallback x).first idx)) =
        PTOP.TracePhysP.physEquiv row ↔ idx.val = d.val
      rw [Equiv.apply_eq_iff_eq, Fin.ext_iff, source_tau]
      have hf : ((issuedOf fallback x).first idx).val = idx.val := rfl
      rw [hf, ← htd]
      constructor
      · intro htau_eq
        exact congrArg Fin.val (tau_inj_fin1024 ⟨idx.val, by omega⟩ d htau_eq)
      · intro hv; rw [hv]
    simp only [hiff]
  simp only [hcoeff56]
  unfold extraPoly
  by_cases hd28 : d.val < 28
  · rw [ite_eq_left hd28]
    rw [Finset.sum_eq_single (⟨d.val, hd28⟩ : Fin 28)]
    · simp [aVar, yx, chalVecOf, show (8 : ℕ) < 10 by omega, show ¬ (28 + d.val = d.val) by omega]
    · intro k _ hne
      have h1 : k.val ≠ d.val := fun hv => hne (Fin.ext hv)
      have h2 : 28 + k.val ≠ d.val := by omega
      simp [h1, h2]
    · intro hm; exact absurd (Finset.mem_univ _) hm
  · by_cases hd56 : d.val < 56
    · rw [ite_eq_right hd28, ite_eq_left hd56]
      rw [Finset.sum_eq_single (⟨d.val - 28, by omega⟩ : Fin 28)]
      · simp [aVar, yx, chalVecOf, show (9 : ℕ) < 10 by omega,
          show ¬ (d.val - 28 = d.val) by omega, show 28 + (d.val - 28) = d.val by omega]
      · intro k _ hne
        have h1 : k.val ≠ d.val := by omega
        have h2 : 28 + k.val ≠ d.val := fun hv => hne (Fin.ext (by dsimp; omega))
        simp [h1, h2]
      · intro hm; exact absurd (Finset.mem_univ _) hm
    · rw [ite_eq_right hd28, ite_eq_right hd56, map_zero]
      refine Finset.sum_eq_zero fun k _ => ?_
      have h1 : k.val ≠ d.val := by omega
      have h2 : 28 + k.val ≠ d.val := by omega
      simp [h1, h2]

private theorem g4aB0_eval_circle_row (fallback : QM31 × QM31) (x : AttemptChallenge)
    (p : Fin 2) (d row : Fin 1024) (hd4 : d.val % 4 = 0) (htd : tau d.val = row.val) :
    rawWeight (issuedOf fallback x) ⟨5 + p.val, by omega⟩ row =
      PTOP.ProtocolRecords.lineBasis (d.val / 4)
        (2 * (issuedOf fallback x).zx p * (issuedOf fallback x).zx p - 1) := by
  fin_cases p
  · dsimp only
    rw [rawWeight_row5]
    unfold PTOP.ProtocolRecords.circleEval
    dsimp only
    rw [circleChannels_coeff_single _ (issuedOf_order fallback x) d row htd _ 0,
        circleChannels_coeff_single _ (issuedOf_order fallback x) d row htd _ 1,
        circleChannels_coeff_single _ (issuedOf_order fallback x) d row htd _ 2,
        circleChannels_coeff_single _ (issuedOf_order fallback x) d row htd _ 3]
    simp [hd4]
  · dsimp only
    rw [rawWeight_row6]
    unfold PTOP.ProtocolRecords.circleEval
    dsimp only
    rw [circleChannels_coeff_single _ (issuedOf_order fallback x) d row htd _ 0,
        circleChannels_coeff_single _ (issuedOf_order fallback x) d row htd _ 1,
        circleChannels_coeff_single _ (issuedOf_order fallback x) d row htd _ 2,
        circleChannels_coeff_single _ (issuedOf_order fallback x) d row htd _ 3]
    simp [hd4]

private theorem native_shift0_ofFn (f : Fin 10 → QM31) :
    PTOP.Satisfier.Native.shift 0 (List.ofFn f) =
      List.ofFn (fun k : Fin 10 => R0P.SemSource.successorPoint f k) := by
  unfold PTOP.Satisfier.Native.shift
  rw [ite_eq_left rfl]
  congr 1; funext k; congr 1; funext c
  change (List.ofFn f).getD c.val 0 = f c
  rw [List.getD_eq_getElem?_getD, List.getElem?_ofFn]; simp

private theorem native_shift1_ofFn (f : Fin 10 → QM31) :
    PTOP.Satisfier.Native.shift 1 (List.ofFn f) =
      List.ofFn (fun k : Fin 10 => R0P.SemSource.xor12Point f k) := by
  unfold PTOP.Satisfier.Native.shift
  rw [ite_eq_right (by decide : (1 : Fin 2) ≠ 0)]
  congr 1; funext k; congr 1; funext c
  change (List.ofFn f).getD c.val 0 = f c
  rw [List.getD_eq_getElem?_getD, List.getElem?_ofFn]; simp

private theorem issuedOf_shift0_ofFn (fallback : QM31 × QM31) (x : AttemptChallenge) :
    (issuedOf fallback x).shift 0 (List.ofFn (issuedOf fallback x).alpha) =
      List.ofFn (fun k : Fin 10 => R0P.SemSource.successorPoint x.alpha k) := by
  rw [issuedOf_shift, issuedOf_alpha_list]
  exact native_shift0_ofFn x.alpha

private theorem issuedOf_shift1_ofFn (fallback : QM31 × QM31) (x : AttemptChallenge) :
    (issuedOf fallback x).shift 1 (List.ofFn (issuedOf fallback x).alpha) =
      List.ofFn (fun k : Fin 10 => R0P.SemSource.xor12Point x.alpha k) := by
  rw [issuedOf_shift, issuedOf_alpha_list]
  exact native_shift1_ofFn x.alpha

theorem g4aB0Poly_eval_det (fallback : QM31 × QM31) (x : AttemptChallenge)
    (ht0 : x.t0 * x.t0 + 1 ≠ 0) (ht1 : x.t1 * x.t1 + 1 ≠ 0) :
    evalTwo (fun q => algebraMap M31 QM31 (cosetNode (coset4Tuple x.queries q))) (chalVecOf x) g4aB0Poly.det =
      (1 + x.t0 ^ 2) ^ 488 * (1 + x.t1 ^ 2) ^ 488 * (g4aB0Mat fallback x).det := by
  set vx : Fin 22 → QM31 := fun q => algebraMap M31 QM31 (cosetNode (coset4Tuple x.queries q))
  set yx : Fin 12 → QM31 := chalVecOf x
  set scale : Fin 28 → QM31 := fun i =>
    if i.val = 4 then (1 + x.t0 ^ 2) ^ 488
    else if i.val = 5 then (1 + x.t1 ^ 2) ^ 488
    else 1
  have htau0 : tau (0 : Fin 1024).val = (0 : Fin 1024).val := by decide
  have hmat : g4aB0Poly.map (evalTwo vx yx) = Matrix.of (fun i j => scale i * g4aB0Mat fallback x i j) := by
    apply Matrix.ext; intro i j
    simp only [Matrix.map_apply, Matrix.of_apply]
    have htm := g4aS0_tau_match j
    set r := paddingRows (eC94 (Sum.inl j))
    set m := g4aS0M.getD j.val 0
    have hr_val : g4aS0Row.getD j.val 0 = r.val := htm.2.2
    have hm_le : 4 * m ≤ 244 := by
      have : g4aS0M.getD j.val 0 ≤ 61 := by fin_cases j <;> decide
      omega
    have ha_eq : (fun k : Fin 10 => yx ⟨k.val, by omega⟩) = x.alpha := by
      funext k; simp [yx, chalVecOf, k.isLt]
    have hlist_alpha : List.ofFn x.alpha =
        List.ofFn (fun k : Fin 10 => MvPolynomial.eval yx (aVar k)) := by
      congr 1; funext k; simp [aVar, yx, chalVecOf, k.isLt]
    by_cases h0 : i.val = 0
    · simp only [g4aB0Poly, g4aB0Mat, scale, Matrix.of_apply, h0,
        show (0 : ℕ) ≠ 4 by decide, show (0 : ℕ) ≠ 5 by decide,
        show (0 : ℕ) < 6 by omega, ↓reduceIte, ↓reduceDIte, one_mul, evalTwo_C]
      have heq0 : MvPolynomial.eval yx (eqPoly 0 aVar) =
          PTOP.EarlyRows.mle (Pi.single (physicalRow (0 : Fin 1024)) 1)
            (List.ofFn (fun k : Fin 10 => MvPolynomial.eval yx (aVar k))) := eqPoly_eval_mle 0 aVar yx
      rw [map_sub, hr_val, eqPoly_eval_mle r, heq0, rawWeight_row1, rawWeight_row1,
          issuedOf_alpha_list, hlist_alpha]
    · by_cases h1 : i.val = 1
      · simp only [g4aB0Poly, g4aB0Mat, scale, Matrix.of_apply, h1,
          show (1 : ℕ) ≠ 0 by decide, show (1 : ℕ) ≠ 4 by decide, show (1 : ℕ) ≠ 5 by decide,
          show (1 : ℕ) < 6 by omega, ↓reduceIte, ↓reduceDIte, one_mul, evalTwo_C]
        have heq0 : MvPolynomial.eval yx (eqPoly 0 succPointPoly) =
            PTOP.EarlyRows.mle (Pi.single (physicalRow (0 : Fin 1024)) 1)
              (List.ofFn (fun k : Fin 10 => MvPolynomial.eval yx (succPointPoly k))) :=
          eqPoly_eval_mle 0 succPointPoly yx
        have hlist_s : List.ofFn (fun k : Fin 10 => R0P.SemSource.successorPoint x.alpha k) =
            List.ofFn (fun k : Fin 10 => MvPolynomial.eval yx (succPointPoly k)) := by
          congr 1; funext k; rw [succPointPoly_eval, ha_eq]
        rw [map_sub, hr_val, eqPoly_eval_mle r, heq0, rawWeight_row2, rawWeight_row2,
            issuedOf_shift0_ofFn fallback x, hlist_s]
      · by_cases h2 : i.val = 2
        · simp only [g4aB0Poly, g4aB0Mat, scale, Matrix.of_apply, h2,
            show (2 : ℕ) ≠ 0 by decide, show (2 : ℕ) ≠ 1 by decide,
            show (2 : ℕ) ≠ 4 by decide, show (2 : ℕ) ≠ 5 by decide,
            show (2 : ℕ) < 6 by omega, ↓reduceIte, ↓reduceDIte, one_mul, evalTwo_C]
          have heq0 : MvPolynomial.eval yx (eqPoly 0 xor12PointPoly) =
              PTOP.EarlyRows.mle (Pi.single (physicalRow (0 : Fin 1024)) 1)
                (List.ofFn (fun k : Fin 10 => MvPolynomial.eval yx (xor12PointPoly k))) :=
            eqPoly_eval_mle 0 xor12PointPoly yx
          have hlist_x : List.ofFn (fun k : Fin 10 => R0P.SemSource.xor12Point x.alpha k) =
              List.ofFn (fun k : Fin 10 => MvPolynomial.eval yx (xor12PointPoly k)) := by
            congr 1; funext k; rw [xor12PointPoly_eval, ha_eq]
          rw [map_sub, hr_val, eqPoly_eval_mle r, heq0, rawWeight_row3, rawWeight_row3,
              issuedOf_shift1_ofFn fallback x, hlist_x]
        · by_cases h3 : i.val = 3
          · simp only [g4aB0Poly, g4aB0Mat, scale, Matrix.of_apply, h3,
              show (3 : ℕ) ≠ 0 by decide, show (3 : ℕ) ≠ 1 by decide, show (3 : ℕ) ≠ 2 by decide,
              show (3 : ℕ) ≠ 4 by decide, show (3 : ℕ) ≠ 5 by decide,
              show (3 : ℕ) < 6 by omega, ↓reduceIte, ↓reduceDIte, one_mul, evalTwo_C]
            rw [map_sub, g4aB0_eval_extra_row fallback x ⟨16 * m, htm.1⟩ r htm.2.1,
                g4aB0_eval_extra_row fallback x 0 0 htau0]
            rfl
          · by_cases h4 : i.val = 4
            · simp only [g4aB0Poly, g4aB0Mat, scale, Matrix.of_apply, h4,
                show (4 : ℕ) ≠ 0 by decide, show (4 : ℕ) ≠ 1 by decide,
                show (4 : ℕ) ≠ 2 by decide, show (4 : ℕ) ≠ 3 by decide,
                show (4 : ℕ) < 6 by omega, ↓reduceIte, ↓reduceDIte, evalTwo_C]
              have ht0_ev : MvPolynomial.eval yx t0Var = x.t0 := by simp [t0Var, yx, chalVecOf]
              have ht0_ne' : 1 + MvPolynomial.eval yx t0Var ^ 2 ≠ 0 := by
                rw [ht0_ev, sq, add_comm]; exact ht0
              rw [clearedLinePoly_eval (4 * m) 244 hm_le t0Var yx ht0_ne', ht0_ev]
              have hzx0 : (issuedOf fallback x).zx 0 = (1 - x.t0 ^ 2) / (1 + x.t0 ^ 2) := by
                rw [issuedOf_zx, ite_eq_left rfl]
                unfold circleOf
                have ht0' : 1 + x.t0 ^ 2 ≠ 0 := by rw [sq, add_comm]; exact ht0
                rw [ite_eq_right ht0']
              have hidx5 : (⟨1 + 4, by omega⟩ : Fin 7) = ⟨5 + (0 : Fin 2).val, by omega⟩ := rfl
              rw [hidx5,
                  g4aB0_eval_circle_row fallback x 0 ⟨16 * m, htm.1⟩ (paddingRows (eC94 (Sum.inl j)))
                    (show (⟨16 * m, htm.1⟩ : Fin 1024).val % 4 = 0 by dsimp; omega) htm.2.1,
                  g4aB0_eval_circle_row fallback x 0 0 0 rfl htau0, hzx0]
              have hlb0 : PTOP.ProtocolRecords.lineBasis 0
                  (2 * ((1 - x.t0 ^ 2) / (1 + x.t0 ^ 2)) * ((1 - x.t0 ^ 2) / (1 + x.t0 ^ 2)) - 1) = 1 := by
                rw [PTOP.ProtocolRecords.lineBasis, ite_eq_left rfl]
              simp only [show (⟨16 * m, htm.1⟩ : Fin 1024).val / 4 = 4 * m by dsimp; omega,
                show (0 : Fin 1024).val / 4 = 0 from rfl, hlb0]
            · by_cases h5 : i.val = 5
              · simp only [g4aB0Poly, g4aB0Mat, scale, Matrix.of_apply, h5,
                  show (5 : ℕ) ≠ 0 by decide, show (5 : ℕ) ≠ 1 by decide,
                  show (5 : ℕ) ≠ 2 by decide, show (5 : ℕ) ≠ 3 by decide, show (5 : ℕ) ≠ 4 by decide,
                  show (5 : ℕ) < 6 by omega, ↓reduceIte, ↓reduceDIte, evalTwo_C]
                have ht1_ev : MvPolynomial.eval yx t1Var = x.t1 := by simp [t1Var, yx, chalVecOf]
                have ht1_ne' : 1 + MvPolynomial.eval yx t1Var ^ 2 ≠ 0 := by
                  rw [ht1_ev, sq, add_comm]; exact ht1
                rw [clearedLinePoly_eval (4 * m) 244 hm_le t1Var yx ht1_ne', ht1_ev]
                have hzx1 : (issuedOf fallback x).zx 1 = (1 - x.t1 ^ 2) / (1 + x.t1 ^ 2) := by
                  rw [issuedOf_zx, ite_eq_right (by decide : (1 : Fin 2) ≠ 0)]
                  unfold circleOf
                  have ht1' : 1 + x.t1 ^ 2 ≠ 0 := by rw [sq, add_comm]; exact ht1
                  rw [ite_eq_right ht1']
                have hidx6 : (⟨1 + 5, by omega⟩ : Fin 7) = ⟨5 + (1 : Fin 2).val, by omega⟩ := rfl
                rw [hidx6,
                    g4aB0_eval_circle_row fallback x 1 ⟨16 * m, htm.1⟩ (paddingRows (eC94 (Sum.inl j)))
                      (show (⟨16 * m, htm.1⟩ : Fin 1024).val % 4 = 0 by dsimp; omega) htm.2.1,
                    g4aB0_eval_circle_row fallback x 1 0 0 rfl htau0, hzx1]
                have hlb0 : PTOP.ProtocolRecords.lineBasis 0
                    (2 * ((1 - x.t1 ^ 2) / (1 + x.t1 ^ 2)) * ((1 - x.t1 ^ 2) / (1 + x.t1 ^ 2)) - 1) = 1 := by
                  rw [PTOP.ProtocolRecords.lineBasis, ite_eq_left rfl]
                simp only [show (⟨16 * m, htm.1⟩ : Fin 1024).val / 4 = 4 * m by dsimp; omega,
                  show (0 : Fin 1024).val / 4 = 0 from rfl, hlb0]
              · have hge6 : ¬ (i.val < 6) := by omega
                simp only [g4aB0Poly, g4aB0Mat, scale, Matrix.of_apply, h0, h1, h2, h3, h4, h5,
                  hge6, ↓reduceIte, ↓reduceDIte, one_mul]
                rw [evalTwo_isRingHom]
                simp only [RingHom.comp_apply, map_sub, map_one]
                rw [linePolyMv_map_eval, MvPolynomial.map_X]
                change MvPolynomial.eval₂ (RingHom.id QM31) vx (linePolyMv _ _) - 1 = _
                rw [linePolyMv_eval (RingHom.id QM31) vx]
                simp only [MvPolynomial.eval₂_X, vx]
                rw [lineBasis_map (algebraMap M31 QM31)]
  rw [evalTwo_isRingHom, ← map_det_eq, ← evalTwo_isRingHom, hmat]
  have hdiag : Matrix.of (fun i j : Fin 28 => scale i * g4aB0Mat fallback x i j) =
      Matrix.diagonal scale * g4aB0Mat fallback x := by
    apply Matrix.ext; intro i j; simp [Matrix.diagonal_mul]
  rw [hdiag, Matrix.det_mul, Matrix.det_diagonal]
  have hprod : (∏ i : Fin 28, scale i) = (1 + x.t0 ^ 2) ^ 488 * (1 + x.t1 ^ 2) ^ 488 := by
    rw [← Finset.mul_prod_erase Finset.univ scale (Finset.mem_univ (⟨4, by omega⟩ : Fin 28))]
    have hmem5 : (⟨5, by omega⟩ : Fin 28) ∈ (Finset.univ : Finset (Fin 28)).erase ⟨4, by omega⟩ := by decide
    rw [← Finset.mul_prod_erase _ scale hmem5]
    have hrest : ∏ i ∈ ((Finset.univ : Finset (Fin 28)).erase ⟨4, by omega⟩).erase ⟨5, by omega⟩, scale i = 1 := by
      refine Finset.prod_eq_one fun i hi => ?_
      simp only [Finset.mem_erase, Finset.mem_univ, and_true] at hi
      have h5 : i.val ≠ 5 := fun h => hi.1 (Fin.ext h)
      have h4 : i.val ≠ 4 := fun h => hi.2 (Fin.ext h)
      simp [scale, h4, h5]
    rw [hrest, mul_one]
    simp [scale]
  rw [hprod]

/-! ### Witness non-vanishing of `g4aB0Poly.det` via `g4aB0_ok` and `g4aB0A_nat_match` -/

def witAlphaM31 : Fin 10 → M31 := fun c => (witAlphaNat c : M31)

def witChalM31 : Fin 12 → M31 :=
  fun k => if h : k.val < 10 then witAlphaM31 ⟨k.val, h⟩
           else if k.val = 10 then 2 else 4

def witB0EntryM31 (i j : Fin 28) : M31 :=
  let m := g4aS0M.getD j.val 0
  let r := g4aS0Row.getD j.val 0
  let eqM (row : ℕ) (pts : Fin 10 → M31) : M31 :=
    ∏ c : Fin 10, if row.testBit (9 - c.val) then pts c else 1 - pts c
  if i.val = 0 then eqM r witAlphaM31 - eqM 0 witAlphaM31
  else if i.val = 1 then eqM r (R0P.SemSource.successorPoint witAlphaM31) - eqM 0 (R0P.SemSource.successorPoint witAlphaM31)
  else if i.val = 2 then eqM r (R0P.SemSource.xor12Point witAlphaM31) - eqM 0 (R0P.SemSource.xor12Point witAlphaM31)
  else if i.val = 3 then
    (if 16 * m < 28 then (witAlphaM31 ⟨8, by omega⟩) ^ (16 * m) else 0) - 1
  else if i.val = 4 then
    let x0 : M31 := (1 - 2 * 2) / (1 + 2 * 2)
    PTOP.ProtocolRecords.lineBasis (4 * m) (2 * x0 * x0 - 1) - 1
  else if i.val = 5 then
    let x1 : M31 := (1 - 4 * 4) / (1 + 4 * 4)
    PTOP.ProtocolRecords.lineBasis (4 * m) (2 * x1 * x1 - 1) - 1
  else
    PTOP.ProtocolRecords.lineBasis m (((2 + (i.val - 6) : ℕ) : M31)) - 1

theorem succCarryNat_cast : ∀ k : ℕ,
    (succCarryNat k : M31) = R0P.SemSource.succCarry witAlphaM31 k
  | 0 => by simp [succCarryNat, R0P.SemSource.succCarry]
  | k + 1 => by
    rw [succCarryNat, R0P.SemSource.succCarry, mulP_cast, succCarryNat_cast k]
    split_ifs <;> simp [witAlphaM31]

theorem succPointNat_cast (c : Fin 10) :
    (succPointNat c : M31) = R0P.SemSource.successorPoint witAlphaM31 c := by
  unfold succPointNat R0P.SemSource.successorPoint
  rw [subP_cast, addP_cast, addP_cast, mulP_cast, succCarryNat_cast]
  rfl

theorem xor12PointNat_cast (c : Fin 10) :
    (xor12PointNat c : M31) = R0P.SemSource.xor12Point witAlphaM31 c := by
  unfold xor12PointNat R0P.SemSource.xor12Point
  split_ifs
  · rw [subP_cast]; rfl
  · rfl

theorem foldl_mulP_cast (f : Fin 10 → ℕ) : ∀ (l : List (Fin 10)) (acc : ℕ),
    ((l.foldl (fun a c => mulP a (f c)) acc : ℕ) : M31) =
      (acc : M31) * (l.map (fun c => (f c : M31))).prod
  | [], acc => by simp
  | c :: cs, acc => by
    simp only [List.foldl_cons, List.map_cons, List.prod_cons]
    rw [foldl_mulP_cast f cs (mulP acc (f c)), mulP_cast, mul_assoc]

theorem eqNat_cast (row : ℕ) (ptsN : Fin 10 → ℕ) (ptsM : Fin 10 → M31)
    (hpts : ∀ c, (ptsN c : M31) = ptsM c) :
    (eqNat row ptsN : M31) =
      ∏ c : Fin 10, if row.testBit (9 - c.val) then ptsM c else 1 - ptsM c := by
  unfold eqNat
  rw [foldl_mulP_cast (fun c => if row.testBit (9 - c.val) then ptsN c else subP 1 (ptsN c))
    (List.finRange 10) 1]
  rw [Nat.cast_one, one_mul, Fin.prod_univ_def]
  congr 1
  refine List.map_congr_left fun c _ => ?_
  split_ifs
  · exact hpts c
  · rw [subP_cast, Nat.cast_one, hpts c]

theorem witX0Nat_cast : (witX0Nat : M31) = (1 - 2 * 2) / (1 + 2 * 2) := by
  have h5 : (1 + 2 * 2 : M31) ≠ 0 := by decide
  rw [eq_div_iff h5]
  have hm := congrArg (fun n : ℕ => (n : M31)) witX0Nat_mul
  rw [mulP_cast, subP_cast] at hm
  simp only [Nat.cast_ofNat, Nat.cast_one] at hm
  calc (witX0Nat : M31) * (1 + 2 * 2) = (witX0Nat : M31) * 5 := by ring
    _ = 1 - 4 := hm
    _ = 1 - 2 * 2 := by ring

theorem witX1Nat_cast : (witX1Nat : M31) = (1 - 4 * 4) / (1 + 4 * 4) := by
  have h17 : (1 + 4 * 4 : M31) ≠ 0 := by decide
  rw [eq_div_iff h17]
  have hm := congrArg (fun n : ℕ => (n : M31)) witX1Nat_mul
  rw [mulP_cast, subP_cast] at hm
  simp only [Nat.cast_ofNat, Nat.cast_one] at hm
  calc (witX1Nat : M31) * (1 + 4 * 4) = (witX1Nat : M31) * 17 := by ring
    _ = 1 - 16 := hm
    _ = 1 - 4 * 4 := by ring

theorem witB0EntryNat_cast (i j : Fin 28) :
    (witB0EntryNat i j : M31) = witB0EntryM31 i j := by
  unfold witB0EntryNat witB0EntryM31
  have hm61 : g4aS0M.getD j.val 0 ≤ 61 := by fin_cases j <;> decide
  by_cases h0 : i.val = 0
  · simp only [h0, ↓reduceIte]
    rw [subP_cast, eqNat_cast _ witAlphaNat witAlphaM31 (fun _ => rfl),
        eqNat_cast _ witAlphaNat witAlphaM31 (fun _ => rfl)]
  · by_cases h1 : i.val = 1
    · simp only [h1, show (1 : ℕ) ≠ 0 by decide, ↓reduceIte]
      rw [subP_cast, eqNat_cast _ succPointNat _ succPointNat_cast,
          eqNat_cast _ succPointNat _ succPointNat_cast]
    · by_cases h2 : i.val = 2
      · simp only [h2, show (2 : ℕ) ≠ 0 by decide, show (2 : ℕ) ≠ 1 by decide, ↓reduceIte]
        rw [subP_cast, eqNat_cast _ xor12PointNat _ xor12PointNat_cast,
            eqNat_cast _ xor12PointNat _ xor12PointNat_cast]
      · by_cases h3 : i.val = 3
        · simp only [h3, show (3 : ℕ) ≠ 0 by decide, show (3 : ℕ) ≠ 1 by decide,
            show (3 : ℕ) ≠ 2 by decide, ↓reduceIte]
          rw [subP_cast, Nat.cast_one]
          congr 1
          split_ifs
          · rw [powP_cast]; rfl
          · simp
        · by_cases h4 : i.val = 4
          · simp only [h4, show (4 : ℕ) ≠ 0 by decide, show (4 : ℕ) ≠ 1 by decide,
              show (4 : ℕ) ≠ 2 by decide, show (4 : ℕ) ≠ 3 by decide, ↓reduceIte]
            rw [subP_cast, lineBasisNat_cast _ _ (by omega), subP_cast, mulP_cast, mulP_cast, witX0Nat_cast]
            simp [mul_assoc]
          · by_cases h5 : i.val = 5
            · simp only [h5, show (5 : ℕ) ≠ 0 by decide, show (5 : ℕ) ≠ 1 by decide,
                show (5 : ℕ) ≠ 2 by decide, show (5 : ℕ) ≠ 3 by decide,
                show (5 : ℕ) ≠ 4 by decide, ↓reduceIte]
              rw [subP_cast, lineBasisNat_cast _ _ (by omega), subP_cast, mulP_cast, mulP_cast, witX1Nat_cast]
              simp [mul_assoc]
            · simp only [h0, h1, h2, h3, h4, h5, ↓reduceIte]
              rw [subP_cast, lineBasisNat_cast _ _ (by omega), Nat.cast_one]

theorem g4aB0A_matches_witness (i j : Fin 28) :
    (((g4aB0A.getD i.val []).getD j.val 0 : ℕ) : M31) = witB0EntryM31 i j := by
  rw [g4aB0A_nat_match i j, witB0EntryNat_cast i j]

theorem g4aB0Poly_det_ne_zero : g4aB0Poly.det ≠ 0 := by
  intro h0
  let v0 : Fin 22 → QM31 := fun q => algebraMap M31 QM31 ((2 + q.val : ℕ) : M31)
  let y0 : Fin 12 → QM31 := fun k => algebraMap M31 QM31 (witChalM31 k)
  have hev0 : evalTwo v0 y0 g4aB0Poly.det = 0 := by
    rw [h0, evalTwo_isRingHom, map_zero]
  let sc : Fin 28 → QM31 := fun i =>
    if i.val = 4 then (1 + (2 : QM31) ^ 2) ^ 488
    else if i.val = 5 then (1 + (4 : QM31) ^ 2) ^ 488
    else 1
  have h5ne : (1 + (2 : QM31) ^ 2) ≠ 0 := by
    intro h
    have : (5 : M31) = 0 := algebraMap_m31_qm31_injective (by
      rw [show (5 : M31) = 1 + 2 ^ 2 by decide, map_add, map_one, map_pow, map_ofNat]
      exact h.trans (map_zero _).symm)
    exact absurd this (by decide)
  have h17ne : (1 + (4 : QM31) ^ 2) ≠ 0 := by
    intro h
    have : (17 : M31) = 0 := algebraMap_m31_qm31_injective (by
      rw [show (17 : M31) = 1 + 4 ^ 2 by decide, map_add, map_one, map_pow, map_ofNat]
      exact h.trans (map_zero _).symm)
    exact absurd this (by decide)
  have hmat : g4aB0Poly.map (evalTwo v0 y0) =
      Matrix.diagonal sc * (Matrix.of witB0EntryM31).map (algebraMap M31 QM31) := by
    apply Matrix.ext; intro i j
    simp only [Matrix.map_apply, Matrix.diagonal_mul, Matrix.of_apply]
    have ha_map : ∀ k : Fin 10, y0 ⟨k.val, by omega⟩ = algebraMap M31 QM31 (witAlphaM31 k) := by
      intro k; simp [y0, witChalM31, k.isLt]
    have hsucc_map : ∀ c : Fin 10,
        R0P.SemSource.successorPoint (fun k : Fin 10 => y0 ⟨k.val, by omega⟩) c =
          algebraMap M31 QM31 (R0P.SemSource.successorPoint witAlphaM31 c) := by
      intro c
      have hc : ∀ k : ℕ, R0P.SemSource.succCarry (fun i : Fin 10 => y0 ⟨i.val, by omega⟩) k =
          algebraMap M31 QM31 (R0P.SemSource.succCarry witAlphaM31 k) := by
        intro k; induction k with
        | zero => simp [R0P.SemSource.succCarry]
        | succ k ih =>
          rw [R0P.SemSource.succCarry, R0P.SemSource.succCarry, ih, map_mul]
          split_ifs with hk
          · rw [ha_map ⟨9 - k, by omega⟩]
          · simp
      unfold R0P.SemSource.successorPoint
      dsimp only
      rw [hc (9 - c.val), ha_map c]
      simp only [map_add, map_sub, map_mul]
    have hxor_map : ∀ c : Fin 10,
        R0P.SemSource.xor12Point (fun k : Fin 10 => y0 ⟨k.val, by omega⟩) c =
          algebraMap M31 QM31 (R0P.SemSource.xor12Point witAlphaM31 c) := by
      intro c; unfold R0P.SemSource.xor12Point
      dsimp only
      split_ifs
      · rw [ha_map c, map_sub, map_one]
      · rw [ha_map c]
    have heq_map : ∀ (row : ℕ) (pts : Fin 10 → ChalPoly) (ptm : Fin 10 → M31),
        (∀ c, MvPolynomial.eval y0 (pts c) = algebraMap M31 QM31 (ptm c)) →
        MvPolynomial.eval y0 (eqPoly row pts) =
          algebraMap M31 QM31 (∏ c : Fin 10, if row.testBit (9 - c.val) then ptm c else 1 - ptm c) := by
      intro row pts ptm hp
      unfold eqPoly
      rw [map_prod, map_prod]
      refine Finset.prod_congr rfl fun c _ => ?_
      split_ifs
      · exact hp c
      · rw [map_sub, map_one, hp c, map_sub, map_one]
    by_cases h0 : i.val = 0
    · simp only [g4aB0Poly, witB0EntryM31, sc, Matrix.of_apply, h0,
        show (0 : ℕ) ≠ 4 by decide, show (0 : ℕ) ≠ 5 by decide, ↓reduceIte, one_mul, evalTwo_C]
      rw [map_sub, map_sub,
        heq_map _ aVar witAlphaM31 (fun c => by simp [aVar, y0, witChalM31, c.isLt]),
        heq_map _ aVar witAlphaM31 (fun c => by simp [aVar, y0, witChalM31, c.isLt])]
    · by_cases h1 : i.val = 1
      · simp only [g4aB0Poly, witB0EntryM31, sc, Matrix.of_apply, h1,
          show (1 : ℕ) ≠ 0 by decide, show (1 : ℕ) ≠ 4 by decide, show (1 : ℕ) ≠ 5 by decide,
          ↓reduceIte, one_mul, evalTwo_C]
        rw [map_sub, map_sub,
          heq_map _ succPointPoly (R0P.SemSource.successorPoint witAlphaM31)
            (fun c => by rw [succPointPoly_eval, hsucc_map]),
          heq_map _ succPointPoly (R0P.SemSource.successorPoint witAlphaM31)
            (fun c => by rw [succPointPoly_eval, hsucc_map])]
      · by_cases h2 : i.val = 2
        · simp only [g4aB0Poly, witB0EntryM31, sc, Matrix.of_apply, h2,
            show (2 : ℕ) ≠ 0 by decide, show (2 : ℕ) ≠ 1 by decide,
            show (2 : ℕ) ≠ 4 by decide, show (2 : ℕ) ≠ 5 by decide,
            ↓reduceIte, one_mul, evalTwo_C]
          rw [map_sub, map_sub,
            heq_map _ xor12PointPoly (R0P.SemSource.xor12Point witAlphaM31)
              (fun c => by rw [xor12PointPoly_eval, hxor_map]),
            heq_map _ xor12PointPoly (R0P.SemSource.xor12Point witAlphaM31)
              (fun c => by rw [xor12PointPoly_eval, hxor_map])]
        · by_cases h3 : i.val = 3
          · simp only [g4aB0Poly, witB0EntryM31, sc, Matrix.of_apply, h3,
              show (3 : ℕ) ≠ 0 by decide, show (3 : ℕ) ≠ 1 by decide, show (3 : ℕ) ≠ 2 by decide,
              show (3 : ℕ) ≠ 4 by decide, show (3 : ℕ) ≠ 5 by decide,
              ↓reduceIte, one_mul, evalTwo_C]
            have hm_cases : g4aS0M.getD j.val 0 = 1 ∨ 4 ≤ g4aS0M.getD j.val 0 := by fin_cases j <;> decide
            rw [map_sub]
            rcases hm_cases with hm1 | hm4
            · rw [hm1]; unfold extraPoly
              simp [aVar, y0, witChalM31, show (8 : ℕ) < 10 by omega, map_sub, map_pow, map_one]
            · unfold extraPoly
              rw [ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_left (by omega), ite_eq_right (by omega)]
              simp
          · by_cases h4 : i.val = 4
            · simp only [g4aB0Poly, witB0EntryM31, sc, Matrix.of_apply, h4,
                show (4 : ℕ) ≠ 0 by decide, show (4 : ℕ) ≠ 1 by decide,
                show (4 : ℕ) ≠ 2 by decide, show (4 : ℕ) ≠ 3 by decide,
                ↓reduceIte, evalTwo_C]
              have hm_le : 4 * g4aS0M.getD j.val 0 ≤ 244 := by
                have : g4aS0M.getD j.val 0 ≤ 61 := by fin_cases j <;> decide
                omega
              have ht0_ev : MvPolynomial.eval y0 t0Var = (2 : QM31) := by
                simp [t0Var, y0, witChalM31, map_ofNat]
              rw [clearedLinePoly_eval _ 244 hm_le t0Var y0 (by rwa [ht0_ev]), ht0_ev,
                  show (2 * 244 : ℕ) = 488 from rfl,
                  map_sub, map_one, ← lineBasis_map (algebraMap M31 QM31)]
              have hu0 : (2 * ((1 - (2 : QM31) ^ 2) / (1 + 2 ^ 2)) * ((1 - 2 ^ 2) / (1 + 2 ^ 2)) - 1) =
                  algebraMap M31 QM31 (2 * ((1 - 2 * 2) / (1 + 2 * 2)) * ((1 - 2 * 2) / (1 + 2 * 2)) - 1) := by
                simp only [map_sub, map_mul, map_div₀, map_add, map_one, map_ofNat, pow_two]
              rw [hu0]
            · by_cases h5 : i.val = 5
              · simp only [g4aB0Poly, witB0EntryM31, sc, Matrix.of_apply, h5,
                  show (5 : ℕ) ≠ 0 by decide, show (5 : ℕ) ≠ 1 by decide,
                  show (5 : ℕ) ≠ 2 by decide, show (5 : ℕ) ≠ 3 by decide,
                  show (5 : ℕ) ≠ 4 by decide,
                  ↓reduceIte, evalTwo_C]
                have hm_le : 4 * g4aS0M.getD j.val 0 ≤ 244 := by
                  have : g4aS0M.getD j.val 0 ≤ 61 := by fin_cases j <;> decide
                  omega
                have ht1_ev : MvPolynomial.eval y0 t1Var = (4 : QM31) := by
                  simp [t1Var, y0, witChalM31, map_ofNat]
                rw [clearedLinePoly_eval _ 244 hm_le t1Var y0 (by rwa [ht1_ev]), ht1_ev,
                    show (2 * 244 : ℕ) = 488 from rfl,
                    map_sub, map_one, ← lineBasis_map (algebraMap M31 QM31)]
                have hu1 : (2 * ((1 - (4 : QM31) ^ 2) / (1 + 4 ^ 2)) * ((1 - 4 ^ 2) / (1 + 4 ^ 2)) - 1) =
                    algebraMap M31 QM31 (2 * ((1 - 4 * 4) / (1 + 4 * 4)) * ((1 - 4 * 4) / (1 + 4 * 4)) - 1) := by
                  simp only [map_sub, map_mul, map_div₀, map_add, map_one, map_ofNat, pow_two]
                rw [hu1]
              · simp only [g4aB0Poly, witB0EntryM31, sc, Matrix.of_apply, h0, h1, h2, h3, h4, h5, ↓reduceIte, one_mul]
                rw [evalTwo_isRingHom]
                simp only [RingHom.comp_apply, map_sub, map_one]
                rw [linePolyMv_map_eval, MvPolynomial.map_X]
                change MvPolynomial.eval₂ (RingHom.id QM31) v0 (linePolyMv _ _) - 1 = _
                rw [linePolyMv_eval (RingHom.id QM31) v0]
                simp only [MvPolynomial.eval₂_X, v0,
                  lineBasis_map (algebraMap M31 QM31), map_sub, map_one]
  rw [evalTwo_isRingHom, ← map_det_eq, ← evalTwo_isRingHom, hmat, Matrix.det_mul,
      Matrix.det_diagonal, map_det_eq] at hev0
  have hsc_ne : (∏ i : Fin 28, sc i) ≠ 0 := by
    apply Finset.prod_ne_zero_iff.mpr
    intro i _
    unfold sc
    split_ifs
    · exact pow_ne_zero 488 h5ne
    · exact pow_ne_zero 488 h17ne
    · exact one_ne_zero
  have hdet0 : (Matrix.of witB0EntryM31).det = 0 := by
    have hmap0 : algebraMap M31 QM31 (Matrix.of witB0EntryM31).det = 0 :=
      (mul_eq_zero.mp hev0).resolve_left hsc_ne
    exact algebraMap_m31_qm31_injective (by simpa using hmap0)
  have hmat_eq : Matrix.of witB0EntryM31 =
      Matrix.of (fun i j : Fin 28 => (((g4aB0A.getD i.val []).getD j.val 0 : ℕ) : M31)) := by
    apply Matrix.ext; intro i j; simp only [Matrix.of_apply, g4aB0A_matches_witness i j]
  rw [hmat_eq] at hdet0
  exact det_ne_zero_of_list_inv g4aB0A g4aB0BT g4aB0_dims.1 g4aB0_dims.2 g4aB0_ok hdet0

/-! ### Projection of `AttemptChallenge` onto `(queries, (alpha, t0, t1))` and `B0` real-event bound -/

def chal12Equiv : _root_.Equiv ((Fin 10 → QM31) × (QM31 × QM31)) (Fin 12 → QM31) where
  toFun p k := if h : k.val < 10 then p.1 ⟨k.val, h⟩ else if k.val = 10 then p.2.1 else p.2.2
  invFun f := (fun i => f ⟨i.val, by omega⟩, (f ⟨10, by omega⟩, f ⟨11, by omega⟩))
  left_inv p := by
    apply Prod.ext
    · funext i; simp [i.isLt]
    · apply Prod.ext <;> simp
  right_inv f := by
    funext k
    by_cases h : k.val < 10
    · simp [h]
    · by_cases h10 : k.val = 10
      · have hk : k = ⟨10, by omega⟩ := Fin.ext h10
        simp [hk]
      · have hk : k = ⟨11, by omega⟩ := Fin.ext (show k.val = 11 by have := k.isLt; omega)
        simp [hk]

abbrev RestCarrier12 := (QM31 × QM31) × WideE × (WideE × WideE) × WideE

theorem failFrac_of_queries_chal12
    (P : (Fin 22 ↪ Fin (4 * 65536)) → (Fin 12 → QM31) → Prop)
    [d₁ : DecidablePred (fun x : AttemptChallenge => P x.queries (chalVecOf x))]
    [d₂ : DecidablePred (fun p : (Fin 22 ↪ Fin (4 * 65536)) × (Fin 12 → QM31) => P p.1 p.2)] :
    @failFrac AttemptChallenge _ (fun x => P x.queries (chalVecOf x)) d₁ =
      @failFrac ((Fin 22 ↪ Fin (4 * 65536)) × (Fin 12 → QM31)) _ (fun p => P p.1 p.2) d₂ := by
  let e : _root_.Equiv AttemptChallenge
      (((Fin 22 ↪ Fin (4 * 65536)) × (Fin 12 → QM31)) × RestCarrier12) :=
    { toFun := fun x => ((x.queries, chalVecOf x), ((x.lam, x.chi), x.gamma, (x.kappa, x.alpha0), x.alpha1))
      invFun := fun (p : ((Fin 22 ↪ Fin (4 * 65536)) × (Fin 12 → QM31)) × RestCarrier12) =>
        let at01 := chal12Equiv.symm p.1.2
        { lam := p.2.1.1, chi := p.2.1.2, alpha := at01.1, t0 := at01.2.1, t1 := at01.2.2,
          gamma := p.2.2.1, kappa := p.2.2.2.1.1, alpha0 := p.2.2.2.1.2, alpha1 := p.2.2.2.2,
          queries := p.1.1 }
      left_inv := fun x => by
        have h : chal12Equiv.symm (chalVecOf x) = (x.alpha, (x.t0, x.t1)) :=
          chal12Equiv.left_inv (x.alpha, (x.t0, x.t1))
        cases x
        dsimp only at h ⊢
        rw [h]
      right_inv := fun p => by
        rcases p with ⟨⟨q, f⟩, ⟨⟨l, ch⟩, g, ⟨k, a0⟩, a1⟩⟩
        dsimp only
        have hf : chalVecOf
          { lam := l, chi := ch, alpha := (chal12Equiv.symm f).1, t0 := (chal12Equiv.symm f).2.1,
            t1 := (chal12Equiv.symm f).2.2, gamma := g, kappa := k, alpha0 := a0, alpha1 := a1,
            queries := q } = f := chal12Equiv.right_inv f
        rw [hf] }
  rw [failFrac_dec_irrel _ d₁ (fun x => d₂ (x.queries, chalVecOf x))]
  rw [← failFrac_equiv e.symm]
  have hfst := failFrac_prod_fst
    (A := (Fin 22 ↪ Fin (4 * 65536)) × (Fin 12 → QM31))
    (B := RestCarrier12)
    (fun p => P p.1 p.2)
  have hcongr : failFrac (fun p : ((Fin 22 ↪ Fin (4 * 65536)) × (Fin 12 → QM31)) × RestCarrier12 =>
        P (e.symm p).queries (chalVecOf (e.symm p))) =
      failFrac (fun p : ((Fin 22 ↪ Fin (4 * 65536)) × (Fin 12 → QM31)) × RestCarrier12 =>
        P p.1.1 p.1.2) :=
    failFrac_congr _ _ fun p => by
      have hr := e.apply_symm_apply p
      have h1 : (e.symm p).queries = p.1.1 := congrArg (fun z => z.1.1) hr
      have h2 : chalVecOf (e.symm p) = p.1.2 := congrArg (fun z => z.1.2) hr
      rw [h1, h2]
  exact (failFrac_dec_irrel _ _ _).trans (hcongr.trans ((failFrac_dec_irrel _ _ _).trans
    (hfst.trans (failFrac_dec_irrel _ _ _))))

theorem quad_roots_card_le_two :
    (Finset.univ.filter (fun t : QM31 => t * t + 1 = 0)).card ≤ 2 := by
  let f : Polynomial QM31 := Polynomial.X ^ 2 + 1
  have hf_ne : f ≠ 0 := by
    intro h0
    have h1 : f.eval 0 = 0 := by rw [h0, Polynomial.eval_zero]
    simp [f] at h1
  have hdeg : f.natDegree ≤ 2 := by
    exact (Polynomial.natDegree_add_le _ _).trans (max_le (by simp) (by simp))
  have hsub : Finset.univ.filter (fun t : QM31 => t * t + 1 = 0) ⊆ f.roots.toFinset := by
    intro t ht
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at ht
    rw [Multiset.mem_toFinset, Polynomial.mem_roots hf_ne]
    simpa [f, sq] using ht
  calc (Finset.univ.filter (fun t : QM31 => t * t + 1 = 0)).card
      ≤ f.roots.toFinset.card := Finset.card_le_card hsub
    _ ≤ f.roots.card := Multiset.toFinset_card_le _
    _ ≤ f.natDegree := Polynomial.card_roots' f
    _ ≤ 2 := hdeg

theorem g4a_t01_bad_failFrac_le :
    failFrac (fun x : AttemptChallenge => x.t0 * x.t0 + 1 = 0 ∨ x.t1 * x.t1 + 1 = 0) ≤
      (4 : NNRat) / ((FieldInstance54.P : NNRat) ^ 4) := by
  have hor := failFrac_or_le
    (fun x : AttemptChallenge => x.t0 * x.t0 + 1 = 0)
    (fun x : AttemptChallenge => x.t1 * x.t1 + 1 = 0)
  have hbound : ∀ (proj : QM31 × QM31 → QM31),
      (∀ t0 t1, proj (t0, t1) = t0) ∨ (∀ t0 t1, proj (t0, t1) = t1) →
      failFrac (fun p : QM31 × QM31 => proj p * proj p + 1 = 0) ≤
        (2 : NNRat) / ((FieldInstance54.P : NNRat) ^ 4) := by
    intro proj hproj
    rcases hproj with hfst | hsnd
    · have hc : failFrac (fun p : QM31 × QM31 => proj p * proj p + 1 = 0) =
          failFrac (fun p : QM31 × QM31 => p.1 * p.1 + 1 = 0) :=
        failFrac_congr _ _ fun ⟨a, b⟩ => by rw [hfst]
      rw [hc, failFrac_prod_fst (A := QM31) (B := QM31) (fun t => t * t + 1 = 0)]
      unfold failFrac; rw [qm31_card, Nat.cast_pow]
      exact div_le_div_of_nonneg_right (by exact_mod_cast quad_roots_card_le_two) (by positivity)
    · have hc : failFrac (fun p : QM31 × QM31 => proj p * proj p + 1 = 0) =
          failFrac (fun p : QM31 × QM31 => p.2 * p.2 + 1 = 0) :=
        failFrac_congr _ _ fun ⟨a, b⟩ => by rw [hsnd]
      rw [hc, failFrac_prod_snd (A := QM31) (B := QM31) (fun t => t * t + 1 = 0)]
      unfold failFrac; rw [qm31_card, Nat.cast_pow]
      exact div_le_div_of_nonneg_right (by exact_mod_cast quad_roots_card_le_two) (by positivity)
  have h1 : failFrac (fun x : AttemptChallenge => x.t0 * x.t0 + 1 = 0) ≤
      (2 : NNRat) / ((FieldInstance54.P : NNRat) ^ 4) := by
    rw [failFrac_of_t01 (fun t0 _ => t0 * t0 + 1 = 0)]
    exact hbound Prod.fst (Or.inl fun _ _ => rfl)
  have h2 : failFrac (fun x : AttemptChallenge => x.t1 * x.t1 + 1 = 0) ≤
      (2 : NNRat) / ((FieldInstance54.P : NNRat) ^ 4) := by
    rw [failFrac_of_t01 (fun _ t1 => t1 * t1 + 1 = 0)]
    exact hbound Prod.snd (Or.inr fun _ _ => rfl)
  calc failFrac (fun x : AttemptChallenge => x.t0 * x.t0 + 1 = 0 ∨ x.t1 * x.t1 + 1 = 0)
      ≤ failFrac (fun x : AttemptChallenge => x.t0 * x.t0 + 1 = 0) +
        failFrac (fun x : AttemptChallenge => x.t1 * x.t1 + 1 = 0) := hor
    _ ≤ (2 : NNRat) / ((FieldInstance54.P : NNRat) ^ 4) +
        (2 : NNRat) / ((FieldInstance54.P : NNRat) ^ 4) := add_le_add h1 h2
    _ = (4 : NNRat) / ((FieldInstance54.P : NNRat) ^ 4) := by ring

private theorem failFrac_coset4_two_block_sz_le
    (f : Fin 65536 → QM31) (hf : Function.Injective f)
    (P : MvPolynomial (Fin 22) ChalPoly) (d₁ d₂ : ℕ)
    (hd₁ : P.totalDegree ≤ d₁) (hd₂ : coeffDeg P ≤ d₂) (hne : P ≠ 0) :
    failFrac (fun p : (Fin 22 ↪ Fin (4 * 65536)) × (Fin 12 → QM31) =>
      evalTwo (fun i => f (coset4Tuple p.1 i)) p.2 P = 0) ≤
      ((1001 : NNRat) / 1000) *
        ((d₁ : NNRat) / 65536 + (d₂ : NNRat) / ((FieldInstance54.P : NNRat) ^ 4)) := by
  set S4Q : Finset QM31 := Finset.univ.image f
  have hS4Q_card : S4Q.card = 65536 := by
    rw [Finset.card_image_of_injective _ hf, Finset.card_univ, Fintype.card_fin]
  have hS4Q_ne : S4Q.Nonempty := Finset.card_pos.mp (by rw [hS4Q_card]; omega)
  set TQ : Finset QM31 := Finset.univ
  have hTQ_card : TQ.card = FieldInstance54.P ^ 4 := by
    rw [Finset.card_univ, qm31_card]
  have hTQ_ne : TQ.Nonempty := Finset.card_pos.mp (by rw [hTQ_card]; unfold FieldInstance54.P; positivity)
  have hsz := schwartz_zippel_two_block P d₁ d₂ hd₁ hd₂ hne S4Q TQ hS4Q_ne hTQ_ne
  rw [hS4Q_card, hTQ_card, Nat.cast_pow] at hsz
  set Pbox := Fintype.piFinset (fun _ : Fin 22 => S4Q) ×ˢ Fintype.piFinset (fun _ : Fin 12 => TQ)
  have hcard_le :
      (Finset.univ.filter (fun p : (Fin 22 ↪ Fin (4 * 65536)) × (Fin 12 → QM31) =>
        evalTwo (fun i => f (coset4Tuple p.1 i)) p.2 P = 0)).card ≤
      4 ^ 22 * (Pbox.filter (fun xy => evalTwo xy.1 xy.2 P = 0)).card := by
    have hL : (Finset.univ.filter (fun p : (Fin 22 ↪ Fin (4 * 65536)) × (Fin 12 → QM31) =>
        evalTwo (fun i => f (coset4Tuple p.1 i)) p.2 P = 0)).card =
        ∑ y : Fin 12 → QM31,
          (Finset.univ.filter (fun q : Fin 22 ↪ Fin (4 * 65536) =>
            evalTwo (fun i => f (coset4Tuple q i)) y P = 0)).card := by
      rw [Finset.card_filter, Fintype.sum_prod_type_right]
      refine Finset.sum_congr rfl fun y _ => by rw [Finset.card_filter]
    have hR : (Pbox.filter (fun xy => evalTwo xy.1 xy.2 P = 0)).card =
        ∑ y : Fin 12 → QM31,
          ((Fintype.piFinset (fun _ : Fin 22 => S4Q)).filter (fun v => evalTwo v y P = 0)).card := by
      have hTuniv : Fintype.piFinset (fun _ : Fin 12 => TQ) = Finset.univ := by ext y; simp [TQ]
      rw [show Pbox = Fintype.piFinset (fun _ : Fin 22 => S4Q) ×ˢ Finset.univ by simp [Pbox, hTuniv]]
      rw [Finset.card_filter, Finset.sum_product_right]
      refine Finset.sum_congr rfl fun y _ => by rw [Finset.card_filter]
    rw [hL, hR, Finset.mul_sum]
    refine Finset.sum_le_sum fun y _ => ?_
    have h1 := coset4_emb_card_le (fun c : Fin 22 → Fin 65536 =>
      evalTwo (fun i => f (c i)) y P = 0)
    rw [card_filter_dec_irrel Finset.univ (fun q : Fin 22 ↪ Fin (4 * 65536) =>
          evalTwo (fun i => f (coset4Tuple q i)) y P = 0) _ _]
    refine h1.trans (Nat.mul_le_mul_left (4 ^ 22) ?_)
    rw [card_filter_dec_irrel Finset.univ (fun c : Fin 22 → Fin 65536 =>
          evalTwo (fun i => f (c i)) y P = 0) _ _]
    exact card_filter_comp_le_piFinset_image f hf (fun v => evalTwo v y P = 0)
  unfold failFrac
  have hcard_dom : (Fintype.card ((Fin 22 ↪ Fin (4 * 65536)) × (Fin 12 → QM31)) : NNRat) =
      (Nat.descFactorial 262144 22 : NNRat) * (((FieldInstance54.P : NNRat) ^ 4) ^ 12) := by
    rw [Fintype.card_prod, Fintype.card_embedding_eq, Fintype.card_fin, Fintype.card_fin,
        Fintype.card_fun, Fintype.card_fin, qm31_card]
    push_cast; rfl
  rw [hcard_dom]
  have hPpos : (0 : NNRat) < (FieldInstance54.P : NNRat) := by unfold FieldInstance54.P; positivity
  have hP48pos : (0 : NNRat) < ((FieldInstance54.P : NNRat) ^ 4) ^ 12 :=
    pow_pos (pow_pos hPpos 4) 12
  have h65536pos : (0 : NNRat) < (65536 : NNRat) ^ 22 := pow_pos (by norm_num) 22
  have hdesc_pos : (0 : NNRat) < (Nat.descFactorial 262144 22 : NNRat) := by
    exact_mod_cast Nat.descFactorial_pos.mpr (by omega : 22 ≤ 262144)
  have hbox_mul : ((Pbox.filter (fun xy => evalTwo xy.1 xy.2 P = 0)).card : NNRat) ≤
      ((d₁ : NNRat) / 65536 + (d₂ : NNRat) / ((FieldInstance54.P : NNRat) ^ 4)) *
        ((65536 : NNRat) ^ 22 * ((FieldInstance54.P : NNRat) ^ 4) ^ 12) := by
    rw [card_filter_dec_irrel Pbox (fun xy => evalTwo xy.1 xy.2 P = 0) _ _]
    exact (div_le_iff₀ (mul_pos h65536pos hP48pos)).mp hsz
  set rate : NNRat := (d₁ : NNRat) / 65536 + (d₂ : NNRat) / ((FieldInstance54.P : NNRat) ^ 4)
  have hnum : ((Finset.univ.filter (fun p : (Fin 22 ↪ Fin (4 * 65536)) × (Fin 12 → QM31) =>
      evalTwo (fun i => f (coset4Tuple p.1 i)) p.2 P = 0)).card : NNRat) ≤
      rate * ((262144 : NNRat) ^ 22 * ((FieldInstance54.P : NNRat) ^ 4) ^ 12) := by
    calc ((Finset.univ.filter _).card : NNRat)
        ≤ (4 : NNRat) ^ 22 * ((Pbox.filter (fun xy => evalTwo xy.1 xy.2 P = 0)).card : NNRat) := by
          exact_mod_cast hcard_le
      _ ≤ (4 : NNRat) ^ 22 * (rate * ((65536 : NNRat) ^ 22 * ((FieldInstance54.P : NNRat) ^ 4) ^ 12)) :=
          mul_le_mul_of_nonneg_left hbox_mul (by positivity)
      _ = rate * ((262144 : NNRat) ^ 22 * ((FieldInstance54.P : NNRat) ^ 4) ^ 12) := by
          have h4 : (4 : NNRat) ^ 22 * (65536 : NNRat) ^ 22 = (262144 : NNRat) ^ 22 := by
            rw [← mul_pow]; norm_num
          rw [mul_left_comm, ← mul_assoc ((4 : NNRat) ^ 22), h4]
  have hstep : ((Finset.univ.filter _).card : NNRat) /
      ((Nat.descFactorial 262144 22 : NNRat) * (((FieldInstance54.P : NNRat) ^ 4) ^ 12)) ≤
      (rate * ((262144 : NNRat) ^ 22 * ((FieldInstance54.P : NNRat) ^ 4) ^ 12)) /
      ((Nat.descFactorial 262144 22 : NNRat) * (((FieldInstance54.P : NNRat) ^ 4) ^ 12)) :=
    div_le_div_of_nonneg_right hnum (le_of_lt (mul_pos hdesc_pos hP48pos))
  refine hstep.trans ?_
  have hcancel : (rate * ((262144 : NNRat) ^ 22 * ((FieldInstance54.P : NNRat) ^ 4) ^ 12)) /
      ((Nat.descFactorial 262144 22 : NNRat) * (((FieldInstance54.P : NNRat) ^ 4) ^ 12)) =
      ((262144 : NNRat) ^ 22 / (Nat.descFactorial 262144 22 : NNRat)) * rate := by
    rw [← mul_assoc, mul_div_mul_right _ _ (ne_of_gt hP48pos), mul_div_assoc, mul_comm rate]
  rw [hcancel]
  exact mul_le_mul_of_nonneg_right emb_prod_ratio_262144_22 (by positivity)

theorem g4a_b0_real_failFrac_le (fallback : QM31 × QM31) :
    failFrac (fun x : AttemptChallenge => (g4aB0Mat fallback x).det = 0) ≤
      (4 : NNRat) / ((FieldInstance54.P : NNRat) ^ 4) +
      ((1001 : NNRat) / 1000) *
        ((763 : NNRat) / 65536 + (2043 : NNRat) / ((FieldInstance54.P : NNRat) ^ 4)) := by
  have hsplit : ∀ x : AttemptChallenge, (g4aB0Mat fallback x).det = 0 →
      (x.t0 * x.t0 + 1 = 0 ∨ x.t1 * x.t1 + 1 = 0) ∨
      evalTwo (fun q => algebraMap M31 QM31 (cosetNode (coset4Tuple x.queries q)))
        (chalVecOf x) g4aB0Poly.det = 0 := by
    intro x hdet
    by_cases ht0 : x.t0 * x.t0 + 1 = 0
    · exact Or.inl (Or.inl ht0)
    · by_cases ht1 : x.t1 * x.t1 + 1 = 0
      · exact Or.inl (Or.inr ht1)
      · right
        rw [g4aB0Poly_eval_det fallback x ht0 ht1, hdet, mul_zero]
  refine (failFrac_mono _ _ hsplit).trans ((failFrac_or_le _ _).trans (add_le_add g4a_t01_bad_failFrac_le ?_))
  rw [failFrac_of_queries_chal12 (fun q y =>
    evalTwo (fun i => algebraMap M31 QM31 (cosetNode (coset4Tuple q i))) y g4aB0Poly.det = 0)]
  exact (failFrac_dec_irrel _ _ _).trans_le
    (failFrac_coset4_two_block_sz_le
      (fun k => algebraMap M31 QM31 (cosetNode k))
      (algebraMap_m31_qm31_injective.comp cosetNode_injective)
      g4aB0Poly.det 763 2043
      g4aB0Poly_totalDegree g4aB0Poly_coeffDeg g4aB0Poly_det_ne_zero)

/-! ## 8. Main `G4a` bound (`≤ 21 / 1000`) and updated 5-open-guard union bound -/

/-- **G4a CLOSED unconditionally on `AttemptChallenge`**:
The real fraction of challenge tuples failing `G4aAt 0 (matricesFixed (issuedOf fallback x))`
is at most `21 / 1000` (`0.0205`). -/
theorem g4a_real_failFrac_le (fallback : QM31 × QM31) :
    failFrac (fun x : AttemptChallenge =>
      ¬ PTOP.EndLinkPivot.G4aAt 0 (matricesFixed (issuedOf fallback x))) ≤
      (21 : NNRat) / 1000 := by
  have hmono : ∀ x : AttemptChallenge,
      ¬ PTOP.EndLinkPivot.G4aAt 0 (matricesFixed (issuedOf fallback x)) →
      (g4aV1Mat (fun q => cosetNode (coset4Tuple x.queries q))).det = 0 ∨
      (g4aB0Mat fallback x).det = 0 := by
    intro x hfail
    by_contra h
    push Not at h
    exact hfail (g4a_of_v1_b0_det_ne_zero fallback x h.1 h.2)
  have hsum : failFrac (fun x : AttemptChallenge =>
      ¬ PTOP.EndLinkPivot.G4aAt 0 (matricesFixed (issuedOf fallback x))) ≤
      ((1001 : NNRat) / 1000) * ((577 : NNRat) / 65536) +
      ((4 : NNRat) / ((FieldInstance54.P : NNRat) ^ 4) +
       ((1001 : NNRat) / 1000) *
         ((763 : NNRat) / 65536 + (2043 : NNRat) / ((FieldInstance54.P : NNRat) ^ 4))) :=
    (failFrac_mono _ _ hmono).trans
      ((failFrac_or_le _ _).trans (add_le_add g4a_v1_real_failFrac_le (g4a_b0_real_failFrac_le fallback)))
  refine hsum.trans ?_
  have hPge : (1000000000 : NNRat) ≤ (FieldInstance54.P : NNRat) := by
    unfold FieldInstance54.P; norm_num
  have hP4ge : (1000000000 : NNRat) ^ 4 ≤ (FieldInstance54.P : NNRat) ^ 4 :=
    pow_le_pow_left₀ (by positivity) hPge 4
  have hP4pos : (0 : NNRat) < (FieldInstance54.P : NNRat) ^ 4 := by
    have : (0 : NNRat) < (1000000000 : NNRat) ^ 4 := by positivity
    exact lt_of_lt_of_le this hP4ge
  have hp4_1 : (4 : NNRat) / ((FieldInstance54.P : NNRat) ^ 4) ≤ (1 : NNRat) / 1000000 := by
    rw [div_le_div_iff₀ hP4pos (by positivity)]
    calc (4 : NNRat) * 1000000 ≤ (1000000000 : NNRat) ^ 4 := by norm_num
      _ ≤ 1 * (FieldInstance54.P : NNRat) ^ 4 := by simpa using hP4ge
  have hp4_2 : (2043 : NNRat) / ((FieldInstance54.P : NNRat) ^ 4) ≤ (1 : NNRat) / 1000000 := by
    rw [div_le_div_iff₀ hP4pos (by positivity)]
    calc (2043 : NNRat) * 1000000 ≤ (1000000000 : NNRat) ^ 4 := by norm_num
      _ ≤ 1 * (FieldInstance54.P : NNRat) ^ 4 := by simpa using hP4ge
  have h1 : ((1001 : NNRat) / 1000) * ((577 : NNRat) / 65536) +
      ((4 : NNRat) / ((FieldInstance54.P : NNRat) ^ 4) +
       ((1001 : NNRat) / 1000) *
         ((763 : NNRat) / 65536 + (2043 : NNRat) / ((FieldInstance54.P : NNRat) ^ 4))) ≤
      ((1001 : NNRat) / 1000) * ((577 : NNRat) / 65536) +
      ((1 : NNRat) / 1000000 +
       ((1001 : NNRat) / 1000) * ((763 : NNRat) / 65536 + (1 : NNRat) / 1000000)) :=
    add_le_add le_rfl (add_le_add hp4_1 (mul_le_mul_of_nonneg_left (add_le_add le_rfl hp4_2) (by positivity)))
  refine h1.trans ?_
  have hnum : ((1001 : NNRat) / 1000) * ((577 : NNRat) / 65536) +
      ((1 : NNRat) / 1000000 +
       ((1001 : NNRat) / 1000) * ((763 : NNRat) / 65536 + (1 : NNRat) / 1000000)) =
      (5240121631 : NNRat) / 256000000000 := by norm_num
  rw [hnum, div_le_div_iff₀ (by positivity) (by positivity)]
  norm_num

private theorem failFrac_union9_le {α : Type*} [Fintype α]
    (Q1 Q2 Q3 Q4 Q5 Q6 Q7 Q8 Q9 : α → Prop)
    [DecidablePred Q1] [DecidablePred Q2] [DecidablePred Q3] [DecidablePred Q4]
    [DecidablePred Q5] [DecidablePred Q6] [DecidablePred Q7] [DecidablePred Q8]
    [DecidablePred Q9]
    [DecidablePred (fun x => Q1 x ∨ Q2 x ∨ Q3 x ∨ Q4 x ∨ Q5 x ∨ Q6 x ∨ Q7 x ∨ Q8 x ∨ Q9 x)] :
    failFrac (fun x => Q1 x ∨ Q2 x ∨ Q3 x ∨ Q4 x ∨ Q5 x ∨ Q6 x ∨ Q7 x ∨ Q8 x ∨ Q9 x) ≤
      failFrac Q1 + (failFrac Q2 + (failFrac Q3 + (failFrac Q4 + (failFrac Q5 +
        (failFrac Q6 + (failFrac Q7 + (failFrac Q8 + failFrac Q9))))))) := by
  have h1 := failFrac_or_le Q1 (fun x => Q2 x ∨ Q3 x ∨ Q4 x ∨ Q5 x ∨ Q6 x ∨ Q7 x ∨ Q8 x ∨ Q9 x)
  have h2 := failFrac_or_le Q2 (fun x => Q3 x ∨ Q4 x ∨ Q5 x ∨ Q6 x ∨ Q7 x ∨ Q8 x ∨ Q9 x)
  have h3 := failFrac_or_le Q3 (fun x => Q4 x ∨ Q5 x ∨ Q6 x ∨ Q7 x ∨ Q8 x ∨ Q9 x)
  have h4 := failFrac_or_le Q4 (fun x => Q5 x ∨ Q6 x ∨ Q7 x ∨ Q8 x ∨ Q9 x)
  have h5 := failFrac_or_le Q5 (fun x => Q6 x ∨ Q7 x ∨ Q8 x ∨ Q9 x)
  have h6 := failFrac_or_le Q6 (fun x => Q7 x ∨ Q8 x ∨ Q9 x)
  have h7 := failFrac_or_le Q7 (fun x => Q8 x ∨ Q9 x)
  have h8 := failFrac_or_le Q8 Q9
  exact (failFrac_dec_irrel _ _ _).trans_le
    (h1.trans (add_le_add le_rfl (h2.trans (add_le_add le_rfl (h3.trans (add_le_add le_rfl
      (h4.trans (add_le_add le_rfl (h5.trans (add_le_add le_rfl (h6.trans (add_le_add le_rfl
        (h7.trans (add_le_add le_rfl h8))))))))))))))

private theorem failFrac_union5_le {α : Type*} [Fintype α]
    (Q1 Q2 Q3 Q4 Q5 : α → Prop)
    [DecidablePred Q1] [DecidablePred Q2] [DecidablePred Q3] [DecidablePred Q4] [DecidablePred Q5]
    [DecidablePred (fun x => Q1 x ∨ Q2 x ∨ Q3 x ∨ Q4 x ∨ Q5 x)] :
    failFrac (fun x => Q1 x ∨ Q2 x ∨ Q3 x ∨ Q4 x ∨ Q5 x) ≤
      failFrac Q1 + (failFrac Q2 + (failFrac Q3 + (failFrac Q4 + failFrac Q5))) := by
  have h1 := failFrac_or_le Q1 (fun x => Q2 x ∨ Q3 x ∨ Q4 x ∨ Q5 x)
  have h2 := failFrac_or_le Q2 (fun x => Q3 x ∨ Q4 x ∨ Q5 x)
  have h3 := failFrac_or_le Q3 (fun x => Q4 x ∨ Q5 x)
  have h4 := failFrac_or_le Q4 Q5
  exact (failFrac_dec_irrel _ _ _).trans_le
    (h1.trans (add_le_add le_rfl (h2.trans (add_le_add le_rfl (h3.trans (add_le_add le_rfl h4))))))

/-- **Updated G34 real-event per-attempt union bound (10 guards CLOSED, 5 open)**:
Discharges all 8 Step-3 closed guards (`≤ 3/1000`), eliminates `early16` (`0` cost via
`traceGuard_imp_early16`), and closes `G4aAt 0` (`≤ 21/1000`). Only FIVE individual real-event
open guard hypotheses remain: `earlySearch`, `traceGuard`, `G4b`, `G4d`, `G4eTailPass`. -/
theorem real_perAttempt_refusal_bound_of_five_open_guards
    (fallback : QM31 × QM31) (badPole : QM31 → Finset QM31)
    (hpole : ∀ lam : QM31, (badPole lam).card ≤ 4096)
    (pGuard3 pTrace pG4b pG4d pG4eTail : NNRat)
    (hGuard3  : failFrac (fun x : AttemptChallenge => ¬ PTOP.GuardModel.earlySearch (issuedOf fallback x)) ≤ pGuard3)
    (hTrace   : failFrac (fun x : AttemptChallenge => ¬ PTOP.GuardModel.traceGuard (issuedOf fallback x)) ≤ pTrace)
    (hG4b     : failFrac (fun x : AttemptChallenge => ¬ PTOP.EndLink.G4b (matricesFixed (issuedOf fallback x))) ≤ pG4b)
    (hG4d     : failFrac (fun x : AttemptChallenge => ¬ PTOP.EndLink.G4d (matricesFixed (issuedOf fallback x))) ≤ pG4d)
    (hG4eTail : failFrac (fun x : AttemptChallenge => ¬ G4eTailPass (matricesFixed (issuedOf fallback x))) ≤ pG4eTail) :
    failFrac (Refused fallback badPole) ≤
      (24 : NNRat) / 1000 + pGuard3 + pTrace + pG4b + pG4d + pG4eTail := by
  let C1 : AttemptChallenge → Prop := fun x => x.chi ∈ badPole x.lam
  let C2 : AttemptChallenge → Prop := fun x => circleOf fallback x.t0 = circleOf fallback x.t1
  let C3 : AttemptChallenge → Prop := fun x => ¬ ExtraFullRank (x.alpha 8) (x.alpha 9)
  let C4 : AttemptChallenge → Prop := fun x => ¬ PTOP.EndLink.row0Inactive (matricesFixed (issuedOf fallback x))
  let C5 : AttemptChallenge → Prop := fun x => ¬ PTOP.EndLink.G4c (matricesFixed (issuedOf fallback x))
  let C6 : AttemptChallenge → Prop := fun x => ¬ PTOP.EndLink.scheduledChart ((matricesFixed (issuedOf fallback x)).interpolation 0)
  let C7 : AttemptChallenge → Prop := fun x => ¬ PTOP.EndLink.scheduledChart ((matricesFixed (issuedOf fallback x)).interpolation 1)
  let C8 : AttemptChallenge → Prop := fun x => ¬ PTOP.GuardModel.NonDegenerate (issuedOf fallback x)
  let C9 : AttemptChallenge → Prop := fun x => ¬ PTOP.EndLinkPivot.G4aAt 0 (matricesFixed (issuedOf fallback x))
  let O1 : AttemptChallenge → Prop := fun x => ¬ PTOP.GuardModel.earlySearch (issuedOf fallback x)
  let O2 : AttemptChallenge → Prop := fun x => ¬ PTOP.GuardModel.traceGuard (issuedOf fallback x)
  let O3 : AttemptChallenge → Prop := fun x => ¬ PTOP.EndLink.G4b (matricesFixed (issuedOf fallback x))
  let O4 : AttemptChallenge → Prop := fun x => ¬ PTOP.EndLink.G4d (matricesFixed (issuedOf fallback x))
  let O5 : AttemptChallenge → Prop := fun x => ¬ G4eTailPass (matricesFixed (issuedOf fallback x))
  let ClosedEv : AttemptChallenge → Prop := fun x => C1 x ∨ C2 x ∨ C3 x ∨ C4 x ∨ C5 x ∨ C6 x ∨ C7 x ∨ C8 x ∨ C9 x
  let OpenEv : AttemptChallenge → Prop := fun x => O1 x ∨ O2 x ∨ O3 x ∨ O4 x ∨ O5 x
  have href_mono : ∀ x : AttemptChallenge, Refused fallback badPole x → ClosedEv x ∨ OpenEv x := by
    intro x hx
    rw [refused_iff_real_guards] at hx
    rcases hx with h | h | h | he16 | h | h | h | h | h | h | h | hg4e | h
    · exact Or.inl (Or.inl h)
    · exact Or.inl (Or.inr (Or.inl h))
    · exact Or.inl (Or.inr (Or.inr (Or.inl h)))
    · exact Or.inr (Or.inr (Or.inl fun ht => he16 (traceGuard_imp_early16 _ ht)))
    · exact Or.inr (Or.inl h)
    · exact Or.inr (Or.inr (Or.inl h))
    · exact Or.inl (Or.inr (Or.inr (Or.inr (Or.inl h))))
    · exact Or.inl (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr h))))))))
    · exact Or.inr (Or.inr (Or.inr (Or.inl h)))
    · exact Or.inl (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h)))))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h))))
    · by_cases h0 : PTOP.EndLink.scheduledChart ((matricesFixed (issuedOf fallback x)).interpolation 0)
      · by_cases h1 : PTOP.EndLink.scheduledChart ((matricesFixed (issuedOf fallback x)).interpolation 1)
        · by_cases ht : G4eTailPass (matricesFixed (issuedOf fallback x))
          · exact False.elim (hg4e (g4e_of_charts_and_tail _ h0 h1 ht))
          · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ht))))
        · exact Or.inl (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h1)))))))
      · exact Or.inl (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h0))))))
    · exact Or.inl (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h))))))))
  have hClosed9 : failFrac ClosedEv ≤ (24 : NNRat) / 1000 := by
    have hu := failFrac_union9_le C1 C2 C3 C4 C5 C6 C7 C8 C9
    have hb : failFrac C1 + (failFrac C2 + (failFrac C3 + (failFrac C4 + (failFrac C5 +
        (failFrac C6 + (failFrac C7 + (failFrac C8 + failFrac C9))))))) ≤
        (4096 : NNRat) / (FieldInstance54.P : NNRat) ^ 4 +
        ((3 : NNRat) / (FieldInstance54.P : NNRat) ^ 4 +
         ((42 : NNRat) / (FieldInstance54.P : NNRat) +
          (0 + ((1 : NNRat) / (FieldInstance54.P : NNRat) ^ 4 +
           (0 + ((693 : NNRat) / 262143 +
            ((2 : NNRat) / (FieldInstance54.P : NNRat) ^ 4 + (21 : NNRat) / 1000))))))) :=
      add_le_add (pole_real_failFrac_le badPole hpole)
        (add_le_add (eqCircle_real_failFrac_le fallback)
          (add_le_add extraMask_real_failFrac_le
            (add_le_add (le_of_eq (row0Inactive_real_failFrac_eq_zero fallback))
              (add_le_add (le_of_eq (g4c_real_failFrac_eq fallback))
                (add_le_add (le_of_eq (g4e_f0_chart_real_failFrac_eq_zero fallback))
                  (add_le_add (g4e_f1_chart_real_failFrac_le fallback)
                    (add_le_add (nonDegenerate_real_failFrac_le fallback)
                      (g4a_real_failFrac_le fallback))))))))
    refine (hu.trans hb).trans ?_
    have heq :
        (4096 : NNRat) / (FieldInstance54.P : NNRat) ^ 4 +
        ((3 : NNRat) / (FieldInstance54.P : NNRat) ^ 4 +
         ((42 : NNRat) / (FieldInstance54.P : NNRat) +
          (0 + ((1 : NNRat) / (FieldInstance54.P : NNRat) ^ 4 +
           (0 + ((693 : NNRat) / 262143 +
            ((2 : NNRat) / (FieldInstance54.P : NNRat) ^ 4 + (21 : NNRat) / 1000))))))) =
        closedRefusalBound + (21 : NNRat) / 1000 := by
      unfold closedRefusalBound; ring
    rw [heq]
    calc closedRefusalBound + (21 : NNRat) / 1000
        ≤ (3 : NNRat) / 1000 + (21 : NNRat) / 1000 := add_le_add closedRefusalBound_le_three_thousandths le_rfl
      _ = (24 : NNRat) / 1000 := by norm_num
  have hOpen5 : failFrac OpenEv ≤ pGuard3 + (pTrace + (pG4b + (pG4d + pG4eTail))) :=
    (failFrac_union5_le O1 O2 O3 O4 O5).trans
      (add_le_add hGuard3 (add_le_add hTrace (add_le_add hG4b (add_le_add hG4d hG4eTail))))
  have htot := (failFrac_mono _ _ href_mono).trans ((failFrac_or_le ClosedEv OpenEv).trans (add_le_add hClosed9 hOpen5))
  have hassoc : ∀ a b c d e f : NNRat, a + (b + (c + (d + (e + f)))) = a + b + c + d + e + f :=
    fun _ _ _ _ _ _ => by ring
  exact htot.trans_eq (hassoc _ _ _ _ _ _)

#print axioms traceGuard_imp_early16
#print axioms g4a_v1_real_failFrac_le
#print axioms g4a_b0_real_failFrac_le
#print axioms g4a_real_failFrac_le
#print axioms real_perAttempt_refusal_bound_of_five_open_guards

end AspisG34.G4a
end
