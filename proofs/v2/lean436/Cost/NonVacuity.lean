import Cost.Security

/-!
# Concrete non-vacuity instances on real Aspis V2 data

Instantiates every headline theorem in `Cost/` on real Aspis V2 parameters
(`M = ZMod (2^31 - 1)`, `F = AdjoinRoot (X^5 - X - 6)`, `G = AdjoinRoot (Y^2 + 1)`,
`N = 2^21`, `21` queries, `27` base / `30` total columns, `256 × 364` matrix,
V2 circle generator `(2, 1268011823)`, real `TABLE_A`/`TABLE_B` factor tables,
and a 21-level binary Merkle log) so no headline theorem can hold vacuously.
-/

namespace V2.Cost.NonVacuity

open Polynomial Finset
open V2.Sound V2.Sound.IOP V2.Sound.RO V2.Cost V2.Cost.CostM V2.Cost.Security
open scoped Classical V2.Sound.Concrete
set_option autoImplicit false

/-! ### Part 1: Concrete `F5` and `G10` arithmetic non-vacuity -/

def sampleF5A : F5 := ⟨1, 2, 3, 4, 5⟩
def sampleF5B : F5 := ⟨7, 11, 13, 17, 19⟩
def sampleG10A : G10 := ⟨sampleF5A, sampleF5B⟩
def sampleG10B : G10 := ⟨sampleF5A, sampleF5B⟩

theorem nonvacuity_field_arithmetic :
    (F5.mulM sampleF5A sampleF5B).cost.fieldOps = 53 ∧
    (F5.mulM sampleF5A sampleF5B).val.toF = sampleF5A.toF * sampleF5B.toF ∧
    (F5.mulM sampleF5A sampleF5B).val ≠ F5.zero ∧
    (G10.mulM sampleG10A sampleG10B).cost.fieldOps = 222 ∧
    (G10.mulM sampleG10A sampleG10B).val.toG = sampleG10A.toG * sampleG10B.toG ∧
    (G10.mulM sampleG10A sampleG10B).val ≠ G10.zero := by
  refine ⟨F5.mulM_fieldOps _ _, F5.toF_mulM _ _, ?_,
    G10.mulM_fieldOps _ _, G10.toG_mulM _ _, ?_⟩
  · intro h
    have h0 := congrArg F5.c0 h
    revert h0; decide
  · intro h
    have h0 := congrArg (fun x => x.lo.c0) h
    revert h0; decide

/-! ### Part 2: Concrete 21-level clean binary Merkle log and trie non-vacuity -/

/-- Distinct concrete 256-bit digests `d_0, ..., d_22` (`d_k = k + 1` in `Fin (2^256)`). -/
def sampleDigest (k : ℕ) : Digest :=
  ⟨(k + 1) % radix, Nat.mod_lt _ (by unfold radix; positivity)⟩

private theorem sampleDigest_val {k : ℕ} (hk : k < 250) :
    (sampleDigest k).val = k + 1 := by
  unfold sampleDigest radix
  exact Nat.mod_eq_of_lt (by omega)

theorem sampleDigest_inj {j k : ℕ} (hj : j < 250) (hk : k < 250)
    (h : sampleDigest j = sampleDigest k) : j = k := by
  have hv := congrArg Fin.val h
  rw [sampleDigest_val hj, sampleDigest_val hk] at hv
  omega

def sampleLeafBytes : Exchange.Bytes := List.replicate 108 (1 : UInt8)

/-- 22-entry clean Merkle log: leaf `d_0` plus 21 internal nodes `d_1..d_21`,
each chaining `(d_k, d_k) ↦ d_{k+1}` on the all-`false` 21-bit path. -/
def sampleMerkleLog : ℕ → Log Exchange.Bytes Unit
  | 0 => [(.leaf sampleLeafBytes, sampleDigest 0, ())]
  | k + 1 => (.parent (sampleDigest k) (sampleDigest k), sampleDigest (k + 1), ()) :: sampleMerkleLog k

def log21 : Log Exchange.Bytes Unit := sampleMerkleLog 21

theorem log21_length : log21.length = 22 := rfl

private theorem mem_marked_sampleMerkleLog (n : ℕ) (d : Digest) :
    d ∈ marked (sampleMerkleLog n) → ∃ j ≤ n, d = sampleDigest j := by
  induction n with
  | zero =>
    intro hd
    simp only [sampleMerkleLog, marked, refs, Finset.union_empty, Finset.mem_insert,
      Finset.notMem_empty, or_false] at hd
    exact ⟨0, le_rfl, hd⟩
  | succ n ih =>
    intro hd
    simp only [sampleMerkleLog, marked, refs, Finset.mem_insert, Finset.mem_union,
      Finset.mem_singleton] at hd
    rcases hd with rfl | (rfl | rfl) | hm
    · exact ⟨n + 1, le_rfl, rfl⟩
    · exact ⟨n, Nat.le_succ n, rfl⟩
    · exact ⟨n, Nat.le_succ n, rfl⟩
    · obtain ⟨j, hj, rfl⟩ := ih hm
      exact ⟨j, Nat.le_succ_of_le hj, rfl⟩

private theorem sampleMerkleLog_clean (n : ℕ) (hn : n ≤ 21) :
    Clean (fun (_ : Log Exchange.Bytes Unit) (_ : Key Exchange.Bytes) (_ : Unit) => False)
      (sampleMerkleLog n) := by
  induction n with
  | zero =>
    refine ⟨trivial, ?_, id⟩
    unfold RO.Safe
    simp [refs, marked]
  | succ n ih =>
    refine ⟨ih (by omega), ?_, id⟩
    intro hmem
    simp only [refs, Finset.mem_union, Finset.mem_insert, Finset.mem_singleton] at hmem
    rcases hmem with (heq | heq) | hm
    · have := sampleDigest_inj (by omega) (by omega) heq; omega
    · have := sampleDigest_inj (by omega) (by omega) heq; omega
    · obtain ⟨j, hj, heq⟩ := mem_marked_sampleMerkleLog n _ hm
      have := sampleDigest_inj (by omega) (by omega) heq; omega

private theorem opens_mono {P X : Type} {l₁ l₂ : Log P X}
    (hsub : ∀ e ∈ l₁, e ∈ l₂) {r : Digest} {bs : List Bool} {v : P}
    (hop : Opens l₁ r bs v) : Opens l₂ r bs v := by
  induction bs generalizing r with
  | nil =>
    obtain ⟨x, hx⟩ := hop
    exact ⟨x, hsub _ hx⟩
  | cons b bs ih =>
    obtain ⟨u, w, x, hx, hrest⟩ := hop
    exact ⟨u, w, x, hsub _ hx, ih hrest⟩

private theorem sampleMerkleLog_opens (n : ℕ) :
    Opens (sampleMerkleLog n) (sampleDigest n) (List.replicate n false) sampleLeafBytes := by
  induction n with
  | zero =>
    exact ⟨(), List.mem_cons_self⟩
  | succ n ih =>
    refine ⟨sampleDigest n, sampleDigest n, (), List.mem_cons_self, ?_⟩
    exact opens_mono (fun _ hx => List.mem_cons_of_mem _ hx) ih

theorem nonvacuity_trie_merkle :
    Clean (fun (_ : Log Exchange.Bytes Unit) (_ : Key Exchange.Bytes) (_ : Unit) => False) log21 ∧
    Opens log21 (sampleDigest 21) (List.replicate 21 false) sampleLeafBytes ∧
    (buildLogTrieM log21).cost.total = 22 * 513 ∧
    (trieDescendM (buildLogTrieM log21).val log21.length (sampleDigest 21)
      (List.replicate 21 false)).val = some sampleLeafBytes ∧
    (trieDescendM (buildLogTrieM log21).val log21.length (sampleDigest 21)
      (List.replicate 21 false)).cost.total ≤ 22 * lookupBeforeCost.total := by
  have hcl : Clean (fun (_ : Log Exchange.Bytes Unit) (_ : Key Exchange.Bytes) (_ : Unit) => False) log21 :=
    sampleMerkleLog_clean 21 le_rfl
  have hop : Opens log21 (sampleDigest 21) (List.replicate 21 false) sampleLeafBytes :=
    sampleMerkleLog_opens 21
  have hbuild : (buildLogTrieM log21).cost.total = 22 * 513 := by
    rw [buildLogTrieM_cost, log21_length, OpCost.total_smul, indexEntryCost_exact.2]
  have heq : (trieDescendM (buildLogTrieM log21).val log21.length (sampleDigest 21)
      (List.replicate 21 false)).val = some sampleLeafBytes := by
    have hsuf : ∃ newer, log21 = newer ++ log21 := ⟨[], rfl⟩
    rw [trieDescendM_eq_descend hcl hsuf]
    exact (RO.equivalent hcl (sampleDigest 21) (List.replicate 21 false) sampleLeafBytes).mpr hop
  have hcost : (trieDescendM (buildLogTrieM log21).val log21.length (sampleDigest 21)
      (List.replicate 21 false)).cost.total ≤ 22 * lookupBeforeCost.total := by
    have h1 := OpCost.total_le_of_le
      (trieDescendM_cost_le (buildLogTrieM log21).val log21.length (sampleDigest 21)
        (List.replicate 21 false))
    simpa [OpCost.total_smul] using h1
  exact ⟨hcl, hop, hbuild, heq, hcost⟩

/-! ### Part 3: Concrete `256 × 364` regular elimination non-vacuity -/

def sampleWitness : Witness M :=
  fun j r => ((j.val + 1) * (r.1.1.val + r.1.2.val + r.2.val + 1) : M)

/-- Concrete `256 × 364` augmented matrix `[I_256 | B]` over `M = ZMod (2^31 - 1)`. -/
def sampleAug : Dense.Aug M := fun r c =>
  match c with
  | .inl k => if r = k then 1 else 0
  | .inr ch => sampleWitness ch.1 (Payment.perm.symm (r, ch.2))

private theorem pivot_sampleAug_self (i : Mid) :
    Eliminate.pivot sampleAug i i = sampleAug := by
  funext r c
  simp only [Eliminate.pivot, Function.comp_apply, Equiv.swap_self, Equiv.refl_apply]
  by_cases hri : r = i
  · subst hri
    simp only [↓reduceIte, Pi.smul_apply, smul_eq_mul]
    have hdiag : sampleAug r (.inl r) = 1 := by simp [sampleAug]
    rw [hdiag, inv_one, one_mul]
  · simp only [hri, ↓reduceIte, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
    have hoff : sampleAug r (.inl i) = 0 := by simp [sampleAug, hri]
    rw [hoff, zero_mul, sub_zero]

private theorem sweep_sampleAug (l : List Mid) :
    Eliminate.sweep sampleAug l = some sampleAug := by
  induction l with
  | nil => rfl
  | cons i is ih =>
    simp only [Eliminate.sweep]
    have hdiag : decide (sampleAug i (.inl i) ≠ 0) = true := by
      simp [sampleAug]
    simp only [List.find?_cons, hdiag, pivot_sampleAug_self]
    exact ih

theorem nonvacuity_elim_256x364 :
    (solveM sampleAug Dense.order).val = some sampleAug ∧
    (readWitnessM Payment.perm sampleAug).val = sampleWitness ∧
    (solveM sampleAug Dense.order).cost.fieldOps ≤ 47617280 ∧
    (solveM sampleAug Dense.order).cost.total ≤ 95617536 ∧
    (readWitnessM Payment.perm sampleAug).cost.total = 27648 := by
  have hsol : (solveM sampleAug Dense.order).val = some sampleAug := by
    rw [solveM_val]
    exact sweep_sampleAug Dense.order
  have hread : (readWitnessM Payment.perm sampleAug).val = sampleWitness := by
    funext j r
    rw [readWitnessM_val]
    simp only [sampleAug, Prod.mk.eta, Equiv.symm_apply_apply]
  have hle := solveM_order_cost_le sampleAug
  have hf := OpCost.fieldOps_le_of_le hle
  rw [solveCost_fieldOps] at hf
  have ht := OpCost.total_le_of_le hle
  have hst : solveCost.total = 95617536 := rfl
  rw [hst] at ht
  have hrt : (readWitnessM Payment.perm sampleAug).cost.total = 27648 := by
    rw [readWitnessM_cost]; rfl
  exact ⟨hsol, hread, hf, ht, hrt⟩

/-! ### Part 4: Real V2 circle generator `(2, 1268011823)`, `TABLE_A`/`TABLE_B`, and `RealizesGeometry` -/

/-- Exact V2 circle generator `g = (2, 1268011823)` of order `2^31` in `M31²` (`proof128.py:40`). -/
def v2Gen : PointM := (2, 1268011823)

def pointMulM (a b : PointM) : PointM :=
  (a.1 * b.1 - a.2 * b.2, a.1 * b.2 + a.2 * b.1)

/-- Structural binary exponentiation over `k` bits (fast concrete evaluation). -/
def pointPowBits : ℕ → PointM → ℕ → PointM
  | 0, _, _ => (1, 0)
  | k + 1, p, n =>
    let half := pointPowBits k p (n / 2)
    let sq := pointMulM half half
    if n % 2 = 0 then sq else pointMulM p sq

/-- Unary structural circle power: kernel `whnf` never unfolds symbolic exponents. -/
def pointPowM (p : PointM) : ℕ → PointM
  | 0 => (1, 0)
  | n + 1 => pointMulM (pointPowM p n) p

private theorem pointMulM_one_left (a : PointM) : pointMulM (1, 0) a = a := by
  ext <;> (simp only [pointMulM]; ring)

private theorem pointMulM_one_right (a : PointM) : pointMulM a (1, 0) = a := by
  ext <;> (simp only [pointMulM]; ring)

private theorem pointMulM_comm (a b : PointM) : pointMulM a b = pointMulM b a := by
  ext <;> (simp only [pointMulM]; ring)

private theorem pointMulM_assoc (a b c : PointM) :
    pointMulM (pointMulM a b) c = pointMulM a (pointMulM b c) := by
  ext <;> (simp only [pointMulM]; ring)

private theorem pointPowM_add (p : PointM) (a b : ℕ) :
    pointPowM p (a + b) = pointMulM (pointPowM p a) (pointPowM p b) := by
  induction b with
  | zero => simp [pointPowM, pointMulM_one_right]
  | succ b ih =>
    rw [Nat.add_succ, pointPowM, pointPowM, ih, pointMulM_assoc]

private theorem pointPowBits_eq_pointPowM (k : ℕ) (p : PointM) (n : ℕ) :
    pointPowBits k p n = pointPowM p (n % 2 ^ k) := by
  induction k generalizing n with
  | zero => simp [pointPowBits, pointPowM, Nat.mod_one]
  | succ k ih =>
    simp only [pointPowBits]
    have hsplit : n % 2 ^ (k + 1) = (n / 2) % 2 ^ k + (n / 2) % 2 ^ k + n % 2 := by
      have h1 : n % 2 ^ (k + 1) = 2 * (n % 2 ^ (k + 1) / 2) + n % 2 ^ (k + 1) % 2 :=
        (Nat.div_add_mod _ 2).symm
      rw [h1, pow_succ', Nat.mod_mul_right_div_self, Nat.mod_mul_right_mod]
      omega
    split
    · rename_i heven
      rw [ih (n / 2), ← pointPowM_add, hsplit, heven, Nat.add_zero]
    · rename_i hodd
      have h1 : n % 2 = 1 := by omega
      rw [ih (n / 2), ← pointPowM_add, pointMulM_comm, ← pointPowM, hsplit, h1]

theorem v2Gen_norm : v2Gen.1 ^ 2 + v2Gen.2 ^ 2 = 1 := by decide

theorem v2Gen_pow30 : pointPowM v2Gen (2 ^ 30) = (-1, 0) := by
  have hmod : (2 ^ 30 : ℕ) % 2 ^ 31 = 2 ^ 30 := by decide
  rw [← hmod, ← pointPowBits_eq_pointPowM 31]
  decide

/-- `w`-bit reversal of `n` (`2 ^ w` on the left so kernel `Nat.mul` never expands symbolic bits). -/
def bitrev : ℕ → ℕ → ℕ
  | 0, _ => 0
  | w + 1, n => 2 ^ w * (n % 2) + bitrev w (n / 2)

private theorem bitrev_lt (w n : ℕ) : bitrev w n < 2 ^ w := by
  induction w generalizing n with
  | zero => simp [bitrev]
  | succ w ih =>
    simp only [bitrev]
    have h1 := ih (n / 2)
    have h2 : n % 2 ≤ 1 := by omega
    rw [pow_succ']
    nlinarith

private theorem bitrev_inj (w : ℕ) {a b : ℕ} (ha : a < 2 ^ w) (hb : b < 2 ^ w)
    (heq : bitrev w a = bitrev w b) : a = b := by
  induction w generalizing a b with
  | zero => omega
  | succ w ih =>
    simp only [bitrev] at heq
    have hlt_a := bitrev_lt w (a / 2)
    have hlt_b := bitrev_lt w (b / 2)
    have hmod : a % 2 = b % 2 := by
      rcases Nat.mod_two_eq_zero_or_one a with ha2 | ha2 <;>
        rcases Nat.mod_two_eq_zero_or_one b with hb2 | hb2 <;>
        simp only [ha2, hb2] at heq ⊢ <;> omega
    have hrem : bitrev w (a / 2) = bitrev w (b / 2) := by
      rw [hmod] at heq; omega
    have hdiv : a / 2 = b / 2 :=
      ih (by rw [pow_succ'] at ha; omega) (by rw [pow_succ'] at hb; omega) hrem
    omega

private theorem bitrev_split (n : ℕ) :
    bitrev 21 n = 2 ^ 10 * bitrev 11 (n % 2048) + bitrev 10 (n / 2048) := by
  have hgen : ∀ k m x, bitrev (k + m) x = 2 ^ m * bitrev k (x % 2 ^ k) + bitrev m (x / 2 ^ k) := by
    intro k
    induction k with
    | zero => intro m x; simp [bitrev]
    | succ k ih =>
      intro m x
      have hkm : k + 1 + m = (k + m) + 1 := by omega
      rw [hkm, bitrev, ih m (x / 2), bitrev]
      have hmod1 : x % 2 ^ (k + 1) % 2 = x % 2 := by
        rw [pow_succ', Nat.mod_mul_right_mod]
      have hdiv1 : x % 2 ^ (k + 1) / 2 = (x / 2) % 2 ^ k := by
        rw [pow_succ', Nat.mod_mul_right_div_self]
      have hdiv2 : x / 2 / 2 ^ k = x / 2 ^ (k + 1) := by
        rw [Nat.div_div_eq_div_mul, pow_succ']
      rw [hmod1, hdiv1, hdiv2]
      have hpow : 2 ^ (k + m) = 2 ^ m * 2 ^ k := by rw [pow_add, mul_comm]
      rw [hpow]; ring
  simpa using hgen 11 10 n

private theorem bitrev21_mul4 (v : ℕ) : bitrev 21 (4 * v) = bitrev 19 v := by
  simp only [bitrev]
  have h1 : (4 * v) % 2 = 0 := by omega
  have h2 : (4 * v) / 2 = 2 * v := by omega
  have h3 : (2 * v) % 2 = 0 := by omega
  have h4 : (2 * v) / 2 = v := by omega
  rw [h1, h2, h3, h4]
  simp

/-- Actual V2 `TABLE_A` (`2048` entries) and `TABLE_B` (`1024` entries) matching `proof128.py:399-405`. -/
def v2TableA (i : Fin 2048) : PointM := pointPowBits 31 v2Gen (128 + 2 ^ 19 * bitrev 11 i.val)
def v2TableB (j : Fin 1024) : PointM := pointPowBits 31 v2Gen (512 * bitrev 10 j.val)

private theorem v2TableA_eq (i : Fin 2048) :
    v2TableA i = pointPowM v2Gen (128 + 2 ^ 19 * bitrev 11 i.val) := by
  unfold v2TableA
  rw [pointPowBits_eq_pointPowM]
  have hb := bitrev_lt 11 i.val
  rw [Nat.mod_eq_of_lt (by omega)]

private theorem v2TableB_eq (j : Fin 1024) :
    v2TableB j = pointPowM v2Gen (512 * bitrev 10 j.val) := by
  unfold v2TableB
  rw [pointPowBits_eq_pointPowM]
  have hb := bitrev_lt 10 j.val
  rw [Nat.mod_eq_of_lt (by omega)]

private def dblM (x : M) : M := 2 * x ^ 2 - 1

private theorem mDouble_val_dblM (x : M) : (mDouble x).val = dblM x := by
  simp only [mDouble, bind_val, mMul, mAdd, mSub, dblM]
  ring

private theorem mDouble_val_eq_dblM {x y : M} (h : x = y) : (mDouble x).val = dblM y := by
  rw [h]; exact mDouble_val_dblM y

private theorem fibreGeomM_lineNode_val (tableA : Fin 2048 → PointM) (tableB : Fin 1024 → PointM)
    (u : Line₁) :
    (fibreGeomM tableA tableB u).val.lineNode =
      dblM (pointAtM tableA tableB (4 * u.1.val + u.2.val)).val.1 :=
  mDouble_val_dblM _

private theorem fibreGeomM_scales_val (tableA : Fin 2048 → PointM) (tableB : Fin 1024 → PointM)
    (u : Line₁) :
    let g := (fibreGeomM tableA tableB u).val
    let pu := (pointAtM tableA tableB (4 * u.1.val + u.2.val)).val
    let p0 := (pointAtM tableA tableB (4 * u.1.val)).val
    let p3 := (pointAtM tableA tableB (4 * u.1.val + 3)).val
    g.circleSc 0 = (4 : M)⁻¹ ∧
    g.circleSc 1 = (4 : M)⁻¹ * pu.2⁻¹ ∧
    g.circleSc 2 = (4 : M)⁻¹ * pu.1⁻¹ ∧
    g.circleSc 3 = (4 : M)⁻¹ * pu.1⁻¹ * pu.2⁻¹ ∧
    g.lineInvL0 = (dblM p0.1)⁻¹ ∧
    g.lineInvL3 = (dblM p3.1)⁻¹ ∧
    g.inv4 = (4 : M)⁻¹ ∧
    g.inv4Z = (4 : M)⁻¹ * (dblM (dblM p0.1))⁻¹ :=
  ⟨rfl, rfl, rfl, rfl,
   congrArg Inv.inv (mDouble_val_dblM _),
   congrArg Inv.inv (mDouble_val_dblM _),
   rfl,
   congrArg (fun t => (4 : M)⁻¹ * t⁻¹) (mDouble_val_eq_dblM (mDouble_val_dblM _))⟩

private theorem fibreGeomM_finalFacts_val (tableA : Fin 2048 → PointM) (tableB : Fin 1024 → PointM)
    (u : Line₁) (k : Fin 6) :
    (fibreGeomM tableA tableB u).val.finalFacts k =
      dblM^[k.val + 1] (dblM (dblM (pointAtM tableA tableB (4 * u.1.val)).val.1)) := by
  have hgen : ∀ (mD : M → M) (_hmD : ∀ t, mD t = dblM t) (x0 : M),
      let l0 := mD x0
      let z  := mD l0
      let f0 := mD z
      let f1 := mD f0
      let f2 := mD f1
      let f3 := mD f2
      let f4 := mD f3
      let f5 := mD f4
      (match k.val with
       | 0 => f0
       | 1 => f1
       | 2 => f2
       | 3 => f3
       | 4 => f4
       | _ => f5) = dblM^[k.val + 1] (dblM (dblM x0)) := by
    intro mD hmD x0
    have hfun : mD = dblM := funext hmD
    subst hfun
    fin_cases k <;> rfl
  exact hgen (fun t => (mDouble t).val) mDouble_val_dblM
    (pointAtM tableA tableB (4 * u.1.val)).val.1

private theorem doublingFactors8M_val (x : M) (k : Fin 8) :
    (doublingFactors8M x).val k = dblM^[k.val] x := by
  fin_cases k
  · rfl
  · exact mDouble_val_dblM x
  · exact mDouble_val_eq_dblM (mDouble_val_dblM x)
  · exact mDouble_val_eq_dblM (mDouble_val_eq_dblM (mDouble_val_dblM x))
  · exact mDouble_val_eq_dblM (mDouble_val_eq_dblM (mDouble_val_eq_dblM (mDouble_val_dblM x)))
  · exact mDouble_val_eq_dblM (mDouble_val_eq_dblM (mDouble_val_eq_dblM (mDouble_val_eq_dblM (mDouble_val_dblM x))))
  · exact mDouble_val_eq_dblM (mDouble_val_eq_dblM (mDouble_val_eq_dblM (mDouble_val_eq_dblM (mDouble_val_eq_dblM (mDouble_val_dblM x)))))
  · exact mDouble_val_eq_dblM (mDouble_val_eq_dblM (mDouble_val_eq_dblM (mDouble_val_eq_dblM (mDouble_val_eq_dblM (mDouble_val_eq_dblM (mDouble_val_dblM x))))))

private theorem fibreGeomM_line_indep (tableA : Fin 2048 → PointM) (tableB : Fin 1024 → PointM)
    (v : Line₂) (a : Lane) :
    let g := (fibreGeomM tableA tableB (v, a)).val
    let g0 := (fibreGeomM tableA tableB (v, 0)).val
    g.lineInvL0 = g0.lineInvL0 ∧ g.lineInvL3 = g0.lineInvL3 ∧
    g.inv4 = g0.inv4 ∧ g.inv4Z = g0.inv4Z ∧ g.finalFacts = g0.finalFacts := by
  obtain ⟨_, _, _, _, hl0, hl3, hi4, hi4z⟩ := fibreGeomM_scales_val tableA tableB (v, a)
  obtain ⟨_, _, _, _, hl0', hl3', hi4', hi4z'⟩ := fibreGeomM_scales_val tableA tableB (v, 0)
  refine ⟨hl0.trans hl0'.symm, hl3.trans hl3'.symm, hi4.trans hi4'.symm, hi4z.trans hi4z'.symm, ?_⟩
  funext k
  exact (fibreGeomM_finalFacts_val tableA tableB (v, a) k).trans
    (fibreGeomM_finalFacts_val tableA tableB (v, 0) k).symm

/-! Algebraic verification directly in `G = AdjoinRoot (Y^2 + 1 : F[X])` that `v2TableA`
and `v2TableB` generate `2^21` distinct coset points with nonzero coordinates and nodes. -/

section AlgebraicGeometry
noncomputable section

private def embedM (x : M) : G := algebraMap F G (algebraMap M F x)

private theorem embedM_inj : Function.Injective embedM :=
  (algebraMap F G).injective.comp (algebraMap M F).injective

private theorem embedM_add (a b : M) : embedM (a + b) = embedM a + embedM b := by
  unfold embedM; rw [map_add, map_add]

private theorem embedM_sub (a b : M) : embedM (a - b) = embedM a - embedM b := by
  unfold embedM; rw [map_sub, map_sub]

private theorem embedM_mul (a b : M) : embedM (a * b) = embedM a * embedM b := by
  unfold embedM; rw [map_mul, map_mul]

private theorem embedM_pow (a : M) (n : ℕ) : embedM (a ^ n) = (embedM a) ^ n := by
  unfold embedM; rw [map_pow, map_pow]

private theorem embedM_zero : embedM 0 = 0 := by unfold embedM; rw [map_zero, map_zero]
private theorem embedM_one : embedM 1 = 1 := by unfold embedM; rw [map_one, map_one]
private theorem embedM_neg (a : M) : embedM (-a) = -embedM a := by unfold embedM; rw [map_neg, map_neg]
private theorem embedM_inv (a : M) : embedM a⁻¹ = (embedM a)⁻¹ := by unfold embedM; rw [map_inv₀, map_inv₀]
private theorem embedM_two : embedM (2 : M) = (2 : G) := by unfold embedM; rw [map_ofNat, map_ofNat]

private theorem embedM_ne_zero {a : M} (ha : a ≠ 0) : embedM a ≠ 0 := by
  intro h; exact ha (embedM_inj (h.trans embedM_zero.symm))

private def iG : G := AdjoinRoot.root (quadratic F)

private theorem iG_sq : iG ^ 2 = -1 := by
  have h : eval₂ (AdjoinRoot.of (quadratic F)) iG (X ^ 2 - C (-1 : F)) = 0 :=
    AdjoinRoot.eval₂_root (quadratic F)
  rw [eval₂_sub, eval₂_X_pow, eval₂_C, map_neg, map_one, sub_neg_eq_add] at h
  exact eq_neg_of_add_eq_zero_left h

private def toG2 (p : PointM) : G := embedM p.1 + embedM p.2 * iG

private theorem toG2_mul (a b : PointM) : toG2 (pointMulM a b) = toG2 a * toG2 b := by
  simp only [toG2, pointMulM, embedM_sub, embedM_add, embedM_mul]
  have h := iG_sq
  linear_combination -(embedM a.2 * embedM b.2) * h

private theorem toG2_pow (p : PointM) (n : ℕ) :
    toG2 (pointPowM p n) = (toG2 p) ^ n := by
  induction n with
  | zero => simp [pointPowM, toG2, embedM_one, embedM_zero]
  | succ n ih => rw [pointPowM, toG2_mul, ih, pow_succ]

private def ζG : G := toG2 v2Gen
private def ζGInv : G := toG2 (v2Gen.1, -v2Gen.2)

private theorem ζG_mul_inv : ζG * ζGInv = 1 := by
  rw [ζG, ζGInv, ← toG2_mul]
  have h : pointMulM v2Gen (v2Gen.1, -v2Gen.2) = (1, 0) := by decide
  rw [h]; simp [toG2, embedM_one, embedM_zero]

private theorem ζG_pow30 : ζG ^ (2 ^ 30) = -1 := by
  rw [ζG, ← toG2_pow, v2Gen_pow30]
  simp [toG2, embedM_neg, embedM_one, embedM_zero]

private theorem ζG_pow31 : ζG ^ (2 ^ 31) = 1 := by
  rw [show (2 ^ 31 : ℕ) = 2 ^ 30 * 2 by decide, pow_mul, ζG_pow30]
  norm_num

private theorem two_ne_zero_M : (2 : M) ≠ 0 := by decide

private theorem two_ne_zero_G : (2 : G) ≠ 0 := by
  rw [← embedM_two]
  exact embedM_ne_zero two_ne_zero_M

private theorem orderOf_ζG : orderOf ζG = 2 ^ 31 := by
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  apply orderOf_eq_prime_pow
  · rw [ζG_pow30]
    intro h
    have h2 : (2 : G) = 0 := by linear_combination -h
    exact two_ne_zero_G h2
  · exact ζG_pow31

private theorem pointPowM_toG2_parts (k : ℕ) :
    embedM (pointPowM v2Gen k).1 = (ζG ^ k + ζGInv ^ k) / 2 ∧
    embedM (pointPowM v2Gen k).2 * iG = (ζG ^ k - ζGInv ^ k) / 2 := by
  have hconj : ∀ (p : PointM) (n : ℕ),
      ((pointPowM p n).1, -(pointPowM p n).2) = pointPowM (p.1, -p.2) n := by
    intro p n
    induction n with
    | zero => simp [pointPowM]
    | succ n ih =>
      simp only [pointPowM, pointMulM]
      have h1 := congrArg Prod.fst ih
      have h2 := congrArg Prod.snd ih
      dsimp only at h1 h2
      ext <;> dsimp only
      · rw [← h1, ← h2]; ring
      · rw [← h1, ← h2]; ring
  have hplus : embedM (pointPowM v2Gen k).1 + embedM (pointPowM v2Gen k).2 * iG = ζG ^ k :=
    toG2_pow v2Gen k
  have hminus : embedM (pointPowM v2Gen k).1 - embedM (pointPowM v2Gen k).2 * iG = ζGInv ^ k := by
    have h := congrArg toG2 (hconj v2Gen k)
    rw [toG2_pow] at h
    change embedM (pointPowM v2Gen k).1 + embedM (-(pointPowM v2Gen k).2) * iG = ζGInv ^ k at h
    rw [embedM_neg, neg_mul, ← sub_eq_add_neg] at h
    exact h
  have h2 := two_ne_zero_G
  constructor
  · exact (eq_div_iff h2).mpr (by linear_combination hplus + hminus)
  · exact (eq_div_iff h2).mpr (by linear_combination hplus - hminus)

private theorem double_pointPowM_x (k : ℕ) :
    dblM (pointPowM v2Gen k).1 = (pointPowM v2Gen (2 * k)).1 := by
  apply embedM_inj
  have hmap : embedM (dblM (pointPowM v2Gen k).1) =
      2 * (embedM (pointPowM v2Gen k).1) ^ 2 - 1 := by
    rw [dblM, embedM_sub, embedM_mul, embedM_two, embedM_pow, embedM_one]
  rw [hmap, (pointPowM_toG2_parts k).1, (pointPowM_toG2_parts (2 * k)).1]
  have h2 := two_ne_zero_G
  have hinv : ζG ^ k * ζGInv ^ k = 1 := by
    rw [← mul_pow, ζG_mul_inv, one_pow]
  have hp1 : ζG ^ (2 * k) = (ζG ^ k) ^ 2 := by rw [mul_comm, pow_mul]
  have hp2 : ζGInv ^ (2 * k) = (ζGInv ^ k) ^ 2 := by rw [mul_comm, pow_mul]
  rw [hp1, hp2]
  field_simp [h2]
  linear_combination 2 * hinv

private theorem pointPowM_x_eq_iff {k l : ℕ}
    (h : (pointPowM v2Gen k).1 = (pointPowM v2Gen l).1) :
    k ≡ l [MOD 2 ^ 31] ∨ 2 ^ 31 ∣ k + l := by
  have hc := congrArg embedM h
  rw [(pointPowM_toG2_parts k).1, (pointPowM_toG2_parts l).1] at hc
  have h2 := two_ne_zero_G
  have hsum : ζG ^ k + ζGInv ^ k = ζG ^ l + ζGInv ^ l := (div_left_inj' h2).mp hc
  have hk : ζG ^ k * ζGInv ^ k = 1 := by rw [← mul_pow, ζG_mul_inv, one_pow]
  have hl : ζG ^ l * ζGInv ^ l = 1 := by rw [← mul_pow, ζG_mul_inv, one_pow]
  have hmul : (ζG ^ k - ζG ^ l) * (ζG ^ k * ζG ^ l - 1) = 0 := by
    have h' := congrArg (fun t => t * ζG ^ k * ζG ^ l) hsum
    linear_combination h' - ζG ^ l * hk + ζG ^ k * hl
  rcases mul_eq_zero.mp hmul with h1 | h2
  · left
    have heq : ζG ^ k = ζG ^ l := sub_eq_zero.mp h1
    let u := Units.mkOfMulEqOne ζG ζGInv ζG_mul_inv
    have hunit : u ^ k = u ^ l := Units.ext (by simpa [u] using heq)
    rw [pow_eq_pow_iff_modEq] at hunit
    have hord : orderOf u = 2 ^ 31 := by
      have hu : (u : G) = ζG := rfl
      rw [← orderOf_units, hu, orderOf_ζG]
    rwa [hord] at hunit
  · right
    have heq : ζG ^ (k + l) = 1 := by rw [pow_add]; exact sub_eq_zero.mp h2
    rw [← orderOf_ζG]
    exact orderOf_dvd_of_pow_eq_one heq

private theorem pointPowM_x_ne_zero {k : ℕ} (hnd : ¬ 2 ^ 29 ∣ k) :
    (pointPowM v2Gen k).1 ≠ 0 := by
  intro hz
  have hc := congrArg embedM hz
  rw [embedM_zero, (pointPowM_toG2_parts k).1] at hc
  have hsum : ζG ^ k + ζGInv ^ k = 0 := (div_eq_zero_iff.mp hc).resolve_right two_ne_zero_G
  have hk : ζG ^ k * ζGInv ^ k = 1 := by rw [← mul_pow, ζG_mul_inv, one_pow]
  have hsq : ζG ^ (2 * k) = -1 := by
    rw [show 2 * k = k + k by omega, pow_add]
    have h' := congrArg (fun t => t * ζG ^ k) hsum
    linear_combination h' - hk
  have h4 : ζG ^ (4 * k) = 1 := by
    rw [show 4 * k = 2 * k * 2 by omega, pow_mul, hsq]; norm_num
  have hdvd : 2 ^ 31 ∣ 4 * k := by
    rw [← orderOf_ζG]; exact orderOf_dvd_of_pow_eq_one h4
  exact hnd (by omega)

private theorem pointPowM_y_ne_zero {k : ℕ} (hnd : ¬ 2 ^ 30 ∣ k) :
    (pointPowM v2Gen k).2 ≠ 0 := by
  intro hz
  have hc := congrArg (fun x => embedM x * iG) hz
  rw [embedM_zero, zero_mul, (pointPowM_toG2_parts k).2] at hc
  have hsub : ζG ^ k - ζGInv ^ k = 0 := (div_eq_zero_iff.mp hc).resolve_right two_ne_zero_G
  have hk : ζG ^ k * ζGInv ^ k = 1 := by rw [← mul_pow, ζG_mul_inv, one_pow]
  have hsq : ζG ^ (2 * k) = 1 := by
    rw [show 2 * k = k + k by omega, pow_add]
    have h' := congrArg (fun t => t * ζG ^ k) hsub
    linear_combination h' + hk
  have hdvd : 2 ^ 31 ∣ 2 * k := by
    rw [← orderOf_ζG]; exact orderOf_dvd_of_pow_eq_one hsq
  exact hnd (by omega)

private theorem toG2_inj : Function.Injective toG2 := by
  intro a b h
  have hdeg : (quadratic F).natDegree = 2 := by
    rw [quadratic, natDegree_sub_C, natDegree_X_pow]
  have hne : quadratic F ≠ 0 := fun hz => by simp [hz] at hdeg
  let pb := AdjoinRoot.powerBasis hne
  have hdim : pb.dim = 2 := by rw [AdjoinRoot.powerBasis_dim, hdeg]
  have h0val : ((finCongr hdim).symm 0).val = 0 := rfl
  have h1val : ((finCongr hdim).symm 1).val = 1 := rfl
  have hrepr : ∀ p : PointM,
      pb.basis.repr (toG2 p) ((finCongr hdim).symm 0) = algebraMap M F p.1 ∧
      pb.basis.repr (toG2 p) ((finCongr hdim).symm 1) = algebraMap M F p.2 := by
    intro p
    have h0 : pb.basis ((finCongr hdim).symm 0) = 1 := by
      rw [pb.basis_eq_pow, h0val, pow_zero]
    have h1 : pb.basis ((finCongr hdim).symm 1) = iG := by
      rw [pb.basis_eq_pow, h1val, pow_one, AdjoinRoot.powerBasis_gen]; rfl
    have hlin : toG2 p = (algebraMap M F p.1) • pb.basis ((finCongr hdim).symm 0) +
        (algebraMap M F p.2) • pb.basis ((finCongr hdim).symm 1) := by
      rw [h0, h1, Algebra.smul_def, Algebra.smul_def, mul_one]; rfl
    rw [hlin, map_add, map_smul, map_smul, pb.basis.repr_self, pb.basis.repr_self]
    simp
  have h1 := congrArg (fun x => pb.basis.repr x ((finCongr hdim).symm 0)) h
  have h2 := congrArg (fun x => pb.basis.repr x ((finCongr hdim).symm 1)) h
  rw [(hrepr a).1, (hrepr b).1] at h1
  rw [(hrepr a).2, (hrepr b).2] at h2
  exact Prod.ext ((algebraMap M F).injective h1) ((algebraMap M F).injective h2)

private theorem pointAtM_v2 (u : ℕ) (hu : u < 2 ^ 21) :
    (pointAtM v2TableA v2TableB u).val = pointPowM v2Gen (128 + 512 * bitrev 21 u) := by
  have hval : (pointAtM v2TableA v2TableB u).val =
      pointMulM (v2TableA ⟨u % 2048, Nat.mod_lt _ (by decide)⟩)
        (v2TableB ⟨(u / 2048) % 1024, Nat.mod_lt _ (by decide)⟩) := rfl
  rw [hval, v2TableA_eq, v2TableB_eq, ← pointPowM_add]
  have hdiv : (u / 2048) % 1024 = u / 2048 := Nat.mod_eq_of_lt (by omega)
  simp only [hdiv]
  apply congrArg (pointPowM v2Gen)
  rw [bitrev_split u]
  ring

private theorem v2_lineNode_eq (u : Line₁) :
    (fibreGeomM v2TableA v2TableB u).val.lineNode =
      (pointPowM v2Gen (256 + 1024 * bitrev 21 (4 * u.1.val + u.2.val))).1 := by
  have hu : 4 * u.1.val + u.2.val < 2 ^ 21 := by
    have := u.1.isLt; have := u.2.isLt; omega
  rw [fibreGeomM_lineNode_val, pointAtM_v2 _ hu, double_pointPowM_x]
  apply congrArg Prod.fst
  apply congrArg (pointPowM v2Gen)
  ring

private theorem nat_pow_x_inj {off step a b : ℕ}
    (hoff : 0 < off) (hoff2 : 2 * off < step)
    (hstep : step ∣ 2 ^ 31)
    (ha : off + step * a < 2 ^ 31) (hb : off + step * b < 2 ^ 31)
    (h : (pointPowM v2Gen (off + step * a)).1 = (pointPowM v2Gen (off + step * b)).1) :
    a = b := by
  rcases pointPowM_x_eq_iff h with hmod | hdvd
  · rw [Nat.ModEq, Nat.mod_eq_of_lt ha, Nat.mod_eq_of_lt hb] at hmod
    have hstep_pos : 0 < step := by omega
    have hmul : step * a = step * b := by omega
    exact Nat.eq_of_mul_eq_mul_left hstep_pos hmul
  · exfalso
    have hdiv : step ∣ (off + step * a) + (off + step * b) := dvd_trans hstep hdvd
    have hrem : ((off + step * a) + (off + step * b)) % step = 2 * off := by
      have heq : (off + step * a) + (off + step * b) = 2 * off + step * (a + b) := by ring
      rw [heq, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hoff2]
    have hzero := Nat.mod_eq_zero_of_dvd hdiv
    omega

private theorem v2_lineNode_inj :
    Function.Injective (fun u : Line₁ => (fibreGeomM v2TableA v2TableB u).val.lineNode) := by
  intro u1 u2 h
  dsimp only at h
  rw [v2_lineNode_eq, v2_lineNode_eq] at h
  have hb1 := bitrev_lt 21 (4 * u1.1.val + u1.2.val)
  have hb2 := bitrev_lt 21 (4 * u2.1.val + u2.2.val)
  have hbr := nat_pow_x_inj (off := 256) (step := 1024)
    (by decide) (by decide) ⟨2 ^ 21, by decide⟩ (by omega) (by omega) h
  have hu1 : 4 * u1.1.val + u1.2.val < 2 ^ 21 := by have := u1.1.isLt; have := u1.2.isLt; omega
  have hu2 : 4 * u2.1.val + u2.2.val < 2 ^ 21 := by have := u2.1.isLt; have := u2.2.isLt; omega
  have heq := bitrev_inj 21 hu1 hu2 hbr
  have h1 := u1.2.isLt; have h2 := u2.2.isLt
  exact Prod.ext (Fin.ext (by omega)) (Fin.ext (by omega))

private def v2ZNode (v : Line₂) : M :=
  (pointPowM v2Gen (512 + 2048 * bitrev 19 v.val)).1

private theorem v2_zNode_inj : Function.Injective v2ZNode := by
  intro v1 v2 h
  unfold v2ZNode at h
  have hb1 := bitrev_lt 19 v1.val
  have hb2 := bitrev_lt 19 v2.val
  have hbr := nat_pow_x_inj (off := 512) (step := 2048)
    (by decide) (by decide) ⟨2 ^ 20, by decide⟩ (by omega) (by omega) h
  have h1 : v1.val < 2 ^ 19 := v1.isLt
  have h2 : v2.val < 2 ^ 19 := v2.isLt
  exact Fin.ext (bitrev_inj 19 h1 h2 hbr)

private def v2CircleNode (c : Circle) : M :=
  (pointPowM v2Gen (64 + 128 * (16 * c.1.1.val + 4 * c.1.2.val + c.2.val))).1

private theorem v2CircleNode_inj : Function.Injective v2CircleNode := by
  intro c1 c2 h
  unfold v2CircleNode at h
  have h1a := c1.1.1.isLt; have h1b := c1.1.2.isLt; have h1c := c1.2.isLt
  have h2a := c2.1.1.isLt; have h2b := c2.1.2.isLt; have h2c := c2.2.isLt
  rcases pointPowM_x_eq_iff h with hmod | hdvd
  · have hlt1 : 64 + 128 * (16 * c1.1.1.val + 4 * c1.1.2.val + c1.2.val) < 2 ^ 31 := by omega
    have hlt2 : 64 + 128 * (16 * c2.1.1.val + 4 * c2.1.2.val + c2.2.val) < 2 ^ 31 := by omega
    rw [Nat.ModEq, Nat.mod_eq_of_lt hlt1, Nat.mod_eq_of_lt hlt2] at hmod
    exact Prod.ext (Prod.ext (Fin.ext (by omega)) (Fin.ext (by omega))) (Fin.ext (by omega))
  · exfalso
    have hle := Nat.le_of_dvd (by omega) hdvd
    omega

/-! ### Non-vanishing of all inverse scales in `fibreGeomM v2TableA v2TableB u` -/

private theorem v2_scales_ne_zero (u : Line₁) :
    let g := (fibreGeomM v2TableA v2TableB u).val
    g.circleSc 0 ≠ 0 ∧ g.circleSc 1 ≠ 0 ∧ g.circleSc 2 ≠ 0 ∧ g.circleSc 3 ≠ 0 ∧
    g.lineInvL0 ≠ 0 ∧ g.lineInvL3 ≠ 0 ∧ g.inv4 ≠ 0 ∧ g.inv4Z ≠ 0 := by
  have hu : 4 * u.1.val + u.2.val < 2 ^ 21 := by have := u.1.isLt; have := u.2.isLt; omega
  have h0 : 4 * u.1.val < 2 ^ 21 := by have := u.1.isLt; omega
  have h3 : 4 * u.1.val + 3 < 2 ^ 21 := by have := u.1.isLt; omega
  have h4ne : (4 : M) ≠ 0 := by decide
  have hinv4 : (4 : M)⁻¹ ≠ 0 := inv_ne_zero h4ne
  have hpx : (pointAtM v2TableA v2TableB (4 * u.1.val + u.2.val)).val.1 ≠ 0 := by
    rw [pointAtM_v2 _ hu]; exact pointPowM_x_ne_zero (by omega)
  have hpy : (pointAtM v2TableA v2TableB (4 * u.1.val + u.2.val)).val.2 ≠ 0 := by
    rw [pointAtM_v2 _ hu]; exact pointPowM_y_ne_zero (by omega)
  have hl0 : dblM (pointAtM v2TableA v2TableB (4 * u.1.val)).val.1 ≠ 0 := by
    rw [pointAtM_v2 _ h0, double_pointPowM_x]; exact pointPowM_x_ne_zero (by omega)
  have hl3 : dblM (pointAtM v2TableA v2TableB (4 * u.1.val + 3)).val.1 ≠ 0 := by
    rw [pointAtM_v2 _ h3, double_pointPowM_x]; exact pointPowM_x_ne_zero (by omega)
  have hz : dblM (dblM (pointAtM v2TableA v2TableB (4 * u.1.val)).val.1) ≠ 0 := by
    rw [pointAtM_v2 _ h0, double_pointPowM_x, double_pointPowM_x]; exact pointPowM_x_ne_zero (by omega)
  obtain ⟨h0s, h1s, h2s, h3s, hl0s, hl3s, hi4, hi4z⟩ := fibreGeomM_scales_val v2TableA v2TableB u
  dsimp only
  rw [h0s, h1s, h2s, h3s, hl0s, hl3s, hi4, hi4z]
  exact ⟨hinv4, mul_ne_zero hinv4 (inv_ne_zero hpy),
    mul_ne_zero hinv4 (inv_ne_zero hpx),
    mul_ne_zero (mul_ne_zero hinv4 (inv_ne_zero hpx)) (inv_ne_zero hpy),
    inv_ne_zero hl0, inv_ne_zero hl3, hinv4, mul_ne_zero hinv4 (inv_ne_zero hz)⟩

/-! ### Explicit 4-point butterfly `Equiv`s over `G` matching `circleInvG10M` and `lineInvG10M` -/

private def circleInvGFun (sc : Lane → M) (vals : Lane → G) : Lane → G :=
  let uP := vals 0 + vals 1
  let uM := vals 0 - vals 1
  let vP := vals 3 + vals 2
  let vM := vals 3 - vals 2
  fun k : Lane =>
    match k.val with
    | 0 => (uP + vP) * embedM (sc 0)
    | 1 => (uM + vM) * embedM (sc 1)
    | 2 => (uP - vP) * embedM (sc 2)
    | _ => (uM - vM) * embedM (sc 3)

private theorem lane_mk0 : (⟨0, by decide⟩ : Lane) = 0 := rfl
private theorem lane_mk1 : (⟨1, by decide⟩ : Lane) = 1 := rfl
private theorem lane_mk2 : (⟨2, by decide⟩ : Lane) = 2 := rfl
private theorem lane_mk3 : (⟨3, by decide⟩ : Lane) = 3 := rfl

private def circleInvGEquiv (sc : Lane → M)
    (h0 : sc 0 ≠ 0) (h1 : sc 1 ≠ 0) (h2 : sc 2 ≠ 0) (h3 : sc 3 ≠ 0) :
    (Lane → G) ≃ (Lane → G) where
  toFun := circleInvGFun sc
  invFun r :=
    let c0 := r 0 * embedM (sc 0)⁻¹
    let c1 := r 1 * embedM (sc 1)⁻¹
    let c2 := r 2 * embedM (sc 2)⁻¹
    let c3 := r 3 * embedM (sc 3)⁻¹
    let uP := (c0 + c2) * (2 : G)⁻¹
    let vP := (c0 - c2) * (2 : G)⁻¹
    let uM := (c1 + c3) * (2 : G)⁻¹
    let vM := (c1 - c3) * (2 : G)⁻¹
    fun k : Lane =>
      match k.val with
      | 0 => (uP + uM) * (2 : G)⁻¹
      | 1 => (uP - uM) * (2 : G)⁻¹
      | 2 => (vP - vM) * (2 : G)⁻¹
      | _ => (vP + vM) * (2 : G)⁻¹
  left_inv vals := by
    have h0G := embedM_ne_zero h0
    have h1G := embedM_ne_zero h1
    have h2G := embedM_ne_zero h2
    have h3G := embedM_ne_zero h3
    funext k
    fin_cases k <;>
      simp only [circleInvGFun, embedM_inv, lane_mk0, lane_mk1, lane_mk2, lane_mk3,
        Fin.val_zero, Fin.val_one, Fin.val_two, show (3 : Lane).val = 3 by decide] <;>
      (field_simp [two_ne_zero_G, h0G, h1G, h2G, h3G]; ring)
  right_inv r := by
    have h0G := embedM_ne_zero h0
    have h1G := embedM_ne_zero h1
    have h2G := embedM_ne_zero h2
    have h3G := embedM_ne_zero h3
    funext k
    fin_cases k <;>
      simp only [circleInvGFun, embedM_inv, lane_mk0, lane_mk1, lane_mk2, lane_mk3,
        Fin.val_zero, Fin.val_one, Fin.val_two, show (3 : Lane).val = 3 by decide] <;>
      (field_simp [two_ne_zero_G, h0G, h1G, h2G, h3G]; ring)

private def lineInvGFun (invL0 invL3 inv4 inv4Z : M) (vals : Lane → G) : Lane → G :=
  let uP := vals 0 + vals 1
  let uM := embedM invL0 * (vals 0 - vals 1)
  let vP := vals 3 + vals 2
  let vM := embedM invL3 * (vals 3 - vals 2)
  fun k : Lane =>
    match k.val with
    | 0 => embedM inv4 * (uP + vP)
    | 1 => embedM inv4 * (uM + vM)
    | 2 => embedM inv4Z * (uP - vP)
    | _ => embedM inv4Z * (uM - vM)

private def lineInvGEquiv (invL0 invL3 inv4 inv4Z : M)
    (h0 : invL0 ≠ 0) (h3 : invL3 ≠ 0) (h4 : inv4 ≠ 0) (h4z : inv4Z ≠ 0) :
    (Lane → G) ≃ (Lane → G) where
  toFun := lineInvGFun invL0 invL3 inv4 inv4Z
  invFun r :=
    let c0 := embedM inv4⁻¹ * r 0
    let c1 := embedM inv4⁻¹ * r 1
    let c2 := embedM inv4Z⁻¹ * r 2
    let c3 := embedM inv4Z⁻¹ * r 3
    let uP := (c0 + c2) * (2 : G)⁻¹
    let vP := (c0 - c2) * (2 : G)⁻¹
    let uM := embedM invL0⁻¹ * ((c1 + c3) * (2 : G)⁻¹)
    let vM := embedM invL3⁻¹ * ((c1 - c3) * (2 : G)⁻¹)
    fun k : Lane =>
      match k.val with
      | 0 => (uP + uM) * (2 : G)⁻¹
      | 1 => (uP - uM) * (2 : G)⁻¹
      | 2 => (vP - vM) * (2 : G)⁻¹
      | _ => (vP + vM) * (2 : G)⁻¹
  left_inv vals := by
    have h0G := embedM_ne_zero h0
    have h3G := embedM_ne_zero h3
    have h4G := embedM_ne_zero h4
    have h4zG := embedM_ne_zero h4z
    funext k
    fin_cases k <;>
      simp only [lineInvGFun, embedM_inv, lane_mk0, lane_mk1, lane_mk2, lane_mk3,
        Fin.val_zero, Fin.val_one, Fin.val_two, show (3 : Lane).val = 3 by decide] <;>
      (field_simp [two_ne_zero_G, h0G, h3G, h4G, h4zG]; ring)
  right_inv r := by
    have h0G := embedM_ne_zero h0
    have h3G := embedM_ne_zero h3
    have h4G := embedM_ne_zero h4
    have h4zG := embedM_ne_zero h4z
    funext k
    fin_cases k <;>
      simp only [lineInvGFun, embedM_inv, lane_mk0, lane_mk1, lane_mk2, lane_mk3,
        Fin.val_zero, Fin.val_one, Fin.val_two, show (3 : Lane).val = 3 by decide] <;>
      (field_simp [two_ne_zero_G, h0G, h3G, h4G, h4zG]; ring)

/-! ### Exact doubling-basis polynomials for `D.line` (`Mid = 256`) and `D.last` (`Tail = 64`) -/

private def dblIter : ℕ → G[X]
  | 0 => X
  | k + 1 => (dblIter k).comp (2 * X ^ 2 - 1)

private theorem eval_dblIter (k : ℕ) (x : M) :
    (dblIter k).eval (embedM x) = embedM (dblM^[k] x) := by
  induction k generalizing x with
  | zero => simp [dblIter]
  | succ k ih =>
    rw [dblIter, eval_comp, Function.iterate_succ_apply]
    have hstep : (2 * X ^ 2 - 1 : G[X]).eval (embedM x) = embedM (dblM x) := by
      simp only [eval_sub, eval_mul, eval_ofNat, eval_pow, eval_X, eval_one,
        dblM, embedM_sub, embedM_mul, embedM_two, embedM_pow, embedM_one]
    rw [hstep, ih]

private def lineBasisAtom (j : Mid) : G[X] :=
  ∏ k : Fin 8, if ((finProdFinEquiv j).val >>> k.val) % 2 = 1 then dblIter k.val else 1

private def tailBasisAtom (t : Tail) : G[X] :=
  ∏ k : Fin 6, if (t.val >>> k.val) % 2 = 1 then dblIter (k.val + 1) else 1

private def lineBasisV2 : Basis Mid G where
  poly :=
    { toFun := fun c => ∑ j : Mid, C (c j) * lineBasisAtom j
      map_add' := fun c1 c2 => by simp [add_mul, Finset.sum_add_distrib]
      map_smul' := fun s c => by
        simp only [Pi.smul_apply, smul_eq_mul, map_mul, mul_assoc, ← Finset.mul_sum,
          RingHom.id_apply, Polynomial.smul_eq_C_mul] }

private def lastBasisV2 : Basis Tail G where
  poly :=
    { toFun := fun c => ∑ t : Tail, C (c t) * tailBasisAtom t
      map_add' := fun c1 c2 => by simp [add_mul, Finset.sum_add_distrib]
      map_smul' := fun s c => by
        simp only [Pi.smul_apply, smul_eq_mul, map_mul, mul_assoc, ← Finset.mul_sum,
          RingHom.id_apply, Polynomial.smul_eq_C_mul] }

private def dummyCircleBasis : Basis Row G where
  poly := 0

/-- Concrete V2 `Geometry M F G` built from the real V2 circle generator `(2, 1268011823)`,
`TABLE_A`/`TABLE_B`, 4-point butterfly transforms, and doubling-basis polynomials. -/
def v2Geometry : Geometry M F G where
  b := algebraMap M F
  e := algebraMap F G
  t := v2CircleNode
  nodes :=
    ⟨fun c => embedM (v2CircleNode c),
     fun u => embedM (fibreGeomM v2TableA v2TableB u).val.lineNode,
     fun v => embedM (v2ZNode v),
     embedM_inj.comp v2CircleNode_inj,
     embedM_inj.comp v2_lineNode_inj,
     embedM_inj.comp v2_zNode_inj⟩
  circle := dummyCircleBasis
  line := lineBasisV2
  last := lastBasisV2
  inv₀ := fun u =>
    let sc := (fibreGeomM v2TableA v2TableB u).val.circleSc
    let h := v2_scales_ne_zero u
    circleInvGEquiv sc h.1 h.2.1 h.2.2.1 h.2.2.2.1
  inv₁ := fun v =>
    let g := (fibreGeomM v2TableA v2TableB (v, 0)).val
    let h := v2_scales_ne_zero (v, 0)
    lineInvGEquiv g.lineInvL0 g.lineInvL3 g.inv4 g.inv4Z
      h.2.2.2.2.1 h.2.2.2.2.2.1 h.2.2.2.2.2.2.1 h.2.2.2.2.2.2.2
  read := fun _ _ => 0
  baseRead := fun _ _ => 0
  parity := 0

private theorem expandLevelM_val {n : ℕ} (f : M) (prev : Fin n → M) (j : Fin (n + n)) :
    (expandLevelM n f prev).val j =
      if h : j.val < n then prev ⟨j.val, h⟩ else f * prev ⟨j.val - n, by omega⟩ := by
  simp only [expandLevelM, bind_val, mk_pure_val, tabM_val, readAt, mMul]

private theorem expand256M_prod (fs : Fin 8 → M) (j : Mid) :
    (expand256M fs).val j =
      ∏ k : Fin 8, if ((finProdFinEquiv j).val >>> k.val) % 2 = 1 then fs k else 1 := by
  have hstep : ∀ (d : ℕ) (hd : d < 8) (f : M) (prev : Fin (2 ^ d) → M)
      (_hprev : ∀ i : Fin (2 ^ d), prev i = ∏ k : Fin d, if (i.val >>> k.val) % 2 = 1 then fs ⟨k.val, by omega⟩ else 1)
      (_hf : f = fs ⟨d, hd⟩) (i : Fin (2 ^ d + 2 ^ d)),
      (expandLevelM (2 ^ d) f prev).val i =
        ∏ k : Fin (d + 1), if (i.val >>> k.val) % 2 = 1 then fs ⟨k.val, by omega⟩ else 1 := by
    intro d hd f prev hprev hf i
    rw [expandLevelM_val, Fin.prod_univ_castSucc]
    simp only [Fin.val_castSucc, Fin.val_last]
    have hbit : (i.val >>> d) % 2 = if i.val < 2 ^ d then 0 else 1 := by
      have hi : i.val < 2 ^ d + 2 ^ d := i.isLt
      rw [Nat.shiftRight_eq_div_pow]
      split_ifs with hlt
      · rw [Nat.div_eq_of_lt hlt]
      · have h1 : i.val / 2 ^ d = 1 := by
          apply Nat.div_eq_of_lt_le <;> omega
        rw [h1]
    by_cases hlt : i.val < 2 ^ d
    · simp only [hlt, ↓reduceDIte, hbit, ↓reduceIte, zero_ne_one, mul_one, hprev ⟨i.val, hlt⟩]
    · simp only [hlt, ↓reduceDIte, hbit, ↓reduceIte, hprev ⟨i.val - 2 ^ d, by omega⟩, hf, mul_comm]
      congr 1
      refine Finset.prod_congr rfl fun k _ => ?_
      have hk : k.val < d := k.isLt
      have hdiv : ((i.val - 2 ^ d) >>> k.val) % 2 = (i.val >>> k.val) % 2 := by
        rw [Nat.shiftRight_eq_div_pow, Nat.shiftRight_eq_div_pow]
        have hpow : 2 ^ d = 2 ^ (d - k.val) * 2 ^ k.val := by
          rw [← pow_add]; congr 1; omega
        have heven : 2 ∣ 2 ^ (d - k.val) := dvd_pow_self 2 (by omega)
        have hsub : i.val / 2 ^ k.val = (i.val - 2 ^ d) / 2 ^ k.val + 2 ^ (d - k.val) := by
          have h1 : i.val = (i.val - 2 ^ d) + 2 ^ (d - k.val) * 2 ^ k.val := by omega
          conv_lhs => rw [h1]
          exact Nat.add_mul_div_right _ _ (show 0 < 2 ^ k.val by positivity)
        rw [hsub]
        obtain ⟨q, hq⟩ := heven
        rw [hq]; omega
      rw [hdiv]
  have h0 : ∀ i : Fin (2 ^ 0), (fun _ : Fin 1 => (1 : M)) i =
      ∏ k : Fin 0, if (i.val >>> k.val) % 2 = 1 then fs ⟨k.val, by omega⟩ else 1 := by
    intro _; simp
  have h1 := hstep 0 (by decide) (fs 0) _ h0 rfl
  have h2 := hstep 1 (by decide) (fs 1) _ h1 rfl
  have h3 := hstep 2 (by decide) (fs 2) _ h2 rfl
  have h4 := hstep 3 (by decide) (fs 3) _ h3 rfl
  have h5 := hstep 4 (by decide) (fs 4) _ h4 rfl
  have h6 := hstep 5 (by decide) (fs 5) _ h5 rfl
  have h7 := hstep 6 (by decide) (fs 6) _ h6 rfl
  have h8 := hstep 7 (by decide) (fs 7) _ h7 rfl
  exact h8 (finProdFinEquiv j)

private theorem foldPairLevelM_toG {n : ℕ} (f : M) (c : Fin (n + n) → G10) (i : Fin n) :
    ((foldPairLevelM n f c).val i).toG =
      (c ⟨2 * i.val, by omega⟩).toG + embedM f * (c ⟨2 * i.val + 1, by omega⟩).toG := by
  simp only [foldPairLevelM, tabM_val, bind_val, readAt, G10.toG_addM, G10.toG_mulMM, embedM]

private theorem foldPairLevelM_step (coeffs : Tail → G10) (fs : Fin 6 → M)
    (d n : ℕ) (hd : d < 6) (hpow : 2 ^ d * (n + n) = 64) (c : Fin (n + n) → G10)
    (hc : ∀ i : Fin (n + n), (c i).toG =
      ∑ r : Fin (2 ^ d), (coeffs ⟨2 ^ d * i.val + r.val, by
        have := i.isLt; have := r.isLt; nlinarith⟩).toG *
        ∏ k : Fin d, if (r.val >>> k.val) % 2 = 1 then embedM (fs ⟨k.val, by omega⟩) else 1)
    (i : Fin n) :
    ((foldPairLevelM n (fs ⟨d, hd⟩) c).val i).toG =
      ∑ r : Fin (2 ^ (d + 1)), (coeffs ⟨2 ^ (d + 1) * i.val + r.val, by
        have := i.isLt; have := r.isLt
        have h1 : 2 ^ (d + 1) * n = 64 := by rw [pow_succ]; nlinarith
        nlinarith⟩).toG *
        ∏ k : Fin (d + 1), if (r.val >>> k.val) % 2 = 1 then embedM (fs ⟨k.val, by omega⟩) else 1 := by
  rw [foldPairLevelM_toG, hc, hc]
  have hsplit : ∀ (g : Fin (2 ^ (d + 1)) → G),
      (∑ r : Fin (2 ^ (d + 1)), g r) =
        (∑ r : Fin (2 ^ d), g ⟨r.val, by rw [pow_succ]; omega⟩) +
        (∑ r : Fin (2 ^ d), g ⟨2 ^ d + r.val, by rw [pow_succ]; omega⟩) := by
    intro g
    have hcard : 2 ^ (d + 1) = 2 ^ d + 2 ^ d := by rw [pow_succ]; omega
    let e : Fin (2 ^ d) ⊕ Fin (2 ^ d) ≃ Fin (2 ^ (d + 1)) :=
      finSumFinEquiv.trans (finCongr hcard.symm)
    rw [← Equiv.sum_comp e, Fintype.sum_sum_type]
    rfl
  rw [hsplit, Finset.mul_sum]
  apply congrArg₂ (· + ·)
  · refine Finset.sum_congr rfl fun r _ => ?_
    rw [Fin.prod_univ_castSucc]
    have hidx : 2 ^ d * (2 * i.val) + r.val = 2 ^ (d + 1) * i.val + r.val := by
      rw [pow_succ]; ring
    have hbit0 : (r.val >>> d) % 2 = 0 := by
      rw [Nat.shiftRight_eq_div_pow, Nat.div_eq_of_lt r.isLt]
    simp only [Fin.val_castSucc, Fin.val_last, hbit0, zero_ne_one, ↓reduceIte, mul_one, hidx]
  · refine Finset.sum_congr rfl fun r _ => ?_
    rw [Fin.prod_univ_castSucc]
    have hidx : 2 ^ d * (2 * i.val + 1) + r.val = 2 ^ (d + 1) * i.val + (2 ^ d + r.val) := by
      rw [pow_succ]; ring
    have hbit1 : ((2 ^ d + r.val) >>> d) % 2 = 1 := by
      rw [Nat.shiftRight_eq_div_pow]
      have h1 : (2 ^ d + r.val) / 2 ^ d = 1 := by
        apply Nat.div_eq_of_lt_le <;> have := r.isLt <;> omega
      rw [h1]
    simp only [Fin.val_castSucc, Fin.val_last, hbit1, ↓reduceIte, hidx]
    have hprod : (∏ k : Fin d, if ((2 ^ d + r.val) >>> k.val) % 2 = 1 then embedM (fs ⟨k.val, by omega⟩) else 1) =
        ∏ k : Fin d, if (r.val >>> k.val) % 2 = 1 then embedM (fs ⟨k.val, by omega⟩) else 1 := by
      refine Finset.prod_congr rfl fun k _ => ?_
      have hk : k.val < d := k.isLt
      have hdiv : ((2 ^ d + r.val) >>> k.val) % 2 = (r.val >>> k.val) % 2 := by
        rw [Nat.shiftRight_eq_div_pow, Nat.shiftRight_eq_div_pow]
        have h2d : 2 ^ d + r.val = 2 ^ k.val * 2 ^ (d - k.val) + r.val := by
          have : 2 ^ d = 2 ^ k.val * 2 ^ (d - k.val) := by rw [← pow_add]; congr 1; omega
          omega
        have heven : 2 ∣ 2 ^ (d - k.val) := dvd_pow_self 2 (by omega)
        rw [h2d, Nat.mul_add_div (show 0 < 2 ^ k.val by positivity)]
        obtain ⟨q, hq⟩ := heven; rw [hq]; omega
      rw [hdiv]
    rw [hprod]; ring

private theorem evalFinal64M_sum (coeffs : Tail → G10) (fs : Fin 6 → M) :
    (evalFinal64M coeffs fs).val.toG =
      ∑ t : Tail, (coeffs t).toG *
        ∏ k : Fin 6, if (t.val >>> k.val) % 2 = 1 then embedM (fs k) else 1 := by
  have h0 : ∀ i : Fin (32 + 32), (coeffs i).toG =
      ∑ r : Fin (2 ^ 0), (coeffs ⟨2 ^ 0 * i.val + r.val, by have := i.isLt; have := r.isLt; omega⟩).toG *
        ∏ k : Fin 0, if (r.val >>> k.val) % 2 = 1 then embedM (fs ⟨k.val, by omega⟩) else 1 := by
    intro i; simp
  have h1 := foldPairLevelM_step coeffs fs 0 32 (by decide) (by decide) coeffs h0
  have h2 := foldPairLevelM_step coeffs fs 1 16 (by decide) (by decide) _ h1
  have h3 := foldPairLevelM_step coeffs fs 2 8  (by decide) (by decide) _ h2
  have h4 := foldPairLevelM_step coeffs fs 3 4  (by decide) (by decide) _ h3
  have h5 := foldPairLevelM_step coeffs fs 4 2  (by decide) (by decide) _ h4
  have h6 := foldPairLevelM_step coeffs fs 5 1  (by decide) (by decide) _ h5
  have hfin := h6 0
  rw [evalFinal64M, bind_val, bind_val, bind_val, bind_val, bind_val, bind_val]
  simpa [readAt] using hfin

theorem v2Geometry_realizes : RealizesGeometry v2Geometry v2TableA v2TableB where
  b_eq := rfl
  e_eq := rfl
  lineNode_eq := fun _ => rfl
  linePoly_eq := fun u j => by
    dsimp only [v2Geometry, lineBasisV2, LinearMap.coe_mk, AddHom.coe_mk]
    rw [eval_finsetSum, Finset.sum_eq_single j]
    · simp only [Pi.single_eq_same, eval_mul, eval_C, one_mul, lineBasisAtom, eval_prod]
      rw [expand256M_prod]
      have hmp : ∀ (f : Fin 8 → M), embedM (∏ k : Fin 8, f k) = ∏ k : Fin 8, embedM (f k) := by
        intro f; unfold embedM; rw [map_prod, map_prod]
      change _ = embedM _
      rw [hmp]
      refine Finset.prod_congr rfl fun k _ => ?_
      split_ifs
      · rw [eval_dblIter, doublingFactors8M_val]
      · rw [eval_one, embedM_one]
    · intro i _ hij
      rw [Pi.single_eq_of_ne hij, map_zero, zero_mul, eval_zero]
    · intro h; simp at h
  inv0_eq := fun u vals k => by
    change circleInvGFun _ (fun a => (vals a).toG) k = _
    fin_cases k <;>
      simp only [circleInvGFun, circleInvG10M, bind_val, mk_pure_val, readAt,
        G10.toG_addM, G10.toG_subM, G10.toG_mulMM, embedM, lane_mk0, lane_mk1, lane_mk2, lane_mk3,
        Fin.val_zero, Fin.val_one, Fin.val_two, show (3 : Lane).val = 3 by decide] <;> ring
  inv0_base := fun u vals k => by
    change circleInvGFun _ (fun a => embedM (vals a)) k = _
    fin_cases k <;>
      simp only [circleInvGFun, circleInv4M, bind_val, mk_pure_val, readAt,
        mAdd, mSub, mMul, embedM, map_add, map_sub, map_mul,
        lane_mk0, lane_mk1, lane_mk2, lane_mk3,
        Fin.val_zero, Fin.val_one, Fin.val_two, show (3 : Lane).val = 3 by decide] <;> ring
  inv1_eq := fun u vals k => by
    rcases u with ⟨v, a⟩
    change lineInvGFun _ _ _ _ (fun j => (vals j).toG) k = _
    have hind := fibreGeomM_line_indep v2TableA v2TableB v a
    fin_cases k <;>
      simp only [lineInvGFun, lineInvG10M, bind_val, mk_pure_val, readAt,
        G10.toG_addM, G10.toG_subM, G10.toG_mulMM, embedM,
        hind.1, hind.2.1, hind.2.2.1, hind.2.2.2.1,
        lane_mk0, lane_mk1, lane_mk2, lane_mk3,
        Fin.val_zero, Fin.val_one, Fin.val_two, show (3 : Lane).val = 3 by decide] <;> ring
  lastPoly_eq := fun u coeffs => by
    dsimp only [v2Geometry, lastBasisV2, LinearMap.coe_mk, AddHom.coe_mk]
    rw [evalFinal64M_sum, eval_finsetSum]
    have hz_eq : v2ZNode u.1 =
        dblM (dblM (pointAtM v2TableA v2TableB (4 * u.1.val)).val.1) := by
      have h0 : 4 * u.1.val < 2 ^ 21 := by have := u.1.isLt; omega
      rw [v2ZNode, pointAtM_v2 _ h0, bitrev21_mul4, double_pointPowM_x, double_pointPowM_x]
      apply congrArg Prod.fst
      apply congrArg (pointPowM v2Gen)
      ring
    have hfac : ∀ k : Fin 6,
        (fibreGeomM v2TableA v2TableB u).val.finalFacts k = dblM^[k.val + 1] (v2ZNode u.1) := by
      intro k
      rw [fibreGeomM_finalFacts_val, ← hz_eq]
    refine Finset.sum_congr rfl fun t _ => ?_
    rw [eval_mul, eval_C, tailBasisAtom, eval_prod]
    apply congrArg ((coeffs t).toG * ·)
    refine Finset.prod_congr rfl fun k _ => ?_
    split_ifs
    · rw [eval_dblIter, hfac k]
    · exact eval_one

end
end AlgebraicGeometry

/-! ### Part 5: End-to-end non-vacuity on real V2 data (`Check`, `Extractor`, `Security`) -/

def sampleStatement : Payment.Statement where
  transfer := true
  asset := 1
  fee := 10
  amount := 0
  anchor := fun _ => 0
  nullifier := fun _ => 0
  recipient := fun _ => 0
  change := fun _ => 0
  nextRoot := fun _ => 0
  appendIndex := 0
  frontier := fun _ _ => 0
  after := fun _ _ => 0

def sampleScan : Scan where
  order := List.ofFn (finProdFinEquiv.symm : Fin (524288 * 4) → Line₁)
  distinct := (List.nodup_ofFn).mpr finProdFinEquiv.symm.injective
  all := by
    ext u
    simp only [List.mem_toFinset, Finset.mem_univ, iff_true, List.mem_ofFn]
    exact ⟨finProdFinEquiv u, Equiv.symm_apply_apply _ _⟩

def sampleConcreteLayout : ConcreteLayout Exchange.Bytes where
  c1 _ _ := (fun _ => 0, F5.zero)
  c2 _ _ _ := F5.zero
  fold _ _ := G10.zero

private def bits21 (n : ℕ) : List Bool :=
  List.ofFn fun k : Fin 21 => n.testBit k.val

private theorem bits21_inj {a b : ℕ} (ha : a < 2 ^ 21) (hb : b < 2 ^ 21)
    (h : bits21 a = bits21 b) : a = b := by
  apply Nat.eq_of_testBit_eq
  intro k
  by_cases hk : k < 21
  · have := congrArg (fun l => l[k]?) h
    simp only [bits21, List.getElem?_ofFn, hk, ↓reduceDIte, Option.some.injEq] at this
    exact this
  · rw [Nat.testBit_lt_two_pow (ha.trans_le (Nat.pow_le_pow_right (by decide) (by omega))),
      Nat.testBit_lt_two_pow (hb.trans_le (Nat.pow_le_pow_right (by decide) (by omega)))]

noncomputable def sampleLayout : Layout M F G Exchange.Bytes where
  c1 _ _ := (fun _ => 0, 0)
  c2 _ _ _ := 0
  fold _ _ := 0
  zero := []
  path u := bits21 (4 * u.1.val + u.2.val)
  height _ := List.length_ofFn
  distinct u1 u2 h := by
    have h1 := u1.1.isLt; have h2 := u1.2.isLt; have h3 := u2.1.isLt; have h4 := u2.2.isLt
    have heq := bits21_inj (by omega) (by omega) h
    exact Prod.ext (Fin.ext (by omega)) (Fin.ext (by omega))
  foldedPath v := bits21 v.val
  foldedHeight _ := List.length_ofFn
  foldedDistinct v1 v2 h :=
    Fin.ext (bits21_inj (v1.isLt.trans (by decide)) (v2.isLt.trans (by decide)) h)

theorem sampleLayout_matches : LayoutMatches sampleLayout sampleConcreteLayout where
  c1_base _ _ _ := rfl
  c1_mask _ _ := F5.toF_zero
  c2_eq _ _ _ := F5.toF_zero
  fold_eq _ _ := G10.toG_zero

def sampleRoot : RO.Root Exchange.Bytes Unit where
  pre := log21
  state := sampleDigest 0
  digest := sampleDigest 21
  payload := []
  answer := (sampleDigest 22, ())

def sampleRoots : RO.Roots Exchange.Bytes Unit where
  first := sampleRoot
  second := sampleRoot
  folded := sampleRoot

noncomputable def sampleMessages : Messages M F G where
  base _ _ := 0
  mask _ := 0
  helpers _ _ := 0
  total := 0
  semantic _ := ⟨0, by simp⟩
  answers _ _ := 0
  inactive := 0
  first := ⟨0, by simp⟩
  V _ := 0
  second := ⟨0, by simp⟩
  final _ := 0
  certificate _ := ⟨0, by simp⟩

noncomputable def sampleCoins : Coins v2Geometry Record.excluded :=
  fun _ => Classical.arbitrary _

theorem nonvacuity_check_extractor_security :
    ((checkWitnessM sampleStatement sampleWitness).val = true ↔
      Valid (Payment.relation sampleStatement v2Geometry) sampleWitness) ∧
    (checkWitnessM sampleStatement sampleWitness).cost.total ≤ 16245229 ∧
    (extractCoreM v2TableA v2TableB
      (concreteInputOf sampleMessages sampleCoins) sampleStatement sampleScan).val =
      (Dense.run (Dense.Metered.data v2Geometry sampleMessages sampleCoins
        Payment.perm (Payment.relation sampleStatement v2Geometry)) sampleScan).1 ∧
    (extractCoreM v2TableA v2TableB
      (concreteInputOf sampleMessages sampleCoins) sampleStatement sampleScan).cost.total ≤
      14538475759 ∧
    (extractCostM v2TableA v2TableB (PathSpec.ofLayout sampleLayout) sampleConcreteLayout
      log21 sampleRoots (fun _ => G10.zero) (fun _ => G10.zero) G10.zero G10.zero
      sampleStatement sampleScan).cost.total ≤
      513 * 22 + 94471424239 ∧
    combinedBound 0 0 1 1 (baselineAdversaryWork 0 0 1) < (701 / 1000 : ℚ) * unit133 ∧
    poseidonBound (extractorWork 0 0 (2 ^ 116)) 1 < 1 / 2 := by
  refine ⟨checkWitnessM_iff_valid v2Geometry rfl sampleStatement sampleWitness,
    OpCost.total_le_of_le (checkWitnessM_cost_le sampleStatement sampleWitness),
    extractCoreM_eq_dense_run v2Geometry_realizes
      (matchesInput_concreteInputOf sampleMessages sampleCoins) sampleStatement sampleScan,
    (OpCost.total_le_of_le (extractCoreM_cost_le v2TableA v2TableB
      (concreteInputOf sampleMessages sampleCoins) sampleStatement sampleScan)).trans_eq
      coreCost_exact.2.2,
    (extractCostM_total_bound v2TableA v2TableB (PathSpec.ofLayout sampleLayout)
      sampleConcreteLayout log21 sampleRoots (fun _ => G10.zero) (fun _ => G10.zero)
      G10.zero G10.zero sampleStatement sampleScan),
    fresh_submission_133_bits.2.2.1,
    multi_extraction_safe_below_crossing⟩

#print axioms nonvacuity_field_arithmetic
#print axioms nonvacuity_trie_merkle
#print axioms nonvacuity_elim_256x364
#print axioms v2Geometry_realizes
#print axioms nonvacuity_check_extractor_security

end V2.Cost.NonVacuity
