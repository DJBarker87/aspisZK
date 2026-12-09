import AspisHonestIdentifyW6

/-! W7, part 1 (1 December 2026): Refines (iii), `point_claims` against `honestClaims`.

Rust at ca8ecf2f3c4, read as written:
- host_semantic.rs `point_claims` / `lane_claims`: for each of the three statement points, the 29
  lanes in order, each `multilinear_evaluate_qm31(&columns[lane], at)`.
- constraints_v4.rs `multilinear_evaluate_qm31`, `sparse_eq_weights`, `sparse_eq_weight_rows`,
  `sparse_eq_prefix_weight`, `sparse_eq_weight_step`, `trailing_boolean_count`: the trailing
  coordinates that are 0 or 1 (from coordinate 9 down) are not expanded; `suffix` is their bits,
  most significant first; for every `prefix < 2^prefix_len` the row `(prefix << trailing) | suffix`
  gets the weight `prod_{c < prefix_len} (bit (prefix_len-1-c) of prefix ? p_c : 1 - p_c)`; the
  value is `sum weight * column[row]` in that order.
- aspis-core state_only_prefix.rs `statement_points` (`state_only_statement_points`):
  `[alpha, successor(alpha), xor12(alpha)]`, the model's `SemanticTransport.points`
  (emitted refinement `AspisRefine.weights_statement_points_refines`, AspisX1 emission of the
  verifier pin; aspis-core is byte-identical between that pin and ca8ecf2f3c4).

The `column.len() != 1024` exit of `multilinear_evaluate_qm31` is unreachable here: every column
of `semantic_columns` has 1024 rows (the C1 columns pass `noncanonical_inputs`, which rejects any
other length; h1, g, d are arrays of 1024). The model columns are `Fin 1024 → K`.

Proved, with loop-shape lemmas and no evaluation:
- `mleRust_eq`: the sparse algorithm equals the dense multilinear sum with LSB-first `toR0`
  weights, for every point (any split of the trailing Boolean coordinates works; the one
  `trailing_boolean_count` returns is used).
- `claims_refines`: Refines (iii) for a run whose `claimsFn` is this transcription, given
  Refines (i) (column 26). -/
set_option autoImplicit false
noncomputable section
namespace AspisRefine.PointClaimsW7
open scoped BigOperators
open Finset

/-! ### Folds and blocks (generic) -/

theorem foldl_add {K : Type} [AddCommMonoid K] (f : ℕ → K) (l : List ℕ) (z : K) :
    l.foldl (fun acc a => acc + f a) z = z + (l.map f).sum := by
  induction l generalizing z with
  | nil => simp
  | cons a l ih => simp only [List.foldl_cons, List.map_cons, List.sum_cons, ih]; abel

theorem foldl_mul {K : Type} [CommMonoid K] (f : ℕ → K) (l : List ℕ) (z : K) :
    l.foldl (fun acc a => acc * f a) z = z * (l.map f).prod := by
  induction l generalizing z with
  | nil => simp
  | cons a l ih => simp only [List.foldl_cons, List.map_cons, List.prod_cons, ih, mul_assoc]

theorem list_sum_range {K : Type} [AddCommMonoid K] (f : ℕ → K) (n : ℕ) :
    ((List.range n).map f).sum = ∑ i ∈ range n, f i := by
  induction n with
  | zero => simp
  | succ n ih => rw [List.range_succ, List.map_append, List.sum_append, ih, sum_range_succ]; simp

theorem list_prod_range {K : Type} [CommMonoid K] (f : ℕ → K) (n : ℕ) :
    ((List.range n).map f).prod = ∏ i ∈ range n, f i := by
  induction n with
  | zero => simp
  | succ n ih => rw [List.range_succ, List.map_append, List.prod_append, ih, prod_range_succ]; simp

theorem sum_block {K : Type} [AddCommMonoid K] (f : ℕ → K) (m n : ℕ) :
    ∑ r ∈ range (m * n), f r = ∑ a ∈ range m, ∑ b ∈ range n, f (a * n + b) := by
  induction m with
  | zero => simp
  | succ m ih => rw [Nat.succ_mul, sum_range_add, ih, sum_range_succ]

/-! ### Bits of `a * 2^T + b` -/

theorem bit_lo (a b T β : ℕ) (hβ : β < T) :
    (a * 2 ^ T + b) / 2 ^ β % 2 = b / 2 ^ β % 2 := by
  obtain ⟨k, rfl⟩ : ∃ k, T = β + 1 + k := ⟨T - β - 1, by omega⟩
  have h1 : a * 2 ^ (β + 1 + k) + b = b + (2 * (a * 2 ^ k)) * 2 ^ β := by ring
  rw [h1, Nat.add_mul_div_right _ _ (by positivity), Nat.add_mul_mod_self_left]

theorem bit_hi (a b T γ : ℕ) (hb : b < 2 ^ T) :
    (a * 2 ^ T + b) / 2 ^ (T + γ) % 2 = a / 2 ^ γ % 2 := by
  rw [pow_add, ← Nat.div_div_eq_div_mul, show a * 2 ^ T + b = b + a * 2 ^ T by ring,
    Nat.add_mul_div_right _ _ (by positivity), Nat.div_eq_of_lt hb, zero_add]

section Generic
variable {K : Type} [Field K] [DecidableEq K]

/-! ### The Boolean low block -/

/-- The low-bit factor of the dense weight at row `b`. -/
def lowProd (e : ℕ → K) (T b : ℕ) : K :=
  ∏ β ∈ range T, (if b / 2 ^ β % 2 = 0 then 1 - e β else e β)

/-- The row whose low bits are the Boolean coordinates `e`. -/
def sufE (e : ℕ → K) (T : ℕ) : ℕ := ∑ β ∈ range T, (if e β = 1 then 2 ^ β else 0)

theorem sufE_succ (e : ℕ → K) (T : ℕ) :
    sufE e (T + 1) = 2 * sufE (fun β => e (β + 1)) T + (if e 0 = 1 then 1 else 0) := by
  unfold sufE
  rw [sum_range_succ', mul_sum]
  congr 1
  · refine sum_congr rfl (fun β _ => ?_)
    split_ifs <;> ring

theorem low_spec : ∀ (T : ℕ) (e : ℕ → K), (∀ β < T, e β = 0 ∨ e β = 1) →
    sufE e T < 2 ^ T ∧ ∀ b < 2 ^ T, lowProd e T b = if b = sufE e T then 1 else 0 := by
  intro T
  induction T with
  | zero =>
    intro e _
    refine ⟨by simp [sufE], fun b hb => ?_⟩
    have : b = 0 := by simpa using hb
    subst this
    simp [lowProd, sufE]
  | succ T ih =>
    intro e he
    obtain ⟨hs, hl⟩ := ih (fun β => e (β + 1)) (fun β hβ => he (β + 1) (by omega))
    have he0 := he 0 (by omega)
    have hp : 2 ^ (T + 1) = 2 * 2 ^ T := by rw [pow_succ]; ring
    refine ⟨?_, fun b hb => ?_⟩
    · rw [sufE_succ, hp]
      split_ifs <;> omega
    · have hb2 : b / 2 < 2 ^ T := by omega
      have hlow : lowProd e (T + 1) b =
          lowProd (fun β => e (β + 1)) T (b / 2) * (if b % 2 = 0 then 1 - e 0 else e 0) := by
        unfold lowProd
        rw [prod_range_succ']
        congr 1
        · refine prod_congr rfl (fun β _ => ?_)
          rw [Nat.div_div_eq_div_mul, show 2 * 2 ^ β = 2 ^ (β + 1) by rw [pow_succ]; ring]
        · simp
      rw [hlow, hl (b / 2) hb2, sufE_succ]
      have hdm := Nat.mod_add_div b 2
      set s := sufE (fun β => e (β + 1)) T with hsdef
      rcases he0 with h0 | h0
      · have ht : (if e 0 = 1 then 1 else 0 : ℕ) = 0 := by rw [h0]; simp
        rw [ht, h0, sub_zero]
        by_cases hq : b / 2 = s
        · by_cases hr : b % 2 = 0
          · rw [if_pos hq, if_pos hr, if_pos (show b = 2 * s + 0 by omega)]; simp
          · rw [if_pos hq, if_neg hr, if_neg (show ¬ b = 2 * s + 0 by omega)]; simp
        · rw [if_neg hq, if_neg (show ¬ b = 2 * s + 0 by omega)]; simp
      · have ht : (if e 0 = 1 then 1 else 0 : ℕ) = 1 := by rw [h0]; simp
        rw [ht, h0, sub_self]
        by_cases hq : b / 2 = s
        · by_cases hr : b % 2 = 0
          · rw [if_pos hq, if_pos hr, if_neg (show ¬ b = 2 * s + 1 by omega)]; simp
          · rw [if_pos hq, if_neg hr, if_pos (show b = 2 * s + 1 by omega)]; simp
        · rw [if_neg hq, if_neg (show ¬ b = 2 * s + 1 by omega)]; simp

/-! ### The Rust function, as written -/

/-- Point coordinates by natural index, zero outside 0..9 (never read there). -/
def qN (q : Fin 10 → K) (c : ℕ) : K := if h : c < 10 then q ⟨c, h⟩ else 0

/-- Column rows by natural index, zero outside 0..1023 (never read there). -/
def colN (col : Fin 1024 → K) (n : ℕ) : K := if h : n < 1024 then col ⟨n, h⟩ else 0

/-- `trailing_boolean_count`: from coordinate `9 - k` downwards while the value is 0 or 1. -/
def tbc (q : Fin 10 → K) (k : ℕ) : ℕ :=
  if h : k < 10 then
    (if q ⟨9 - k, by omega⟩ = 0 ∨ q ⟨9 - k, by omega⟩ = 1 then tbc q (k + 1) else k)
  else k
termination_by 10 - k

theorem tbc_spec (q : Fin 10 → K) : ∀ n k, k + n = 10 →
    k ≤ tbc q k ∧ tbc q k ≤ 10 ∧ ∀ i, k ≤ i → i < tbc q k → (qN q (9 - i) = 0 ∨ qN q (9 - i) = 1) := by
  intro n
  induction n with
  | zero =>
    intro k hk
    rw [tbc, dif_neg (by omega)]
    exact ⟨le_rfl, by omega, fun i h1 h2 => absurd h2 (by omega)⟩
  | succ n ih =>
    intro k hk
    rw [tbc, dif_pos (by omega)]
    split_ifs with hb
    · obtain ⟨h1, h2, h3⟩ := ih (k + 1) (by omega)
      refine ⟨by omega, h2, fun i hi1 hi2 => ?_⟩
      rcases Nat.eq_or_lt_of_le hi1 with h | hlt
      · subst h
        simpa only [qN, dif_pos (show 9 - k < 10 by omega)] using hb
      · exact h3 i (by omega) hi2
    · exact ⟨le_rfl, by omega, fun i h1 h2 => absurd h2 (by omega)⟩

/-- `suffix = (suffix << 1) | (coordinate == ONE)` over coordinates `L..9`, in order. -/
def sufStep (q : Fin 10 → K) (s c : ℕ) : ℕ := (s <<< 1) ||| (if qN q c = 1 then 1 else 0)

def sufRust (q : Fin 10 → K) (L : ℕ) : ℕ := (List.range' L (10 - L)).foldl (sufStep q) 0

/-- `sparse_eq_weight_step`. -/
def stepW (q : Fin 10 → K) (a L c : ℕ) : K :=
  if (a >>> (L - 1 - c)) &&& 1 = 0 then 1 - qN q c else qN q c

/-- `sparse_eq_prefix_weight`: from one, coordinates `0..L-1` in order. -/
def prefW (q : Fin 10 → K) (a L : ℕ) : K := (List.range L).foldl (fun w c => w * stepW q a L c) 1

/-- `(prefix << trailing_boolean) | suffix`. -/
def rowR (a T s : ℕ) : ℕ := (a <<< T) ||| s

/-- `multilinear_evaluate_qm31` on a 1024-row column. -/
def mleRust (q : Fin 10 → K) (col : Fin 1024 → K) : K :=
  (List.range (2 ^ (10 - tbc q 0))).foldl
    (fun acc a => acc + prefW q a (10 - tbc q 0) * colN col (rowR a (tbc q 0) (sufRust q (10 - tbc q 0)))) 0

/-- The dense multilinear evaluation with LSB-first weights `toR0 q` (R-D's `eqWeight`). -/
def dense (q : Fin 10 → K) (col : Fin 1024 → K) : K :=
  ∑ r : Fin 1024, (∏ b : Fin 10, if r.val / 2 ^ b.val % 2 = 0 then 1 - q ⟨9 - b.val, by omega⟩
    else q ⟨9 - b.val, by omega⟩) * col r

/-! ### Shapes of the loops -/

theorem sufStep_eq (q : Fin 10 → K) (s c : ℕ) :
    sufStep q s c = 2 * s + (if qN q c = 1 then 1 else 0) := by
  unfold sufStep
  rw [← Nat.shiftLeft_add_eq_or_of_lt (by split_ifs <;> norm_num), Nat.shiftLeft_eq]
  ring

theorem sufFold (q : Fin 10 → K) (L : ℕ) : ∀ n, (List.range' L n).foldl (sufStep q) 0 =
    sufE (fun β => qN q (L + n - 1 - β)) n := by
  intro n
  induction n with
  | zero => simp [sufE]
  | succ n ih =>
    rw [List.range'_concat, List.foldl_append, ih, List.foldl_cons, List.foldl_nil, sufStep_eq,
      sufE_succ]
    have e1 : (fun β => qN q (L + (n + 1) - 1 - (β + 1))) = fun β => qN q (L + n - 1 - β) := by
      funext β; congr 1; omega
    have e2 : L + 1 * n = L + (n + 1) - 1 - 0 := by omega
    rw [e1, e2]

theorem prefW_eq (q : Fin 10 → K) (a L : ℕ) :
    prefW q a L = ∏ c ∈ range L,
      (if a / 2 ^ (L - 1 - c) % 2 = 0 then 1 - qN q c else qN q c) := by
  unfold prefW
  rw [foldl_mul (fun c => stepW q a L c), one_mul, list_prod_range]
  refine prod_congr rfl (fun c _ => ?_)
  simp only [stepW, Nat.shiftRight_eq_div_pow, Nat.and_one_is_mod]

/-! ### The main identity -/

theorem mleRust_eq (q : Fin 10 → K) (col : Fin 1024 → K) : mleRust q col = dense q col := by
  obtain ⟨-, hT10, hbool⟩ := tbc_spec q 10 0 (by omega)
  set T := tbc q 0 with hTdef
  set L := 10 - T with hL
  have hTL : T + L = 10 := by omega
  -- the low coordinates
  let e : ℕ → K := fun β => qN q (9 - β)
  have he : ∀ β < T, e β = 0 ∨ e β = 1 := fun β hβ => hbool β (by omega) hβ
  obtain ⟨hsuf, hlow⟩ := low_spec T e he
  have hs : sufRust q L = sufE e T := by
    unfold sufRust
    rw [show 10 - L = T by omega, sufFold]
    congr 1
    funext β
    show qN q (L + T - 1 - β) = qN q (9 - β)
    congr 1
    omega
  -- the Rust side as a sum
  have hR : mleRust q col = ∑ a ∈ range (2 ^ L), prefW q a L * colN col (a * 2 ^ T + sufE e T) := by
    unfold mleRust
    rw [← hTdef, ← hL, hs]
    rw [foldl_add (fun a => prefW q a L * colN col (rowR a T (sufE e T))), zero_add, list_sum_range]
    refine sum_congr rfl (fun a _ => ?_)
    unfold rowR
    rw [← Nat.shiftLeft_add_eq_or_of_lt hsuf, Nat.shiftLeft_eq]
  -- the dense side as a sum over blocks
  let tN : ℕ → ℕ → K := fun r b => if r / 2 ^ b % 2 = 0 then 1 - qN q (9 - b) else qN q (9 - b)
  have hD : dense q col = ∑ a ∈ range (2 ^ L), ∑ b ∈ range (2 ^ T),
      (∏ β ∈ range 10, tN (a * 2 ^ T + b) β) * colN col (a * 2 ^ T + b) := by
    unfold dense
    rw [← sum_block (fun r => (∏ β ∈ range 10, tN r β) * colN col r), ← pow_add,
      show L + T = 10 by omega]
    rw [← Fin.sum_univ_eq_sum_range (fun r => (∏ β ∈ range 10, tN r β) * colN col r) (2 ^ 10)]
    refine Fintype.sum_congr _ _ (fun r => ?_)
    have hr : r.val < 1024 := r.isLt
    rw [← Fin.prod_univ_eq_prod_range (fun β => tN r.val β) 10]
    simp only [colN, dif_pos hr, tN, qN, dif_pos (show ∀ b : Fin 10, 9 - b.val < 10 from fun b => by omega)]
    rfl
  rw [hR, hD]
  refine sum_congr rfl (fun a ha => ?_)
  have hsplit : ∀ b < 2 ^ T, (∏ β ∈ range 10, tN (a * 2 ^ T + b) β) =
      prefW q a L * lowProd e T b := by
    intro b hb
    have h10 : range 10 = range (T + L) := by rw [hTL]
    rw [h10, prod_range_add, mul_comm]
    refine congrArg₂ (· * ·) ?_ ?_
    · rw [prefW_eq, ← prod_range_reflect]
      refine prod_congr rfl (fun γ hγ => ?_)
      have hγ' : γ < L := mem_range.mp hγ
      simp only [tN]
      rw [bit_hi a b T (L - 1 - γ) hb, show 9 - (T + (L - 1 - γ)) = γ by omega]
    · unfold lowProd
      refine prod_congr rfl (fun β hβ => ?_)
      simp only [tN, bit_lo a b T β (mem_range.mp hβ)]
      rfl
  rw [sum_congr rfl (fun b hb => by rw [hsplit b (mem_range.mp hb), hlow b (mem_range.mp hb)]),
    sum_eq_single (sufE e T)]
  · simp
  · intro b _ hb
    simp [hb]
  · intro h
    exact absurd (mem_range.mpr hsuf) h

end Generic

/-! ### Ring-hom transport of the model points -/

section Map
variable {K L : Type} [Field K] [Field L]

theorem map_succCarry (f : K →+* L) (p : Fin 10 → K) :
    ∀ k, f (R0P.SemSource.succCarry p k) = R0P.SemSource.succCarry (fun j => f (p j)) k := by
  intro k
  induction k with
  | zero => simp [R0P.SemSource.succCarry]
  | succ k ih =>
    simp only [R0P.SemSource.succCarry, map_mul, ih]
    split_ifs <;> simp

theorem map_successorPoint (f : K →+* L) (p : Fin 10 → K) (c : Fin 10) :
    f (R0P.SemSource.successorPoint p c) = R0P.SemSource.successorPoint (fun j => f (p j)) c := by
  simp only [R0P.SemSource.successorPoint, map_add, map_sub, map_mul, map_succCarry]

theorem map_xor12Point (f : K →+* L) (p : Fin 10 → K) (c : Fin 10) :
    f (R0P.SemSource.xor12Point p c) = R0P.SemSource.xor12Point (fun j => f (p j)) c := by
  simp only [R0P.SemSource.xor12Point]
  split_ifs <;> simp

/-- `state_only_statement_points`: `[alpha, successor, xor12]` (= `SemanticTransport.points`). -/
def pts (v : Fin 10 → K) : Fin 3 → Fin 10 → K :=
  ![v, R0P.SemSource.successorPoint v, R0P.SemSource.xor12Point v]

theorem map_pts (f : K →+* L) (v : Fin 10 → K) (j : Fin 3) (c : Fin 10) :
    f (pts v j c) = pts (fun k => f (v k)) j c := by
  fin_cases j
  · rfl
  · exact map_successorPoint f v c
  · exact map_xor12Point f v c

theorem toR0_pts (v : Fin 10 → K) (j : Fin 3) :
    R0P.SemSource.toR0 (pts v j) = R0P.SemSource.openingPoints v j := by
  fin_cases j <;> rfl

theorem map_dense [DecidableEq K] [DecidableEq L] (f : K →+* L) (q : Fin 10 → K) (col : Fin 1024 → K) :
    f (dense q col) = dense (fun k => f (q k)) (fun r => f (col r)) := by
  simp only [dense, map_sum, map_mul, map_prod]
  refine Fintype.sum_congr _ _ (fun r => ?_)
  congr 1
  refine Finset.prod_congr rfl (fun b _ => ?_)
  split_ifs <;> simp

end Map

/-! ### Refines (iii) for the run -/

section Run
open AspisRefine.IdentifyW6 AspisV8R15.ExactTowerBase AspisWideTower

/-- `point_claims(&columns, point)` on the run's `semantic_columns`. -/
def claimsRust (r : RustSem) (v : Fin 10 → QM31Exact) : Fin 3 → Fin 29 → QM31Exact :=
  fun j l => mleRust (pts v j) (r.cols l)

theorem dense_eq_claims (t : R0P.Trace WideExact) (v : Fin 10 → WideExact) (j : Fin 3) (l : Fin 29) :
    dense (pts v j) (t l) = R0P.SemSource.honestClaims t v j l := by
  simp only [R0P.SemSource.honestClaims, ← toR0_pts, AspisR0.LinearDual.dot,
    AspisR0.Opening.eqWeight, R0P.SemSource.toR0, dense]

/-- Refines (iii): the lifted Rust claims are the model's honest claims of the run's trace,
given Refines (i) (column 26 is the model helper column). -/
theorem claims_refines (r : RustSem) (x : R0P.Public HonestSpend.M31)
    (h26 : ∀ b, lift (r.h1 b) = r.trace x 26 b) (v : Fin 10 → QM31Exact) (j : Fin 3) (l : Fin 29) :
    lift (claimsRust r v j l) = R0P.SemSource.honestClaims (r.trace x) (fun k => lift (v k)) j l := by
  unfold claimsRust
  rw [mleRust_eq, map_dense, ← dense_eq_claims]
  have hp : (fun k => lift (pts v j k)) = pts (fun k => lift (v k)) j := funext (map_pts lift v j)
  have hc : (fun b => lift (r.cols l b)) = r.trace x l := by
    funext b
    by_cases h : l.val = 26
    · have hl : l = 26 := Fin.ext h
      subst hl
      exact h26 b
    · exact cols_lift r x l h b
  rw [hp, hc]

/-- Refines (iii) in W6's form, for a run whose `claimsFn` is `point_claims` as written. -/
theorem refines_iii (r : RustSem) (x : R0P.Public HonestSpend.M31)
    (hc : r.claimsFn = claimsRust r) (h26 : ∀ b, lift (r.h1 b) = r.trace x 26 b) :
    ∀ v j l, lift (r.claimsFn v j l) =
      R0P.SemSource.honestClaims (r.trace x) (fun k => lift (v k)) j l := by
  intro v j l
  rw [hc]
  exact claims_refines r x h26 v j l

end Run

#print axioms foldl_add
#print axioms sum_block
#print axioms bit_lo
#print axioms bit_hi
#print axioms low_spec
#print axioms tbc_spec
#print axioms sufFold
#print axioms prefW_eq
#print axioms mleRust_eq
#print axioms map_pts
#print axioms map_dense
#print axioms dense_eq_claims
#print axioms claims_refines
#print axioms refines_iii
end AspisRefine.PointClaimsW7
