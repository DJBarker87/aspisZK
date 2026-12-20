import F2NightChebTable

/-! Materialize the initial natural-line basis using the nine shared powers. -/
set_option autoImplicit false
namespace AspisE2E.F2Night

open CompPoly AspisWide.NaturalBasisComputable

variable {K : Type} [Field K] [BEq K] [LawfulBEq K]

/-- Follow the right fold of the basis definition, retaining the exact
operand order of each convolution. -/
def chebProductWork (f : Nat → CPolynomial K) :
    List Nat → CPolynomial K × Nat × Nat
  | [] => (1, 0, 0)
  | b :: bs =>
    let prev := chebProductWork f bs
    let prod := polynomialMulWork (f b) prev.1
    (prod.1, prev.2.1 + prod.2.1, prev.2.2 + prod.2.2)

theorem chebProductWork_value (f g : Nat → CPolynomial K) (bs : List Nat)
    (h : ∀ b ∈ bs, f b = g b) :
    (chebProductWork f bs).1 = bs.foldr (fun b acc => g b * acc) 1 := by
  induction bs with
  | nil => rfl
  | cons b bs ih =>
    simp only [chebProductWork, polynomialMulWork_value, List.foldr_cons,
      h b List.mem_cons_self, ih (fun b hb => h b (List.mem_cons_of_mem _ hb))]

/-- The sum of selected power-of-two degrees bounds every suffix degree.
Each convolution charges its left width times the common cap. -/
theorem chebProductWork_counts (f : Nat → CPolynomial K) (bs : List Nat) (cap : Nat)
    (hf : ∀ b ∈ bs, (f b).val.size ≤ 2 ^ b + 1)
    (hc : (bs.map (fun b => 2 ^ b)).sum + 1 ≤ cap) :
    let degree := (bs.map (fun b => 2 ^ b)).sum
    let out := chebProductWork f bs
    out.1.val.size ≤ degree + 1 ∧
      out.2.1 ≤ 2 * degree * cap ∧ out.2.2 ≤ 2 * degree * cap := by
  induction bs with
  | nil => exact ⟨Nat.le_refl _, Nat.zero_le _, Nat.zero_le _⟩
  | cons b bs ih =>
    let degree := (bs.map (fun b => 2 ^ b)).sum
    let prev := chebProductWork f bs
    let prod := polynomialMulWork (f b) prev.1
    simp only [List.map_cons, List.sum_cons] at hc
    change 2 ^ b + degree + 1 ≤ cap at hc
    obtain ⟨hw, hm, ha⟩ := ih (fun b hb => hf b (List.mem_cons_of_mem _ hb))
      ((Nat.add_le_add_right (Nat.le_add_left degree (2 ^ b)) 1).trans hc)
    change prev.1.val.size ≤ degree + 1 at hw
    change prev.2.1 ≤ 2 * degree * cap at hm
    change prev.2.2 ≤ 2 * degree * cap at ha
    have hb := hf b List.mem_cons_self
    have hpos : 0 < (2 : Nat) ^ b := Nat.pow_pos (by decide)
    have hleft : (f b).val.size ≤ 2 * 2 ^ b := by omega
    have hwidth : (f b).val.size + prev.1.val.size - 1 ≤ 2 ^ b + degree + 1 := by omega
    obtain ⟨hpm, hpa⟩ := polynomialMulWork_counts (f b) prev.1
    have htail : degree + 1 ≤ cap :=
      (Nat.add_le_add_right (Nat.le_add_left degree (2 ^ b)) 1).trans hc
    have hpm' : prod.2.1 ≤ 2 * 2 ^ b * cap :=
      hpm.le.trans (Nat.mul_le_mul hleft (hw.trans htail))
    have hpa' : prod.2.2 ≤ 2 * 2 ^ b * cap :=
      hpa.trans (Nat.mul_le_mul hleft (hwidth.trans hc))
    change prod.1.val.size ≤ 2 ^ b + degree + 1 ∧
      prev.2.1 + prod.2.1 ≤ 2 * (2 ^ b + degree) * cap ∧
      prev.2.2 + prod.2.2 ≤ 2 * (2 ^ b + degree) * cap
    rw [Nat.mul_add, Nat.add_mul]
    refine ⟨?_, by omega, by omega⟩
    change (polynomialMulWork (f b) prev.1).1.val.size ≤ _
    rw [polynomialMulWork_value]
    exact (polynomialMulWork_size _ _).trans hwidth

private theorem initial_bit_le (i : Fin 512) (b : Nat) (hb : b ∈ i.val.bitIndices) :
    b ≤ 8 := by
  have hpow := Nat.two_pow_le_of_mem_bitIndices hb
  by_contra! hn
  have hlarge : 512 ≤ (2 : Nat) ^ b := Nat.pow_le_pow_right (show 0 < (2 : Nat) by decide) hn
  omega

private theorem initial_row_value (powers : Array (CPolynomial K))
    (hpow : ∀ i, i ≤ 8 → powers.getD i 0 = cChebPow i) (i : Fin 512) :
    (chebProductWork (fun b => powers.getD b 0) i.val.bitIndices).1 =
      cNaturalLinePoly i.val :=
  chebProductWork_value _ _ _ (fun b hb => hpow b (initial_bit_le i b hb))

variable [DecidableEq K] [NeZero (2 : K)]

private theorem initial_row_counts (powers : Array (CPolynomial K))
    (hpow : ∀ i, i ≤ 8 → powers.getD i 0 = cChebPow i) (i : Fin 512) :
    let row := chebProductWork (fun b => powers.getD b 0) i.val.bitIndices
    row.2.1 ≤ 523264 ∧ row.2.2 ≤ 523264 := by
  have h := Nat.sum_map_two_pow_bitIndices i.val
  obtain ⟨_, hm, ha⟩ := chebProductWork_counts
    (fun b => powers.getD b 0) i.val.bitIndices 512
    (fun b hb => by
      rw [hpow b (initial_bit_le i b hb)]
      exact chebPow_width b)
    (by rw [h]; exact i.isLt)
  rw [h] at hm ha
  have hcap : 2 * i.val * 512 ≤ 523264 := by omega
  exact ⟨hm.trans hcap, ha.trans hcap⟩

/-- Build the shared powers once, then materialize each of the 512 basis
entries once. Track coefficient products and additions in these phases. -/
def initialBasisTableWork : Array (CPolynomial K) × Nat × Nat :=
  let powers := chebTableWork (K := K) 8
  let rows := Array.ofFn (fun i : Fin 512 =>
    chebProductWork (fun b => powers.1.getD b 0) i.val.bitIndices)
  (rows.map Prod.fst,
    powers.2.1 + (rows.toList.map fun r => r.2.1).sum,
    powers.2.2 + (rows.toList.map fun r => r.2.2).sum)

theorem initialBasisTableWork_value :
    (initialBasisTableWork (K := K)).1 = initialBasisTable := by
  apply Array.ext
  · simp only [initialBasisTableWork, initialBasisTable, Array.size_map, Array.size_ofFn]
  · intro i hi hj
    have h : i < 512 := by simpa only [initialBasisTable, Array.size_ofFn] using hj
    simp only [initialBasisTableWork, initialBasisTable, Array.getElem_map, Array.getElem_ofFn]
    exact initial_row_value _ (chebTableWork_getD 8) ⟨i, h⟩

private theorem sum_map_le {A : Type} (xs : List A) (f : A → Nat) (cap : Nat)
    (h : ∀ x ∈ xs, f x ≤ cap) : (xs.map f).sum ≤ xs.length * cap := by
  induction xs with
  | nil => exact Nat.zero_le _
  | cons x xs ih =>
    simp only [List.map_cons, List.sum_cons, List.length_cons, Nat.add_mul, Nat.one_mul]
    have hx := h x List.mem_cons_self
    have ht := ih (fun y hy => h y (List.mem_cons_of_mem _ hy))
    omega

theorem initialBasisTableWork_counts :
    (initialBasisTableWork (K := K)).2.1 ≤ 268045328 ∧
    (initialBasisTableWork (K := K)).2.2 ≤ 268179480 := by
  let powers := chebTableWork (K := K) 8
  let rows := Array.ofFn (fun i : Fin 512 =>
    chebProductWork (fun b => powers.1.getD b 0) i.val.bitIndices)
  have hlen : rows.toList.length = 512 := by simp only [Array.length_toList, rows, Array.size_ofFn]
  have hr (r : CPolynomial K × Nat × Nat) (h : r ∈ rows.toList) :
      r.2.1 ≤ 523264 ∧ r.2.2 ≤ 523264 := by
    obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem h
    have hi' : i < 512 := by omega
    simpa only [Array.getElem_toList, rows, Array.getElem_ofFn] using
      initial_row_counts powers.1 (chebTableWork_getD 8) ⟨i, hi'⟩
  have hm := sum_map_le rows.toList (fun r => r.2.1) 523264 (fun r h => (hr r h).1)
  have ha := sum_map_le rows.toList (fun r => r.2.2) 523264 (fun r h => (hr r h).2)
  obtain ⟨hpm, hpa⟩ := chebTableWork_counts (K := K) 8 (Nat.le_refl _)
  rw [hlen] at hm ha
  exact ⟨Nat.add_le_add hpm hm, Nat.add_le_add hpa ha⟩

#print axioms chebProductWork_value
#print axioms chebProductWork_counts
#print axioms initialBasisTableWork_value
#print axioms initialBasisTableWork_counts

end AspisE2E.F2Night
