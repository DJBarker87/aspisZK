import AspisHonestIdentifyW6

/-! W8, part 1 (1 December 2026): Refines (i), column 26.

The prover (crates/aspis-r1-cost-probe/src/host_semantic.rs at ca8ecf2f3c4, `build` and
`build_with_material`) builds the helper column with
`build_pool_v1_pair_forest_copy_helper_v1(&compiled.trace, next_pair_index, lambda, chi)` on the
UNMASKED compiled trace, then `apply_pool_v1_pair_forest_h1_padding_mask_v1(&mut h1, h1_padding)`.
Transcribed here, over any field `Q`, as written:

- aspis-statement/src/logup.rs `compress_tagged_tuple`: `compress` (counted loop
  `compressed += power * v_i; power *= lambda`, from `lift(tag)` and `power = lambda`);
- pair_forest_trace.rs `pool_v1_pair_forest_copy_rows_v1`, `place_copy_link`,
  `place_copy_endpoint`, `first_zero_weight`: `copyRows`, `placeLink`, `placeAt`, `place`. The
  registry loop stops at the first failure (`foldlM` in `Option`). An endpoint goes to the FIRST
  slot of its row and side whose weight is zero; a zero-weight endpoint therefore leaves its slot
  free and may be overwritten by a later endpoint (the dynamic slot assignment);
- logup.rs `build_copy_logup_helper`, `copy_logup_helper_row`, `copy_logup_helper_term`:
  `helperRust`, `helperRow`, `addStep`/`subStep`, `helperTerm` (`try_inv` is `none` exactly at
  zero);
- aspis-prover/src/state_only_hiding.rs `apply_h1_padding_mask_for_active` with the pair-forest
  active rows: `applyPad`.

The registry entry the loop reads is `RLink`: tag, the producer and consumer rows, the sixteen
limbs `tuple_value` reads from the compiled trace (lifted), and the weight `copy_weight`. Comparisons
of lifted M31 values with zero are faithful because the lift is injective.

Proved (`col26_generic`): if the registry reads the model trace `U` (`RegReads`: the Rust registry,
in order, carries the rows, tags and weights of `R0P.copyLinks`, and its limbs are the model
endpoint tuples of `U`), `chi` is off the row poles of `U`, the padding is a `ProverPad` and the
active-row list is `CopyActiveRow`, then the Rust run returns `Some h1` (no `CopyLayout`, no
`ActivePole`, no `TraceShape`) and, for every masked trace `M` that agrees with `U` off the mask
cells, `h1` is column 26 of `withHelper .. M`. The proof uses the dynamic-slot invariant (the sum
over the two slots of `w / (chi - v)` is the sum over the endpoints placed on that row), the
static-slot catalogue of the model (`copy_*_slots_nodup`), W3's `rowHelper_ignores_masks` and W2's
`col26_rust`.

`refines_i` instantiates this at a `RustSem` (Q = QM31Exact, K = WideExact, M = the committed
trace, U = the lifted model trace of the wallet). -/
set_option autoImplicit false
noncomputable section
namespace AspisRefine.HelperColumnW8
open R0P AspisRefine.HonestCopyHelper AspisRefine.HonestHelperW2 AspisRefine.HonestMaskReads
attribute [local instance] Classical.propDecidable

theorem fin2 (s : Fin 2) : s = 0 ∨ s = 1 := by
  rcases s with ⟨_ | _ | n, h⟩
  · exact Or.inl rfl
  · exact Or.inr rfl
  · omega

/-! ### The Rust helper builder, as written -/
section Rust
variable {Q : Type} [Field Q]

/-- One side of a `CopyLogUpRow`: two slot values and two slot weights. -/
structure Slots (Q : Type) where
  v : Fin 2 → Q
  w : Fin 2 → Q

def emptySlots : Slots Q := ⟨fun _ => 0, fun _ => 0⟩

/-- `place_copy_endpoint` on one side of one row: `first_zero_weight`, then write the value and
the weight to that slot; `None` (`CopyLayout`) when both weights are nonzero. -/
def place (s : Slots Q) (val wt : Q) : Option (Slots Q) :=
  if s.w 0 = 0 then some ⟨Function.update s.v 0 val, Function.update s.w 0 wt⟩
  else if s.w 1 = 0 then some ⟨Function.update s.v 1 val, Function.update s.w 1 wt⟩
  else none

/-- One registry link as the loop reads it; side 0 is the producer, side 1 the consumer. -/
structure RLink (Q : Type) where
  tag : Q
  row : Fin 2 → Fin 1024
  limbs : Fin 2 → Fin 16 → Q
  wt : Q

/-- `compress_tagged_tuple`, the counted loop over the sixteen values. -/
def compressAux (tag : Q) (vals : Fin 16 → Q) (lam : Q) : Nat → Q × Q
  | 0 => (tag, lam)
  | n + 1 =>
    ((compressAux tag vals lam n).1 +
        (compressAux tag vals lam n).2 * (if h : n < 16 then vals ⟨n, h⟩ else 0),
      (compressAux tag vals lam n).2 * lam)

def compress (tag : Q) (vals : Fin 16 → Q) (lam : Q) : Q := (compressAux tag vals lam 16).1

/-- The rows table: side, then row. -/
abbrev Table (Q : Type) := Fin 2 → Fin 1024 → Slots Q

def placeAt (t : Table Q) (side : Fin 2) (r : Fin 1024) (val wt : Q) : Option (Table Q) :=
  (place (t side r) val wt).map fun s => Function.update t side (Function.update (t side) r s)

def endVal (lam : Q) (e : RLink Q) (side : Fin 2) : Q := compress e.tag (e.limbs side) lam

/-- `place_copy_link`: producer endpoint, then consumer endpoint. -/
def placeLink (lam : Q) (t : Table Q) (e : RLink Q) : Option (Table Q) :=
  (placeAt t 0 (e.row 0) (endVal lam e 0) e.wt).bind fun t1 =>
    placeAt t1 1 (e.row 1) (endVal lam e 1) e.wt

/-- `pool_v1_pair_forest_copy_rows_v1`: 1024 empty rows, the registry in order. -/
def copyRows (lam : Q) (reg : List (RLink Q)) : Option (Table Q) :=
  reg.foldlM (placeLink lam) (fun _ _ => emptySlots)

/-- `copy_logup_helper_term_total`: total `(chi - endpoint)^-1 * weight` (`0⁻¹ = 0` at a pole). -/
def helperTerm (chi val wt : Q) : Option Q :=
  some ((chi - val)⁻¹ * wt)

def addStep (chi : Q) (s : Slots Q) (i : Fin 2) (acc : Q) : Option Q :=
  if s.w i ≠ 0 then (helperTerm chi (s.v i) (s.w i)).map (fun y => acc + y) else some acc

def subStep (chi : Q) (s : Slots Q) (i : Fin 2) (acc : Q) : Option Q :=
  if s.w i ≠ 0 then (helperTerm chi (s.v i) (s.w i)).map (fun y => acc - y) else some acc

/-- `copy_logup_helper_row`: producer slots 0, 1 added, consumer slots 0, 1 subtracted. -/
def helperRow (chi : Q) (p c : Slots Q) : Option Q :=
  ((((some 0).bind (addStep chi p 0)).bind (addStep chi p 1)).bind (subStep chi c 0)).bind
    (subStep chi c 1)

/-- `build_pool_v1_pair_forest_copy_helper_v1`: the rows, then `build_copy_logup_helper`, which
fails if any row fails. -/
def helperRust (lam chi : Q) (reg : List (RLink Q)) : Option (Fin 1024 → Q) :=
  (copyRows lam reg).bind fun t =>
    if h : ∀ b, (helperRow chi (t 0 b) (t 1 b)).isSome then
      some fun b => (helperRow chi (t 0 b) (t 1 b)).get (h b)
    else none

/-- `apply_h1_padding_mask_for_active` at the active-row list `act`: refuse unless the padding is
zero on active rows and sums to zero on the others, then add it row by row. -/
def applyPad (act : Fin 1024 → Prop) (pad : Fin 1024 → Q) (h : Fin 1024 → Q) :
    Option (Fin 1024 → Q) :=
  if (∀ r, act r → pad r = 0) ∧ ∑ r ∈ Finset.univ.filter (fun r => ¬ act r), pad r = 0 then
    some fun r => h r + pad r
  else none

/-! #### Shape lemmas -/

theorem compressAux_spec (tag : Q) (vals : Fin 16 → Q) (lam : Q) (n : Nat) :
    compressAux tag vals lam n =
      (tag + ∑ i ∈ Finset.range n, lam ^ (i + 1) * (if h : i < 16 then vals ⟨i, h⟩ else 0),
        lam ^ (n + 1)) := by
  induction n with
  | zero => simp [compressAux]
  | succ n ih =>
    simp only [compressAux, ih]
    refine Prod.ext ?_ ?_
    · simp only [Finset.sum_range_succ]
      ring
    · ring

theorem compress_eq (tag : Q) (vals : Fin 16 → Q) (lam : Q) :
    compress tag vals lam = tag + ∑ i : Fin 16, lam ^ (i.val + 1) * vals i := by
  unfold compress
  rw [compressAux_spec]
  dsimp only
  congr 1

theorem upd_apply (t : Table Q) (side : Fin 2) (r : Fin 1024) (s : Slots Q) (side' : Fin 2)
    (r' : Fin 1024) :
    Function.update t side (Function.update (t side) r s) side' r' =
      if side' = side ∧ r' = r then s else t side' r' := by
  by_cases h1 : side' = side
  · subst h1
    rw [Function.update_self]
    by_cases h2 : r' = r
    · subst h2
      rw [Function.update_self, if_pos ⟨rfl, rfl⟩]
    · rw [Function.update_of_ne h2, if_neg (fun h => h2 h.2)]
  · rw [Function.update_of_ne h1, if_neg (fun h => h1 h.1)]

end Rust

/-! ### The dynamic-slot invariant -/
section Invariant
variable {Q K : Type} [Field Q] [Field K] (f : Q →+* K)

/-- The two slots' contributions, in `K`. A zero-weight slot contributes zero. -/
def Ssum (chi : Q) (s : Slots Q) : K := ∑ i : Fin 2, (f chi - f (s.v i))⁻¹ * f (s.w i)

/-- Every weighted slot is off the pole. -/
def Good (chi : Q) (s : Slots Q) : Prop := ∀ i, s.w i ≠ 0 → chi - s.v i ≠ 0

/-- Number of zero-weight slots. -/
def free {Q : Type} [Field Q] (s : Slots Q) : Nat :=
  (if s.w 0 = 0 then 1 else 0) + (if s.w 1 = 0 then 1 else 0)

/-- Number of registry endpoints on a row and side. -/
def cnt {Q : Type} (L : List (RLink Q)) (side : Fin 2) (r : Fin 1024) : Nat :=
  (L.filter fun e => decide (e.row side = r)).length

/-- The sum, over the registry endpoints on a row and side, of `w / (chi - value)`. -/
def rsum (chi lam : Q) (L : List (RLink Q)) (side : Fin 2) (r : Fin 1024) : K :=
  (L.map fun e => if e.row side = r then (f chi - f (endVal lam e side))⁻¹ * f e.wt else 0).sum

theorem cnt_cons {Q : Type} (e : RLink Q) (L : List (RLink Q)) (side : Fin 2) (r : Fin 1024) :
    cnt (e :: L) side r = (if e.row side = r then 1 else 0) + cnt L side r := by
  unfold cnt
  by_cases h : e.row side = r
  · simp only [List.filter_cons, h, decide_true, if_true, List.length_cons]
    omega
  · simp only [List.filter_cons, h, decide_false, Bool.false_eq_true, if_false]
    omega

theorem rsum_cons (chi lam : Q) (e : RLink Q) (L : List (RLink Q)) (side : Fin 2) (r : Fin 1024) :
    rsum f chi lam (e :: L) side r =
      (if e.row side = r then (f chi - f (endVal lam e side))⁻¹ * f e.wt else 0) +
        rsum f chi lam L side r := by
  simp only [rsum, List.map_cons, List.sum_cons]

theorem place_spec (chi : Q) (s : Slots Q) (val wt : Q) (hfree : 1 ≤ free s)
    (hg : Good chi s) (hv : wt ≠ 0 → chi - val ≠ 0) :
    ∃ s', place s val wt = some s' ∧ free s ≤ free s' + 1 ∧ Good chi s' ∧
      Ssum f chi s' = Ssum f chi s + (f chi - f val)⁻¹ * f wt := by
  have n10 : (1 : Fin 2) ≠ 0 := by decide
  have n01 : (0 : Fin 2) ≠ 1 := by decide
  unfold place
  by_cases h0 : s.w 0 = 0
  · rw [if_pos h0]
    refine ⟨_, rfl, ?_, ?_, ?_⟩
    · simp only [free, Function.update_self, Function.update_of_ne n10, h0, if_true]
      split_ifs <;> omega
    · intro i hi
      rcases fin2 i with rfl | rfl
      · simp only [Function.update_self] at hi ⊢
        exact hv hi
      · simp only [Function.update_of_ne n10] at hi ⊢
        exact hg 1 hi
    · simp only [Ssum, Fin.sum_univ_two, Function.update_self, Function.update_of_ne n10, h0,
        map_zero, mul_zero, zero_add]
      ring
  · rw [if_neg h0]
    by_cases h1 : s.w 1 = 0
    · rw [if_pos h1]
      refine ⟨_, rfl, ?_, ?_, ?_⟩
      · simp only [free, Function.update_self, Function.update_of_ne n01, h0, h1, if_false]
        split_ifs <;> omega
      · intro i hi
        rcases fin2 i with rfl | rfl
        · simp only [Function.update_of_ne n01] at hi ⊢
          exact hg 0 hi
        · simp only [Function.update_self] at hi ⊢
          exact hv hi
      · simp only [Ssum, Fin.sum_univ_two, Function.update_self, Function.update_of_ne n01, h1,
          map_zero, mul_zero, add_zero]
    · exfalso
      simp only [free, h0, h1, if_false] at hfree
      omega

/-- The registry loop does not fail when every row and side receives at most as many endpoints
as it has free slots and no weighted endpoint is a pole; the slot sums then grow by exactly the
endpoints placed. -/
theorem fold_spec (lam chi : Q) : ∀ (L : List (RLink Q)) (t : Table Q),
    (∀ side r, cnt L side r ≤ free (t side r)) → (∀ side r, Good chi (t side r)) →
    (∀ e ∈ L, ∀ side, e.wt ≠ 0 → chi - endVal lam e side ≠ 0) →
    ∃ t', L.foldlM (placeLink lam) t = some t' ∧ (∀ side r, Good chi (t' side r)) ∧
      ∀ side r, Ssum f chi (t' side r) = Ssum f chi (t side r) + rsum f chi lam L side r
  | [], t, _, hg, _ => ⟨t, rfl, hg, fun _ _ => by simp [rsum]⟩
  | e :: L, t, hfree, hg, hpole => by
    have n10 : ¬ ((1 : Fin 2) = 0) := by decide
    have f0 : 1 ≤ free (t 0 (e.row 0)) := by
      have := hfree 0 (e.row 0)
      rw [cnt_cons, if_pos rfl] at this
      omega
    obtain ⟨s1, hs1, hf1, hg1, hS1⟩ := place_spec f chi (t 0 (e.row 0)) (endVal lam e 0) e.wt f0
      (hg _ _) (hpole e List.mem_cons_self 0)
    obtain ⟨t1, ht1⟩ : ∃ t1, t1 = Function.update t 0 (Function.update (t 0) (e.row 0) s1) :=
      ⟨_, rfl⟩
    have t1a : ∀ side r, t1 side r = if side = 0 ∧ r = e.row 0 then s1 else t side r := by
      intro side r; rw [ht1, upd_apply]
    have e11 : t1 1 (e.row 1) = t 1 (e.row 1) := by
      rw [t1a, if_neg (fun h => n10 h.1)]
    have f1 : 1 ≤ free (t1 1 (e.row 1)) := by
      have := hfree 1 (e.row 1)
      rw [cnt_cons, if_pos rfl] at this
      rw [e11]
      omega
    have g1 : Good chi (t1 1 (e.row 1)) := by rw [e11]; exact hg _ _
    obtain ⟨s2, hs2, hf2, hg2, hS2⟩ := place_spec f chi (t1 1 (e.row 1)) (endVal lam e 1) e.wt f1
      g1 (hpole e List.mem_cons_self 1)
    obtain ⟨t2, ht2⟩ : ∃ t2, t2 = Function.update t1 1 (Function.update (t1 1) (e.row 1) s2) :=
      ⟨_, rfl⟩
    have t2a : ∀ side r, t2 side r = if side = 1 ∧ r = e.row 1 then s2 else t1 side r := by
      intro side r; rw [ht2, upd_apply]
    rw [e11] at hf2 hS2
    have hstep : placeLink lam t e = some t2 := by
      simp only [placeLink, placeAt, hs1, Option.map_some, Option.bind_some]
      rw [← ht1, hs2, Option.map_some, ← ht2]
    -- the three facts at t2, by position
    have pos : ∀ side r, (side = 1 ∧ r = e.row 1) ∨ (side = 0 ∧ r = e.row 0) ∨
        (e.row side ≠ r ∧ t2 side r = t side r) := by
      intro side r
      by_cases c2 : side = 1 ∧ r = e.row 1
      · exact Or.inl c2
      · by_cases c1 : side = 0 ∧ r = e.row 0
        · exact Or.inr (Or.inl c1)
        · refine Or.inr (Or.inr ⟨?_, ?_⟩)
          · intro h
            rcases fin2 side with rfl | rfl
            · exact c1 ⟨rfl, h.symm⟩
            · exact c2 ⟨rfl, h.symm⟩
          · rw [t2a, if_neg c2, t1a, if_neg c1]
    have hfree' : ∀ side r, cnt L side r ≤ free (t2 side r) := by
      intro side r
      have h := hfree side r
      rw [cnt_cons] at h
      rcases pos side r with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨hne, he⟩
      · rw [t2a, if_pos ⟨rfl, rfl⟩]
        rw [if_pos rfl] at h
        omega
      · rw [t2a, if_neg (fun h => n10 h.1.symm), t1a, if_pos ⟨rfl, rfl⟩]
        rw [if_pos rfl] at h
        omega
      · rw [he]
        rw [if_neg hne] at h
        omega
    have hg' : ∀ side r, Good chi (t2 side r) := by
      intro side r
      rcases pos side r with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨-, he⟩
      · rw [t2a, if_pos ⟨rfl, rfl⟩]; exact hg2
      · rw [t2a, if_neg (fun h => n10 h.1.symm), t1a, if_pos ⟨rfl, rfl⟩]; exact hg1
      · rw [he]; exact hg _ _
    have hS : ∀ side r, Ssum f chi (t2 side r) = Ssum f chi (t side r) +
        (if e.row side = r then (f chi - f (endVal lam e side))⁻¹ * f e.wt else 0) := by
      intro side r
      rcases pos side r with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨hne, he⟩
      · rw [t2a, if_pos ⟨rfl, rfl⟩, if_pos rfl, hS2]
      · rw [t2a, if_neg (fun h => n10 h.1.symm), t1a, if_pos ⟨rfl, rfl⟩, if_pos rfl, hS1]
      · rw [he, if_neg hne, add_zero]
    obtain ⟨t', hfold, hgt, hSt⟩ := fold_spec lam chi L t2 hfree' hg'
      (fun e' he' => hpole e' (List.mem_cons_of_mem _ he'))
    refine ⟨t', ?_, hgt, ?_⟩
    · rw [List.foldlM_cons, hstep]
      exact hfold
    · intro side r
      rw [hSt, hS, rsum_cons]
      ring

theorem addStep_eq_total (chi : Q) (s : Slots Q) (i : Fin 2) (acc : Q) :
    addStep chi s i acc = some (acc + (chi - s.v i)⁻¹ * s.w i) := by
  unfold addStep
  by_cases hw : s.w i = 0
  · rw [if_neg (not_not.mpr hw), hw, mul_zero, add_zero]
  · rw [if_pos hw, helperTerm, Option.map_some]

theorem subStep_eq_total (chi : Q) (s : Slots Q) (i : Fin 2) (acc : Q) :
    subStep chi s i acc = some (acc - (chi - s.v i)⁻¹ * s.w i) := by
  unfold subStep
  by_cases hw : s.w i = 0
  · rw [if_neg (not_not.mpr hw), hw, mul_zero, sub_zero]
  · rw [if_pos hw, helperTerm, Option.map_some]

theorem helperRow_eq_total (chi : Q) (p c : Slots Q) :
    helperRow chi p c = some (0 + (chi - p.v 0)⁻¹ * p.w 0 + (chi - p.v 1)⁻¹ * p.w 1 -
      (chi - c.v 0)⁻¹ * c.w 0 - (chi - c.v 1)⁻¹ * c.w 1) := by
  unfold helperRow
  rw [Option.bind_some, addStep_eq_total chi p, Option.bind_some, addStep_eq_total chi p,
    Option.bind_some, subStep_eq_total chi c, Option.bind_some, subStep_eq_total chi c]

theorem addStep_eq (chi : Q) (s : Slots Q) (_hs : Good chi s) (i : Fin 2) (acc : Q) :
    addStep chi s i acc = some (acc + (chi - s.v i)⁻¹ * s.w i) :=
  addStep_eq_total chi s i acc

theorem subStep_eq (chi : Q) (s : Slots Q) (_hs : Good chi s) (i : Fin 2) (acc : Q) :
    subStep chi s i acc = some (acc - (chi - s.v i)⁻¹ * s.w i) :=
  subStep_eq_total chi s i acc

theorem helperRow_eq (chi : Q) (p c : Slots Q) (_hp : Good chi p) (_hc : Good chi c) :
    helperRow chi p c = some (0 + (chi - p.v 0)⁻¹ * p.w 0 + (chi - p.v 1)⁻¹ * p.w 1 -
      (chi - c.v 0)⁻¹ * c.w 0 - (chi - c.v 1)⁻¹ * c.w 1) :=
  helperRow_eq_total chi p c

theorem place_spec_total (chi : Q) (s : Slots Q) (val wt : Q) (hfree : 1 ≤ free s) :
    ∃ s', place s val wt = some s' ∧ free s ≤ free s' + 1 ∧
      Ssum f chi s' = Ssum f chi s + (f chi - f val)⁻¹ * f wt := by
  have n10 : (1 : Fin 2) ≠ 0 := by decide
  have n01 : (0 : Fin 2) ≠ 1 := by decide
  unfold place
  by_cases h0 : s.w 0 = 0
  · rw [if_pos h0]
    refine ⟨_, rfl, ?_, ?_⟩
    · simp only [free, Function.update_self, Function.update_of_ne n10, h0, if_true]
      split_ifs <;> omega
    · simp only [Ssum, Fin.sum_univ_two, Function.update_self, Function.update_of_ne n10, h0,
        map_zero, mul_zero, zero_add]
      ring
  · rw [if_neg h0]
    by_cases h1 : s.w 1 = 0
    · rw [if_pos h1]
      refine ⟨_, rfl, ?_, ?_⟩
      · simp only [free, Function.update_self, Function.update_of_ne n01, h0, h1, if_false]
        split_ifs <;> omega
      · simp only [Ssum, Fin.sum_univ_two, Function.update_self, Function.update_of_ne n01, h1,
          map_zero, mul_zero, add_zero]
    · exfalso
      simp only [free, h0, h1, if_false] at hfree
      omega

theorem fold_spec_total (lam chi : Q) : ∀ (L : List (RLink Q)) (t : Table Q),
    (∀ side r, cnt L side r ≤ free (t side r)) →
    ∃ t', L.foldlM (placeLink lam) t = some t' ∧
      ∀ side r, Ssum f chi (t' side r) = Ssum f chi (t side r) + rsum f chi lam L side r
  | [], t, _ => ⟨t, rfl, fun _ _ => by simp [rsum]⟩
  | e :: L, t, hfree => by
    have n10 : ¬ ((1 : Fin 2) = 0) := by decide
    have f0 : 1 ≤ free (t 0 (e.row 0)) := by
      have := hfree 0 (e.row 0)
      rw [cnt_cons, if_pos rfl] at this
      omega
    obtain ⟨s1, hs1, hf1, hS1⟩ := place_spec_total f chi (t 0 (e.row 0)) (endVal lam e 0) e.wt f0
    obtain ⟨t1, ht1⟩ : ∃ t1, t1 = Function.update t 0 (Function.update (t 0) (e.row 0) s1) :=
      ⟨_, rfl⟩
    have t1a : ∀ side r, t1 side r = if side = 0 ∧ r = e.row 0 then s1 else t side r := by
      intro side r; rw [ht1, upd_apply]
    have e11 : t1 1 (e.row 1) = t 1 (e.row 1) := by
      rw [t1a, if_neg (fun h => n10 h.1)]
    have f1 : 1 ≤ free (t1 1 (e.row 1)) := by
      have := hfree 1 (e.row 1)
      rw [cnt_cons, if_pos rfl] at this
      rw [e11]
      omega
    obtain ⟨s2, hs2, hf2, hS2⟩ := place_spec_total f chi (t1 1 (e.row 1)) (endVal lam e 1) e.wt f1
    obtain ⟨t2, ht2⟩ : ∃ t2, t2 = Function.update t1 1 (Function.update (t1 1) (e.row 1) s2) :=
      ⟨_, rfl⟩
    have t2a : ∀ side r, t2 side r = if side = 1 ∧ r = e.row 1 then s2 else t1 side r := by
      intro side r; rw [ht2, upd_apply]
    rw [e11] at hf2 hS2
    have hstep : placeLink lam t e = some t2 := by
      simp only [placeLink, placeAt, hs1, Option.map_some, Option.bind_some]
      rw [← ht1, hs2, Option.map_some, ← ht2]
    have pos : ∀ side r, (side = 1 ∧ r = e.row 1) ∨ (side = 0 ∧ r = e.row 0) ∨
        (e.row side ≠ r ∧ t2 side r = t side r) := by
      intro side r
      by_cases c2 : side = 1 ∧ r = e.row 1
      · exact Or.inl c2
      · by_cases c1 : side = 0 ∧ r = e.row 0
        · exact Or.inr (Or.inl c1)
        · refine Or.inr (Or.inr ⟨?_, ?_⟩)
          · intro h
            rcases fin2 side with rfl | rfl
            · exact c1 ⟨rfl, h.symm⟩
            · exact c2 ⟨rfl, h.symm⟩
          · rw [t2a, if_neg c2, t1a, if_neg c1]
    have hfree' : ∀ side r, cnt L side r ≤ free (t2 side r) := by
      intro side r
      have h := hfree side r
      rw [cnt_cons] at h
      rcases pos side r with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨hne, he⟩
      · rw [t2a, if_pos ⟨rfl, rfl⟩]
        rw [if_pos rfl] at h
        omega
      · rw [t2a, if_neg (fun h => n10 h.1.symm), t1a, if_pos ⟨rfl, rfl⟩]
        rw [if_pos rfl] at h
        omega
      · rw [he]
        rw [if_neg hne] at h
        omega
    have hS : ∀ side r, Ssum f chi (t2 side r) = Ssum f chi (t side r) +
        (if e.row side = r then (f chi - f (endVal lam e side))⁻¹ * f e.wt else 0) := by
      intro side r
      rcases pos side r with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨hne, he⟩
      · rw [t2a, if_pos ⟨rfl, rfl⟩, if_pos rfl, hS2]
      · rw [t2a, if_neg (fun h => n10 h.1.symm), t1a, if_pos ⟨rfl, rfl⟩, if_pos rfl, hS1]
      · rw [he, if_neg hne, add_zero]
    obtain ⟨t', hfold, hSt⟩ := fold_spec_total lam chi L t2 hfree'
    refine ⟨t', ?_, ?_⟩
    · rw [List.foldlM_cons, hstep]
      exact hfold
    · intro side r
      rw [hSt, hS, rsum_cons]
      ring

theorem map_helperRow (chi : Q) (p c : Slots Q) :
    f (0 + (chi - p.v 0)⁻¹ * p.w 0 + (chi - p.v 1)⁻¹ * p.w 1 -
      (chi - c.v 0)⁻¹ * c.w 0 - (chi - c.v 1)⁻¹ * c.w 1) = Ssum f chi p - Ssum f chi c := by
  simp only [Ssum, Fin.sum_univ_two, map_add, map_sub, map_mul, map_inv₀, map_zero]
  ring

theorem map_compress (tag : Q) (vals : Fin 16 → Q) (lam : Q) :
    f (compress tag vals lam) = f tag + ∑ i : Fin 16, f lam ^ (i.val + 1) * f (vals i) := by
  rw [compress_eq]
  simp only [map_add, map_sum, map_mul, map_pow]

end Invariant

/-! ### The model side: static slots -/
section Model
variable {K : Type} [Field K]

theorem slotSum_key {α : Type} (L : List α) (row : α → Fin 1024) (slot : α → Fin 2) (v : α → K)
    (hn : (L.map fun l => (row l, slot l)).Nodup) (l : α) (hl : l ∈ L) :
    slotSum L row slot v (row l) (slot l) = v l := by
  induction L with
  | nil => exact absurd hl List.not_mem_nil
  | cons a L ih =>
    rw [List.map_cons, List.nodup_cons] at hn
    rw [slotSum_cons]
    rcases List.mem_cons.mp hl with rfl | hl'
    · rw [if_pos ⟨rfl, rfl⟩, slotSum_eq_zero l L row slot v hn.1, add_zero]
    · have hne : ¬ (row a = row l ∧ slot a = slot l) := by
        rintro ⟨h1, h2⟩
        apply hn.1
        rw [h1, h2]
        exact List.mem_map.mpr ⟨l, hl', rfl⟩
      rw [if_neg hne, zero_add, ih hn.2 hl']

theorem slots_row {α : Type} (L : List α) (row : α → Fin 1024) (slot : α → Fin 2) (v w : α → K)
    (chi : K) (b : Fin 1024) (hn : (L.map fun l => (row l, slot l)).Nodup) :
    ∑ s : Fin 2, (chi - slotSum L row slot v b s)⁻¹ * slotSum L row slot w b s =
      (L.map fun l => if row l = b then (chi - v l)⁻¹ * w l else 0).sum := by
  induction L with
  | nil => simp [slotSum]
  | cons a L ih =>
    rw [List.map_cons, List.nodup_cons] at hn
    rw [List.map_cons, List.sum_cons, ← ih hn.2]
    by_cases hb : row a = b
    · subst hb
      have key : ∀ s : Fin 2,
          (chi - slotSum (a :: L) row slot v (row a) s)⁻¹ * slotSum (a :: L) row slot w (row a) s =
            (chi - slotSum L row slot v (row a) s)⁻¹ * slotSum L row slot w (row a) s +
              if slot a = s then (chi - v a)⁻¹ * w a else 0 := by
        intro s
        rw [slotSum_cons, slotSum_cons]
        by_cases hc : slot a = s
        · subst hc
          rw [slotSum_eq_zero a L row slot v hn.1, slotSum_eq_zero a L row slot w hn.1]
          simp only [and_self, if_true, add_zero, sub_zero, mul_zero, zero_add]
        · simp only [hc, and_false, if_false, add_zero, zero_add]
      rw [Finset.sum_congr rfl (fun s _ => key s), Finset.sum_add_distrib, Finset.sum_ite_eq,
        if_pos (Finset.mem_univ _), if_pos rfl]
      ring
    · have key : ∀ s : Fin 2,
          (chi - slotSum (a :: L) row slot v b s)⁻¹ * slotSum (a :: L) row slot w b s =
            (chi - slotSum L row slot v b s)⁻¹ * slotSum L row slot w b s := by
        intro s
        rw [slotSum_cons, slotSum_cons]
        simp only [hb, false_and, if_false, zero_add]
      rw [Finset.sum_congr rfl (fun s _ => key s), if_neg hb, zero_add]

/-- The two endpoints of a link, side 0 the producer, side 1 the consumer. -/
def ep (l : CopyLink) : Fin 2 → CopyEndpoint := ![l.producer, l.consumer]

/-- The model's row sum on one side: the static slot catalogue collapses to the endpoints on the
row. -/
def modelSum (pub : Public K) (lam chi : K) (A : Trace K) (side : Fin 2) (b : Fin 1024) : K :=
  (copyLinks.map fun l => if (ep l side).row = b then
    (chi - copyTupleValue lam (copyEndpointTuple A l.tag (ep l side)))⁻¹ *
      copyLinkWeight l pub.nextPairIndex pub.variant else 0).sum

theorem rowHelper_rows (pub : Public K) (lam chi : K) (A : Trace K) (b : Fin 1024) :
    rowHelper pub lam chi A b = modelSum pub lam chi A 0 b - modelSum pub lam chi A 1 b := by
  rw [rowHelper_slots]
  rw [slots_row copyLinks (fun l => l.producer.row) (fun l => l.producer.slot) _ _ chi b
      copy_producer_slots_nodup,
    slots_row copyLinks (fun l => l.consumer.row) (fun l => l.consumer.slot) _ _ chi b
      copy_consumer_slots_nodup]
  rfl

theorem keys_nodup (side : Fin 2) :
    (copyLinks.map fun l => ((ep l side).row, (ep l side).slot)).Nodup := by
  rcases fin2 side with rfl | rfl
  · exact copy_producer_slots_nodup
  · exact copy_consumer_slots_nodup

/-- At most two registry endpoints on each row and side (the static slots are distinct). -/
theorem row_count_le (side : Fin 2) (r : Fin 1024) :
    (copyLinks.filter fun l => decide ((ep l side).row = r)).length ≤ 2 := by
  have hn := keys_nodup side
  have hs : ((copyLinks.filter fun l => decide ((ep l side).row = r)).map
      fun l => ((ep l side).row, (ep l side).slot)).Nodup :=
    hn.sublist (List.Sublist.map _ List.filter_sublist)
  have hs2 : (((copyLinks.filter fun l => decide ((ep l side).row = r)).map
      fun l => ((ep l side).row, (ep l side).slot)).map Prod.snd).Nodup := by
    refine hs.map_on ?_
    intro x hx y hy hxy
    obtain ⟨l1, hl1, rfl⟩ := List.mem_map.mp hx
    obtain ⟨l2, hl2, rfl⟩ := List.mem_map.mp hy
    have r1 := (List.mem_filter.mp hl1).2
    have r2 := (List.mem_filter.mp hl2).2
    simp only [decide_eq_true_eq] at r1 r2
    exact Prod.ext (r1.trans r2.symm) hxy
  have := hs2.length_le_card
  simpa only [List.length_map, Fintype.card_fin] using this

end Model

/-! ### Column 26 -/
section Column
variable {Q K : Type} [Field Q] [Field K] (f : Q →+* K)

/-- The Rust registry reads the model trace `U`: in order, the rows, tags and weights of
`R0P.copyLinks`, and as limbs the model endpoint tuples of `U` (after the lift). For the honest
run this is the claim that `build_pool_v1_pair_forest_copy_registry_v1` is `copyLinks` and that
`tuple_value` on the unmasked compiled trace reads the model trace's cells. -/
def RegReads (pub : Public K) (U : Trace K) (reg : List (RLink Q)) : Prop :=
  reg.map (fun e => (e.row, f e.tag, fun side i => f (e.limbs side i), f e.wt)) =
    copyLinks.map (fun l => ((fun side => (ep l side).row), ((l.tag : Nat) : K),
      (fun side => (copyEndpointTuple U l.tag (ep l side)).2),
      copyLinkWeight l pub.nextPairIndex pub.variant))

theorem rsum_reg (pub : Public K) (U : Trace K) (reg : List (RLink Q)) (hreg : RegReads f pub U reg)
    (lam chi : Q) (side : Fin 2) (r : Fin 1024) :
    rsum f chi lam reg side r = modelSum pub (f lam) (f chi) U side r := by
  let ψ : (Fin 2 → Fin 1024) × K × (Fin 2 → Fin 16 → K) × K → K := fun x =>
    if x.1 side = r then (f chi - (x.2.1 + ∑ i : Fin 16, f lam ^ (i.val + 1) * x.2.2.1 side i))⁻¹ *
      x.2.2.2 else 0
  have h1 : rsum f chi lam reg side r =
      ((reg.map (fun e => (e.row, f e.tag, fun side i => f (e.limbs side i), f e.wt))).map ψ).sum := by
    rw [List.map_map]
    unfold rsum
    congr 1
    apply List.map_congr_left
    intro e _
    simp only [Function.comp, ψ, endVal, map_compress]
  rw [h1, hreg, List.map_map]
  rfl

theorem cnt_reg (pub : Public K) (U : Trace K) (reg : List (RLink Q)) (hreg : RegReads f pub U reg)
    (side : Fin 2) (r : Fin 1024) : cnt reg side r ≤ 2 := by
  have h := congrArg (fun L => (L.filter fun x => decide (x.1 side = r)).length) hreg
  simp only [List.filter_map, List.length_map] at h
  unfold cnt
  have e : (reg.filter fun e => decide (e.row side = r)).length =
      (List.filter ((fun x : (Fin 2 → Fin 1024) × K × (Fin 2 → Fin 16 → K) × K =>
        decide (x.1 side = r)) ∘ fun e => (e.row, f e.tag, fun side i => f (e.limbs side i), f e.wt))
        reg).length := rfl
  rw [e, h]
  exact row_count_le side r

theorem nopole_reg (pub : Public K) (U : Trace K) (reg : List (RLink Q)) (hreg : RegReads f pub U reg)
    (lam chi : Q) (hpole : OffPole (f lam) (f chi) U) :
    ∀ e ∈ reg, ∀ side, e.wt ≠ 0 → chi - endVal lam e side ≠ 0 := by
  intro e he side hw hz
  have hm : (e.row, f e.tag, (fun side i => f (e.limbs side i)), f e.wt) ∈
      copyLinks.map (fun l => ((fun side => (ep l side).row), ((l.tag : Nat) : K),
        (fun side => (copyEndpointTuple U l.tag (ep l side)).2),
        copyLinkWeight l pub.nextPairIndex pub.variant)) := by
    rw [← hreg]
    exact List.mem_map.mpr ⟨e, he, rfl⟩
  obtain ⟨l, hl, hle⟩ := List.mem_map.mp hm
  simp only [Prod.mk.injEq] at hle
  obtain ⟨hrow, htag, hlimbs, hwt⟩ := hle
  have hz' : f chi = (l.tag : K) + ∑ i : Fin 16, f lam ^ (i.val + 1) *
      (copyEndpointTuple U l.tag (ep l side)).2 i := by
    have := congrArg f (sub_eq_zero.mp hz)
    rw [this, endVal, map_compress, ← htag]
    congr 1
    refine Finset.sum_congr rfl (fun i _ => ?_)
    rw [← congrFun (congrFun hlimbs side) i]
  have hw' : copyLinkWeight (K := K) l pub.nextPairIndex pub.variant ≠ 0 := by
    rw [hwt]; exact (map_ne_zero f).mpr hw
  have hact := copyLinks_endpoints_active l hl
  rcases fin2 side with rfl | rfl
  · have hp := (hpole l.producer.row hact.1 l.producer.slot).1
    apply hp
    show f chi = slotSum copyLinks (fun l => l.producer.row) (fun l => l.producer.slot)
      (fun l => copyTupleValue (f lam) (copyEndpointTuple U l.tag l.producer)) l.producer.row
      l.producer.slot
    rw [slotSum_key copyLinks _ _ _ copy_producer_slots_nodup l hl, hz']
    rfl
  · have hp := (hpole l.consumer.row hact.2 l.consumer.slot).2
    apply hp
    show f chi = slotSum copyLinks (fun l => l.consumer.row) (fun l => l.consumer.slot)
      (fun l => copyTupleValue (f lam) (copyEndpointTuple U l.tag l.consumer)) l.consumer.row
      l.consumer.slot
    rw [slotSum_key copyLinks _ _ _ copy_consumer_slots_nodup l hl, hz']
    rfl

theorem proverPad_map (pad : Fin 1024 → Q) (hp : ProverPad pad) : ProverPad (fun b => f (pad b)) := by
  refine ⟨fun r hr => by show f (pad r) = 0; rw [hp.1 r hr, map_zero], ?_⟩
  show f (pad 0) = -∑ j ∈ copyInactiveRows.erase 0, f (pad j)
  rw [hp.2, map_neg, map_sum]

/-- Refines (i) in general form: the Rust helper builder plus the padding, run on a registry that
reads `U`, returns `Some h1`, and `h1` lifts to column 26 of `withHelper` on every trace that
agrees with `U` off the mask cells. -/
theorem col26_generic (pub : Public K) (U M : Trace K) (lam chi : Q) (reg : List (RLink Q))
    (act : Fin 1024 → Prop) (padQ : Fin 1024 → Q)
    (hreg : RegReads f pub U reg) (hpole : OffPole (f lam) (f chi) U) (hp : ProverPad padQ)
    (hact : ∀ b, act b ↔ CopyActiveRow b) (hM : Agree M U) :
    ∃ h1, (helperRust lam chi reg).bind (applyPad act padQ) = some h1 ∧
      ∀ b, f (h1 b) = withHelper pub (f lam) (f chi) (fun b => f (padQ b)) M 26 b := by
  have hfree0 : ∀ side r, cnt reg side r ≤ free ((fun _ _ => emptySlots : Table Q) side r) := by
    intro side r
    have := cnt_reg f pub U reg hreg side r
    simp only [free, emptySlots, if_true]
    omega
  have hgood0 : ∀ side r, Good chi ((fun _ _ => emptySlots : Table Q) side r) := by
    intro side r i hi
    exact absurd rfl hi
  obtain ⟨t, hfold, hgood, hS⟩ := fold_spec f lam chi reg (fun _ _ => emptySlots) hfree0 hgood0
    (nopole_reg f pub U reg hreg lam chi hpole)
  have hS0 : ∀ side r, Ssum f chi ((fun _ _ => emptySlots : Table Q) side r) = 0 := by
    intro side r
    simp only [Ssum, emptySlots, map_zero, mul_zero, Finset.sum_const_zero]
  obtain ⟨hv, hhv⟩ : ∃ hv : Fin 1024 → Q, hv = fun b => 0 + (chi - (t 0 b).v 0)⁻¹ * (t 0 b).w 0 +
      (chi - (t 0 b).v 1)⁻¹ * (t 0 b).w 1 - (chi - (t 1 b).v 0)⁻¹ * (t 1 b).w 0 -
      (chi - (t 1 b).v 1)⁻¹ * (t 1 b).w 1 := ⟨_, rfl⟩
  have hrow : ∀ b, helperRow chi (t 0 b) (t 1 b) = some (hv b) := by
    intro b
    rw [hhv]
    exact helperRow_eq chi (t 0 b) (t 1 b) (hgood 0 b) (hgood 1 b)
  have hS0' : Ssum f chi (emptySlots : Slots Q) = 0 := hS0 0 0
  have hrust : helperRust lam chi reg = some hv := by
    unfold helperRust copyRows
    rw [hfold, Option.bind_some, dif_pos (fun b => by rw [hrow b]; rfl)]
    congr 1
    funext b
    simp only [hrow b, Option.get_some]
  have hval : ∀ b, f (hv b) = rowHelper pub (f lam) (f chi) M b := by
    intro b
    have e1 : f (hv b) = Ssum f chi (t 0 b) - Ssum f chi (t 1 b) := by
      rw [hhv]
      exact map_helperRow f chi (t 0 b) (t 1 b)
    rw [e1, hS, hS]
    simp only [hS0', zero_add]
    rw [rsum_reg f pub U reg hreg, rsum_reg f pub U reg hreg, ← rowHelper_rows,
      rowHelper_ignores_masks pub (f lam) (f chi) M U hM b]
  have hpadok : (∀ r, act r → padQ r = 0) ∧
      ∑ r ∈ Finset.univ.filter (fun r => ¬ act r), padQ r = 0 := by
    refine ⟨fun r hr => hp.1 r ((hact r).mp hr), ?_⟩
    have e : Finset.univ.filter (fun r => ¬ act r) = copyInactiveRows :=
      Finset.filter_congr (fun r _ => not_congr (hact r))
    rw [e]
    exact pad_inactive_sum hp
  refine ⟨fun r => hv r + padQ r, ?_, ?_⟩
  · rw [hrust, Option.bind_some]
    unfold applyPad
    rw [if_pos hpadok]
  · intro b
    rw [map_add, hval b, col26_rust pub (f lam) (f chi) _ M (proverPad_map f padQ hp) b]

/-- Unconditional version of `col26_generic` under the total helper (`helperTerm` total):
no `OffPole` hypothesis required. -/
theorem col26_generic_total (pub : Public K) (U M : Trace K) (lam chi : Q) (reg : List (RLink Q))
    (act : Fin 1024 → Prop) (padQ : Fin 1024 → Q)
    (hreg : RegReads f pub U reg) (hp : ProverPad padQ)
    (hact : ∀ b, act b ↔ CopyActiveRow b) (hM : Agree M U) :
    ∃ h1, (helperRust lam chi reg).bind (applyPad act padQ) = some h1 ∧
      ∀ b, f (h1 b) = withHelper pub (f lam) (f chi) (fun b => f (padQ b)) M 26 b := by
  have hfree0 : ∀ side r, cnt reg side r ≤ free ((fun _ _ => emptySlots : Table Q) side r) := by
    intro side r
    have := cnt_reg f pub U reg hreg side r
    simp only [free, emptySlots, if_true]
    omega
  obtain ⟨t, hfold, hS⟩ := fold_spec_total f lam chi reg (fun _ _ => emptySlots) hfree0
  have hS0 : ∀ side r, Ssum f chi ((fun _ _ => emptySlots : Table Q) side r) = 0 := by
    intro side r
    simp only [Ssum, emptySlots, map_zero, mul_zero, Finset.sum_const_zero]
  obtain ⟨hv, hhv⟩ : ∃ hv : Fin 1024 → Q, hv = fun b => 0 + (chi - (t 0 b).v 0)⁻¹ * (t 0 b).w 0 +
      (chi - (t 0 b).v 1)⁻¹ * (t 0 b).w 1 - (chi - (t 1 b).v 0)⁻¹ * (t 1 b).w 0 -
      (chi - (t 1 b).v 1)⁻¹ * (t 1 b).w 1 := ⟨_, rfl⟩
  have hrow : ∀ b, helperRow chi (t 0 b) (t 1 b) = some (hv b) := by
    intro b
    rw [hhv]
    exact helperRow_eq_total chi (t 0 b) (t 1 b)
  have hS0' : Ssum f chi (emptySlots : Slots Q) = 0 := hS0 0 0
  have hrust : helperRust lam chi reg = some hv := by
    unfold helperRust copyRows
    rw [hfold, Option.bind_some, dif_pos (fun b => by rw [hrow b]; rfl)]
    congr 1
    funext b
    simp only [hrow b, Option.get_some]
  have hval : ∀ b, f (hv b) = rowHelper pub (f lam) (f chi) M b := by
    intro b
    have e1 : f (hv b) = Ssum f chi (t 0 b) - Ssum f chi (t 1 b) := by
      rw [hhv]
      exact map_helperRow f chi (t 0 b) (t 1 b)
    rw [e1, hS, hS]
    simp only [hS0', zero_add]
    rw [rsum_reg f pub U reg hreg, rsum_reg f pub U reg hreg, ← rowHelper_rows,
      rowHelper_ignores_masks pub (f lam) (f chi) M U hM b]
  have hpadok : (∀ r, act r → padQ r = 0) ∧
      ∑ r ∈ Finset.univ.filter (fun r => ¬ act r), padQ r = 0 := by
    refine ⟨fun r hr => hp.1 r ((hact r).mp hr), ?_⟩
    have e : Finset.univ.filter (fun r => ¬ act r) = copyInactiveRows :=
      Finset.filter_congr (fun r _ => not_congr (hact r))
    rw [e]
    exact pad_inactive_sum hp
  refine ⟨fun r => hv r + padQ r, ?_, ?_⟩
  · rw [hrust, Option.bind_some]
    unfold applyPad
    rw [if_pos hpadok]
  · intro b
    rw [map_add, hval b, col26_rust pub (f lam) (f chi) _ M (proverPad_map f padQ hp) b]

end Column

/-! ### At a `RustSem` -/
section Instance
open AspisV8R15.ExactTowerBase AspisWideTower

/-- Refines (i) for one run. `hrun`: the run's `h1` is the helper builder plus the padding, on the
registry `reg` (by construction of a `RustSem` from the run). `hpadE`: the run's `pad` is the lift
of its QM31 padding (construction). Retained: `hreg` (the registry reads the model trace `T`, the
helper's link to the compiled trace) and `hact` (the Rust active-row list is `CopyActiveRow`).
`hp` holds for every sampled padding (`samplePad_prover`); `hM` and `hpole` are `TraceOK`'s. -/
theorem refines_i (r : IdentifyW6.RustSem) (x : R0P.Public HonestSpend.M31)
    (T : Trace HonestSpend.M31) (reg : List (RLink QM31Exact)) (act : Fin 1024 → Prop)
    (padQ : Fin 1024 → QM31Exact)
    (hrun : (helperRust (r.pre 0) (r.pre 1) reg).bind (applyPad act padQ) = some r.h1)
    (hpadE : r.pad = fun b => IdentifyW6.lift (padQ b)) (hp : ProverPad padQ)
    (hact : ∀ b, act b ↔ CopyActiveRow b)
    (hreg : RegReads IdentifyW6.lift (AspisRefine.WideW1X.pubE x)
      (AspisRefine.WideW1X.mapTrace AspisRefine.WideW1X.embed T) reg)
    (hM : Agree r.C T)
    (hpole : OffPole (r.pre 0) (r.pre 1)
      (AspisRefine.WideW1X.mapTrace AspisRefine.WideW1X.embedQ T)) :
    ∀ b, IdentifyW6.lift (r.h1 b) = r.trace x 26 b := by
  obtain ⟨h1, hrun', hcol⟩ := col26_generic IdentifyW6.lift (AspisRefine.WideW1X.pubE x)
    (AspisRefine.WideW1X.mapTrace AspisRefine.WideW1X.embed T)
    (AspisRefine.MaskedWideW4.committed r.C r.g r.d) (r.pre 0) (r.pre 1) reg act padQ hreg
    (AspisRefine.WideW1X.offPole_wide (r.pre 0) (r.pre 1) T hpole) hp hact
    (AspisRefine.MaskedWideW4.agree_committed r.C T r.g r.d hM)
  rw [hrun] at hrun'
  cases Option.some.inj hrun'
  intro b
  rw [hcol b]
  unfold IdentifyW6.RustSem.trace
  rw [hpadE]

/-- Unconditional version of `refines_i` under the total helper (no `OffPole` hypothesis). -/
theorem refines_i_total (r : IdentifyW6.RustSem) (x : R0P.Public HonestSpend.M31)
    (T : Trace HonestSpend.M31) (reg : List (RLink QM31Exact)) (act : Fin 1024 → Prop)
    (padQ : Fin 1024 → QM31Exact)
    (hrun : (helperRust (r.pre 0) (r.pre 1) reg).bind (applyPad act padQ) = some r.h1)
    (hpadE : r.pad = fun b => IdentifyW6.lift (padQ b)) (hp : ProverPad padQ)
    (hact : ∀ b, act b ↔ CopyActiveRow b)
    (hreg : RegReads IdentifyW6.lift (AspisRefine.WideW1X.pubE x)
      (AspisRefine.WideW1X.mapTrace AspisRefine.WideW1X.embed T) reg)
    (hM : Agree r.C T) :
    ∀ b, IdentifyW6.lift (r.h1 b) = r.trace x 26 b := by
  obtain ⟨h1, hrun', hcol⟩ := col26_generic_total IdentifyW6.lift (AspisRefine.WideW1X.pubE x)
    (AspisRefine.WideW1X.mapTrace AspisRefine.WideW1X.embed T)
    (AspisRefine.MaskedWideW4.committed r.C r.g r.d) (r.pre 0) (r.pre 1) reg act padQ hreg
    hp hact (AspisRefine.MaskedWideW4.agree_committed r.C T r.g r.d hM)
  rw [hrun] at hrun'
  cases Option.some.inj hrun'
  intro b
  rw [hcol b]
  unfold IdentifyW6.RustSem.trace
  rw [hpadE]

end Instance

#print axioms col26_generic_total
#print axioms refines_i_total

#print axioms compress_eq
#print axioms place_spec
#print axioms fold_spec
#print axioms helperRow_eq
#print axioms slotSum_key
#print axioms slots_row
#print axioms rowHelper_rows
#print axioms row_count_le
#print axioms rsum_reg
#print axioms cnt_reg
#print axioms nopole_reg
#print axioms col26_generic
#print axioms refines_i
end AspisRefine.HelperColumnW8
