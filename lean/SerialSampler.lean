import Mathlib.Tactic

/-! Authored finite counting model for a shared, advancing candidate cursor.
No attachment to received program answers or numerical failure estimate is made. -/
noncomputable section
open Classical
open scoped BigOperators
namespace PTOP.SerialSampler
attribute [local instance] Classical.propDecidable Classical.decEq
set_option maxHeartbeats 800000
set_option linter.unusedSectionVars false

variable {Cand X : Type} [Fintype Cand]

/-- A read consumes exactly one candidate. Acceptance immediately advances to
its continuation, resetting the retry budget; rejection stays at the same item.
The returned natural is the total consumption, including rejected candidates.
The first argument structurally decreases, so neither suffixes nor answer
boundaries can be skipped. Empty input is a separate finite-tape failure. -/
def run (accept : Cand → Option X) (R : ℕ) :
    (N : ℕ) → (Fin N → Cand) → (m r : ℕ) → Option ((Fin m → X) × ℕ)
  | _, _, 0, _ => some (Fin.elim0, 0)
  | 0, _, _+1, _ => none
  | _+1, _, _+1, 0 => none
  | N+1, t, m+1, r+1 =>
    match accept (t 0) with
    | none => (run accept R N (Fin.tail t) (m+1) r).map
        (fun z => (z.1, z.2+1))
    | some x => (run accept R N (Fin.tail t) m R).map
        (fun z => (Fin.cons x z.1, z.2+1))

/-- Public sampler; the operational recursion retains consumption in `run`.
The intended interface supplies `m * R ≤ N` (see `no_tape_exhaustion`). -/
def out (accept : Cand → Option X) (R m N : ℕ) (t : Fin N → Cand) :
    Option (Fin m → X) := (run accept R N t m R).map Prod.fst

/-- Natural-valued predicate indicator with one fixed classical instance. -/
def mark (P : Prop) : ℕ := if P then 1 else 0

/-- Counting notation, kept as a sum for the cursor recurrence. -/
def count {A : Type} [Fintype A] (P : A → Prop) : ℕ :=
  ∑ a, mark (P a)

theorem count_card {A : Type} [Fintype A] (P : A → Prop) :
    count P = Nat.card {a // P a} := by
  simp only [count, mark, Nat.card_eq_fintype_card, Fintype.card_subtype, Finset.card_eq_sum_ones, Finset.sum_filter]

private def splitTape (N : ℕ) :
    (Fin (N+1) → Cand) ≃ Cand × (Fin N → Cand) where
  toFun t := (t 0, Fin.tail t)
  invFun z := Fin.cons z.1 z.2
  left_inv t := by funext i; exact Fin.cases rfl (fun _ => rfl) i
  right_inv z := rfl

private theorem sum_tape (N : ℕ) (f : (Fin (N+1) → Cand) → ℕ) :
    (∑ t, f t) = ∑ c, ∑ t, f (Fin.cons c t) := by
  rw [Fintype.sum_equiv (splitTape N) f (fun z => f (Fin.cons z.1 z.2))
    (fun t => congrArg f ((splitTape N).left_inv t).symm)]
  exact Fintype.sum_prod_type _

private theorem cons_eq {m : ℕ} (x : X) (z : Fin m → X) (y : Fin (m+1) → X) :
    Fin.cons x z = y ↔ x = y 0 ∧ z = Fin.tail y := by
  constructor
  · intro h; exact ⟨congrFun h 0, congrArg Fin.tail h⟩
  · rintro ⟨rfl, rfl⟩; funext i; exact Fin.cases rfl (fun _ => rfl) i

/-- Successful fibres refined by *exact* total candidate consumption. -/
def fibre (accept : Cand → Option X) (R N m r : ℕ)
    (y : Fin m → X) (s : ℕ) : ℕ :=
  count (fun t : Fin N → Cand => run accept R N t m r = some (y,s))

/-- One cursor step: rejection and acceptance are disjoint, and the unread
suffix remains a full independent finite tape. No product-of-item-tapes model
is used. This formula permits unequal accepting fibres as well. -/
theorem fibre_step (accept : Cand → Option X) (R N m r s : ℕ)
    (y : Fin (m+1) → X) :
    fibre accept R (N+1) (m+1) (r+1) y (s+1) =
      count (fun c => accept c = none) * fibre accept R N (m+1) r y s +
      count (fun c => accept c = some (y 0)) *
        fibre accept R N m R (Fin.tail y) s := by
  unfold fibre count
  rw [sum_tape]
  have step (c : Cand) (t : Fin N → Cand) :
      mark (run accept R (N+1) (Fin.cons c t) (m+1) (r+1) = some (y,s+1)) =
      mark (accept c = none) * mark (run accept R N t (m+1) r = some (y,s)) +
      mark (accept c = some (y 0)) * mark (run accept R N t m R = some (Fin.tail y,s)) := by
    cases hc : accept c with
    | none =>
      cases ht : run accept R N t (m+1) r with
      | none => simp [mark, run, hc, ht]
      | some z =>
        rcases z with ⟨v,n⟩
        simp [mark, run, hc, ht, Prod.mk.injEq]
    | some x =>
      cases ht : run accept R N t m R with
      | none => simp [mark, run, hc, ht]
      | some z =>
        rcases z with ⟨v,n⟩
        simp only [run, Fin.cons_zero, Fin.tail_cons, hc, ht, Option.map_some,
          Option.some.injEq, Prod.mk.injEq, Nat.add_right_cancel_iff, cons_eq]
        by_cases h : x = y 0 <;> simp [mark, h]
  simp_rw [step, Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.sum_mul]

/-- Symbolic fibre-count recursion; the base case counts every unread suffix. -/
def ways (C q k R : ℕ) : (N m r s : ℕ) → ℕ
  | N, 0, _, s => if s = 0 then C^N else 0
  | 0, _+1, _, _ => 0
  | _+1, _+1, 0, _ => 0
  | _+1, _+1, _+1, 0 => 0
  | N+1, m+1, r+1, s+1 =>
      q * ways C q k R N (m+1) r s + k * ways C q k R N m R s

/-- Induction hypothesis: for every remaining item count, current retry
budget, requested output and exact consumption s, its fibre has `ways` tapes.
This generalises both the cursor suffix length and the in-progress retry. -/
theorem fibre_formula (accept : Cand → Option X) (k : ℕ)
    (hk : ∀ x, Nat.card {c // accept c = some x} = k)
    (R N m r : ℕ) (y : Fin m → X) (s : ℕ) :
    fibre accept R N m r y s =
      ways (Fintype.card Cand) (count (fun c => accept c = none)) k R N m r s := by
  induction N generalizing m r s with
  | zero =>
    cases m with
    | zero =>
      have hy : y = Fin.elim0 := Subsingleton.elim _ _
      subst hy
      simp [fibre, count, mark, run, ways, eq_comm]
    | succ m => simp [fibre, count, mark, run, ways]
  | succ N ih =>
    cases m with
    | zero =>
      have hy : y = Fin.elim0 := Subsingleton.elim _ _
      subst hy
      simp [fibre, count, mark, run, ways, eq_comm]
    | succ m =>
      cases r with
      | zero => simp [fibre, count, mark, run, ways]
      | succ r =>
        cases s with
        | zero =>
          have hz (t : Fin (N+1) → Cand) :
              run accept R (N+1) t (m+1) (r+1) ≠ some (y,0) := by
            cases hc : accept (t 0) <;>
              simp only [run, hc] <;>
              cases h : run accept R N (Fin.tail t) _ _ <;> simp [Prod.mk.injEq]
          simp [fibre, count, mark, hz, ways]
        | succ s =>
          rw [fibre_step, ih, ih, count_card (fun c => accept c = some (y 0)), hk]
          rfl

/-- Every successful run consumes at most the length of its input tape. -/
theorem consumption_le (accept : Cand → Option X) (R N : ℕ)
    (t : Fin N → Cand) (m r : ℕ) (y : Fin m → X) (s : ℕ)
    (h : run accept R N t m r = some (y,s)) : s ≤ N := by
  induction N generalizing m r s with
  | zero => cases m <;> simp_all [run]
  | succ N ih =>
    cases m with
    | zero => simp [run] at h; omega
    | succ m =>
      cases r with
      | zero => simp [run] at h
      | succ r =>
        cases hc : accept (t 0) with
        | none =>
          cases ht : run accept R N (Fin.tail t) (m+1) r with
          | none => simp [run, hc, ht] at h
          | some z =>
            have hz := ih (Fin.tail t) (m+1) r z.1 z.2 ht
            simp [run, hc, ht, Prod.mk.injEq] at h
            omega
        | some x =>
          cases ht : run accept R N (Fin.tail t) m R with
          | none => simp [run, hc, ht] at h
          | some z =>
            have hz := ih (Fin.tail t) m R z.1 z.2 ht
            simp [run, hc, ht, Prod.mk.injEq] at h
            omega

/-- Sum over exact consumptions, retaining the unused suffix in every fibre. -/
theorem out_fibre_sum (accept : Cand → Option X) (R m N : ℕ) (y : Fin m → X) :
    Nat.card {t // out accept R m N t = some y} =
      ∑ s : Fin (N+1), fibre accept R N m R y s.val := by
  rw [← count_card]
  unfold fibre count
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro t _
  cases ht : run accept R N t m R with
  | none => simp [out, ht, mark]
  | some z =>
    rcases z with ⟨v,s⟩
    have hs := consumption_le accept R N t m R v s ht
    let j : Fin (N+1) := ⟨s, by omega⟩
    have hj (i : Fin (N+1)) : s = i.val ↔ j = i := by
      exact ⟨fun h => Fin.ext h, fun h => congrArg Fin.val h⟩
    simp only [mark, out, ht, Option.map_some, Option.some.injEq, Prod.mk.injEq]
    by_cases hy : v = y
    · simp [hy, hj]
    · simp [hy]

/-- Success fibre count as a completely symbolic finite recursion. -/
theorem serial_fibre_count (accept : Cand → Option X) (k : ℕ)
    (hk : ∀ x, Nat.card {c // accept c = some x} = k)
    (R m N : ℕ) (y : Fin m → X) :
    Nat.card {t // out accept R m N t = some y} =
      ∑ s : Fin (N+1), ways (Fintype.card Cand)
        (count (fun c => accept c = none)) k R N m R s.val := by
  rw [out_fibre_sum]
  exact Finset.sum_congr rfl (fun _ _ => fibre_formula accept k hk _ _ _ _ _ _)

/-- Equal success fibres for the shared cursor. In fact the equality also holds
for short tapes; `m * R ≤ N` is needed to exclude finite-input exhaustion,
not for this symmetry. No positivity of R or inhabitance of X is assumed. -/
theorem serial_balanced (accept : Cand → Option X) (k : ℕ)
    (hk : ∀ x, Nat.card {c // accept c = some x} = k)
    (R m N : ℕ) (y y' : Fin m → X) :
    Nat.card {t // out accept R m N t = some y} =
      Nat.card {t // out accept R m N t = some y'} := by
  rw [serial_fibre_count accept k hk, serial_fibre_count accept k hk]

/-- A reached item has used its entire retry budget. The empty-tape case is
false here: this predicate records retry exhaustion only. -/
def retryExhausted (accept : Cand → Option X) (R : ℕ) :
    (N : ℕ) → (Fin N → Cand) → (m r : ℕ) → Prop
  | _, _, 0, _ => False
  | _, _, _+1, 0 => True
  | 0, _, _+1, _+1 => False
  | N+1, t, m+1, r+1 =>
    match accept (t 0) with
    | none => retryExhausted accept R N (Fin.tail t) (m+1) r
    | some _ => retryExhausted accept R N (Fin.tail t) m R

private theorem run_none_iff (accept : Cand → Option X) (R N : ℕ)
    (t : Fin N → Cand) (m r : ℕ) (enough : m ≠ 0 → (m-1)*R+r ≤ N) :
    run accept R N t m r = none ↔ retryExhausted accept R N t m r := by
  induction N generalizing m r with
  | zero =>
    cases m with
    | zero => simp [run, retryExhausted]
    | succ m =>
      cases r with
      | zero => simp [run, retryExhausted]
      | succ r => have hb := enough (by omega); omega
  | succ N ih =>
    cases m with
    | zero => simp [run, retryExhausted]
    | succ m =>
      cases r with
      | zero => simp [run, retryExhausted]
      | succ r =>
        cases hc : accept (t 0) with
        | none =>
          simp only [run, hc, Option.map_eq_none_iff, retryExhausted]
          apply ih
          intro hm
          have hb := enough (by omega)
          simpa using Nat.le_of_succ_le_succ hb
        | some x =>
          simp only [run, hc, Option.map_eq_none_iff, retryExhausted]
          apply ih
          intro hm
          have hb := enough (by omega)
          cases m with
          | zero => simp_all
          | succ m => simp only [Nat.add_sub_cancel, Nat.add_mul, one_mul] at *; omega

/-- With a worst-case sized tape, `none` means exactly R rejections at a
reached item. If R=0, the first requested item exhausts immediately. -/
theorem no_tape_exhaustion (accept : Cand → Option X) (R m N : ℕ)
    (enough : m*R ≤ N) (t : Fin N → Cand) :
    out accept R m N t = none ↔ retryExhausted accept R N t m R := by
  rw [out, Option.map_eq_none_iff]
  cases m with
  | zero => simp [run, retryExhausted]
  | succ m => exact run_none_iff accept R N t (m+1) R (fun _ => by simpa [Nat.add_mul] using enough)

/-- All successful outputs and all exhausted tapes partition the fixed tape
space. The statement also covers empty candidate and output types. -/
theorem success_exhaustion_partition (accept : Cand → Option X) (R m N : ℕ) :
    Nat.card {t // (out accept R m N t).isSome} +
      Nat.card {t // out accept R m N t = none} = (Fintype.card Cand)^N := by
  rw [← count_card, ← count_card]
  simp only [count, ← Finset.sum_add_distrib]
  have h (t : Fin N → Cand) :
      mark ((out accept R m N t).isSome) +
        mark (out accept R m N t = none) = 1 := by
    cases out accept R m N t <;> simp [mark]
  simp_rw [h]
  simp

/-- Total success count from the same recursion (no probability arithmetic). -/
theorem success_count [Fintype X] (accept : Cand → Option X) (k : ℕ)
    (hk : ∀ x, Nat.card {c // accept c = some x} = k) (R m N : ℕ) :
    Nat.card {t // (out accept R m N t).isSome} =
      (Fintype.card X)^m * ∑ s : Fin (N+1), ways (Fintype.card Cand)
        (count (fun c => accept c = none)) k R N m R s.val := by
  have partition : Nat.card {t // (out accept R m N t).isSome} =
      ∑ y : Fin m → X, Nat.card {t // out accept R m N t = some y} := by
    rw [← count_card]
    simp_rw [← count_card]
    unfold count
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro t _
    cases ht : out accept R m N t <;> simp [mark, ht]
  rw [partition]
  simp_rw [serial_fibre_count accept k hk]
  simp

/-- Exhaustion numerator, ready for a later numeric failure-mass computation. -/
theorem exhaustion_count [Fintype X] (accept : Cand → Option X) (k : ℕ)
    (hk : ∀ x, Nat.card {c // accept c = some x} = k) (R m N : ℕ) :
    Nat.card {t // out accept R m N t = none} =
      (Fintype.card Cand)^N -
        (Fintype.card X)^m * ∑ s : Fin (N+1), ways (Fintype.card Cand)
          (count (fun c => accept c = none)) k R N m R s.val := by
  have h := success_exhaustion_partition accept R m N
  rw [success_count accept k hk] at h
  omega

section Postprocess
variable {T V Y D : Type} [Fintype T] [Fintype D]

/-- A fixed output equivalence identifies kept and discarded coordinates.
Discarding happens only after the entire serial stream succeeds. -/
def forget (o : T → Option V) (e : V ≃ Y × D) (t : T) : Option Y :=
  (o t).map (fun z => (e z).1)

/-- A discarded coordinate block contributes one identical sum of success
fibres for every kept output, even though serial consumption is shared. -/
theorem forget_fibre_card (o : T → Option V) (e : V ≃ Y × D) (y : Y) :
    Nat.card {t // forget o e t = some y} =
      ∑ d : D, Nat.card {t // o t = some (e.symm (y,d))} := by
  rw [← count_card]
  simp_rw [← count_card]
  unfold count
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro t _
  cases ht : o t with
  | none => simp [forget, ht, mark]
  | some z =>
    have he (d : D) : z = e.symm (y,d) ↔ (e z).1 = y ∧ (e z).2 = d := by
      constructor
      · intro h; subst h; simp
      · intro h; apply e.injective; simpa using Prod.ext h.1 h.2
    simp only [forget, ht, Option.map_some, Option.some.injEq]
    simp_rw [he]
    by_cases hy : (e z).1 = y <;> simp [mark, hy]

theorem forget_balanced (o : T → Option V) (e : V ≃ Y × D)
    (balanced : ∀ v v', Nat.card {t // o t = some v} = Nat.card {t // o t = some v'})
    (y y' : Y) :
    Nat.card {t // forget o e t = some y} = Nat.card {t // forget o e t = some y'} := by
  rw [forget_fibre_card, forget_fibre_card]
  exact Finset.sum_congr rfl (fun _ _ => balanced _ _)

/-- Projection followed by bijective re-indexing: the equivalence can split
any fixed partition of the original coordinates into kept and discarded ones.
In particular D can be the sixteen overwritten draws. -/
theorem serial_discard_balanced [Fintype X] (accept : Cand → Option X) (k : ℕ)
    (hk : ∀ x, Nat.card {c // accept c = some x} = k) (R m N : ℕ)
    (e : (Fin m → X) ≃ Y × D) (y y' : Y) :
    Nat.card {t // forget (out accept R m N) e t = some y} =
      Nat.card {t // forget (out accept R m N) e t = some y'} :=
  forget_balanced _ e (serial_balanced accept k hk R m N) y y'
end Postprocess

section TwoStreams
variable {T U V W : Type} [Fintype T] [Fintype U]

def pairSampler (o : T → Option V) (q : U → Option W) (t : T × U) : Option (V × W) :=
  match o t.1, q t.2 with
  | some v, some w => some (v,w)
  | _, _ => none

theorem pair_some (o : T → Option V) (q : U → Option W) (t : T × U) (z : V × W) :
    pairSampler o q t = some z ↔ o t.1 = some z.1 ∧ q t.2 = some z.2 := by
  rcases z with ⟨v,w⟩
  cases h : o t.1 <;> cases h' : q t.2 <;> simp [pairSampler, h, h', Prod.mk.injEq]

theorem pair_fibre_card (o : T → Option V) (q : U → Option W) (z : V × W) :
    Nat.card {t // pairSampler o q t = some z} =
      Nat.card {t // o t = some z.1} * Nat.card {u // q u = some z.2} := by
  let e : {t // pairSampler o q t = some z} ≃
      {t // o t = some z.1} × {u // q u = some z.2} :=
    { toFun := fun t => (⟨t.val.1, ((pair_some o q _ _).mp t.property).1⟩,
        ⟨t.val.2, ((pair_some o q _ _).mp t.property).2⟩)
      invFun := fun z => ⟨(z.1.val,z.2.val), (pair_some o q _ _).mpr
        ⟨z.1.property,z.2.property⟩⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  rw [Nat.card_congr e, Nat.card_prod]

theorem pair_balanced (o : T → Option V) (q : U → Option W)
    (ho : ∀ v v', Nat.card {t // o t = some v} = Nat.card {t // o t = some v'})
    (hq : ∀ w w', Nat.card {u // q u = some w} = Nat.card {u // q u = some w'})
    (z z' : V × W) :
    Nat.card {t // pairSampler o q t = some z} =
      Nat.card {t // pairSampler o q t = some z'} := by
  rw [pair_fibre_card, pair_fibre_card, ho z.1 z'.1, hq z.2 z'.2]

/-- Combined exhaustion is the union of the two independent stream failures. -/
theorem pair_none (o : T → Option V) (q : U → Option W) (t : T × U) :
    pairSampler o q t = none ↔ o t.1 = none ∨ q t.2 = none := by
  cases h : o t.1 <;> cases h' : q t.2 <;> simp [pairSampler, h, h']

theorem pair_success_count (o : T → Option V) (q : U → Option W) :
    Nat.card {t // (pairSampler o q t).isSome} =
      Nat.card {t // (o t).isSome} * Nat.card {u // (q u).isSome} := by
  have hs (t : T × U) : (pairSampler o q t).isSome ↔
      (o t.1).isSome ∧ (q t.2).isSome := by
    cases h : o t.1 <;> cases h' : q t.2 <;> simp [pairSampler, h, h']
  let e : {t // (pairSampler o q t).isSome} ≃
      {t // (o t).isSome} × {u // (q u).isSome} :=
    { toFun := fun t => (⟨t.val.1, ((hs _).mp t.property).1⟩,
        ⟨t.val.2, ((hs _).mp t.property).2⟩)
      invFun := fun z => ⟨(z.1.val,z.2.val), (hs _).mpr ⟨z.1.property,z.2.property⟩⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  rw [Nat.card_congr e, Nat.card_prod]

theorem pair_exhaustion_count (o : T → Option V) (q : U → Option W) :
    Nat.card {t // pairSampler o q t = none} =
      Fintype.card T * Fintype.card U -
        Nat.card {t // (o t).isSome} * Nat.card {u // (q u).isSome} := by
  have h : Nat.card {t // (pairSampler o q t).isSome} +
      Nat.card {t // pairSampler o q t = none} = Fintype.card (T × U) := by
    rw [← count_card, ← count_card]
    simp only [count, ← Finset.sum_add_distrib]
    have ht (t : T × U) : mark ((pairSampler o q t).isSome) +
        mark (pairSampler o q t = none) = 1 := by
      cases pairSampler o q t <;> simp [mark]
    simp_rw [ht]
    simp
  rw [pair_success_count, Fintype.card_prod] at h
  omega

/-- Independent serial streams, with arbitrary possibly different alphabets,
word counts, retry bounds and tape lengths. -/
theorem two_serial_balanced {C' X' : Type} [Fintype C']
    (a : Cand → Option X) (b : C' → Option X') (k k' : ℕ)
    (ha : ∀ x, Nat.card {c // a c = some x} = k)
    (hb : ∀ x, Nat.card {c // b c = some x} = k')
    (R m N R' m' N' : ℕ) (z z' : (Fin m → X) × (Fin m' → X')) :
    Nat.card {t // pairSampler (out a R m N) (out b R' m' N') t = some z} =
      Nat.card {t // pairSampler (out a R m N) (out b R' m' N') t = some z'} :=
  pair_balanced _ _ (serial_balanced a k ha R m N)
    (serial_balanced b k' hb R' m' N') z z'
end TwoStreams

section Bytes
abbrev Byte := Fin 256
abbrev Word := Fin (2^32)
def p : ℕ := 2^31-1
abbrev FieldValue := Fin p
abbrev Answer := Fin 32 → Byte

/-- Low digit first. The recursive packing uses low + radix * rest. -/
def digits (b : ℕ) : (n : ℕ) → (Fin n → Fin b) ≃ Fin (b^n)
  | 0 =>
    { toFun := fun _ => ⟨0, by simp⟩
      invFun := fun _ => Fin.elim0
      left_inv := fun _ => Subsingleton.elim _ _
      right_inv := fun x => by
        apply Fin.ext
        have hx : x.val < 1 := by simpa using x.isLt
        dsimp
        omega }
  | n+1 => (splitTape n).trans
      ((Equiv.prodCongr (Equiv.refl _) (digits b n)).trans
        ((Equiv.prodComm _ _).trans
          (finProdFinEquiv.trans (finCongr (Nat.pow_succ b n).symm))))

theorem digits_little_endian (b n : ℕ) (t : Fin (n+1) → Fin b) :
    (digits b (n+1) t).val = (t 0).val + b * (digits b n (Fin.tail t)).val := rfl

/-- Group consecutive cells; index (i,j) is b*i+j. -/
def groupTape (a b : ℕ) {C : Type} :
    (Fin (a*b) → C) ≃ (Fin a → Fin b → C) where
  toFun t i j := t (finProdFinEquiv (i,j))
  invFun f i := f (finProdFinEquiv.symm i).1 (finProdFinEquiv.symm i).2
  left_inv t := by funext i; exact congrArg t (finProdFinEquiv.apply_symm_apply i)
  right_inv f := by funext i j; simp

def reindex {I J C : Type} (e : I ≃ J) : (I → C) ≃ (J → C) where
  toFun f j := f (e.symm j)
  invFun f i := f (e i)
  left_inv f := by funext i; simp
  right_inv f := by funext j; simp

/-- Exactly eight consecutive little-endian words, preserving byte order. -/
def answerWords : Answer ≃ (Fin 8 → Word) :=
  (groupTape 8 4).trans (Equiv.piCongrRight (fun _ =>
    (digits 256 4).trans (finCongr (by norm_num))))

/-- A full fixed answer tape, including every unread suffix byte, is in
bijection with the full fixed candidate tape in stream order. -/
def answerTapeEquiv (n : ℕ) : (Fin n → Answer) ≃ (Fin (8*n) → Word) :=
  (Equiv.piCongrRight (fun _ => answerWords)).trans
    ((groupTape n 8).symm.trans (reindex (finCongr (Nat.mul_comm n 8))))

/-- The first component is the discarded top bit; the second is low 31 bits. -/
def wordParts : Word ≃ Fin 2 × Fin (p+1) :=
  (finCongr (by norm_num [p] : 2^32 = 2*(p+1))).trans finProdFinEquiv.symm

theorem low_bits (w : Word) : (wordParts w).2.val = w.val % 2^31 := by
  rfl

/-- Clear bit 31, accept the canonical field representative, reject only p. -/
def wordAccept (w : Word) : Option FieldValue :=
  if h : (wordParts w).2.val < p then some ⟨(wordParts w).2.val,h⟩ else none

private theorem wordAccept_some (w : Word) (x : FieldValue) :
    wordAccept w = some x ↔ (wordParts w).2 = ⟨x.val, by have := x.isLt; omega⟩ := by
  unfold wordAccept
  split_ifs with h
  · simp only [Option.some.injEq, Fin.ext_iff]
  · simp only [false_iff, Fin.ext_iff]
    intro he
    have := x.isLt
    omega

private theorem wordAccept_none (w : Word) :
    wordAccept w = none ↔ (wordParts w).2 = ⟨p, by omega⟩ := by
  unfold wordAccept
  split_ifs with h
  · simp only [false_iff, Fin.ext_iff]
    omega
  · simp only [true_iff, Fin.ext_iff]
    have := (wordParts w).2.isLt
    omega

private def coordinateFibre {A I J : Type} (e : A ≃ I × J) (j : J) :
    {a // (e a).2 = j} ≃ I where
  toFun a := (e a.val).1
  invFun i := ⟨e.symm (i,j), by simp⟩
  left_inv a := by
    apply Subtype.ext
    apply e.injective
    rw [e.apply_symm_apply]
    exact Prod.ext rfl a.property.symm
  right_inv i := by simp

private def predicateEquiv {A : Type} {P Q : A → Prop} (h : ∀ a, P a ↔ Q a) :
    {a // P a} ≃ {a // Q a} where
  toFun a := ⟨a.val, (h _).mp a.property⟩
  invFun a := ⟨a.val, (h _).mpr a.property⟩
  left_inv _ := rfl
  right_inv _ := rfl

/-- Two candidates per field element, differing exactly in their top bit.
This is symbolic fibre counting, with no enumeration of 2^32 words. -/
theorem word_accepting_count (x : FieldValue) :
    Nat.card {w // wordAccept w = some x} = 2 := by
  rw [Nat.card_congr ((predicateEquiv (fun w => wordAccept_some w x)).trans
    (coordinateFibre wordParts _))]
  simp

/-- The two rejects have low bits p and either top bit. -/
theorem word_rejecting_count : Nat.card {w // wordAccept w = none} = 2 := by
  rw [Nat.card_congr ((predicateEquiv wordAccept_none).trans (coordinateFibre wordParts _))]
  simp

/-- Transport along a fixed input-tape bijection preserves every fibre count. -/
theorem transport_fibre {A B V : Type} [Fintype A] [Fintype B]
    (e : A ≃ B) (o : B → Option V) (y : V) :
    Nat.card {a // o (e a) = some y} = Nat.card {b // o b = some y} := by
  let f : {a // o (e a) = some y} ≃ {b // o b = some y} :=
    { toFun := fun a => ⟨e a.val,a.property⟩
      invFun := fun b => ⟨e.symm b.val, by simpa using b.property⟩
      left_inv := fun a => by apply Subtype.ext; simp
      right_inv := fun b => by apply Subtype.ext; simp }
  exact Nat.card_congr f

def answerOut (R m n : ℕ) (t : Fin n → Answer) : Option (Fin m → FieldValue) :=
  out wordAccept R m (8*n) (answerTapeEquiv n t)

theorem byte_answer_balanced (R m n : ℕ) (y y' : Fin m → FieldValue) :
    Nat.card {t // answerOut R m n t = some y} =
      Nat.card {t // answerOut R m n t = some y'} := by
  unfold answerOut
  rw [transport_fibre, transport_fibre]
  exact serial_balanced wordAccept 2 word_accepting_count R m (8*n) y y'

/-- The protocol word counts, two independent streams, and sixteen attempts
per word. Worst-case tape sizing is an explicit side condition on answers. -/
theorem protocol_two_streams_balanced (nMask nD : ℕ)
    (_hMask : 21375*16 ≤ 8*nMask) (_hD : 4096*16 ≤ 8*nD)
    (z z' : (Fin 21375 → FieldValue) × (Fin 4096 → FieldValue)) :
    Nat.card {t // pairSampler (answerOut 16 21375 nMask) (answerOut 16 4096 nD) t = some z} =
      Nat.card {t // pairSampler (answerOut 16 21375 nMask) (answerOut 16 4096 nD) t = some z'} :=
  pair_balanced _ _ (byte_answer_balanced 16 21375 nMask)
    (byte_answer_balanced 16 4096 nD) z z'
end Bytes

/-- Any fixed partition of coordinates, with the kept coordinates already
bijectively re-indexed by K. No overwritten draw is excused from success. -/
def splitCoordinates {K D : Type} {m : ℕ} (e : K ⊕ D ≃ Fin m) :
    (Fin m → X) ≃ (K → X) × (D → X) where
  toFun y := (fun i => y (e (.inl i)), fun j => y (e (.inr j)))
  invFun z i := Sum.elim z.1 z.2 (e.symm i)
  left_inv y := by
    funext i
    change Sum.elim (fun k => y (e (.inl k))) (fun d => y (e (.inr d))) (e.symm i) = y i
    have h (z : K ⊕ D) : Sum.elim (fun k => y (e (.inl k)))
        (fun d => y (e (.inr d))) z = y (e z) := by cases z <;> rfl
    rw [h, e.apply_symm_apply]
  right_inv z := by
    apply Prod.ext <;> funext i <;> simp

theorem discard_coordinates_balanced {K D : Type} [Fintype D] [Fintype X]
    (accept : Cand → Option X) (k : ℕ)
    (hk : ∀ x, Nat.card {c // accept c = some x} = k) (R m N : ℕ)
    (e : K ⊕ D ≃ Fin m) (y y' : K → X) :
    Nat.card {t // forget (out accept R m N) (splitCoordinates e) t = some y} =
      Nat.card {t // forget (out accept R m N) (splitCoordinates e) t = some y'} :=
  serial_discard_balanced accept k hk R m N (splitCoordinates e) y y'

/-- The specified byte-answer streams can fail only at a reached retry limit
when the answer tapes cover their maximum possible candidate consumption. -/
theorem protocol_exhaustion_iff (nMask nD : ℕ)
    (hMask : 21375*16 ≤ 8*nMask) (hD : 4096*16 ≤ 8*nD)
    (t : (Fin nMask → Answer) × (Fin nD → Answer)) :
    pairSampler (answerOut 16 21375 nMask) (answerOut 16 4096 nD) t = none ↔
      retryExhausted wordAccept 16 (8*nMask) (answerTapeEquiv nMask t.1) 21375 16 ∨
      retryExhausted wordAccept 16 (8*nD) (answerTapeEquiv nD t.2) 4096 16 := by
  rw [pair_none]
  change out wordAccept 16 21375 (8*nMask) _ = none ∨
    out wordAccept 16 4096 (8*nD) _ = none ↔ _
  rw [no_tape_exhaustion wordAccept 16 21375 (8*nMask) hMask,
    no_tape_exhaustion wordAccept 16 4096 (8*nD) hD]

namespace Toy
/-- Two accepting candidates and one genuinely rejecting candidate. -/
def accept (c : Fin 3) : Option Bool :=
  match c.val with
  | 0 => some false
  | 1 => some true
  | _ => none

theorem accepting (x : Bool) : Nat.card {c // accept c = some x} = 1 := by
  rw [← count_card]
  cases x <;> norm_num [count, mark, Fin.sum_univ_succ, accept]

theorem rejecting : count (fun c => accept c = none) = 1 := by
  norm_num [count, mark, Fin.sum_univ_succ, accept]

/-- Each of the four two-word outputs has exactly 16 of the 81 length-4
candidate tapes, including tapes with rejection before acceptance. -/
theorem every_fibre (y : Fin 2 → Bool) :
    Nat.card {t // out accept 2 2 4 t = some y} = 16 := by
  rw [serial_fibre_count accept 1 accepting, rejecting]
  norm_num [ways, Fin.sum_univ_succ]

theorem two_explicit_fibres :
    Nat.card {t // out accept 2 2 4 t = some ![false,true]} = 16 ∧
    Nat.card {t // out accept 2 2 4 t = some ![true,false]} = 16 :=
  ⟨every_fibre _, every_fibre _⟩

theorem exhaustion : Nat.card {t // out accept 2 2 4 t = none} = 17 := by
  rw [exhaustion_count accept 1 accepting, rejecting]
  norm_num [ways, Fin.sum_univ_succ]

/-- One rejection followed by two acceptances consumes three consecutive
candidates; the unused fourth candidate is retained in the tape. -/
theorem rejection_then_success :
    run accept 2 4 ![2,0,1,0] 2 2 = some (![false,true],3) := by
  decide

theorem not_all_succeed : out accept 2 2 4 ![2,2,0,1] = none := by
  decide

/-- An intentionally unbalanced accepting map: false has two candidates,
true has one. This is a different accept function, not a serial counterexample. -/
def unequal (c : Fin 3) : Option Bool :=
  match c.val with
  | 0 => some false
  | 1 => some false
  | _ => some true

private theorem one_word (a : Fin 3 → Option Bool) (y : Fin 1 → Bool) :
    Nat.card {t // out a 1 1 1 t = some y} = Nat.card {c // a c = some (y 0)} := by
  have h (t : Fin 1 → Fin 3) : out a 1 1 1 t = some y ↔ a (t 0) = some (y 0) := by
    cases hc : a (t 0) with
    | none => simp [out, run, hc]
    | some x =>
      have tail : Fin.tail y = Fin.elim0 := Subsingleton.elim _ _
      simp [out, run, hc, cons_eq, tail]
  let e : {t // out a 1 1 1 t = some y} ≃ {c // a c = some (y 0)} :=
    { toFun := fun t => ⟨t.val 0,(h _).mp t.property⟩
      invFun := fun c => ⟨Fin.cons c.val Fin.elim0,(h _).mpr c.property⟩
      left_inv := fun t => by apply Subtype.ext; funext i; exact Fin.cases rfl (fun j => Fin.elim0 j) i
      right_inv := fun _ => rfl }
  exact Nat.card_congr e

/-- Hypothesis violator: two versus one success tapes, already at m=R=N=1. -/
theorem violator :
    Nat.card {t // out unequal 1 1 1 t = some ![false]} = 2 ∧
    Nat.card {t // out unequal 1 1 1 t = some ![true]} = 1 := by
  constructor <;> rw [one_word, ← count_card] <;>
    simp only [count, Fin.sum_univ_succ, Fin.sum_univ_zero] <;>
    norm_num [mark, unequal]

theorem violator_unequal :
    Nat.card {t // out unequal 1 1 1 t = some ![false]} ≠
      Nat.card {t // out unequal 1 1 1 t = some ![true]} := by
  rw [violator.1, violator.2]
  omega
end Toy

#print axioms fibre_step
#print axioms fibre_formula
#print axioms serial_fibre_count
#print axioms serial_balanced
#print axioms no_tape_exhaustion
#print axioms success_exhaustion_partition
#print axioms success_count
#print axioms exhaustion_count
#print axioms forget_fibre_card
#print axioms serial_discard_balanced
#print axioms discard_coordinates_balanced
#print axioms two_serial_balanced
#print axioms pair_none
#print axioms pair_success_count
#print axioms pair_exhaustion_count
#print axioms digits_little_endian
#print axioms answerTapeEquiv
#print axioms low_bits
#print axioms word_accepting_count
#print axioms word_rejecting_count
#print axioms byte_answer_balanced
#print axioms protocol_two_streams_balanced
#print axioms protocol_exhaustion_iff
#print axioms Toy.every_fibre
#print axioms Toy.two_explicit_fibres
#print axioms Toy.exhaustion
#print axioms Toy.rejection_then_success
#print axioms Toy.not_all_succeed
#print axioms Toy.violator
#print axioms Toy.violator_unequal
end PTOP.SerialSampler
