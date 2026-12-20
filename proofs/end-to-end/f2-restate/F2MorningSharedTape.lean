import PublicTapeSelected
import MultiProduct

/-! The one-used-row distribution of a tape is unchanged by coupling
unvisited rows through a common challenge coordinate. -/
set_option autoImplicit false
noncomputable section
namespace AspisE2E.F2Morning

open HonestCall ManySpend.FiniteLaw ManySpend.PublicSampler

def tapeGiven {T S : Type} (localLaw : T → Law S) :
    (n : Nat) → (Fin n → T) → Law (Fin n → S)
  | 0, _ => point Fin.elim0
  | n + 1, tape => bind (localLaw (tape 0)) fun head =>
      push (tapeGiven localLaw n (Fin.tail tape)) (fun tail : Fin n → S => (Fin.cons head tail : Fin (n + 1) → S))

theorem tapeGiven_mix {T S : Type} (common : Law T) (localLaw : T → Law S) :
    ∀ n (test : (Fin n → S) → ℚ),
      expectation (tapeLaw common n) (fun tape => expectation (tapeGiven localLaw n tape) test) =
        expectation (tapeLaw (bind common localLaw) n) test := by
  intro n
  induction n with
  | zero => intro test; simp only [tapeLaw, tapeGiven, expectation_point]
  | succ n ih =>
    intro test
    simp only [tapeLaw, tapeGiven, expectation_bind, expectation_push, Fin.cons_zero, Fin.tail_cons]
    apply congrArg (expectation common)
    funext t
    rw [expectation_comm (tapeLaw common n) (localLaw t)]
    apply congrArg (expectation (localLaw t))
    funext s
    exact ih (fun tail => test (Fin.cons s tail))

private theorem bind_support {T S : Type} (L : Law T) (f : T → Law S) {s : S}
    (h : s ∈ (bind L f).weights.map Prod.fst) :
    ∃ t, t ∈ L.weights.map Prod.fst ∧ s ∈ (f t).weights.map Prod.fst := by
  obtain ⟨_, hw, rfl⟩ := List.mem_map.mp h
  obtain ⟨z, hz, hout⟩ := List.mem_flatMap.mp hw
  obtain ⟨y, hy, rfl⟩ := List.mem_map.mp hout
  exact ⟨z.1, List.mem_map.mpr ⟨z, hz, rfl⟩, List.mem_map.mpr ⟨y, hy, rfl⟩⟩

private theorem push_support {T S : Type} (L : Law T) (f : T → S) {s : S}
    (h : s ∈ (push L f).weights.map Prod.fst) :
    ∃ t, t ∈ L.weights.map Prod.fst ∧ s = f t := by
  obtain ⟨_, hw, rfl⟩ := List.mem_map.mp h
  obtain ⟨z, hz, rfl⟩ := List.mem_map.mp hw
  exact ⟨z.1, List.mem_map.mpr ⟨z, hz, rfl⟩, rfl⟩

private theorem piLaw_support {m : Nat} (S : Fin m → Type) (L : ∀ row, Law (S row))
    {rows : ∀ row, S row} (h : rows ∈ (ManySpend.Multi.piLaw m S L).weights.map Prod.fst) :
    ∀ row, rows row ∈ (L row).weights.map Prod.fst := by
  induction m with
  | zero => intro row; exact Fin.elim0 row
  | succ m ih =>
    rw [ManySpend.Multi.piLaw] at h
    obtain ⟨head, hHead, hTail⟩ := bind_support _ _ h
    obtain ⟨tail, ht, rfl⟩ := push_support _ _ hTail
    refine Fin.cases ?_ (fun row => ?_)
    · simpa only [Fin.cases_zero] using hHead
    · simpa only [Fin.cases_succ] using ih _ _ ht row

theorem tapeGiven_support {T S : Type} (localLaw : T → Law S) (project : S → T)
    (hLocal : ∀ t s, s ∈ (localLaw t).weights.map Prod.fst → project s = t) :
    ∀ n (tape : Fin n → T) (out : Fin n → S),
      out ∈ (tapeGiven localLaw n tape).weights.map Prod.fst → ∀ i, project (out i) = tape i := by
  intro n
  induction n with
  | zero => intro tape out h i; exact Fin.elim0 i
  | succ n ih =>
    intro tape out h
    rw [tapeGiven] at h
    obtain ⟨head, hh, ht⟩ := bind_support _ _ h
    obtain ⟨tail, hTail, rfl⟩ := push_support _ _ ht
    refine Fin.cases ?_ (fun i => ?_)
    · simpa only [Fin.cons_zero] using hLocal _ _ hh
    · simpa only [Fin.cons_succ, Fin.tail] using ih _ _ hTail i

def commonRowTapeLaw {T : Type} {m : Nat} (S : Fin m → Type)
    (common : Law T) (localLaw : ∀ row, T → Law (S row)) (n : Nat) :
    Law (∀ row, Fin n → S row) :=
  bind (tapeLaw common n) fun tc =>
    ManySpend.Multi.piLaw m (fun row => Fin n → S row) (fun row => tapeGiven (localLaw row) n tc)

theorem commonRowTapeLaw_coordinate {T : Type} {m : Nat} (S : Fin m → Type)
    (common : Law T) (localLaw : ∀ row, T → Law (S row)) (n : Nat)
    (row : Fin m) (test : (Fin n → S row) → ℚ) :
    expectation (commonRowTapeLaw S common localLaw n) (fun rows => test (rows row)) =
      expectation (tapeLaw (bind common (localLaw row)) n) test := by
  rw [commonRowTapeLaw, expectation_bind, ← tapeGiven_mix]
  apply congrArg (expectation (tapeLaw common n))
  funext tc
  exact ManySpend.Multi.piLaw_coordinate m (fun r => Fin n → S r) (fun r => tapeGiven (localLaw r) n tc) row test

theorem commonRowTapeLaw_support {T : Type} {m : Nat} (S : Fin m → Type)
    (common : Law T) (localLaw : ∀ row, T → Law (S row)) (n : Nat)
    (project : ∀ row, S row → T)
    (hLocal : ∀ row t s, s ∈ (localLaw row t).weights.map Prod.fst → project row s = t)
    (rows : ∀ row, Fin n → S row)
    (h : rows ∈ (commonRowTapeLaw S common localLaw n).weights.map Prod.fst) :
    ∃ tc : Fin n → T, ∀ row i, project row (rows row i) = tc i := by
  obtain ⟨tc, _, hs⟩ := bind_support _ _ h
  exact ⟨tc, fun row => tapeGiven_support (localLaw row) (project row) (hLocal row) n tc
    (rows row) (piLaw_support (fun r => Fin n → S r) (fun r => tapeGiven (localLaw r) n tc) hs row)⟩

/-- Each step picks its row from the current state, before seeing the
next call tape. It can use that row's complete receipt to pick later rows. -/
def runOneUseRows {S X : Type} {m : Nat} (RowValue : Fin m → Type)
    (control : S → Option (Σ row, RowValue row → S)) (finish : S → X) :
    (n : Nat) → S → (Fin n → (∀ row, RowValue row)) → X
  | 0, s, _ => finish s
  | n + 1, s, tape =>
    match control s with
    | none => finish s
    | some ⟨row, next⟩ => runOneUseRows RowValue control finish n (next (tape 0 row)) (Fin.tail tape)

/-- Any two independent call-tape laws with matching row marginals
induce the same complete adaptive outcome. The controller may stop
early and may record all outputs, including refusals and journals. -/
theorem runOneUseRows_sameLaw {S X : Type} {m : Nat} (RowValue : Fin m → Type)
    (control : S → Option (Σ row, RowValue row → S)) (finish : S → X)
    (L M : Law (∀ row, RowValue row))
    (same : ∀ row (test : RowValue row → ℚ),
      expectation L (fun a => test (a row)) = expectation M (fun a => test (a row))) :
    ∀ n s (test : X → ℚ),
      expectation (tapeLaw L n) (fun tape => test (runOneUseRows RowValue control finish n s tape)) =
      expectation (tapeLaw M n) (fun tape => test (runOneUseRows RowValue control finish n s tape)) := by
  intro n
  induction n with
  | zero => intro s test; simp only [tapeLaw, runOneUseRows, expectation_point]
  | succ n ih =>
    intro s test
    cases h : control s with
    | none => simp only [runOneUseRows, h, expectation_const]
    | some choice =>
      obtain ⟨row, next⟩ := choice
      simp only [tapeLaw, expectation_bind, expectation_push, runOneUseRows, h,
        Fin.cons_zero, Fin.tail_cons]
      calc
        _ = expectation L (fun a => expectation (tapeLaw M n)
                (fun tail => test (runOneUseRows RowValue control finish n (next (a row)) tail))) := by
          apply congrArg (expectation L)
          funext a
          exact ih (next (a row)) test
        _ = _ := same row (fun x => expectation (tapeLaw M n)
          (fun tail => test (runOneUseRows RowValue control finish n (next x) tail)))

#print axioms tapeGiven_mix
#print axioms commonRowTapeLaw_support
#print axioms commonRowTapeLaw_coordinate
#print axioms runOneUseRows_sameLaw
end AspisE2E.F2Morning
