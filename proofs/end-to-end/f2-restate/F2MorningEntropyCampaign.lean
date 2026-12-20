import F2MorningStoppedEntropy

/-! Repeated adaptive preparation against one chronological entropy tape.
Each reached preparation reports its full stopped receipt. The controller
may stop or select the next program using all earlier receipts. -/
set_option autoImplicit false
noncomputable section
namespace AspisE2E.F2Morning

open HonestCall ManySpend.PublicSampler ManySpend.FiniteLaw
open PTOP.T1AssemblyPivot (indicator)

abbrev EntropyController (S R : Type) :=
  List (EntropyReceipt S R) → Option (Program Nat S R)

def entropyCampaignHorizon (cap : Nat) : Nat → Nat
  | 0 => 0
  | n + 1 => cap + entropyCampaignHorizon cap n

def runEntropyCampaign {S R : Type} (cap : Nat) (controller : EntropyController S R) :
    Nat → List (EntropyReceipt S R) → List S → List (EntropyReceipt S R) × List S
  | 0, _, raw => ([], raw)
  | n + 1, history, raw =>
    match controller history with
    | none => ([], raw)
    | some p =>
      let first := runEntropyCursor cap p raw
      let later := runEntropyCampaign cap controller n (first.1 :: history) first.2
      (first.1 :: later.1, later.2)

theorem runEntropyCursor_attempts_le {S R : Type} (n : Nat) (p : Program Nat S R)
    (raw : List S) :
    (runEntropyCursor n p raw).1.2.length ≤ n := by
  induction n generalizing p raw with
  | zero => cases p <;> exact Nat.le_refl 0
  | succ n ih =>
    cases p with
    | done result => simp [runEntropyCursor]
    | ask width next =>
      cases raw with
      | nil => simp [runEntropyCursor]
      | cons answer tail =>
        simpa only [runEntropyCursor, List.length_cons, Nat.succ_le_succ_iff] using
          ih (next answer) tail

private theorem runEntropyCursor_append {S R : Type} (n : Nat) (p : Program Nat S R)
    (left right : List S) (h : n ≤ left.length) :
    runEntropyCursor n p (left ++ right) =
      ((runEntropyCursor n p left).1, (runEntropyCursor n p left).2 ++ right) := by
  induction n generalizing p left with
  | zero => cases p <;> rfl
  | succ n ih =>
    cases p with
    | done result => rfl
    | ask width next =>
      cases left with
      | nil => simp at h
      | cons answer tail =>
        simp only [List.cons_append, runEntropyCursor]
        rw [ih (next answer) tail (by simp only [List.length_cons] at h; omega)]

private theorem runEntropyCampaign_append {S R : Type} (cap : Nat)
    (controller : EntropyController S R) (n : Nat) (history : List (EntropyReceipt S R))
    (left right : List S) (h : entropyCampaignHorizon cap n ≤ left.length) :
    runEntropyCampaign cap controller n history (left ++ right) =
      ((runEntropyCampaign cap controller n history left).1,
        (runEntropyCampaign cap controller n history left).2 ++ right) := by
  induction n generalizing history left with
  | zero => rfl
  | succ n ih =>
    simp only [runEntropyCampaign]
    split
    · rfl
    · rename_i p _
      have hcap : cap ≤ left.length := by simp only [entropyCampaignHorizon] at h; omega
      rw [runEntropyCursor_append cap p left right hcap]
      dsimp only
      have hRest : entropyCampaignHorizon cap n ≤ (runEntropyCursor cap p left).2.length := by
        have hc := runEntropyCursor_attempts_le cap p left
        rw [runEntropyCursor_suffix, List.length_drop]
        simp only [entropyCampaignHorizon] at h
        omega
      rw [ih _ _ hRest]

private theorem runEntropyCampaign_take_receipts {S R : Type} (cap : Nat)
    (controller : EntropyController S R) (n : Nat) (history : List (EntropyReceipt S R))
    (raw : List S) (h : entropyCampaignHorizon cap n ≤ raw.length) :
    (runEntropyCampaign cap controller n history (raw.take (entropyCampaignHorizon cap n))).1 =
      (runEntropyCampaign cap controller n history raw).1 := by
  have htake : entropyCampaignHorizon cap n ≤
      (raw.take (entropyCampaignHorizon cap n)).length := by
    rw [List.length_take, Nat.min_eq_left h]
  have eq := congrArg Prod.fst (runEntropyCampaign_append cap controller n history
    (raw.take (entropyCampaignHorizon cap n)) (raw.drop (entropyCampaignHorizon cap n)) htake)
  rw [List.take_append_drop] at eq
  exact eq.symm

theorem runEntropyCampaign_charge {S R : Type} (cap : Nat)
    (controller : EntropyController S R) (n : Nat) (history : List (EntropyReceipt S R))
    (raw : List S) :
    let out := runEntropyCampaign cap controller n history raw
    out.1.length ≤ n ∧
    (out.1.map (fun receipt => receipt.2.length)).sum ≤ entropyCampaignHorizon cap n ∧
    out.2 = raw.drop (out.1.map (fun receipt => receipt.2.length)).sum := by
  induction n generalizing history raw with
  | zero => simp [runEntropyCampaign, entropyCampaignHorizon]
  | succ n ih =>
    cases hp : controller history with
    | none => simp [runEntropyCampaign, hp]
    | some p =>
      simp only [runEntropyCampaign, hp, List.length_cons, List.map_cons, List.sum_cons]
      obtain ⟨hN, hSum, hRaw⟩ := ih ((runEntropyCursor cap p raw).1 :: history)
        (runEntropyCursor cap p raw).2
      have hc := runEntropyCursor_attempts_le cap p raw
      refine ⟨by omega, ?_, ?_⟩
      · simp only [entropyCampaignHorizon]
        omega
      · rw [hRaw, runEntropyCursor_suffix, List.drop_drop]

/-- Online sampling at each reached preparation uses an independent
raw input block of the configured analysis cap. The receipt is still
stopped early when the program finishes. -/
def entropyCampaignLaw {S R : Type} (fill : Law S) (cap : Nat)
    (controller : EntropyController S R) :
    Nat → List (EntropyReceipt S R) → Law (List (EntropyReceipt S R))
  | 0, _ => point []
  | n + 1, history =>
    match controller history with
    | none => point []
    | some p => bind (tapeLaw fill cap) fun front =>
      let receipt := (runEntropyCursor cap p (List.ofFn front)).1
      push (entropyCampaignLaw fill cap controller n (receipt :: history)) (receipt :: ·)

/-- A single initial product tape gives exactly the online adaptive
receipt law for arbitrarily many bounded preparations, including refusals. -/
theorem entropyCampaign_expectation {S R : Type} (fill : Law S) (cap : Nat)
    (controller : EntropyController S R) (n : Nat) (history : List (EntropyReceipt S R))
    (test : List (EntropyReceipt S R) → ℚ) :
    expectation (tapeLaw fill (entropyCampaignHorizon cap n))
        (fun raw => test (runEntropyCampaign cap controller n history (List.ofFn raw)).1) =
      expectation (entropyCampaignLaw fill cap controller n history) test := by
  induction n generalizing history test with
  | zero => simp only [runEntropyCampaign, entropyCampaignLaw, expectation_const, expectation_point]
  | succ n ih =>
    cases h : controller history with
    | none => simp only [runEntropyCampaign, entropyCampaignLaw, h, expectation_const, expectation_point]
    | some p =>
      simp only [entropyCampaignHorizon, runEntropyCampaign, entropyCampaignLaw, h, expectation_bind,
        expectation_push]
      have he (raw : Fin (cap + entropyCampaignHorizon cap n) → S) :
          let first := runEntropyCursor cap p (List.ofFn raw)
          (runEntropyCampaign cap controller n (first.1 :: history) first.2).1 =
            (runEntropyCampaign cap controller n (first.1 :: history)
              (first.2.take (entropyCampaignHorizon cap n))).1 := by
        intro first
        symm
        apply runEntropyCampaign_take_receipts
        have hc := runEntropyCursor_attempts_le cap p (List.ofFn raw)
        dsimp only [first]
        rw [runEntropyCursor_suffix, List.length_drop, List.length_ofFn]
        omega
      simp_rw [he]
      rw [stoppedEntropy_factors fill cap (entropyCampaignHorizon cap n) p
        (fun receipt tail => test (receipt :: (runEntropyCampaign cap controller n
          (receipt :: history) tail).1))]
      apply congrArg (expectation (tapeLaw fill cap))
      funext front
      let receipt := (runEntropyCursor cap p (List.ofFn front)).1
      exact ih (receipt :: history) (fun tail => test (receipt :: tail))

theorem entropyCampaign_rawComparison {S R : Type} (fill : Law S) (cap : Nat)
    (controller : EntropyController S R) (n : Nat) (history : List (EntropyReceipt S R))
    (actual : Law (Fin (entropyCampaignHorizon cap n) → S)) (error : ℚ)
    (hRaw : ∀ test, actual.mass test ≤ (tapeLaw fill (entropyCampaignHorizon cap n)).mass test + error)
    (event : List (EntropyReceipt S R) → Prop) :
    actual.mass (fun raw => event (runEntropyCampaign cap controller n history (List.ofFn raw)).1) ≤
      (entropyCampaignLaw fill cap controller n history).mass event + error := by
  have he : (tapeLaw fill (entropyCampaignHorizon cap n)).mass
      (fun raw => event (runEntropyCampaign cap controller n history (List.ofFn raw)).1) =
      (entropyCampaignLaw fill cap controller n history).mass event := by
    simp only [mass_expectation]
    exact entropyCampaign_expectation fill cap controller n history (fun receipts => indicator (event receipts))
  rw [← he]
  apply hRaw

/-- Bound any marked stopped receipt across the actual attempted
preparations of the controller. The conditional bound applies at each
selected program, including programs selected after a refusal. -/
theorem entropyCampaign_hit_le {S R : Type} (fill : Law S) (cap : Nat)
    (controller : EntropyController S R) (n : Nat) (history : List (EntropyReceipt S R))
    (hit : EntropyReceipt S R → Prop) (β : ℚ) (hβ : 0 ≤ β)
    (hStep : ∀ prev p, controller prev = some p →
      (tapeLaw fill cap).mass (fun raw => hit (runEntropyCursor cap p (List.ofFn raw)).1) ≤ β) :
    (entropyCampaignLaw fill cap controller n history).mass
      (fun receipts => ∃ r ∈ receipts, hit r) ≤ (n : ℚ) * β := by
  induction n generalizing history with
  | zero =>
    simp [entropyCampaignLaw, mass_expectation, expectation_point, indicator]
  | succ n ih =>
    cases h : controller history with
    | none =>
      simp only [entropyCampaignLaw, h, mass_expectation, expectation_point, List.not_mem_nil,
        false_and, exists_false, indicator, ite_false]
      positivity
    | some p =>
      let nextReceipt := fun raw : Fin cap → S => (runEntropyCursor cap p (List.ofFn raw)).1
      let later := fun raw => entropyCampaignLaw fill cap controller n (nextReceipt raw :: history)
      rw [entropyCampaignLaw, h]
      change (bind (tapeLaw fill cap) (fun raw => push (later raw) (nextReceipt raw :: ·))).mass
        (fun receipts => ∃ r ∈ receipts, hit r) ≤ _
      have step (raw : Fin cap → S) :
          expectation (later raw) (fun xs => indicator (∃ r ∈ nextReceipt raw :: xs, hit r)) ≤
            indicator (hit (nextReceipt raw)) + (n : ℚ) * β := by
        by_cases hh : hit (nextReceipt raw)
        · have ht (xs : List (EntropyReceipt S R)) : ∃ r ∈ nextReceipt raw :: xs, hit r :=
            ⟨_, List.mem_cons_self, hh⟩
          simp only [ht, indicator, hh, ite_true, expectation_const]
          have hn : 0 ≤ (n : ℚ) * β := by positivity
          linarith
        · have eq (xs : List (EntropyReceipt S R)) :
              (∃ r ∈ nextReceipt raw :: xs, hit r) ↔ ∃ r ∈ xs, hit r := by
            simp only [List.mem_cons]
            constructor
            · rintro ⟨r, same | hr, hHit⟩
              · subst r
                exact False.elim (hh hHit)
              · exact ⟨r, hr, hHit⟩
            · rintro ⟨r, hr, hHit⟩
              exact ⟨r, Or.inr hr, hHit⟩
          simp_rw [eq]
          rw [← mass_expectation, show indicator (hit (nextReceipt raw)) = 0 from by simp [indicator, hh],
            zero_add]
          exact ih (nextReceipt raw :: history)
      simp only [mass_expectation, expectation_bind, expectation_push]
      refine le_trans (expectation_mono _ _ _ step) ?_
      rw [expectation_add, expectation_const, ← mass_expectation]
      have hNow := hStep history p h
      change (tapeLaw fill cap).mass (fun raw => hit (nextReceipt raw)) ≤ β at hNow
      push_cast
      linarith only [hNow]

theorem entropyCampaign_raw_hit_le {S R : Type} (fill : Law S) (cap : Nat)
    (controller : EntropyController S R) (n : Nat) (history : List (EntropyReceipt S R))
    (actual : Law (Fin (entropyCampaignHorizon cap n) → S)) (error β : ℚ)
    (hit : EntropyReceipt S R → Prop) (hβ : 0 ≤ β)
    (hRaw : ∀ test, actual.mass test ≤ (tapeLaw fill (entropyCampaignHorizon cap n)).mass test + error)
    (hStep : ∀ prev p, controller prev = some p →
      (tapeLaw fill cap).mass (fun raw => hit (runEntropyCursor cap p (List.ofFn raw)).1) ≤ β) :
    actual.mass (fun raw => ∃ r ∈ (runEntropyCampaign cap controller n history (List.ofFn raw)).1,
      hit r) ≤ (n : ℚ) * β + error :=
  (entropyCampaign_rawComparison fill cap controller n history actual error hRaw
    (fun receipts => ∃ r ∈ receipts, hit r)).trans
    (add_le_add (entropyCampaign_hit_le fill cap controller n history hit β hβ hStep) (le_refl error))

#print axioms runEntropyCampaign_charge
#print axioms entropyCampaign_expectation
#print axioms entropyCampaign_rawComparison
#print axioms entropyCampaign_hit_le
#print axioms entropyCampaign_raw_hit_le
end AspisE2E.F2Morning
