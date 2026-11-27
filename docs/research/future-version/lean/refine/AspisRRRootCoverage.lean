import AspisRRHybrids
import Mathlib.Data.Finset.Powerset
import Mathlib.Data.Finset.Prod

/-! Finite root-reuse envelope. These are counting theorems, not a claim that
S2 supplies the conditional sampler or the saved-label preimage law. -/
set_option autoImplicit false
noncomputable section
namespace AspisRR.RootCoverage
variable {Pos Label : Type} [Fintype Pos] [DecidableEq Pos]
  [Fintype Label] [DecidableEq Label]

/-- Successful Q22 selection is without replacement. Opened must be the UNION
for this root over the entire history, not just the producing call. -/
def choices (q : Nat) : Finset (Finset Pos) := Finset.univ.powersetCard q

def covered (q : Nat) (opened : Finset Pos) : Finset (Finset Pos) :=
  (choices q).filter (fun s => s ⊆ opened)

theorem covered_eq (q : Nat) (opened : Finset Pos) :
    covered q opened = opened.powersetCard q := by
  ext s
  simp only [covered, choices, Finset.mem_filter, Finset.mem_powersetCard,
    Finset.subset_univ, true_and]
  exact and_comm

/-- Exact all-opened probability for a uniform q-subset, before any grinding. -/
theorem reused_root_coverage (q : Nat) (opened : Finset Pos) :
    ((covered q opened).card : ℚ) / (choices (Pos := Pos) q).card =
      (Nat.choose opened.card q : ℚ) / Nat.choose (Fintype.card Pos) q := by
  rw [covered_eq]
  simp only [choices, Finset.card_powersetCard, Finset.card_univ]

/-- A conservative envelope charges ANY missing-leaf preimage hit once. Thus
it includes every partial-overlap size, without assuming independent hits at
different missing leaves. G is a set of guesses against ONE uniform label;
multiple labels/paths need a further union charge and chronological law. -/
def openingEnvelope (q : Nat) (opened : Finset Pos) (G : Finset Label) :
    Finset (Finset Pos × Label) :=
  ((covered q opened).product Finset.univ) ∪ ((choices (Pos := Pos) q).product G)

/-- Explicit coverage plus Q/|Label| bound in the finite uniform envelope.
Label=Fin (2^256) gives Q/2^256. No cryptographic premise or acceptance
probability is assumed; the source event's inclusion in this envelope is OPEN. -/
theorem reused_root_opening_bound (q Q : Nat) (opened : Finset Pos)
    (G : Finset Label) (hG : G.card ≤ Q)
    (hq : q ≤ Fintype.card Pos) [Nonempty Label] :
    ((openingEnvelope q opened G).card : ℚ) /
      ((choices (Pos := Pos) q).card * (Fintype.card Label : ℚ)) ≤
      (Nat.choose opened.card q : ℚ) / Nat.choose (Fintype.card Pos) q +
        (Q : ℚ) / Fintype.card Label := by
  have hc : 0 < ((choices (Pos := Pos) q).card : ℚ) := by
    simp only [choices, Finset.card_powersetCard, Finset.card_univ]
    exact_mod_cast Nat.choose_pos hq
  have hl : 0 < (Fintype.card Label : ℚ) := by
    exact_mod_cast Fintype.card_pos
  have hu := Finset.card_union_le
    ((covered q opened).product (Finset.univ : Finset Label))
    ((choices (Pos := Pos) q).product G)
  simp only [Finset.product_eq_sprod, Finset.card_product, Finset.card_univ] at hu
  have hn : ((openingEnvelope q opened G).card : ℚ) ≤
      (covered q opened).card * (Fintype.card Label : ℚ) +
        (choices (Pos := Pos) q).card * (Q : ℚ) := by
    have hu' : ((openingEnvelope q opened G).card : ℚ) ≤
        (covered q opened).card * (Fintype.card Label : ℚ) +
          (choices (Pos := Pos) q).card * (G.card : ℚ) := by
      change (((covered q opened).product Finset.univ ∪ (choices q).product G).card : ℚ) ≤ _
      exact_mod_cast hu
    have hgq : (G.card : ℚ) ≤ (Q : ℚ) := by exact_mod_cast hG
    have hm : ((choices (Pos := Pos) q).card : ℚ) * (G.card : ℚ) ≤
        ((choices (Pos := Pos) q).card : ℚ) * (Q : ℚ) :=
      mul_le_mul_of_nonneg_left hgq hc.le
    linarith only [hu', hm]
  calc
    _ ≤ ((covered q opened).card * (Fintype.card Label : ℚ) +
        (choices (Pos := Pos) q).card * (Q : ℚ)) /
        ((choices (Pos := Pos) q).card * (Fintype.card Label : ℚ)) :=
      div_le_div_of_nonneg_right hn (le_of_lt (mul_pos hc hl))
    _ = ((covered q opened).card : ℚ) / (choices (Pos := Pos) q).card +
        (Q : ℚ) / Fintype.card Label := by
      field_simp [hc.ne', hl.ne']
    _ = _ := by rw [reused_root_coverage]

/-- Aspis Q22 / 18-bit-index / 256-bit-label specialization. The root's
opened leaves must first be pulled back into the original index domain. -/
theorem aspis_reused_root_opening_bound (Q : Nat)
    (opened : Finset (Fin 262144)) (G : Finset (Fin (2^256)))
    (hG : G.card ≤ Q) :
    ((openingEnvelope 22 opened G).card : ℚ) /
      ((choices (Pos := Fin 262144) 22).card * ((2:ℚ)^256)) ≤
      (Nat.choose opened.card 22 : ℚ) / Nat.choose 262144 22 +
        (Q : ℚ) / (2:ℚ)^256 := by
  have h := reused_root_opening_bound 22 Q opened G hG (by simp)
  simpa only [Fintype.card_fin, Nat.cast_pow, Nat.cast_ofNat] using h

/-- Full coverage makes the proposed small reused-root term equal to one,
even with perfectly fresh uniform selection. No sampler defect is needed. -/
theorem full_coverage (q : Nat) (hq : q ≤ Fintype.card Pos) :
    ((covered q (Finset.univ : Finset Pos)).card : ℚ) /
      (choices (Pos := Pos) q).card = 1 := by
  rw [reused_root_coverage]
  simp only [Finset.card_univ]
  exact div_self (by exact_mod_cast (Nat.choose_pos hq).ne')

open AspisV8R19.DuplexFrames AspisV8R19.SourceDuplexStep
/-- S2 has no bound on the size or shape of programming. This diagnostic
returns bottom; it is not claimed to meet S1 for the real client. -/
def arbitraryProgramming (ps : List (Bytes × State)) : Simulator := fun _ h =>
  let fresh := ps.filter (fun av => h.table av.1 = none)
  [(⟨none,h.table,fresh,fresh,false⟩,1)]

def arbitrarySpec (ps : List (Bytes × State))
    (x : Public) (h : History) : Law (List (Bytes × State)) :=
  (arbitraryProgramming ps x h).map (fun ow => (ow.1.programmed,ow.2))

theorem S2_arbitrary_programming (ps : List (Bytes × State)) :
    S2 (arbitraryProgramming ps) (arbitrarySpec ps) ∧
    ∀ x, ∃ ow ∈ arbitraryProgramming ps x ⟨fun _ => none,[],[]⟩,
      0 < ow.2 ∧ ow.1.programmed = ps := by
  classical
  constructor
  · intro x h
    refine ⟨rfl,?_⟩
    intro ow hm _
    simp only [arbitraryProgramming, List.mem_singleton] at hm
    subst ow
    refine ⟨fun _ _ hv => hv,?_⟩
    intro av hav
    exact ⟨hav, Or.inl (by simpa using (List.mem_filter.mp hav).2)⟩
  · intro x
    refine ⟨(⟨none,(fun _ => none),ps,ps,false⟩,1),?_,by norm_num,rfl⟩
    simp [arbitraryProgramming]

#check @reused_root_coverage
#print axioms reused_root_coverage
#check @reused_root_opening_bound
#print axioms reused_root_opening_bound
#check @aspis_reused_root_opening_bound
#print axioms aspis_reused_root_opening_bound
#check @full_coverage
#print axioms full_coverage
#check @S2_arbitrary_programming
#print axioms S2_arbitrary_programming
#print axioms covered_eq
end AspisRR.RootCoverage
end
