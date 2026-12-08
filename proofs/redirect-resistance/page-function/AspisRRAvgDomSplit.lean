import AspisWXDominates
import AspisRRRealAssembleFinal

/-! Step (1) of job fd3: Averaged dominance (`AvgDominates`) for a randomised
extractor `X' : Coins' → Extractor`, and the per-log indicator split inequality
paying `δ` once (at `firstContactPos`, which does not depend on `c'`). -/

namespace AspisRRAvgDom

open HonestCall HonestCall.Rev2
open AspisV8R19.DuplexFrames (Bytes)
open AspisV8R19.SourceDuplexStep (State)
open AspisV8R19.OracleResampling (mean)
open AspisR1.OraclePortStoredExperimentC4 (Input)
open AspisRR.RealStatement AspisRR.RealComposition AspisRR.RealWitnessGame
open AspisRR.RealDelivered AspisRR.RealDeliveredB AspisRR.RealSimSplit
open AspisRR.RealKSBridge AspisRR.RealAssemble AspisRR.RealAssembleFinal
open AspisRR.BlitzBoundary AspisRR.BlitzEvent
open AspisR1 AspisWX

section Indicator

noncomputable def ind (P : Prop) : ℚ :=
  @ite ℚ P (Classical.propDecidable _) 1 0

theorem ind_nonneg (P : Prop) : 0 ≤ ind P := by
  unfold ind; split_ifs <;> norm_num

theorem ind_true {P : Prop} (h : P) : ind P = 1 := by
  unfold ind; rw [if_pos h]

theorem ind_false {P : Prop} (h : ¬ P) : ind P = 0 := by
  unfold ind; rw [if_neg h]

end Indicator

section AvgDominates

/-- A randomised extractor `X' : Coins' → Extractor` dominates the concrete
coin-indexed extractor `extPub toIn D` on average with failure probability at most `δ`
if, whenever SOME concrete coin vector `c` yields a `RelS`-valid witness on `(t, pub)`,
the mean over `c' : Coins'` of the failure indicator of `X' c'` on `(t, pub)` is `≤ δ`. -/
def AvgDominates {Publication Coins' : Type} [Fintype Coins'] [Nonempty Coins']
    (toIn : Publication → Input) (D : Decoder)
    (X' : Coins' → Extractor (Witness := SpendRelation.Wspend)
      (Publication := Publication) (Q := Bytes) (A := State))
    (δ : ℚ) : Prop :=
  ∀ (t : List (Bytes × State)) (pub : Publication),
    (∃ (c : Coins) (w : SpendRelation.Wspend),
      extPub toIn D c t pub = some w ∧ RelS (toIn pub).statement w) →
    mean (fun c' : Coins' =>
      ind (¬ ∃ w' : SpendRelation.Wspend,
        X' c' t pub = some w' ∧ RelS (toIn pub).statement w')) ≤ δ

/-- Deterministic `Dominates` is the one-point (`Unit`) case of `AvgDominates` with `δ = 0`. -/
theorem avgDominates_of_dominates {Publication : Type}
    (toIn : Publication → Input) (D : Decoder)
    (X' : Extractor (Witness := SpendRelation.Wspend)
      (Publication := Publication) (Q := Bytes) (A := State))
    (hDom : Dominates toIn D X') :
    AvgDominates toIn D (fun (_ : Unit) => X') 0 := by
  intro t pub hex
  obtain ⟨w', hw', hr'⟩ := hDom t pub hex
  rw [← cmean_eq_mean]
  have h0 : ∀ _ : Unit,
      ind (¬ ∃ w : SpendRelation.Wspend, X' t pub = some w ∧ RelS (toIn pub).statement w) = 0 :=
    fun _ => ind_false (fun hne => hne ⟨w', hw', hr'⟩)
  rw [cmean_congr h0, cmean_const]

/-- Per-log split inequality with a randomised extractor `X' : Coins' → Extractor`:
at the single coin-independent position `firstContactPos P V L`, either every concrete
coin vector `c` fails (`∀ c, FreshExtractionFailureG`), or some `c` succeeds and the
mean over `c'` of `WitnessWinAnyX` with `candidatesFirst` is at least `1 - δ`.
Thus `δ` is paid ONCE. -/
theorem honest_contact_splitFirst_avg
    {Secrets Witness Request Publication Ctx Store SimStore Seed Sample SimSample
      Statement Nullifier Coins' : Type}
    [Fintype Coins'] [Nonempty Coins']
    (P : Provider Secrets AspisR1.RawCutProverCompiler.Public Witness Request Publication Bytes State
      Ctx Store SimStore Seed Sample SimSample)
    (V : PublicParser AspisR1.RawCutProverCompiler.Public Statement Nullifier)
    (toIn : Publication → Input) (D : Decoder)
    (hstmt : ∀ p, P.publicationStatement p = (toIn p).statement)
    (X' : Coins' → Extractor (Witness := SpendRelation.Wspend)
      (Publication := Publication) (Q := Bytes) (A := State))
    (δ : ℚ) (hδ : 0 ≤ δ) (hDom : AvgDominates toIn D X' δ)
    (L : List (Entry AspisR1.RawCutProverCompiler.Public Request Publication Bytes State Ctx))
    (tbl : Nat → List (Bytes × State)) :
    ind (RedirectHonestContact P V L) ≤
      mean (fun c' : Coins' =>
        ind (WitnessWinAnyX V RelS (honestStatements L) (candidatesFirst P V (X' c') L tbl))) +
      ind (∀ c : Coins, FreshExtractionFailureG P V RelS (extPub toIn D c) L tbl) +
      δ := by
  have hmean_nonneg :
      0 ≤ mean (fun c' : Coins' =>
        ind (WitnessWinAnyX V RelS (honestStatements L) (candidatesFirst P V (X' c') L tbl))) := by
    rw [← cmean_eq_mean]
    calc (0 : ℚ) = cmean (fun _ : Coins' => (0 : ℚ)) := (cmean_const 0).symm
      _ ≤ _ := cmean_mono (fun _ => ind_nonneg _)
  by_cases hrc : RedirectHonestContact P V L
  · rw [ind_true hrc]
    rcases hrc with ⟨k, pub, s, hk, hs, hf1, hf2, hc⟩
    obtain ⟨pos, x, hx, hvx, htake⟩ := filterMap_getElem?_inv visibleEntry L k _ hk
    obtain ⟨j, rfl⟩ := visibleEntry_verdict x pub true hvx
    have hown : s ∉ ownBook P V (L.take pos) := by
      rw [ownBook_eq_seen P V (L.take pos)]
      show s ∉ seenOwnBook P V ((L.take pos).filterMap visibleEntry)
      rw [htake]
      exact hf2
    have hpos : IsContactPos P V L pos := ⟨j, pub, s, hx, hs, hf1, hown, hc⟩
    obtain ⟨pos0, hfp, j0, pub0, s0, hx0, hs0, hf10, hown0, hc0⟩ :=
      firstContactPos_some_of_exists P V L pos hpos
    by_cases hex : ∃ (c : Coins) (w : SpendRelation.Wspend),
        extPub toIn D c (tbl (pos0 + 1)) pub0 = some w ∧ RelS (toIn pub0).statement w
    · have havg := hDom (tbl (pos0 + 1)) pub0 hex
      have hpt : ∀ c' : Coins',
          (1 : ℚ) ≤
            ind (WitnessWinAnyX V RelS (honestStatements L) (candidatesFirst P V (X' c') L tbl)) +
            ind (¬ ∃ w' : SpendRelation.Wspend,
              X' c' (tbl (pos0 + 1)) pub0 = some w' ∧ RelS (toIn pub0).statement w') := by
        intro c'
        by_cases he : ∃ w' : SpendRelation.Wspend,
            X' c' (tbl (pos0 + 1)) pub0 = some w' ∧ RelS (toIn pub0).statement w'
        · obtain ⟨w', hw', hr'⟩ := he
          have hcand : candidatesFirst P V (X' c') L tbl = [(P.publicationStatement pub0, w')] := by
            unfold candidatesFirst
            simp only [hfp, hx0, hw']
          have hwin : WitnessWinAnyX V RelS (honestStatements L)
              (candidatesFirst P V (X' c') L tbl) := by
            refine ⟨P.publicationStatement pub0, w', s0, ?_, hs0, hc0, ?_⟩
            · rw [hcand]; exact List.mem_singleton_self _
            · rw [hstmt pub0]; exact hr'
          rw [ind_true hwin]
          linarith [ind_nonneg (¬ ∃ w' : SpendRelation.Wspend,
            X' c' (tbl (pos0 + 1)) pub0 = some w' ∧ RelS (toIn pub0).statement w')]
        · rw [ind_true he]
          linarith [ind_nonneg (WitnessWinAnyX V RelS (honestStatements L)
            (candidatesFirst P V (X' c') L tbl))]
      have h1 : (1 : ℚ) ≤
          mean (fun c' : Coins' =>
            ind (WitnessWinAnyX V RelS (honestStatements L) (candidatesFirst P V (X' c') L tbl))) +
          mean (fun c' : Coins' =>
            ind (¬ ∃ w' : SpendRelation.Wspend,
              X' c' (tbl (pos0 + 1)) pub0 = some w' ∧ RelS (toIn pub0).statement w')) := by
        rw [← cmean_eq_mean, ← cmean_eq_mean, ← cmean_add]
        calc (1 : ℚ) = cmean (fun _ : Coins' => (1 : ℚ)) := (cmean_const 1).symm
          _ ≤ _ := cmean_mono hpt
      linarith [ind_nonneg (∀ c : Coins, FreshExtractionFailureG P V RelS (extPub toIn D c) L tbl)]
    · have hfail : ∀ c : Coins, FreshExtractionFailureG P V RelS (extPub toIn D c) L tbl := by
        intro c
        refine ⟨pos0, j0, pub0, s0, hx0, hs0, hf10, hown0, ?_⟩
        rintro ⟨w, hw, hr⟩
        rw [hstmt pub0] at hr
        exact hex ⟨c, w, hw, hr⟩
      rw [ind_true hfail]
      linarith
  · rw [ind_false hrc]
    linarith [ind_nonneg (∀ c : Coins, FreshExtractionFailureG P V RelS (extPub toIn D c) L tbl)]

end AvgDominates

section LawAveraging

theorem law_mass_eq_wsum_ind {T : Type} (law : HonestCall.Law T) (A : T → Prop) :
    law.mass A = (law.weights.map fun z => z.2 * ind (A z.1)).sum := by
  unfold HonestCall.Law.mass
  congr 1
  apply List.map_congr_left
  intro z _
  unfold ind
  split_ifs <;> ring

private theorem list_wsum_const {T : Type} (δ : ℚ) : ∀ l : List (T × ℚ),
    (l.map fun z => z.2 * δ).sum = (l.map Prod.snd).sum * δ
  | [] => by simp
  | z :: l => by
    simp only [List.map_cons, List.sum_cons, list_wsum_const δ l]
    ring

private theorem list_wsum_le_add3 {T : Type} (f g1 g2 g3 : T → ℚ) :
    ∀ l : List (T × ℚ),
      (∀ z ∈ l, 0 ≤ z.2) →
      (∀ d, f d ≤ g1 d + g2 d + g3 d) →
      (l.map fun z => z.2 * f z.1).sum ≤
        (l.map fun z => z.2 * g1 z.1).sum +
        (l.map fun z => z.2 * g2 z.1).sum +
        (l.map fun z => z.2 * g3 z.1).sum
  | [], _, _ => by simp
  | z :: l, hnn, hle => by
    simp only [List.map_cons, List.sum_cons]
    have hz : 0 ≤ z.2 := hnn z List.mem_cons_self
    have hhead : z.2 * f z.1 ≤ z.2 * g1 z.1 + z.2 * g2 z.1 + z.2 * g3 z.1 := by
      have h1 := mul_le_mul_of_nonneg_left (hle z.1) hz
      linarith
    have htail := list_wsum_le_add3 f g1 g2 g3 l
      (fun w hw => hnn w (List.mem_cons_of_mem _ hw)) hle
    linarith

/-- Integrating a pointwise indicator bound with a `Coins'`-mean over a `Law`:
swaps `law.mass` and `mean` via `cmean_wsum` and pays `δ` once via `law.normalized`. -/
theorem law_mass_le_avg_add_add {T Coins' : Type} [Fintype Coins'] [Nonempty Coins']
    (law : HonestCall.Law T) (A F : T → Prop) (B : Coins' → T → Prop) (δ : ℚ)
    (h : ∀ d, ind (A d) ≤ mean (fun c' : Coins' => ind (B c' d)) + ind (F d) + δ) :
    law.mass A ≤ mean (fun c' : Coins' => law.mass (B c')) + law.mass F + δ := by
  rw [law_mass_eq_wsum_ind law A]
  have hle := list_wsum_le_add3
    (fun d => ind (A d))
    (fun d => mean (fun c' : Coins' => ind (B c' d)))
    (fun d => ind (F d))
    (fun _ => δ)
    law.weights law.nonnegative h
  have h1 : (law.weights.map fun z => z.2 * mean (fun c' : Coins' => ind (B c' z.1))).sum =
      mean (fun c' : Coins' => law.mass (B c')) := by
    rw [← cmean_eq_mean]
    have hcongr : cmean (fun c' : Coins' => law.mass (B c')) =
        cmean (fun c' : Coins' => (law.weights.map fun z => z.2 * ind (B c' z.1)).sum) :=
      cmean_congr (fun c' => law_mass_eq_wsum_ind law (B c'))
    rw [hcongr, cmean_wsum (fun c' d => ind (B c' d)) law.weights]
    rfl
  rw [← law_mass_eq_wsum_ind law F] at hle
  rw [list_wsum_const δ law.weights, law.normalized, one_mul] at hle
  linarith

end LawAveraging

#check @AvgDominates
#check @avgDominates_of_dominates
#check @honest_contact_splitFirst_avg
#check @law_mass_le_avg_add_add
#print axioms avgDominates_of_dominates
#print axioms honest_contact_splitFirst_avg
#print axioms law_mass_le_avg_add_add

end AspisRRAvgDom
