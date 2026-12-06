import AspisRRRealStatement
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! Generic composition step for the real-payment redirect statement.

This file proves the implication `RRRealStatement` of AspisRRRealStatement.lean.
It is a GENERIC implication over an arbitrary provider, parser, environment,
law and extractor. It does not show that any premise holds for the real wallet
and is not a security result. AspisRRRealStatement.lean and the interface files
are not edited. See RR-REAL-COMPOSITION-RECORD.md. -/
set_option autoImplicit false
namespace AspisRR.RealComposition
open HonestCall HonestCall.Rev2 AspisRR.RealStatement

variable {Secrets Public Witness Request Publication Q A Ctx Store SimStore Seed Sample SimSample
  Statement Nullifier : Type}

/-! ## 0. Finite-law mass facts, derived from `Law`'s nonnegative weights -/
section Mass
variable {T : Type}

theorem listMass_mono (ws : List (T × ℚ)) (hnn : ∀ z ∈ ws, 0 ≤ z.2) (A B : T → Prop)
    (h : ∀ t, A t → B t) :
    (ws.map fun z => @ite ℚ (A z.1) (Classical.propDecidable _) z.2 0).sum ≤
      (ws.map fun z => @ite ℚ (B z.1) (Classical.propDecidable _) z.2 0).sum := by
  induction ws with
  | nil => simp
  | cons z ws ih =>
    simp only [List.map_cons, List.sum_cons]
    have h0 : 0 ≤ z.2 := hnn z (by simp)
    have ih' := ih (fun y hy => hnn y (by simp [hy]))
    have hz : @ite ℚ (A z.1) (Classical.propDecidable _) z.2 0 ≤
        @ite ℚ (B z.1) (Classical.propDecidable _) z.2 0 := by
      by_cases ha : A z.1
      · rw [if_pos ha, if_pos (h _ ha)]
      · rw [if_neg ha]
        by_cases hb : B z.1
        · rw [if_pos hb]; exact h0
        · rw [if_neg hb]
    exact add_le_add hz ih'

theorem listMass_or_le (ws : List (T × ℚ)) (hnn : ∀ z ∈ ws, 0 ≤ z.2) (A B : T → Prop) :
    (ws.map fun z => @ite ℚ (A z.1 ∨ B z.1) (Classical.propDecidable _) z.2 0).sum ≤
      (ws.map fun z => @ite ℚ (A z.1) (Classical.propDecidable _) z.2 0).sum +
      (ws.map fun z => @ite ℚ (B z.1) (Classical.propDecidable _) z.2 0).sum := by
  induction ws with
  | nil => simp
  | cons z ws ih =>
    simp only [List.map_cons, List.sum_cons]
    have h0 : 0 ≤ z.2 := hnn z (by simp)
    have ih' := ih (fun y hy => hnn y (by simp [hy]))
    have hz : @ite ℚ (A z.1 ∨ B z.1) (Classical.propDecidable _) z.2 0 ≤
        @ite ℚ (A z.1) (Classical.propDecidable _) z.2 0 +
        @ite ℚ (B z.1) (Classical.propDecidable _) z.2 0 := by
      by_cases ha : A z.1
      · rw [if_pos (Or.inl ha), if_pos ha]
        by_cases hb : B z.1
        · rw [if_pos hb]; linarith
        · rw [if_neg hb]; linarith
      · by_cases hb : B z.1
        · rw [if_pos (Or.inr hb), if_neg ha, if_pos hb]; linarith
        · rw [if_neg (not_or.mpr ⟨ha, hb⟩), if_neg ha, if_neg hb]; linarith
    linarith

theorem mass_mono (law : Law T) (A B : T → Prop) (h : ∀ t, A t → B t) :
    law.mass A ≤ law.mass B := by
  unfold Law.mass
  exact listMass_mono law.weights law.nonnegative A B h

theorem mass_or_le (law : Law T) (A B : T → Prop) :
    law.mass (fun t => A t ∨ B t) ≤ law.mass A + law.mass B := by
  unfold Law.mass
  exact listMass_or_le law.weights law.nonnegative A B

theorem mass_congr (law : Law T) (A B : T → Prop) (h : ∀ t, A t ↔ B t) :
    law.mass A = law.mass B := by
  have hAB : A = B := funext fun t => propext (h t)
  rw [hAB]

end Mass

/-! ## 1. `redirect_event_public_projection` -/
section Projection

theorem filterMap_getElem?_of {α β : Type} (f : α → Option β) (l : List α) (pos : Nat)
    (x : α) (y : β) (hx : l[pos]? = some x) (hy : f x = some y) :
    (l.filterMap f)[((l.take pos).filterMap f).length]? = some y ∧
      (l.filterMap f).take ((l.take pos).filterMap f).length = (l.take pos).filterMap f := by
  induction l generalizing pos with
  | nil => simp at hx
  | cons a l ih =>
    cases pos with
    | zero =>
      simp only [List.getElem?_cons_zero, Option.some.injEq] at hx
      subst hx
      rw [List.filterMap_cons_some hy]
      simp
    | succ p =>
      simp only [List.getElem?_cons_succ] at hx
      obtain ⟨h1, h2⟩ := ih p hx
      cases hfa : f a with
      | none =>
        rw [List.take_succ_cons, List.filterMap_cons_none hfa, List.filterMap_cons_none hfa]
        exact ⟨h1, h2⟩
      | some b =>
        rw [List.take_succ_cons, List.filterMap_cons_some hfa, List.filterMap_cons_some hfa,
          List.length_cons, List.getElem?_cons_succ, List.take_succ_cons, h2]
        exact ⟨h1, rfl⟩

theorem filterMap_getElem?_inv {α β : Type} (f : α → Option β) (l : List α) (k : Nat) (y : β)
    (hk : (l.filterMap f)[k]? = some y) :
    ∃ pos x, l[pos]? = some x ∧ f x = some y ∧
      (l.take pos).filterMap f = (l.filterMap f).take k := by
  induction l generalizing k with
  | nil => simp at hk
  | cons a l ih =>
    cases hfa : f a with
    | none =>
      rw [List.filterMap_cons_none hfa] at hk
      obtain ⟨pos, x, h1, h2, h3⟩ := ih k hk
      refine ⟨pos+1, x, by simpa using h1, h2, ?_⟩
      rw [List.take_succ_cons, List.filterMap_cons_none hfa, List.filterMap_cons_none hfa, h3]
    | some b =>
      rw [List.filterMap_cons_some hfa] at hk
      cases k with
      | zero =>
        simp only [List.getElem?_cons_zero, Option.some.injEq] at hk
        subst hk
        exact ⟨0, a, by simp, hfa, by simp⟩
      | succ k =>
        simp only [List.getElem?_cons_succ] at hk
        obtain ⟨pos, x, h1, h2, h3⟩ := ih k hk
        refine ⟨pos+1, x, by simpa using h1, h2, ?_⟩
        rw [List.take_succ_cons, List.filterMap_cons_some hfa, List.filterMap_cons_some hfa,
          List.take_succ_cons, h3]

theorem visibleEntry_verdict (e : Entry Public Request Publication Q A Ctx) (pub : Publication)
    (v : Bool) (h : visibleEntry e = some (.verdict pub v)) :
    ∃ j, e = .event (.submitted j pub v) := by
  rcases e with ⟨o, q, a⟩ | ev
  · cases o <;> simp [visibleEntry] at h
  · cases ev with
    | submitted j p w =>
      simp only [visibleEntry, Option.some.injEq, Seen.verdict.injEq] at h
      obtain ⟨rfl, rfl⟩ := h
      exact ⟨j, rfl⟩
    | replyReturned i r dl => cases dl <;> simp [visibleEntry] at h
    | request i r x => simp [visibleEntry] at h
    | checked i x ok => simp [visibleEntry] at h
    | samplerStarts i => simp [visibleEntry] at h
    | codeStarts i => simp [visibleEntry] at h
    | ownReply x r => simp [visibleEntry] at h
    | contextChanged c => simp [visibleEntry] at h

variable (P : Provider Secrets Public Witness Request Publication Q A Ctx Store SimStore Seed Sample SimSample)
variable (V : PublicParser Public Statement Nullifier)

/-- Successful own-prover replies, read from the visible history only. -/
def seenOwnBook (vis : List (Seen Public Request Publication Q A Ctx)) : List Statement :=
  vis.filterMap fun
    | .proved _ (some pub) => V.parse (P.publicationStatement pub)
    | _ => none

/-- The Redirect event recomputed from `referenceView` alone. -/
def redirectView (view : List Public × List (Seen Public Request Publication Q A Ctx)) : Prop :=
  ∃ k pub s,
    view.2[k]? = some (.verdict pub true) ∧
    V.parse (P.publicationStatement pub) = some s ∧
    s ∉ view.1.filterMap V.parse ∧ s ∉ seenOwnBook P V (view.2.take k) ∧
    ∃ u ∈ view.1.filterMap V.parse, shares V s u

theorem ownBook_eq_seen (log : List (Entry Public Request Publication Q A Ctx)) :
    ownBook P V log = seenOwnBook P V (visible log) := by
  unfold ownBook seenOwnBook visible
  rw [List.filterMap_filterMap]
  congr 1
  funext e
  rcases e with ⟨o, q, a⟩ | ev
  · cases o <;> rfl
  · cases ev with
    | replyReturned i r dl => cases dl <;> rfl
    | ownReply x r => cases r <;> rfl
    | request i r x => rfl
    | checked i x ok => rfl
    | samplerStarts i => rfl
    | codeStarts i => rfl
    | submitted j p w => rfl
    | contextChanged c => rfl

/-- Lemma 1: on EVERY log, real or simulated, Redirect is a function of
`referenceView log = (honestStatements log, visible log)`. -/
theorem redirect_event_public_projection (log : List (Entry Public Request Publication Q A Ctx)) :
    Redirect P V log ↔ redirectView P V (referenceView log) := by
  constructor
  · rintro ⟨pos, j, pub, s, hpos, hs, ⟨hf1, hf2⟩, u, hu, hsh⟩
    obtain ⟨h1, h2⟩ := filterMap_getElem?_of visibleEntry log pos _ (Seen.verdict pub true) hpos rfl
    refine ⟨((log.take pos).filterMap visibleEntry).length, pub, s, h1, hs, hf1, ?_, u, hu, hsh⟩
    show s ∉ seenOwnBook P V ((log.filterMap visibleEntry).take _)
    rw [h2]
    have := ownBook_eq_seen P V (log.take pos)
    unfold visible at this
    rw [← this]
    exact hf2
  · rintro ⟨k, pub, s, hk, hs, hf1, hf2, u, hu, hsh⟩
    obtain ⟨pos, x, hx, hvx, htake⟩ := filterMap_getElem?_inv visibleEntry log k _ hk
    obtain ⟨j, rfl⟩ := visibleEntry_verdict x pub true hvx
    refine ⟨pos, j, pub, s, hx, hs, ⟨hf1, ?_⟩, u, hu, hsh⟩
    rw [ownBook_eq_seen P V (log.take pos)]
    show s ∉ seenOwnBook P V ((log.take pos).filterMap visibleEntry)
    rw [htake]
    exact hf2

theorem redirect_event_public_projection_exists :
    ∃ T : List Public × List (Seen Public Request Publication Q A Ctx) → Prop,
      ∀ log : List (Entry Public Request Publication Q A Ctx),
        Redirect P V log ↔ T (referenceView log) :=
  ⟨redirectView P V, redirect_event_public_projection P V⟩

/-! ## 2. `redirect_extraction_split` -/

theorem redirect_extraction_split
    (extract : Extractor (Witness := Witness) (Publication := Publication) (Q := Q) (A := A))
    (log : List (Entry Public Request Publication Q A Ctx)) :
    Redirect P V log →
      FreshExtractionFailure P V extract log ∨ WitnessExposure P V extract log := by
  rintro ⟨pos, j, pub, s, hpos, hs, hfresh, u, hu, hsh⟩
  by_cases hx : ∃ w, extract (oracleTable (log.take (pos+1))) pub = some w ∧
      P.relation (P.publicationStatement pub) w
  · obtain ⟨w, hw, hr⟩ := hx
    exact Or.inr ⟨pos, j, pub, true, s, w, hpos, hs, hfresh, ⟨u, hu, hsh⟩, hw, hr⟩
  · exact Or.inl ⟨pos, j, pub, s, hpos, hs, hfresh, hx⟩

theorem redirect_mass_split {T : Type}
    (extract : Extractor (Witness := Witness) (Publication := Publication) (Q := Q) (A := A))
    (law : Law T) (f : T → List (Entry Public Request Publication Q A Ctx)) :
    law.mass (fun d => Redirect P V (f d)) ≤
      law.mass (fun d => FreshExtractionFailure P V extract (f d)) +
        law.mass (fun d => WitnessExposure P V extract (f d)) :=
  le_trans
    (mass_mono law _ (fun d => FreshExtractionFailure P V extract (f d) ∨
        WitnessExposure P V extract (f d))
      (fun d h => redirect_extraction_split P V extract (f d) h))
    (mass_or_le law (fun d => FreshExtractionFailure P V extract (f d))
      (fun d => WitnessExposure P V extract (f d)))

end Projection

/-! ## 3. `rr_real_composition` -/
section Composition

/-- The pole factor is an even power, so it is nonnegative for EVERY delta;
`eps.admissible` is not needed for this. -/
theorem pole_nonneg (eps : Losses) (b : Budget) : 0 ≤ eps.pole b := by
  unfold Losses.pole
  rw [show 8 * b.calls = 2 * (4 * b.calls) by omega, pow_mul]
  exact pow_nonneg (sq_nonneg _) _

variable (V : PublicParser Public Statement Nullifier)
variable (RP : ProgProvider Secrets Public Witness Request Publication Q A Ctx Store SimStore Seed Sample SimSample)
variable [DecidableEq Q]
variable (E : Environment Public Witness Publication Q A Ctx Seed) (ctx : Ctx)
variable (law : Law (Draw Secrets Q A Seed))

/-- (a) Strongest form proved: only the three analytic premises are used.
`eps.admissible`, `PublicationAligned`, `ProgrammedReadEnvelope` and
`PaymentShape` are NOT used. -/
theorem rr_real_composition (b : Budget) (eps : Losses)
    (extract : Extractor (Witness := Witness) (Publication := Publication) (Q := Q) (A := A))
    (hT : AugmentedTransport RP E ctx law b eps)
    (hX : SimulatedExtractionBound V RP E ctx law b eps extract)
    (hW : SimulatedWitnessBound V RP E ctx law b eps extract) :
    RRRealTarget V RP E ctx law b eps := by
  unfold RRRealTarget
  intro C hC
  unfold AugmentedTransport at hT
  unfold SimulatedExtractionBound at hX
  unfold SimulatedWitnessBound at hW
  have hpole : 0 ≤ eps.pole b := pole_nonneg eps b
  have h1 := hT C hC (redirectView RP.base V)
  have hreal : law.mass (fun d => Redirect RP.base V (realLog RP E ctx C d)) =
      law.mass (fun d => redirectView RP.base V (referenceView (realLog RP E ctx C d))) :=
    mass_congr law _ _ (fun d => redirect_event_public_projection RP.base V _)
  have hsim : law.mass (fun d => Redirect RP.base V (simLog RP E ctx C d)) =
      law.mass (fun d => redirectView RP.base V (referenceView (simLog RP E ctx C d))) :=
    mass_congr law _ _ (fun d => redirect_event_public_projection RP.base V _)
  have hsplit := redirect_mass_split RP.base V extract law (simLog RP E ctx C)
  have hx := hX C hC
  have hw := hW C hC
  have hsimT : law.mass (fun d => redirectView RP.base V (referenceView (simLog RP E ctx C d))) ≤
      residualCharge b (eps.extraReads b) + eps.witness b := by
    rw [← hsim]; linarith
  unfold Losses.bound
  rw [hreal]
  calc law.mass (fun d => redirectView RP.base V (referenceView (realLog RP E ctx C d)))
      ≤ eps.pole b * (law.mass (fun d => redirectView RP.base V (referenceView (simLog RP E ctx C d))) +
          eps.simulation b + eps.programming b) := h1
    _ ≤ eps.pole b * (residualCharge b (eps.extraReads b) + eps.witness b +
          eps.simulation b + eps.programming b) := by
        apply mul_le_mul_of_nonneg_left _ hpole
        linarith
    _ = eps.pole b * (residualCharge b (eps.extraReads b) + eps.simulation b +
          eps.programming b + eps.witness b) := by ring

/-- (b) The definition's exact form, derived from (a). -/
theorem rr_real_statement (b : Budget) (eps : Losses)
    (extract : Extractor (Witness := Witness) (Publication := Publication) (Q := Q) (A := A)) :
    RRRealStatement V RP E ctx law b eps extract := by
  unfold RRRealStatement
  intro _ _ _ _ hT hX hW
  exact rr_real_composition V RP E ctx law b eps extract hT hX hW

end Composition

#check @rr_real_composition
#check @rr_real_statement
#print axioms redirect_event_public_projection
#print axioms redirect_extraction_split
#print axioms rr_real_composition
#print axioms rr_real_statement
end AspisRR.RealComposition
