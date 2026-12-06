import AspisPrivacyCertificate55aP
import AspisPrivacyCertificate51P
/- Certificate P lexical pivot port of lean/AspisPrivacyCertificate55b.lean (sha256 f3a563e17b2c3366): module/namespace suffix P, specification pivot twins, explicit pivot parameter. Edits against the old file are listed in COMPOSE-RESULT, thirty-sixth pass. -/

/-! Certificate pass 8, part b (suffix 55): the Round151 fresh-hit bound and the guarded Hit bound for a
product law with per-coordinate atom bounds.

`fresh_hit_bound_w55` is Round151.fresh_hit_bound with `mean over u` (uniform product) replaced by the
weighted sum `sum_u pw nu u * (indicator)`, the coordinate factor `W_j/(|A_j| - W_j)` replaced by
`W_j * p_j`, and no range premise.  The pointwise reduction (address-only observation, stable cells,
window cover, Hit => window) is unchanged; only `selected_windows_w55` carries probability.
`hit_bound_guarded55` is the form of hit_bound_guarded49 with two coordinate classes: `isKey` (the
caller-supplied key coordinates, atoms at most pK) and the rest (atoms at most pU). -/
noncomputable section
open Classical
open scoped BigOperators
namespace PTOP.AspisPrivacyCertificate55bP
variable (pivot : Fin 10 → Bool)
open PTOP.AspisPrivacyInstance48P PTOP.ComposeFactor39P PTOP.ComposeCollision30P PTOP.ComposeTerminal31P
open PTOP.AspisPrivacyCertificate48P PTOP.AspisPrivacyCertificate39P PTOP.AspisPrivacyCertificate49P
open PTOP.ComposeSeparation36sP PTOP.ComposeFactor37P PTOP.ComposeFactor38P PTOP.ComposeFactor39P
open ComposeWidths35P ComposeSeparation34P ComposeFactor33P ComposeCollision30P
open ComposeMemo29P ComposeTerminal31P ComposeStaged32P ComposeObligations26P
open ProtocolRecords EarlyRows LateRowsPivot TypedSpecPivot SpecAttemptPivot FoldCoset
open PTOP.LateRows hiding Endpoints Full Late Originals RepeatEquations Tail URecord aProject bProject balance_a balance_b baseOriginalBatch basePreparedParts baseSevenPrepared batch_functional batch_functional_lift batched batchedLift chartP circleL coefficient columnDot columnDotLift columnRecord column_complete complete_record earlyP endpoints equation_pack extraCoefficients extractU extract_full extract_inject fibreL fibre_lift foldResidual foldResidual_apply fullE fullL fullM fullN fullOffset fullRecord fullRhs fullU fullVP full_complete full_end_count full_end_support full_split functional_expansion functionals hom_two inactiveP injectLane injectU lateMap liftVec lineBasis_lift opened_compensation original_batch originals own_u_zero preparedParts queryOriginals queryOriginals_repeated rawVector raw_mle repeatV repeat_record restV restrict_inject row28_lift row28_zero seven_prepared slotsMap sourceColumns source_u source_value specified_slots transport_equation
open PTOP.SpecAttempt hiding Output V boundaryValid geo law mem_support obs pubLaw pubLaw_none publish sE sL sM sN sOffset sRhs sU sVP specPass specPass_public specValid spec_complete spec_count spec_field_privacy spec_public_sampler support terminalDegree uniform_support value weights
open AspisV8R19.DuplexFrames AspisV8R19.SourceDuplexStep
open AspisV8R19.MemoizedProgramLaw AspisV8R19.OracleProgramOps
open AspisRR.Repaired AspisRR.Fixed
open PVSim PVSim.Causal PVSim.Prelude PVSim.PreludeJoin
open PVSim.Round23 PVSim.Round23.Provenance
open PrivacyGame PrivacyGame.Chain CausalWitness20P T1AssemblyPivot CallLawPivot
open PTOP.Weighted55P
open AspisV8R19.MemoizedProgramLaw AspisV8R19.OracleResampling AspisV8PairedCommitment
open AspisRR AspisRR.Round147 AspisRR.Round150.StableSelection
attribute [local instance] Classical.propDecidable
set_option autoImplicit false
set_option maxHeartbeats 800000
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false

section Fresh
variable {I A O R : Type} [DecidableEq I]

theorem fresh_hit_bound_w55 {X C K L J : Type} [Fintype X] [Nonempty X] [Fintype J] [DecidableEq J]
    {Alph : J → Type} [∀ j, Fintype (Alph j)] [∀ j, Nonempty (Alph j)]
    [∀ j, DecidableEq (Alph j)]
    (g : X → ((j : J) → Alph j) → L) (P : Nat)
    (count : ∀ x, (Round150.classes (g x)).card ≤ P)
    (actual : X → ((j : J) → Alph j) → Finset J)
    (ext : X → L → ((j : J) → Alph j) → Finset J)
    (stable : ∀ x l, Stable (ext x l)) (agree : ∀ x u, ext x (g x u) u = actual x u)
    (coins : X → ((j : J) → Alph j) → Set C) (slots : X → ((j : J) → Alph j) → Set Nat)
    (ci : X → ((j : J) → Alph j) → C → K) (ti : X → ((j : J) → Alph j) → Nat → A)
    (split : ∀ x u v, (∀ j, j ∉ actual x u → v j = u j) →
      Round141.SameRest (coins x u) (slots x u) (ci x u) (ci x v) (ti x u) (ti x v))
    (S : I → Prop) (H : X → I → A) (p : (C → K) → Round146.Code I A O)
    (ao : Round151.AddressOnly coins slots ci ti g S H p)
    (det : Option O → I → Option A) (post : X → Option O → Program I A R)
    (windows : (j : J) → I → List (Alph j)) (W : J → Nat)
    (mapCarrier : ∀ x u i,
      Round139.Hidden S det (run S (H x) (ti x u) (p (ci x u))).2
        (Round139.freshCache S (run S (H x) (ti x u) (p (ci x u))).1) i →
      ∃ j ∈ actual x u, u j ∈ windows j i)
    (budget : ∀ x u j, ((eval
      (Round139.programmed det (run S (H x) (ti x u) (p (ci x u))).2 (H x))
      (post x (run S (H x) (ti x u) (p (ci x u))).2)).1.flatMap (fun r => windows j r.1)).length ≤ W j)
    (ν : ∀ j, Alph j → ℚ) (hν0 : ∀ j a, 0 ≤ ν j a) (hν : ∀ j, ∑ a, ν j a = 1)
    (pp : J → ℚ) (hp0 : ∀ j, 0 ≤ pp j) (hp : ∀ j a, ν j a ≤ pp j)
    (d : ℚ) (nonneg : 0 ≤ d)
    (inventory : ∀ x u, (∑ j ∈ actual x u, (W j : ℚ) * pp j) ≤ d) :
    mean (fun x => ∑ u, (if ¬Round146.Alias S (H x) (ti x u) (p (ci x u)) ∧
        Hit S det (H x) (run S (H x) (ti x u) (p (ci x u)))
          (post x (run S (H x) (ti x u) (p (ci x u))).2) then pw ν u else 0)) ≤ (P : ℚ) * d := by
  refine (Round149.mean_mono _ (fun _ : X => (P : ℚ) * d) ?_).trans (le_of_eq (mean_const _))
  intro x
  let r := fun u => run S (H x) (ti x u) (p (ci x u))
  let safe := fun u => ¬Round146.Alias S (H x) (ti x u) (p (ci x u))
  let obs := fun u => (r u).2
  let log := fun pi => (eval (Round139.programmed det pi (H x)) (post x pi)).1.map Prod.fst
  have blind : ∀ u v, g x u = g x v → Cell (ext x (g x u)) u v →
      safe u → safe v → obs u = obs v := by
    intro u v hg hc hu hv
    exact (ao.1 x u v hg (split x u v (by simpa only [agree] using hc.2)) hu hv).1
  have b := selected_windows_w55 (g x) P (count x) (actual x) (ext x) (stable x) (agree x)
    safe obs blind log windows W
    (by intro u j; simpa only [log, obs, r, List.flatMap_map, Function.comp_def] using budget x u j)
    ν hν0 hν pp hp0 hp d nonneg (inventory x)
  refine le_trans (Finset.sum_le_sum (fun u _ => ?_)) b
  by_cases hit : safe u ∧ Hit S det (H x) (r u) (post x (r u).2)
  · obtain ⟨i, a, hi, hh⟩ := (Round141.touched_log _ _ _).mp hit.2
    obtain ⟨j, hj, hm⟩ := mapCarrier x u i hh
    have he : safe u ∧ ∃ j ∈ actual x u, u j ∈ (log (obs u)).flatMap (windows j) := by
      refine ⟨hit.1, j, hj, List.mem_flatMap.mpr ⟨i, ?_, hm⟩⟩
      exact List.mem_map.mpr ⟨(i, a), hi, rfl⟩
    rw [if_pos hit, if_pos he]
  · rw [if_neg hit]
    split_ifs
    · exact pw_nonneg ν hν0 u
    · exact le_rfl

end Fresh

/-- The cover-form (as hit_charge39): fresh non-shared reads not mentioned by the replay log lie in a
window of a selected coordinate. -/
theorem hit_charge55 {I A O R : Type} [DecidableEq I]
    {X C K L J : Type} [Fintype X] [Nonempty X] [Fintype J] [DecidableEq J]
    {Alph : J → Type} [∀ j, Fintype (Alph j)] [∀ j, Nonempty (Alph j)]
    [∀ j, DecidableEq (Alph j)]
    (g : X → ((j : J) → Alph j) → L) (P : Nat)
    (count : ∀ x, (AspisRR.Round150.classes (g x)).card ≤ P)
    (actual : X → ((j : J) → Alph j) → Finset J)
    (ext : X → L → ((j : J) → Alph j) → Finset J)
    (stable : ∀ x l, AspisRR.Round150.StableSelection.Stable (ext x l))
    (agree : ∀ x u, ext x (g x u) u = actual x u)
    (coins : X → ((j : J) → Alph j) → Set C) (slots : X → ((j : J) → Alph j) → Set Nat)
    (ci : X → ((j : J) → Alph j) → C → K) (ti : X → ((j : J) → Alph j) → Nat → A)
    (split : ∀ x u v, (∀ j, j ∉ actual x u → v j = u j) →
      AspisRR.Round141.SameRest (coins x u) (slots x u) (ci x u) (ci x v) (ti x u) (ti x v))
    (S : I → Prop) (H : X → I → A) (p : (C → K) → AspisRR.Round146.Code I A O)
    (ao : AspisRR.Round151.AddressOnly coins slots ci ti g S H p)
    (reads : O → List (I × A)) (post : X → Option O → Program I A R)
    (windows : (j : J) → I → List (Alph j)) (W : J → Nat)
    (cover : ∀ x u i, ¬S i →
      AspisRR.Round139.freshCache S (AspisRR.Round147.run S (H x) (ti x u) (p (ci x u))).1 i ≠ none →
      (match (AspisRR.Round147.run S (H x) (ti x u) (p (ci x u))).2 with
        | none => True | some pi => ∀ e ∈ reads pi, e.1 ≠ i) →
      ∃ j ∈ actual x u, u j ∈ windows j i)
    (budget : ∀ x u j, ((eval
      (AspisRR.Round139.programmed (canonicalDetO39 S reads)
        (AspisRR.Round147.run S (H x) (ti x u) (p (ci x u))).2 (H x))
      (post x (AspisRR.Round147.run S (H x) (ti x u) (p (ci x u))).2)).1.flatMap
        (fun r => windows j r.1)).length ≤ W j)
    (ν : ∀ j, Alph j → ℚ) (hν0 : ∀ j a, 0 ≤ ν j a) (hν : ∀ j, ∑ a, ν j a = 1)
    (pp : J → ℚ) (hp0 : ∀ j, 0 ≤ pp j) (hp : ∀ j a, ν j a ≤ pp j)
    (d : ℚ) (nonneg : 0 ≤ d)
    (inventory : ∀ x u, (∑ j ∈ actual x u, (W j : ℚ) * pp j) ≤ d) :
    mean (fun x => ∑ u, (if ¬AspisRR.Round146.Alias S (H x) (ti x u) (p (ci x u)) ∧
        AspisRR.Round147.Hit S (canonicalDetO39 S reads) (H x)
          (AspisRR.Round147.run S (H x) (ti x u) (p (ci x u)))
          (post x (AspisRR.Round147.run S (H x) (ti x u) (p (ci x u))).2)
      then pw ν u else 0)) ≤ (P : ℚ) * d :=
  fresh_hit_bound_w55 g P count actual ext stable agree coins slots ci ti split S H p
    ao (canonicalDetO39 S reads) post windows W
    (fun x u i hh => cover_of_undetermined39
      (Q := fun i => ∃ j ∈ actual x u, u j ∈ windows j i) S reads _ _ (cover x u) i hh)
    budget ν hν0 hν pp hp0 hp d nonneg inventory

/-- Two-class inventory: at most `Nu` selected non-key coordinates (atoms `pU`) and at most `k` selected
key coordinates (atoms `pK`), each with window `Wd`. -/
theorem inventory_two55 {J : Type} [DecidableEq J] (isKey : J → Prop) (act : Finset J) (Nu k Wd : Nat)
    (pU pK : ℚ) (hU : 0 ≤ pU) (hK : 0 ≤ pK)
    (cU : (act.filter (fun j => ¬ isKey j)).card ≤ Nu) (cK : (act.filter (fun j => isKey j)).card ≤ k) :
    (∑ j ∈ act, (Wd : ℚ) * (if isKey j then pK else pU)) ≤
      (Wd : ℚ) * ((Nu : ℚ) * pU + (k : ℚ) * pK) := by
  have hW : (0 : ℚ) ≤ Wd := Nat.cast_nonneg _
  rw [← Finset.sum_filter_add_sum_filter_not act (fun j => isKey j)]
  have e1 : ∑ j ∈ act.filter (fun j => isKey j), (Wd : ℚ) * (if isKey j then pK else pU) =
      ((act.filter (fun j => isKey j)).card : ℚ) * ((Wd : ℚ) * pK) := by
    rw [Finset.sum_congr rfl (fun j hj => by rw [if_pos (Finset.mem_filter.mp hj).2])]
    simp
  have e2 : ∑ j ∈ act.filter (fun j => ¬ isKey j), (Wd : ℚ) * (if isKey j then pK else pU) =
      ((act.filter (fun j => ¬ isKey j)).card : ℚ) * ((Wd : ℚ) * pU) := by
    rw [Finset.sum_congr rfl (fun j hj => by rw [if_neg (Finset.mem_filter.mp hj).2])]
    simp
  rw [e1, e2]
  have a1 : ((act.filter (fun j => isKey j)).card : ℚ) ≤ k := by exact_mod_cast cK
  have a2 : ((act.filter (fun j => ¬ isKey j)).card : ℚ) ≤ Nu := by exact_mod_cast cU
  have b1 : ((act.filter (fun j => isKey j)).card : ℚ) * ((Wd : ℚ) * pK) ≤ (k : ℚ) * ((Wd : ℚ) * pK) :=
    mul_le_mul_of_nonneg_right a1 (mul_nonneg hW hK)
  have b2 : ((act.filter (fun j => ¬ isKey j)).card : ℚ) * ((Wd : ℚ) * pU) ≤ (Nu : ℚ) * ((Wd : ℚ) * pU) :=
    mul_le_mul_of_nonneg_right a2 (mul_nonneg hW hU)
  nlinarith [b1, b2]

/-- THE GUARDED HIT BOUND with key coordinates of min-entropy `h` (atoms at most `pK`; `pK = 2^-h`) and
uniform coordinates (atoms at most `pU = 1/2^256`).  Same objects and cover as hit_bound_guarded49
(`nf`, `fr` are the two halves of the whole-call cover); the cover premises are NOT discharged here.
Conclusion: 156,044,361 * (Q*F) * (Nu * pU + k * pK), with no denominator and no factor 2. -/
theorem hit_bound_guarded55 {R : Type} {C0 D0 : Type}
    {X C K J : Type} [Fintype X] [Nonempty X] [Fintype J] [DecidableEq J]
    {Alph : J → Type} [∀ j, Fintype (Alph j)] [∀ j, Nonempty (Alph j)]
    [∀ j, DecidableEq (Alph j)] (s : CallInputs21 C0 D0)
    (x0 : AspisRR.Public)
    (g : X → ((j : J) → Alph j) → GuardedClass21 s)
    (actual : X → ((j : J) → Alph j) → Finset J)
    (ext : X → GuardedClass21 s → ((j : J) → Alph j) → Finset J)
    (stable : ∀ x l, AspisRR.Round150.StableSelection.Stable (ext x l))
    (agree : ∀ x u, ext x (g x u) u = actual x u)
    (coins : X → ((j : J) → Alph j) → Set C) (slots : X → ((j : J) → Alph j) → Set Nat)
    (ci : X → ((j : J) → Alph j) → C → K) (ti : X → ((j : J) → Alph j) → Nat → State)
    (split : ∀ x u v, (∀ j, j ∉ actual x u → v j = u j) →
      AspisRR.Round141.SameRest (coins x u) (slots x u) (ci x u) (ci x v) (ti x u) (ti x v))
    (S : Bytes → Prop) (H : X → Bytes → State)
    (p : (C → K) → AspisRR.Round146.Code Bytes State Obs48)
    (ao : AspisRR.Round151.AddressOnly coins slots ci ti g S H p)
    (post : X → Option Obs48 → Program Bytes State R)
    (windows : (j : J) → Bytes → List (Alph j))
    (isForest : Bytes → Prop)
    (nf : NonForestCover49 isForest S (wholeReads48 x0)
      (fun x u => AspisRR.Round147.run S (H x) (ti x u) (p (ci x u))) actual windows)
    (fr : ForestReadback49 isForest S (wholeReads48 x0)
      (fun x u => AspisRR.Round147.run S (H x) (ti x u) (p (ci x u))) actual windows)
    (ν : ∀ j, Alph j → ℚ) (hν0 : ∀ j a, 0 ≤ ν j a) (hν : ∀ j, ∑ a, ν j a = 1)
    (isKey : J → Prop) (pU pK : ℚ) (hU : 0 ≤ pU) (hK : 0 ≤ pK)
    (atomU : ∀ j, ¬ isKey j → ∀ a, ν j a ≤ pU) (atomK : ∀ j, isKey j → ∀ a, ν j a ≤ pK)
    (Nu k Q F : Nat)
    (cardU : ∀ x u, ((actual x u).filter (fun j => ¬ isKey j)).card ≤ Nu)
    (cardK : ∀ x u, ((actual x u).filter (fun j => isKey j)).card ≤ k)
    (winLen : ∀ j i, (windows j i).length ≤ F)
    (suffixLen : ∀ x u, (eval
      (AspisRR.Round139.programmed (canonicalDetO39 S (wholeReads48 x0))
        (AspisRR.Round147.run S (H x) (ti x u) (p (ci x u))).2 (H x))
      (post x (AspisRR.Round147.run S (H x) (ti x u) (p (ci x u))).2)).1.length ≤ Q) :
    mean (fun x => ∑ u, (if ¬AspisRR.Round146.Alias S (H x) (ti x u) (p (ci x u)) ∧
        AspisRR.Round147.Hit S (canonicalDetO39 S (wholeReads48 x0)) (H x)
          (AspisRR.Round147.run S (H x) (ti x u) (p (ci x u)))
          (post x (AspisRR.Round147.run S (H x) (ti x u) (p (ci x u))).2)
      then pw ν u else 0)) ≤
      ((156044361 : Nat) : ℚ) * (((Q * F : Nat) : ℚ) * ((Nu : ℚ) * pU + (k : ℚ) * pK)) := by
  have hd : 0 ≤ ((Q * F : Nat) : ℚ) * ((Nu : ℚ) * pU + (k : ℚ) * pK) :=
    mul_nonneg (Nat.cast_nonneg _) (add_nonneg (mul_nonneg (Nat.cast_nonneg _) hU)
      (mul_nonneg (Nat.cast_nonneg _) hK))
  refine hit_charge55 g 156044361 (fun x => classes_guarded39 s (g x)) actual ext stable agree
    coins slots ci ti split S H p ao (wholeReads48 x0) post windows (fun _ => Q * F)
    (cover49 isForest S (wholeReads48 x0) _ actual windows nf fr) ?_ ν hν0 hν
    (fun j => if isKey j then pK else pU)
    (fun j => by
      by_cases h : isKey j
      · rw [if_pos h]; exact hK
      · rw [if_neg h]; exact hU)
    (fun j a => by
      by_cases h : isKey j
      · rw [if_pos h]; exact atomK j h a
      · rw [if_neg h]; exact atomU j h a)
    _ hd (fun x u => inventory_two55 isKey (actual x u) Nu k (Q * F) pU pK hU hK (cardU x u) (cardK x u))
  intro x u j
  exact (flatMap_le_length48 _ _ F (fun r => winLen j r.1)).trans
    (Nat.mul_le_mul_right F (suffixLen x u))

end PTOP.AspisPrivacyCertificate55bP

#print axioms PTOP.AspisPrivacyCertificate55bP.fresh_hit_bound_w55
#print axioms PTOP.AspisPrivacyCertificate55bP.hit_charge55
#print axioms PTOP.AspisPrivacyCertificate55bP.inventory_two55
#print axioms PTOP.AspisPrivacyCertificate55bP.hit_bound_guarded55
