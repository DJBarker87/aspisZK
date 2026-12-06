import AspisRRRealDelivered

/-! Redirect over delivered replies: generic extraction bound and external
relation (TASK 1 of RR-REAL-SPLIT-RECORD.md).

CORRECTION. `SimulatedExtractionBoundDelivered` (AspisRRRealDelivered.lean)
pins its right-hand side to `residualCharge b (extraReads b)`. That pin is
unsupported: round 340 bounds only the reused-root branch of the event, and
the fresh-root branch carries the campaign soundness term. This file replaces
the pin by an ARBITRARY `B : Budget → ℚ`. It is a correction, not a lowering of
the 100-bit target.

GENERALISATION. The extracted witness is checked against an arbitrary relation
`Rel : Public → W' → Prop` on an arbitrary witness type `W'`, independent of
the provider's `Witness` and `relation`. The provider's witness type stays only
where the game uses it: the campaign's own-prover service. The extractor input
is a position-indexed table `tbl : Nat → List (Q × A)`; today's statements use
`fullTable log n = oracleTable (log.take n)`.

No existing file is edited. No premise is discharged for any real provider. -/
set_option autoImplicit false
namespace AspisRR.RealDeliveredB
open HonestCall HonestCall.Rev2 AspisRR.RealStatement AspisRR.RealComposition AspisRR.RealWitnessGame
  AspisRR.RealDelivered

variable {Secrets Public Witness Request Publication Q A Ctx Store SimStore Seed Sample SimSample
  Statement Nullifier W' : Type}

/-! ## 1. Events with an external relation and a table parameter -/
section Events
variable (P : Provider Secrets Public Witness Request Publication Q A Ctx Store SimStore Seed Sample SimSample)
variable (V : PublicParser Public Statement Nullifier)
variable (Rel : Public → W' → Prop)

/-- Today's extractor input: the oracle table of the first `n` log entries. -/
def fullTable (log : List (Entry Public Request Publication Q A Ctx)) (n : Nat) : List (Q × A) :=
  oracleTable (log.take n)

/-- `FreshExtractionFailureDelivered` with an external relation and an
arbitrary position-indexed extractor input. -/
def FreshExtractionFailureG
    (extract : Extractor (Witness := W') (Publication := Publication) (Q := Q) (A := A))
    (log : List (Entry Public Request Publication Q A Ctx)) (tbl : Nat → List (Q × A)) : Prop :=
  ∃ pos j pub s,
    log[pos]? = some (.event (.submitted j pub true)) ∧
    V.parse (P.publicationStatement pub) = some s ∧
    s ∉ deliveredBook P V (visible log) ∧ s ∉ ownBook P V (log.take pos) ∧
    ¬ ∃ w, extract (tbl (pos+1)) pub = some w ∧ Rel (P.publicationStatement pub) w

open Classical in
/-- `candidates` with an external witness type and a table parameter. -/
noncomputable def candidatesG
    (extract : Extractor (Witness := W') (Publication := Publication) (Q := Q) (A := A))
    (log : List (Entry Public Request Publication Q A Ctx)) (tbl : Nat → List (Q × A)) :
    List (Public × W') :=
  (List.range log.length).filterMap fun pos =>
    match (log[pos]? : Option (Entry Public Request Publication Q A Ctx)) with
    | some (Entry.event (Event.submitted _ pub _)) =>
      if ∀ s, V.parse (P.publicationStatement pub) = some s → s ∉ ownBook P V (log.take pos) then
        (extract (tbl (pos+1)) pub).map fun w => (P.publicationStatement pub, w)
      else none
    | _ => none

theorem mem_candidatesG
    (extract : Extractor (Witness := W') (Publication := Publication) (Q := Q) (A := A))
    (log : List (Entry Public Request Publication Q A Ctx)) (tbl : Nat → List (Q × A)) (x : Public) (w : W') :
    (x, w) ∈ candidatesG P V extract log tbl ↔
      ∃ pos j pub ok, log[pos]? = some (Entry.event (Event.submitted j pub ok)) ∧
        (∀ s, V.parse (P.publicationStatement pub) = some s → s ∉ ownBook P V (log.take pos)) ∧
        extract (tbl (pos+1)) pub = some w ∧ x = P.publicationStatement pub := by
  unfold candidatesG
  simp only [List.mem_filterMap, List.mem_range]
  constructor
  · rintro ⟨pos, -, h⟩
    split at h
    next j pub ok hL =>
      split at h
      next hfresh =>
        cases hx : extract (tbl (pos+1)) pub with
        | none => rw [hx] at h; cases h
        | some w' =>
          rw [hx] at h
          change some (P.publicationStatement pub, w') = some (x, w) at h
          simp only [Option.some.injEq, Prod.mk.injEq] at h
          obtain ⟨rfl, rfl⟩ := h
          exact ⟨pos, j, pub, ok, hL, hfresh, hx, rfl⟩
      next => cases h
    next => cases h
  · rintro ⟨pos, j, pub, ok, hL, hfresh, hx, rfl⟩
    refine ⟨pos, (getElem?_eq_some_iff.mp hL).1, ?_⟩
    simp only [hL]
    rw [if_pos hfresh, hx]
    rfl

/-- Win with external relation and witness type; the freshness clause is
absent, as in `WitnessWinAny`. -/
def WitnessWinAnyX (handed : List Public) (cands : List (Public × W')) : Prop :=
  ∃ x w s, (x, w) ∈ cands ∧ V.parse x = some s ∧
    (∃ u ∈ handed.filterMap V.parse, shares V s u) ∧ Rel x w

def WitnessGameAnyX (adv : WAdversary Ctx Request Public W' Q A Seed) (d : Draw Secrets Q A Seed) : Prop :=
  WitnessWinAnyX V Rel (qeval (pubOracle P d.family) (adv (wview d))).2
    (qeval (pubOracle P d.family) (adv (wview d))).1

noncomputable def witnessAdvantageAnyX (law : Law (Draw Secrets Q A Seed))
    (adv : WAdversary Ctx Request Public W' Q A Seed) : ℚ :=
  law.mass (WitnessGameAnyX P V Rel adv)

theorem winAnyX_congr (handed : List Public) (c1 c2 : List (Public × W'))
    (h : ∀ x w, (x, w) ∈ c1 ↔ (x, w) ∈ c2) :
    WitnessWinAnyX V Rel handed c1 ↔ WitnessWinAnyX V Rel handed c2 := by
  unfold WitnessWinAnyX
  simp only [h]

/-- (i) The split on every log, for every table and every external relation. -/
theorem delivered_splitG
    (extract : Extractor (Witness := W') (Publication := Publication) (Q := Q) (A := A))
    (L : List (Entry Public Request Publication Q A Ctx)) (tbl : Nat → List (Q × A))
    (hal : DeliveredAligned P V L) :
    RedirectDelivered P V (visible L) →
      FreshExtractionFailureG P V Rel extract L tbl ∨
        WitnessWinAnyX V Rel (honestStatements L) (candidatesG P V extract L tbl) := by
  rintro ⟨k, pub, s, hk, hs, hf1, hf2, u, hu, hsh⟩
  obtain ⟨pos, x, hx, hvx, htake⟩ := filterMap_getElem?_inv visibleEntry L k _ hk
  obtain ⟨j, rfl⟩ := visibleEntry_verdict x pub true hvx
  have hown : s ∉ ownBook P V (L.take pos) := by
    rw [ownBook_eq_seen P V (L.take pos)]
    show s ∉ seenOwnBook P V ((L.take pos).filterMap visibleEntry)
    rw [htake]
    exact hf2
  by_cases hx' : ∃ w, extract (tbl (pos+1)) pub = some w ∧ Rel (P.publicationStatement pub) w
  · obtain ⟨w, hw, hr⟩ := hx'
    refine Or.inr ⟨P.publicationStatement pub, w, s,
      (mem_candidatesG P V extract L tbl _ _).mpr ⟨pos, j, pub, true, hx, ?_, hw, rfl⟩, hs,
      ⟨u, hal u hu, hsh⟩, hr⟩
    intro s' hs'
    rw [hs] at hs'
    cases hs'
    exact hown
  · exact Or.inl ⟨pos, j, pub, s, hx, hs, hf1, hown, hx'⟩

theorem mem_candidatesG_scrub (x0 : Public)
    (extract : Extractor (Witness := W') (Publication := Publication) (Q := Q) (A := A))
    (L : List (Entry Public Request Publication Q A Ctx)) (tbl : Nat → List (Q × A)) (x : Public) (w : W') :
    (x, w) ∈ candidatesG P V extract (L.map (scrub x0)) tbl ↔ (x, w) ∈ candidatesG P V extract L tbl := by
  rw [mem_candidatesG, mem_candidatesG]
  simp only [getElem?_scrub_submitted, take_map_comm, ownBook_scrub]

theorem fullTable_scrub (x0 : Public) (L : List (Entry Public Request Publication Q A Ctx)) :
    fullTable (L.map (scrub x0)) = fullTable L := by
  funext n
  simp only [fullTable, take_map_comm, oracleTable_scrub]

/-! ### Today's statements are the instance `W' := Witness`, `Rel := P.relation`, full table -/

theorem freshFailure_recovered
    (extract : Extractor (Witness := Witness) (Publication := Publication) (Q := Q) (A := A))
    (L : List (Entry Public Request Publication Q A Ctx)) :
    FreshExtractionFailureG P V P.relation extract L (fullTable L) ↔
      FreshExtractionFailureDelivered P V extract L := Iff.rfl

theorem candidates_recovered
    (extract : Extractor (Witness := Witness) (Publication := Publication) (Q := Q) (A := A))
    (L : List (Entry Public Request Publication Q A Ctx)) :
    candidatesG P V extract L (fullTable L) = candidates P V extract L := rfl

theorem winAny_recovered (handed : List Public) (cands : List (Public × Witness)) :
    WitnessWinAnyX V P.relation handed cands ↔ WitnessWinAny P V handed cands := Iff.rfl

theorem gameAny_recovered (adv : WAdversary Ctx Request Public Witness Q A Seed) (d : Draw Secrets Q A Seed) :
    WitnessGameAnyX P V P.relation adv d ↔ WitnessGameAny P V adv d := Iff.rfl

theorem advantage_recovered (law : Law (Draw Secrets Q A Seed))
    (adv : WAdversary Ctx Request Public Witness Q A Seed) :
    witnessAdvantageAnyX P V P.relation law adv = witnessAdvantageAny P V law adv := rfl

end Events

/-! ## 2. The reduction with an external relation (full table) -/
section Reduction
variable (RP : ProgProvider Secrets Public Witness Request Publication Q A Ctx Store SimStore Seed Sample SimSample)
variable [DecidableEq Q]
variable (E : Environment Public Witness Publication Q A Ctx Seed)
variable (V : PublicParser Public Statement Nullifier) (ctx : Ctx)
variable (Rel : Public → W' → Prop)

/-- `witnessAdversary` with an external witness type: the same fused
interpreter `qrun`, then table-only extraction on every submission. -/
noncomputable def witnessAdversaryX (x0 : Public) (C : Campaign Public Witness Request Publication Q A Ctx)
    (extract : Extractor (Witness := W') (Publication := Publication) (Q := Q) (A := A)) :
    WAdversary Ctx Request Public W' Q A Seed := fun v =>
  (qrun RP E v x0 C ctx RP.base.initial RP.base.simInitial 0 0 0 OracleState.empty).bind fun z =>
    .done (candidatesG RP.base V extract (entries z.journal) (fullTable (entries z.journal)))

theorem witnessAdversary_recovered (x0 : Public) (C : Campaign Public Witness Request Publication Q A Ctx)
    (extract : Extractor (Witness := Witness) (Publication := Publication) (Q := Q) (A := A)) :
    witnessAdversaryX RP E V ctx x0 C extract = witnessAdversary RP E V ctx x0 C extract := rfl

theorem winAnyX_reduction (d : Draw Secrets Q A Seed) (x0 : Public)
    (C : Campaign Public Witness Request Publication Q A Ctx)
    (extract : Extractor (Witness := W') (Publication := Publication) (Q := Q) (A := A)) :
    WitnessWinAnyX V Rel (honestStatements (simLog RP E ctx C d))
        (candidatesG RP.base V extract (simLog RP E ctx C d) (fullTable (simLog RP E ctx C d))) ↔
      WitnessGameAnyX RP.base V Rel (witnessAdversaryX RP E V ctx x0 C extract) d := by
  obtain ⟨h3, h4⟩ := simLog_factor RP E ctx d x0 C
  have hq : qeval (pubOracle RP.base d.family) (witnessAdversaryX RP E V ctx x0 C extract (wview d)) =
      (candidatesG RP.base V extract (entries (qeval (pubOracle RP.base d.family)
        (qrun RP E (wview d) x0 C ctx RP.base.initial RP.base.simInitial 0 0 0 OracleState.empty)).1.journal)
        (fullTable (entries (qeval (pubOracle RP.base d.family)
        (qrun RP E (wview d) x0 C ctx RP.base.initial RP.base.simInitial 0 0 0 OracleState.empty)).1.journal)),
       (qeval (pubOracle RP.base d.family)
        (qrun RP E (wview d) x0 C ctx RP.base.initial RP.base.simInitial 0 0 0 OracleState.empty)).2) :=
    qeval_bind_done _ _ _
  unfold WitnessGameAnyX
  rw [hq]
  dsimp only
  rw [h4]
  apply winAnyX_congr
  intro x w
  have e1 : fullTable (entries (qeval (pubOracle RP.base d.family)
      (qrun RP E (wview d) x0 C ctx RP.base.initial RP.base.simInitial 0 0 0 OracleState.empty)).1.journal) =
      fullTable (simLog RP E ctx C d) := by
    rw [← fullTable_scrub x0, h3, fullTable_scrub]
  rw [e1, ← mem_candidatesG_scrub RP.base V x0 extract (entries (qeval (pubOracle RP.base d.family)
      (qrun RP E (wview d) x0 C ctx RP.base.initial RP.base.simInitial 0 0 0 OracleState.empty)).1.journal),
    h3, mem_candidatesG_scrub]

/-! ## 3. The composition with an arbitrary bound -/
variable (law : Law (Draw Secrets Q A Seed))

/-- The core composition, for any per-draw extractor input `tblOf` and any
witness adversary `adv` related to the simulated candidates by `hred`. -/
theorem delivered_composition_core (b : Budget) (eps : PrivacyTerms) (B : Budget → ℚ)
    (extract : Extractor (Witness := W') (Publication := Publication) (Q := Q) (A := A))
    (C : Campaign Public Witness Request Publication Q A Ctx)
    (tblOf : Draw Secrets Q A Seed → Nat → List (Q × A))
    (adv : WAdversary Ctx Request Public W' Q A Seed)
    (hT : VisibleTransportPendingPrivacy RP E ctx law b eps)
    (hA : SimDeliveredAligned RP E V ctx law b)
    (hr : CampaignBudget RP.base E ctx law b .real C) (hs : PCampaignBudget RP E ctx law b .simulated C)
    (hred : ∀ d, WitnessWinAnyX V Rel (honestStatements (simLog RP E ctx C d))
        (candidatesG RP.base V extract (simLog RP E ctx C d) (tblOf d)) → WitnessGameAnyX RP.base V Rel adv d)
    (hX : law.mass (fun d => FreshExtractionFailureG RP.base V Rel extract (simLog RP E ctx C d) (tblOf d)) ≤ B b) :
    law.mass (fun d => RedirectDelivered RP.base V (visible (realLog RP E ctx C d))) ≤
      B b + eps.bound b + witnessAdvantageAnyX RP.base V Rel law adv := by
  have h1 := hT C hr hs (fun z => RedirectDelivered RP.base V z.2)
  have hd : law.mass (fun d => RedirectDelivered RP.base V (visible (realLog RP E ctx C d))) -
      law.mass (fun d => RedirectDelivered RP.base V (visible (simLog RP E ctx C d))) ≤ eps.bound b :=
    le_trans (le_max_left _ _) h1
  have hsplit : law.mass (fun d => RedirectDelivered RP.base V (visible (simLog RP E ctx C d))) ≤
      law.mass (fun d => FreshExtractionFailureG RP.base V Rel extract (simLog RP E ctx C d) (tblOf d)) +
      law.mass (WitnessGameAnyX RP.base V Rel adv) := by
    refine le_trans (mass_mono_support law _
      (fun d => FreshExtractionFailureG RP.base V Rel extract (simLog RP E ctx C d) (tblOf d) ∨
        WitnessGameAnyX RP.base V Rel adv d) ?_)
      (mass_or_le law _ _)
    intro d hd hR
    rcases delivered_splitG RP.base V Rel extract (simLog RP E ctx C d) (tblOf d) (hA C hr hs d hd) hR with h | h
    · exact Or.inl h
    · exact Or.inr (hred d h)
  unfold witnessAdvantageAnyX
  linarith

/-- (a) The soundness-lane premise with an arbitrary bound `B` and an external
relation. Replaces the unsupported `residualCharge` pin. -/
noncomputable def SimulatedExtractionBoundB (b : Budget) (B : Budget → ℚ)
    (extract : Extractor (Witness := W') (Publication := Publication) (Q := Q) (A := A)) : Prop :=
  ∀ C, CampaignBudget RP.base E ctx law b .real C → PCampaignBudget RP E ctx law b .simulated C →
    law.mass (fun d => FreshExtractionFailureG RP.base V Rel extract (simLog RP E ctx C d)
      (fullTable (simLog RP E ctx C d))) ≤ B b

noncomputable def RRDeliveredTargetB (b : Budget) (eps : PrivacyTerms) (B : Budget → ℚ)
    (extract : Extractor (Witness := W') (Publication := Publication) (Q := Q) (A := A)) (x0 : Public) : Prop :=
  ∀ C, CampaignBudget RP.base E ctx law b .real C → PCampaignBudget RP E ctx law b .simulated C →
    law.mass (fun d => RedirectDelivered RP.base V (visible (realLog RP E ctx C d))) ≤
      B b + eps.bound b + witnessAdvantageAnyX RP.base V Rel law (witnessAdversaryX RP E V ctx x0 C extract)

/-- (a) The composition with an arbitrary bound and an external relation. -/
theorem rr_delivered_composition_B (b : Budget) (eps : PrivacyTerms) (B : Budget → ℚ)
    (extract : Extractor (Witness := W') (Publication := Publication) (Q := Q) (A := A)) (x0 : Public)
    (hT : VisibleTransportPendingPrivacy RP E ctx law b eps)
    (hX : SimulatedExtractionBoundB RP E V ctx Rel law b B extract)
    (hA : SimDeliveredAligned RP E V ctx law b) :
    RRDeliveredTargetB RP E V ctx Rel law b eps B extract x0 := by
  intro C hr hs
  exact delivered_composition_core RP E V ctx Rel law b eps B extract C
    (fun d => fullTable (simLog RP E ctx C d)) (witnessAdversaryX RP E V ctx x0 C extract) hT hA hr hs
    (fun d h => (winAnyX_reduction RP E V ctx Rel d x0 C extract).mp h) (hX C hr hs)

/-- Sanity: today's premise is the instance `Rel := relation`, `B := residualCharge`. -/
theorem simulatedBound_recovered (b : Budget) (extraReads : Budget → Nat)
    (extract : Extractor (Witness := Witness) (Publication := Publication) (Q := Q) (A := A)) :
    SimulatedExtractionBoundB RP E V ctx RP.base.relation law b (fun b => residualCharge b (extraReads b)) extract ↔
      SimulatedExtractionBoundDelivered RP E V ctx law b extraReads extract := Iff.rfl

theorem target_recovered (b : Budget) (eps : PrivacyTerms) (extraReads : Budget → Nat)
    (extract : Extractor (Witness := Witness) (Publication := Publication) (Q := Q) (A := A)) (x0 : Public) :
    RRDeliveredTargetB RP E V ctx RP.base.relation law b eps (fun b => residualCharge b (extraReads b)) extract x0 ↔
      RRDeliveredTarget RP E V ctx law b eps extraReads extract x0 := Iff.rfl

/-- Today's composition, re-derived from the general one. -/
theorem rr_delivered_composition_via_B (b : Budget) (eps : PrivacyTerms) (extraReads : Budget → Nat)
    (extract : Extractor (Witness := Witness) (Publication := Publication) (Q := Q) (A := A)) (x0 : Public)
    (hT : VisibleTransportPendingPrivacy RP E ctx law b eps)
    (hX : SimulatedExtractionBoundDelivered RP E V ctx law b extraReads extract)
    (hA : SimDeliveredAligned RP E V ctx law b) :
    RRDeliveredTarget RP E V ctx law b eps extraReads extract x0 :=
  (target_recovered RP E V ctx law b eps extraReads extract x0).mp
    (rr_delivered_composition_B RP E V ctx RP.base.relation law b eps _ extract x0 hT
      ((simulatedBound_recovered RP E V ctx law b extraReads extract).mpr hX) hA)

end Reduction

#check @delivered_splitG
#check @winAnyX_reduction
#check @delivered_composition_core
#check @rr_delivered_composition_B
#check @rr_delivered_composition_via_B
#check @freshFailure_recovered
#check @candidates_recovered
#check @witnessAdversary_recovered
#check @simulatedBound_recovered
#check @target_recovered
#print axioms delivered_splitG
#print axioms winAnyX_reduction
#print axioms delivered_composition_core
#print axioms rr_delivered_composition_B
#print axioms rr_delivered_composition_via_B
#print axioms candidates_recovered
#print axioms witnessAdversary_recovered
end AspisRR.RealDeliveredB
