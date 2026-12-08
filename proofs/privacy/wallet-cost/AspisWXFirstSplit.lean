import AspisRRIndepGeneric

/-! One-extraction redirect split at the FIRST honest-contact position:
1. `IsContactPos`, `firstContactPos`, `candidatesFirst` (evaluates at the end of the run,
   calls `extract` at most once, `candidatesFirst_length_le_one`).
2. Scrub invariance (`isContactPos_scrub`, `firstContactPos_scrub`, `candidatesFirst_scrub`):
   `scrub x0` only overwrites `.request` and refused `.checked` statements, leaving
   `.submitted`, `visible`, `deliveredBook`, `ownBook`, and `honestBook` invariant.
3. `honest_contact_splitFirst`: replaces `honest_contact_splitG` with `candidatesFirst`
   while preserving the exact same `FreshExtractionFailureG` event.
4. `witnessAdversaryFirst`, `winAnyFirst_reduction`, and `witnessAdversaryFirst_eq_of_samePublicFace`. -/

set_option autoImplicit false
noncomputable section

namespace AspisWX

open HonestCall HonestCall.Rev2
open AspisRR.RealStatement AspisRR.RealComposition AspisRR.RealWitnessGame
open AspisRR.RealDelivered AspisRR.RealDeliveredB AspisRR.RealSimSplit
open AspisRR.RealAssemble AspisRR.BlitzEvent AspisRR.Indep

section FirstSplit

variable {Secrets Public Witness Request Publication Q A Ctx Store SimStore Seed Sample SimSample
  Statement Nullifier W' : Type}
variable (P : Provider Secrets Public Witness Request Publication Q A Ctx Store SimStore Seed Sample SimSample)
variable (V : PublicParser Public Statement Nullifier)

/-- Position `pos` in `L` is an accepted, parsed, delivered-fresh, own-fresh submission
whose statement contacts the honest book. -/
def IsContactPos
    (L : List (Entry Public Request Publication Q A Ctx)) (pos : Nat) : Prop :=
  ∃ j pub s,
    L[pos]? = some (.event (.submitted j pub true)) ∧
    V.parse (P.publicationStatement pub) = some s ∧
    s ∉ deliveredBook P V (visible L) ∧
    s ∉ ownBook P V (L.take pos) ∧
    ∃ u ∈ honestBook V L, shares V s u

open Classical in
/-- The first position in `L` satisfying `IsContactPos`, evaluated at the end of the run. -/
noncomputable def firstContactPos
    (L : List (Entry Public Request Publication Q A Ctx)) : Option Nat :=
  (List.range L.length).find? fun pos => decide (IsContactPos P V L pos)

open Classical in
/-- Candidate list calling `extract` at most ONCE, at `firstContactPos P V L`. -/
noncomputable def candidatesFirst
    (extract : Extractor (Witness := W') (Publication := Publication) (Q := Q) (A := A))
    (L : List (Entry Public Request Publication Q A Ctx)) (tbl : Nat → List (Q × A)) :
    List (Public × W') :=
  match firstContactPos P V L with
  | none => []
  | some pos =>
    match (L[pos]? : Option (Entry Public Request Publication Q A Ctx)) with
    | some (Entry.event (Event.submitted _ pub true)) =>
      match extract (tbl (pos + 1)) pub with
      | some w => [(P.publicationStatement pub, w)]
      | none => []
    | _ => []

theorem candidatesFirst_length_le_one
    (extract : Extractor (Witness := W') (Publication := Publication) (Q := Q) (A := A))
    (L : List (Entry Public Request Publication Q A Ctx)) (tbl : Nat → List (Q × A)) :
    (candidatesFirst P V extract L tbl).length ≤ 1 := by
  unfold candidatesFirst
  split
  · simp
  · split
    · split <;> simp
    · simp

theorem firstContactPos_spec
    (L : List (Entry Public Request Publication Q A Ctx)) (pos : Nat)
    (h : firstContactPos P V L = some pos) :
    IsContactPos P V L pos := by
  classical
  have hs := List.find?_some h
  exact of_decide_eq_true hs

theorem firstContactPos_some_of_exists
    (L : List (Entry Public Request Publication Q A Ctx)) (pos : Nat)
    (hpos : IsContactPos P V L pos) :
    ∃ pos0, firstContactPos P V L = some pos0 ∧ IsContactPos P V L pos0 := by
  classical
  have ⟨j, pub, s, hx, _⟩ := hpos
  have hlt : pos < L.length := (getElem?_eq_some_iff.mp hx).1
  cases hfp : firstContactPos P V L with
  | none =>
    have hnone := List.find?_eq_none.mp hfp pos (List.mem_range.mpr hlt)
    exact absurd (decide_eq_true hpos) hnone
  | some pos0 =>
    exact ⟨pos0, rfl, firstContactPos_spec P V L pos0 hfp⟩

/-! ## Scrub invariance -/

theorem honestBook_scrub (x0 : Public)
    (L : List (Entry Public Request Publication Q A Ctx)) :
    honestBook V (L.map (scrub x0)) = honestBook V L := by
  unfold honestBook
  rw [hs_scrub]

theorem isContactPos_scrub (x0 : Public)
    (L : List (Entry Public Request Publication Q A Ctx)) (pos : Nat) :
    IsContactPos P V (L.map (scrub x0)) pos ↔ IsContactPos P V L pos := by
  unfold IsContactPos
  simp only [getElem?_scrub_submitted, visible_scrub, take_map_comm, ownBook_scrub,
    honestBook_scrub]

theorem firstContactPos_scrub (x0 : Public)
    (L : List (Entry Public Request Publication Q A Ctx)) :
    firstContactPos P V (L.map (scrub x0)) = firstContactPos P V L := by
  classical
  unfold firstContactPos
  rw [List.length_map]
  congr 1
  funext pos
  exact decide_eq_of_iff _ _ (isContactPos_scrub P V x0 L pos)

theorem candidatesFirst_scrub (x0 : Public)
    (extract : Extractor (Witness := W') (Publication := Publication) (Q := Q) (A := A))
    (L : List (Entry Public Request Publication Q A Ctx)) (tbl : Nat → List (Q × A)) :
    candidatesFirst P V extract (L.map (scrub x0)) tbl = candidatesFirst P V extract L tbl := by
  unfold candidatesFirst
  rw [firstContactPos_scrub]
  cases hfp : firstContactPos P V L with
  | none => rfl
  | some pos =>
    obtain ⟨j, pub, _, hx, _⟩ := firstContactPos_spec P V L pos hfp
    have hx' : (L.map (scrub x0))[pos]? = some (.event (.submitted j pub true)) :=
      (getElem?_scrub_submitted x0 L pos j pub true).mpr hx
    simp only [hx, hx']

/-! ## Public-statement congruence (for `SamePublicFace`) -/

theorem deliveredBook_eq_of_pubStmt
    (P' : Provider Secrets Public Witness Request Publication Q A Ctx Store SimStore Seed Sample SimSample)
    (hstmt : P.publicationStatement = P'.publicationStatement)
    (vis : List (Seen Public Request Publication Q A Ctx)) :
    deliveredBook P V vis = deliveredBook P' V vis := by
  unfold deliveredBook
  rw [hstmt]

theorem isContactPos_eq_of_pubStmt
    (P' : Provider Secrets Public Witness Request Publication Q A Ctx Store SimStore Seed Sample SimSample)
    (hstmt : P.publicationStatement = P'.publicationStatement)
    (L : List (Entry Public Request Publication Q A Ctx)) (pos : Nat) :
    IsContactPos P V L pos ↔ IsContactPos P' V L pos := by
  unfold IsContactPos
  rw [hstmt, deliveredBook_eq_of_pubStmt P V P' hstmt, ownBook_eq_of_pubStmt P P' V hstmt]

theorem firstContactPos_eq_of_pubStmt
    (P' : Provider Secrets Public Witness Request Publication Q A Ctx Store SimStore Seed Sample SimSample)
    (hstmt : P.publicationStatement = P'.publicationStatement)
    (L : List (Entry Public Request Publication Q A Ctx)) :
    firstContactPos P V L = firstContactPos P' V L := by
  classical
  unfold firstContactPos
  congr 1
  funext pos
  exact decide_eq_of_iff _ _ (isContactPos_eq_of_pubStmt P V P' hstmt L pos)

theorem candidatesFirst_eq_of_pubStmt
    (P' : Provider Secrets Public Witness Request Publication Q A Ctx Store SimStore Seed Sample SimSample)
    (hstmt : P.publicationStatement = P'.publicationStatement)
    (extract : Extractor (Witness := W') (Publication := Publication) (Q := Q) (A := A))
    (L : List (Entry Public Request Publication Q A Ctx)) (tbl : Nat → List (Q × A)) :
    candidatesFirst P V extract L tbl = candidatesFirst P' V extract L tbl := by
  unfold candidatesFirst
  rw [firstContactPos_eq_of_pubStmt P V P' hstmt L, hstmt]

/-! ## First-position split -/

theorem honest_contact_splitFirst (Rel : Public → W' → Prop)
    (extract : Extractor (Witness := W') (Publication := Publication) (Q := Q) (A := A))
    (L : List (Entry Public Request Publication Q A Ctx)) (tbl : Nat → List (Q × A)) :
    RedirectHonestContact P V L → FreshExtractionFailureG P V Rel extract L tbl ∨
      WitnessWinAnyX V Rel (honestStatements L) (candidatesFirst P V extract L tbl) := by
  classical
  rintro ⟨k, pub, s, hk, hs, hf1, hf2, hc⟩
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
  by_cases he : ∃ w, extract (tbl (pos0 + 1)) pub0 = some w ∧ Rel (P.publicationStatement pub0) w
  · obtain ⟨w, hw, hr⟩ := he
    have hcand : candidatesFirst P V extract L tbl = [(P.publicationStatement pub0, w)] := by
      unfold candidatesFirst
      simp only [hfp, hx0, hw]
    refine Or.inr ⟨P.publicationStatement pub0, w, s0, ?_, hs0, hc0, hr⟩
    rw [hcand]
    exact List.mem_singleton_self _
  · exact Or.inl ⟨pos0, j0, pub0, s0, hx0, hs0, hf10, hown0, he⟩

end FirstSplit

/-! ## One-extraction witness adversary, reduction, and public-face independence -/

section Adversary

variable {Secrets Public Witness Request Publication Q A Ctx Store SimStore Seed Sample SimSample
  Statement Nullifier W' : Type}
variable (RP : ProgProvider Secrets Public Witness Request Publication Q A Ctx Store SimStore Seed Sample SimSample)
variable [DecidableEq Q]
variable (E : Environment Public Witness Publication Q A Ctx Seed)
variable (V : PublicParser Public Statement Nullifier) (ctx : Ctx) (Rel : Public → W' → Prop)

/-- One-extraction witness adversary: runs `qrunJ` once, then applies `candidatesFirst`
at the end of the run (calling `extract` at most once). -/
noncomputable def witnessAdversaryFirst (x0 : Public)
    (C : Campaign Public Witness Request Publication Q A Ctx)
    (extract : Extractor (Witness := W') (Publication := Publication) (Q := Q) (A := A)) :
    WAdversary Ctx Request Public W' Q A Seed := fun v =>
  (qrunJ RP E v x0 C ctx RP.base.initial RP.base.simInitial 0 0 0 OracleState.empty).bind fun z =>
    .done (candidatesFirst RP.base V extract (entries z.journal) (cTbl z.journal))

theorem winAnyFirst_reduction (d : Draw Secrets Q A Seed) (x0 : Public)
    (C : Campaign Public Witness Request Publication Q A Ctx)
    (extract : Extractor (Witness := W') (Publication := Publication) (Q := Q) (A := A)) :
    WitnessWinAnyX V Rel (honestStatements (simLog RP E ctx C d))
        (candidatesFirst RP.base V extract (simLog RP E ctx C d) (cTbl (simJournal RP E ctx C d))) ↔
      WitnessGameAnyX RP.base V Rel (witnessAdversaryFirst RP E V ctx x0 C extract) d := by
  obtain ⟨h3, h4⟩ := qrunJ_sim RP E d x0 C ctx RP.base.initial RP.base.simInitial 0 0 0 OracleState.empty
  have hq : qeval (pubOracle RP.base d.family) (witnessAdversaryFirst RP E V ctx x0 C extract (wview d)) =
      (candidatesFirst RP.base V extract (entries (qeval (pubOracle RP.base d.family)
        (qrunJ RP E (wview d) x0 C ctx RP.base.initial RP.base.simInitial 0 0 0 OracleState.empty)).1.journal)
        (cTbl (qeval (pubOracle RP.base d.family)
        (qrunJ RP E (wview d) x0 C ctx RP.base.initial RP.base.simInitial 0 0 0 OracleState.empty)).1.journal),
       (qeval (pubOracle RP.base d.family)
        (qrunJ RP E (wview d) x0 C ctx RP.base.initial RP.base.simInitial 0 0 0 OracleState.empty)).2) :=
    qeval_bind_done _ _ _
  unfold WitnessGameAnyX
  rw [hq]
  dsimp only
  rw [h4]
  have e1 : cTbl (qeval (pubOracle RP.base d.family)
      (qrunJ RP E (wview d) x0 C ctx RP.base.initial RP.base.simInitial 0 0 0 OracleState.empty)).1.journal =
      cTbl (simJournal RP E ctx C d) := by
    rw [← cTbl_scrubJ x0, h3, cTbl_scrubJ]
    all_goals rfl
  have e2 : (entries (qeval (pubOracle RP.base d.family)
      (qrunJ RP E (wview d) x0 C ctx RP.base.initial RP.base.simInitial 0 0 0 OracleState.empty)).1.journal).map
        (scrub x0) = (simLog RP E ctx C d).map (scrub x0) := by
    rw [← entries_scrubJ, h3, entries_scrubJ]
    all_goals rfl
  have ec : candidatesFirst RP.base V extract (entries (qeval (pubOracle RP.base d.family)
      (qrunJ RP E (wview d) x0 C ctx RP.base.initial RP.base.simInitial 0 0 0 OracleState.empty)).1.journal)
      (cTbl (qeval (pubOracle RP.base d.family)
      (qrunJ RP E (wview d) x0 C ctx RP.base.initial RP.base.simInitial 0 0 0 OracleState.empty)).1.journal) =
      candidatesFirst RP.base V extract (simLog RP E ctx C d) (cTbl (simJournal RP E ctx C d)) := by
    rw [e1, ← candidatesFirst_scrub RP.base V x0 extract, e2, candidatesFirst_scrub]
  rw [ec]
  exact Iff.rfl

theorem witnessAdversaryFirst_eq_of_samePublicFace
    (RP' : ProgProvider Secrets Public Witness Request Publication Q A Ctx Store SimStore Seed Sample SimSample)
    (x0 : Public)
    (C : Campaign Public Witness Request Publication Q A Ctx)
    (extract : Extractor (Witness := W') (Publication := Publication) (Q := Q) (A := A))
    (h : SamePublicFace RP RP')
    (hrel_or_own : (∀ x w, RP.base.relation x w ↔ RP'.base.relation x w) ∨
      (∀ c x w sd, E.ownProve c x w sd = .done none)) :
    witnessAdversaryFirst RP E V ctx x0 C extract =
      witnessAdversaryFirst RP' E V ctx x0 C extract := by
  funext v
  unfold witnessAdversaryFirst
  rw [h.initial_eq, h.simInitial_eq,
    qrunJ_eq_of_samePublicFace RP RP' E h hrel_or_own v x0 C ctx RP'.base.initial RP'.base.simInitial 0 0 0 OracleState.empty]
  congr 1
  funext z
  exact congrArg _ (candidatesFirst_eq_of_pubStmt RP.base V RP'.base h.publicationStatement_eq extract _ _)

end Adversary

#check @candidatesFirst_length_le_one
#check @candidatesFirst_scrub
#check @honest_contact_splitFirst
#check @winAnyFirst_reduction
#check @witnessAdversaryFirst_eq_of_samePublicFace
#print axioms candidatesFirst_length_le_one
#print axioms candidatesFirst_scrub
#print axioms honest_contact_splitFirst
#print axioms winAnyFirst_reduction
#print axioms witnessAdversaryFirst_eq_of_samePublicFace

end AspisWX
end
