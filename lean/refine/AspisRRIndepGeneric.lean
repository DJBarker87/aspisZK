import AspisRRRealAssemble
import AspisRRBlitzAll6OwnProof

/-! Generic public-face independence for `witnessAdversaryC` and `ownWitnessAdversary`,
plus `WitnessGameAnyX` congruence and zero advantage of `ownWitnessAdversary` when
`E.ownProve` is trivial.

FINDING (Target 1): in the `.prove x w next` branch, both `qrunJ`
(`AspisRRRealSimSplit.lean:482`) and `qrunOwn` (`AspisRRBlitzAll6OwnProof.lean:65`)
read `RP.base.relation` (and `RP.base.relationDecidable`) to guard `E.ownProve`.
Neither reads any secret-carrying field (`witnessFor`, `witnessFromFamily`, `fixedFamily`,
`sampler`, `code`, `publicOf`, `exposed`, `cost`, `charges`). Moreover, when
`∀ c x w sd, E.ownProve c x w sd = .done none` (as in `AspisRREnv.modelEnv`),
even `RP.base.relation` drops out completely (`ite_self`). -/

set_option autoImplicit false
noncomputable section

namespace AspisRR.Indep

open HonestCall HonestCall.Rev2
open AspisRR.RealStatement AspisRR.RealWitnessGame AspisRR.RealDeliveredB
open AspisRR.RealSimSplit AspisRR.RealAssemble AspisRR.BlitzAll6

section Generic

variable {Secrets Public Witness Request Publication Q A Ctx Store SimStore Seed Sample SimSample
  Statement Nullifier W' : Type}

/-- The exact public-face fields of a `ProgProvider` read by `qrunJ`, `candidatesG`,
and `qrunOwn` (excluding `relation`, which enters only the `.prove` branch when
`E.ownProve` is non-trivial). -/
structure SamePublicFace
    (RP RP' : ProgProvider Secrets Public Witness Request Publication Q A Ctx Store SimStore Seed Sample SimSample) :
    Prop where
  allowed_iff : ∀ c r, RP.base.allowed c r ↔ RP'.base.allowed c r
  publicationStatement_eq : RP.base.publicationStatement = RP'.base.publicationStatement
  initial_eq : RP.base.initial = RP'.base.initial
  simInitial_eq : RP.base.simInitial = RP'.base.simInitial
  observeRead_eq : RP.base.observeRead = RP'.base.observeRead
  simObserveRead_eq : RP.base.simObserveRead = RP'.base.simObserveRead
  simulateP_eq : RP.simulateP = RP'.simulateP

theorem decide_eq_of_iff {P Q : Prop} (d1 : Decidable P) (d2 : Decidable Q) (h : P ↔ Q) :
    @decide P d1 = @decide Q d2 := by
  cases d1 <;> cases d2 <;> simp_all

theorem external_eq_of_observe
    (P P' : Provider Secrets Public Witness Request Publication Q A Ctx Store SimStore Seed Sample SimSample)
    (hobs : P.observeRead = P'.observeRead)
    (hsobs : P.simObserveRead = P'.simObserveRead)
    {R : Type} (origin : Origin) (p : Program Q A R) (st : Store) (ss : SimStore) :
    external P origin p st ss = external P' origin p st ss := by
  induction p generalizing st ss with
  | done r => rfl
  | ask q next ih =>
    simp only [external, hobs, hsobs, ih]

theorem simPhaseCall_eq_of_simulateP
    (RP RP' : ProgProvider Secrets Public Witness Request Publication Q A Ctx Store SimStore Seed Sample SimSample)
    (hsim : RP.simulateP = RP'.simulateP)
    (i : Nat) (c : Ctx) (r : Request) (x : Public) (ss : SimStore) (sc cc : Seed) :
    simPhaseCall RP i c r x ss sc cc = simPhaseCall RP' i c r x ss sc cc := by
  unfold simPhaseCall
  rw [hsim]

theorem ownBook_eq_of_pubStmt
    (P P' : Provider Secrets Public Witness Request Publication Q A Ctx Store SimStore Seed Sample SimSample)
    (V : PublicParser Public Statement Nullifier)
    (hstmt : P.publicationStatement = P'.publicationStatement)
    (log : RunLog (Public := Public) (Request := Request) (Publication := Publication) (Q := Q) (A := A) (Ctx := Ctx)) :
    ownBook P V log = ownBook P' V log := by
  unfold ownBook
  rw [hstmt]

theorem candidatesG_eq_of_pubStmt
    (P P' : Provider Secrets Public Witness Request Publication Q A Ctx Store SimStore Seed Sample SimSample)
    (V : PublicParser Public Statement Nullifier)
    (hstmt : P.publicationStatement = P'.publicationStatement)
    (extract : Extractor (Witness := W') (Publication := Publication) (Q := Q) (A := A))
    (log : List (Entry Public Request Publication Q A Ctx)) (tbl : Nat → List (Q × A)) :
    candidatesG P V extract log tbl = candidatesG P' V extract log tbl := by
  unfold candidatesG
  congr 1
  funext pos
  cases h : log[pos]? with
  | none =>
    simp only [h]
  | some e =>
    cases e with
    | read _ _ _ =>
      simp only [h]
    | event ev =>
      cases ev with
      | submitted _ pub _ =>
        simp only [h]
        have hiff :
            (∀ s, V.parse (P.publicationStatement pub) = some s → s ∉ ownBook P V (log.take pos)) ↔
            (∀ s, V.parse (P'.publicationStatement pub) = some s → s ∉ ownBook P' V (log.take pos)) := by
          rw [hstmt, ownBook_eq_of_pubStmt P P' V hstmt]
        by_cases hc : ∀ s, V.parse (P'.publicationStatement pub) = some s → s ∉ ownBook P' V (log.take pos)
        · rw [if_pos (hiff.mpr hc), if_pos hc, hstmt]
        · rw [if_neg (fun h1 => hc (hiff.mp h1)), if_neg hc]
      | _ =>
        simp only [h]

theorem qrunJ_eq_of_samePublicFace [DecidableEq Q]
    (RP RP' : ProgProvider Secrets Public Witness Request Publication Q A Ctx Store SimStore Seed Sample SimSample)
    (E : Environment Public Witness Publication Q A Ctx Seed)
    (h : SamePublicFace RP RP')
    (hrel_or_own : (∀ x w, RP.base.relation x w ↔ RP'.base.relation x w) ∨
      (∀ c x w sd, E.ownProve c x w sd = .done none))
    (v : WView Q A Seed) (x0 : Public)
    (C : Campaign Public Witness Request Publication Q A Ctx) :
    ∀ (c : Ctx) (st : Store) (ss : SimStore) (i j o : Nat) (s : OracleState Q A),
      qrunJ RP E v x0 C c st ss i j o s = qrunJ RP' E v x0 C c st ss i j o s := by
  induction C with
  | stop b =>
    intro c st ss i j o s
    rfl
  | ask q next ih =>
    intro c st ss i j o s
    simp only [qrunJ, h.observeRead_eq, h.simObserveRead_eq, ih]
  | call r deliver next ih =>
    intro c st ss i j o s
    have hd := decide_eq_of_iff (RP.base.allowedDecidable c r) (RP'.base.allowedDecidable c r)
      (h.allowed_iff c r)
    have hsp : ∀ x, simPhaseCall RP i c r x ss (v.simSamplerCoins i) (v.simCodeCoins i) =
        simPhaseCall RP' i c r x ss (v.simSamplerCoins i) (v.simCodeCoins i) :=
      fun x => simPhaseCall_eq_of_simulateP RP RP' h.simulateP_eq i c r x ss _ _
    unfold qrunJ
    rw [hd]
    split
    · congr 1
      funext ans
      simp only [hsp, ih]
    · simp only [ih]
  | prove x w next ih =>
    intro c st ss i j o s
    have hprog :
        (if @decide (RP.base.relation x w) (RP.base.relationDecidable x w)
          then E.ownProve c x w (v.ownCoins o) else .done none) =
        (if @decide (RP'.base.relation x w) (RP'.base.relationDecidable x w)
          then E.ownProve c x w (v.ownCoins o) else .done none) := by
      rcases hrel_or_own with hrel | hown
      · rw [decide_eq_of_iff (RP.base.relationDecidable x w) (RP'.base.relationDecidable x w) (hrel x w)]
      · simp only [hown, ite_self]
    have hext :
        external RP.base (.ownProver o)
          (if @decide (RP.base.relation x w) (RP.base.relationDecidable x w)
            then E.ownProve c x w (v.ownCoins o) else .done none) st ss =
        external RP'.base (.ownProver o)
          (if @decide (RP'.base.relation x w) (RP'.base.relationDecidable x w)
            then E.ownProve c x w (v.ownCoins o) else .done none) st ss := by
      rw [hprog]
      exact external_eq_of_observe RP.base RP'.base h.observeRead_eq h.simObserveRead_eq _ _ st ss
    unfold qrunJ
    simp only [hext, ih]
  | submit code next ih =>
    intro c st ss i j o s
    have hext1 := external_eq_of_observe RP.base RP'.base h.observeRead_eq h.simObserveRead_eq
      .requester code st ss
    unfold qrunJ
    simp only [hext1]
    have hext2 := external_eq_of_observe RP.base RP'.base h.observeRead_eq h.simObserveRead_eq
      (.verifier j)
      (E.verify ((embed (external RP'.base .requester code st ss)).runFrom v.oracle s).result.1)
      ((embed (external RP'.base .requester code st ss)).runFrom v.oracle s).result.2.1
      ((embed (external RP'.base .requester code st ss)).runFrom v.oracle s).result.2.2
    simp only [hext2, ih]
  | advance proposed next ih =>
    intro c st ss i j o s
    simp only [qrunJ, ih]

theorem witnessAdversaryC_eq_of_samePublicFace [DecidableEq Q]
    (RP RP' : ProgProvider Secrets Public Witness Request Publication Q A Ctx Store SimStore Seed Sample SimSample)
    (E : Environment Public Witness Publication Q A Ctx Seed)
    (V : PublicParser Public Statement Nullifier) (ctx : Ctx) (x0 : Public)
    (C : Campaign Public Witness Request Publication Q A Ctx)
    (extract : Extractor (Witness := W') (Publication := Publication) (Q := Q) (A := A))
    (h : SamePublicFace RP RP')
    (hrel_or_own : (∀ x w, RP.base.relation x w ↔ RP'.base.relation x w) ∨
      (∀ c x w sd, E.ownProve c x w sd = .done none)) :
    witnessAdversaryC RP E V ctx x0 C extract =
      witnessAdversaryC RP' E V ctx x0 C extract := by
  funext v
  unfold witnessAdversaryC
  rw [h.initial_eq, h.simInitial_eq,
    qrunJ_eq_of_samePublicFace RP RP' E h hrel_or_own v x0 C ctx RP'.base.initial RP'.base.simInitial 0 0 0 OracleState.empty]
  congr 1
  funext z
  rw [candidatesG_eq_of_pubStmt RP.base RP'.base V h.publicationStatement_eq]

theorem qrunOwn_eq_of_samePublicFace [DecidableEq Q]
    (RP RP' : ProgProvider Secrets Public Witness Request Publication Q A Ctx Store SimStore Seed Sample SimSample)
    (E : Environment Public Witness Publication Q A Ctx Seed)
    (h : SamePublicFace RP RP')
    (hrel_or_own : (∀ x w, RP.base.relation x w ↔ RP'.base.relation x w) ∨
      (∀ c x w sd, E.ownProve c x w sd = .done none))
    (v : WView Q A Seed) (x0 : Public)
    (C : Campaign Public Witness Request Publication Q A Ctx) :
    ∀ (c : Ctx) (st : Store) (ss : SimStore) (i j o : Nat) (s : OracleState Q A),
      qrunOwn RP E v x0 C c st ss i j o s = qrunOwn RP' E v x0 C c st ss i j o s := by
  induction C with
  | stop b =>
    intro c st ss i j o s
    rfl
  | ask q next ih =>
    intro c st ss i j o s
    simp only [qrunOwn, h.observeRead_eq, h.simObserveRead_eq, ih]
  | call r deliver next ih =>
    intro c st ss i j o s
    have hd := decide_eq_of_iff (RP.base.allowedDecidable c r) (RP'.base.allowedDecidable c r)
      (h.allowed_iff c r)
    have hsp : ∀ x, simPhaseCall RP i c r x ss (v.simSamplerCoins i) (v.simCodeCoins i) =
        simPhaseCall RP' i c r x ss (v.simSamplerCoins i) (v.simCodeCoins i) :=
      fun x => simPhaseCall_eq_of_simulateP RP RP' h.simulateP_eq i c r x ss _ _
    unfold qrunOwn
    rw [hd]
    split
    · congr 1
      funext ans
      simp only [hsp, ih]
    · simp only [ih]
  | prove x w next ih =>
    intro c st ss i j o s
    have hprog :
        (if @decide (RP.base.relation x w) (RP.base.relationDecidable x w)
          then E.ownProve c x w (v.ownCoins o) else .done none) =
        (if @decide (RP'.base.relation x w) (RP'.base.relationDecidable x w)
          then E.ownProve c x w (v.ownCoins o) else .done none) := by
      rcases hrel_or_own with hrel | hown
      · rw [decide_eq_of_iff (RP.base.relationDecidable x w) (RP'.base.relationDecidable x w) (hrel x w)]
      · simp only [hown, ite_self]
    have hext :
        external RP.base (.ownProver o)
          (if @decide (RP.base.relation x w) (RP.base.relationDecidable x w)
            then E.ownProve c x w (v.ownCoins o) else .done none) st ss =
        external RP'.base (.ownProver o)
          (if @decide (RP'.base.relation x w) (RP'.base.relationDecidable x w)
            then E.ownProve c x w (v.ownCoins o) else .done none) st ss := by
      rw [hprog]
      exact external_eq_of_observe RP.base RP'.base h.observeRead_eq h.simObserveRead_eq _ _ st ss
    unfold qrunOwn
    simp only [hext, ih]
  | submit code next ih =>
    intro c st ss i j o s
    have hext1 := external_eq_of_observe RP.base RP'.base h.observeRead_eq h.simObserveRead_eq
      .requester code st ss
    unfold qrunOwn
    simp only [hext1]
    have hext2 := external_eq_of_observe RP.base RP'.base h.observeRead_eq h.simObserveRead_eq
      (.verifier j)
      (E.verify ((embed (external RP'.base .requester code st ss)).runFrom v.oracle s).result.1)
      ((embed (external RP'.base .requester code st ss)).runFrom v.oracle s).result.2.1
      ((embed (external RP'.base .requester code st ss)).runFrom v.oracle s).result.2.2
    simp only [hext2, ih]
  | advance proposed next ih =>
    intro c st ss i j o s
    simp only [qrunOwn, ih]

theorem ownWitnessAdversary_eq_of_samePublicFace [DecidableEq Q]
    (RP RP' : ProgProvider Secrets Public Witness Request Publication Q A Ctx Store SimStore Seed Sample SimSample)
    (E : Environment Public Witness Publication Q A Ctx Seed)
    (ctx : Ctx) (x0 : Public)
    (C : Campaign Public Witness Request Publication Q A Ctx)
    (h : SamePublicFace RP RP')
    (hrel_or_own : (∀ x w, RP.base.relation x w ↔ RP'.base.relation x w) ∨
      (∀ c x w sd, E.ownProve c x w sd = .done none)) :
    ownWitnessAdversary RP E ctx x0 C =
      ownWitnessAdversary RP' E ctx x0 C := by
  funext v
  unfold ownWitnessAdversary
  rw [h.initial_eq, h.simInitial_eq,
    qrunOwn_eq_of_samePublicFace RP RP' E h hrel_or_own v x0 C ctx RP'.base.initial RP'.base.simInitial 0 0 0 OracleState.empty]

/-- Generic `pubOracle` congruence. -/
theorem pubOracle_eq_of_allowed_publicOf
    (P P' : Provider Secrets Public Witness Request Publication Q A Ctx Store SimStore Seed Sample SimSample)
    (f : Secrets)
    (hallow : ∀ c r, P.allowed c r ↔ P'.allowed c r)
    (hpub : ∀ c r, P.publicOf f c r = P'.publicOf f c r) :
    pubOracle P f = pubOracle P' f := by
  funext c r
  unfold pubOracle
  rw [decide_eq_of_iff (P.allowedDecidable c r) (P'.allowedDecidable c r) (hallow c r), hpub c r]

/-- Generic `WitnessGameAnyX` congruence when `pubOracle`, `Rel`, and the adversary agree. -/
theorem witnessGameAnyX_iff_of_eq
    (P P' : Provider Secrets Public Witness Request Publication Q A Ctx Store SimStore Seed Sample SimSample)
    (V : PublicParser Public Statement Nullifier)
    (Rel Rel' : Public → W' → Prop)
    (adv adv' : WAdversary Ctx Request Public W' Q A Seed)
    (d : Draw Secrets Q A Seed)
    (hpub : pubOracle P d.family = pubOracle P' d.family)
    (hrel : ∀ x w, Rel x w ↔ Rel' x w)
    (hadv : adv (wview d) = adv' (wview d)) :
    WitnessGameAnyX P V Rel adv d ↔ WitnessGameAnyX P' V Rel' adv' d := by
  unfold WitnessGameAnyX WitnessWinAnyX
  rw [hpub, hadv]
  simp only [hrel]

/-- When `E.ownProve` always returns `.done none`, `qrunOwn` always outputs the empty list. -/
theorem qrunOwn_fst_nil_of_noOwnProve [DecidableEq Q]
    (RP : ProgProvider Secrets Public Witness Request Publication Q A Ctx Store SimStore Seed Sample SimSample)
    (E : Environment Public Witness Publication Q A Ctx Seed)
    (hown : ∀ c x w sd, E.ownProve c x w sd = .done none)
    (O : Ctx → Request → Option Public) (v : WView Q A Seed) (x0 : Public)
    (C : Campaign Public Witness Request Publication Q A Ctx) :
    ∀ (c : Ctx) (st : Store) (ss : SimStore) (i j o : Nat) (s : OracleState Q A),
      (qeval O (qrunOwn RP E v x0 C c st ss i j o s)).1 = [] := by
  induction C with
  | stop _ =>
    intro c st ss i j o s
    rfl
  | ask q next ih =>
    intro c st ss i j o s
    exact ih _ c _ _ i j o _
  | call r deliver next ih =>
    intro c st ss i j o s
    unfold qrunOwn
    split
    · simp only [qeval]
      exact ih _ c _ _ (i + 1) j o _
    · exact ih _ c _ _ (i + 1) j o _
  | prove x w next ih =>
    intro c st ss i j o s
    unfold qrunOwn
    simp only [hown, ite_self, external, embed, PTrace.runFrom]
    rw [qeval_bind_done]
    exact ih _ c _ _ i j (o + 1) _
  | submit code next ih =>
    intro c st ss i j o s
    exact ih _ c _ _ i (j + 1) o _
  | advance proposed next ih =>
    intro c st ss i j o s
    exact ih (E.contextStep c proposed) st ss i j o s

/-- Any law assigns mass `0` to an impossible event. -/
theorem law_mass_zero_of_not {T : Type} (law : HonestCall.Law T) (event : T → Prop)
    (h : ∀ x, ¬ event x) : law.mass event = 0 := by
  unfold HonestCall.Law.mass
  have hzero : ∀ l : List (T × ℚ),
      (l.map fun z => @ite ℚ (event z.1) (Classical.propDecidable _) z.2 0).sum = 0 := by
    intro l
    induction l with
    | nil => rfl
    | cons a tl ih =>
      simp only [List.map_cons, List.sum_cons, if_neg (h a.1), zero_add, ih]
  exact hzero law.weights

/-- When `E.ownProve` is trivial (`.done none`), `ownWitnessAdversary` has advantage `0`. -/
theorem ownWitnessAdversary_advantage_zero_of_noOwnProve [DecidableEq Q]
    (RP : ProgProvider Secrets Public Witness Request Publication Q A Ctx Store SimStore Seed Sample SimSample)
    (E : Environment Public Witness Publication Q A Ctx Seed)
    (V : PublicParser Public Statement Nullifier)
    (Rel : Public → Witness → Prop)
    (law : HonestCall.Law (Draw Secrets Q A Seed))
    (ctx : Ctx) (x0 : Public)
    (C : Campaign Public Witness Request Publication Q A Ctx)
    (hown : ∀ c x w sd, E.ownProve c x w sd = .done none) :
    witnessAdvantageAnyX RP.base V Rel law (ownWitnessAdversary RP E ctx x0 C) = 0 := by
  unfold witnessAdvantageAnyX
  apply law_mass_zero_of_not
  intro d
  rintro ⟨x, w, s, hc, _⟩
  unfold ownWitnessAdversary at hc
  rw [qrunOwn_fst_nil_of_noOwnProve RP E hown] at hc
  cases hc

end Generic

#check @witnessAdversaryC_eq_of_samePublicFace
#check @ownWitnessAdversary_eq_of_samePublicFace
#check @witnessGameAnyX_iff_of_eq
#check @ownWitnessAdversary_advantage_zero_of_noOwnProve

#print axioms witnessAdversaryC_eq_of_samePublicFace
#print axioms ownWitnessAdversary_eq_of_samePublicFace
#print axioms witnessGameAnyX_iff_of_eq
#print axioms ownWitnessAdversary_advantage_zero_of_noOwnProve

end AspisRR.Indep
