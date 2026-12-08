import AspisWXFirstSplit
import AspisRRBlitzBoundaryMap

/-! Arbitrary dominating extractor interface (`Dominates`) and non-vacuity:
1. `Dominates toIn D X'`: if for SOME coins `c` the concrete `extPub toIn D c` returns a
   `RelS`-valid witness on `(t, pub)`, then `X' t pub` returns a `RelS`-valid witness.
2. Monotonicity of failure: `freshExtractionFailureG_of_dominates` and
   `freshFailureC_of_dominates` (failure of `X'` implies failure of `extPub toIn D c`
   for EVERY `c : Coins`).
3. Non-vacuity (a) — classical: `classicalExtractor` ("return some valid witness if one
   exists") satisfies `Dominates`.
4. Non-vacuity (b) — algorithmic list decoder: any deterministic list decoder `Ldec`
   whose output list contains `InitialResponses.Close w` (`ListDecoderComplete Ldec`),
   followed by the same lane merge (`jointCandidates`) and terminal scan
   (`LiteralComputedCandidateExtract.extract`), satisfies `Dominates`, has scan success
   monotone in the candidate list (`extractList_mono`), and preserves the unconditional
   cap of 100 (`extOfListDecoder_joint_length_le_100`, `extOfListDecoder_scanCount_le_100`)
   coming from `Close`/joint-agreement filtering rather than list order. -/

set_option autoImplicit false
noncomputable section

namespace AspisWX

open HonestCall HonestCall.Rev2
open AspisV8R19.DuplexFrames (Bytes)
open AspisV8R19.SourceDuplexStep (State)
open AspisR1.OraclePortStoredExperimentC4 (Input)
open AspisRR.RealStatement AspisRR.RealDeliveredB AspisRR.RealKSBridge
open AspisRR.RealAssemble AspisRR.BlitzBoundary
open AspisWideTower AspisV8R15.ExactTowerBase AspisPool.AlgorithmicCircleDecoderV7
open AspisR1

/-! ## 1. The `Dominates` interface and failure monotonicity -/

/-- An arbitrary deterministic extractor `X'` dominates the concrete coin-indexed
extractor `extPub toIn D` if whenever SOME coin vector `c` yields a `RelS`-valid witness,
`X'` yields a `RelS`-valid witness on the same `(table, publication)`. -/
def Dominates {Publication : Type}
    (toIn : Publication → Input) (D : Decoder)
    (X' : Extractor (Witness := SpendRelation.Wspend) (Publication := Publication) (Q := Bytes) (A := State)) :
    Prop :=
  ∀ (t : List (Bytes × State)) (pub : Publication),
    (∃ (c : Coins) (w : SpendRelation.Wspend),
      extPub toIn D c t pub = some w ∧ RelS (toIn pub).statement w) →
    ∃ w' : SpendRelation.Wspend, X' t pub = some w' ∧ RelS (toIn pub).statement w'

theorem freshExtractionFailureG_of_dominates
    {Secrets Witness Request Publication Ctx Store SimStore Seed Sample SimSample
      Statement Nullifier : Type}
    (P : Provider Secrets AspisR1.RawCutProverCompiler.Public Witness Request Publication Bytes State
      Ctx Store SimStore Seed Sample SimSample)
    (V : PublicParser AspisR1.RawCutProverCompiler.Public Statement Nullifier)
    (toIn : Publication → Input) (D : Decoder)
    (hstmt : ∀ p, P.publicationStatement p = (toIn p).statement)
    (X' : Extractor (Witness := SpendRelation.Wspend) (Publication := Publication) (Q := Bytes) (A := State))
    (hDom : Dominates toIn D X')
    (L : List (Entry AspisR1.RawCutProverCompiler.Public Request Publication Bytes State Ctx))
    (tbl : Nat → List (Bytes × State)) (c : Coins) :
    FreshExtractionFailureG P V RelS X' L tbl →
      FreshExtractionFailureG P V RelS (extPub toIn D c) L tbl := by
  rintro ⟨pos, j, pub, s, hx, hs, hf1, hown, hfail⟩
  refine ⟨pos, j, pub, s, hx, hs, hf1, hown, ?_⟩
  rintro ⟨w, hw, hr⟩
  rw [hstmt pub] at hr
  obtain ⟨w', hw', hr'⟩ := hDom (tbl (pos + 1)) pub ⟨c, w, hw, hr⟩
  rw [← hstmt pub] at hr'
  exact hfail ⟨w', hw', hr'⟩

theorem freshFailureC_of_dominates
    {Secrets Witness Request Publication Ctx Store SimStore Seed Sample SimSample
      Statement Nullifier : Type}
    (RP : ProgProvider Secrets AspisR1.RawCutProverCompiler.Public Witness Request Publication Bytes State
      Ctx Store SimStore Seed Sample SimSample)
    (V : PublicParser AspisR1.RawCutProverCompiler.Public Statement Nullifier)
    (toIn : Publication → Input) (D : Decoder)
    (hstmt : ∀ p, RP.base.publicationStatement p = (toIn p).statement)
    (X' : Extractor (Witness := SpendRelation.Wspend) (Publication := Publication) (Q := Bytes) (A := State))
    (hDom : Dominates toIn D X')
    (J : List (Entry AspisR1.RawCutProverCompiler.Public Request Publication Bytes State Ctx ⊕ Aux Bytes State))
    (c : Coins) :
    FreshFailureC RP V RelS X' J →
      FreshFailureC RP V RelS (extPub toIn D c) J :=
  freshExtractionFailureG_of_dominates RP.base V toIn D hstmt X' hDom (entries J) (cTbl J) c

/-! ## 2. Non-vacuity (a): classical witness finder -/

open Classical in
/-- Classical witness finder: returns some `RelS`-valid witness if one exists. -/
noncomputable def classicalExtractor {Publication : Type}
    (toIn : Publication → Input) :
    Extractor (Witness := SpendRelation.Wspend) (Publication := Publication) (Q := Bytes) (A := State) :=
  fun _t pub =>
    if h : ∃ w : SpendRelation.Wspend, RelS (toIn pub).statement w then
      some h.choose
    else none

theorem dominates_classicalExtractor {Publication : Type}
    (toIn : Publication → Input) (D : Decoder) :
    Dominates toIn D (classicalExtractor toIn) := by
  classical
  rintro t pub ⟨_, w, _, hr⟩
  have hex : ∃ w : SpendRelation.Wspend, RelS (toIn pub).statement w := ⟨w, hr⟩
  refine ⟨hex.choose, ?_, hex.choose_spec⟩
  unfold classicalExtractor
  rw [dif_pos hex]

/-! ## 3. Non-vacuity (b): arbitrary complete deterministic list decoder + same merge & scan -/

attribute [local irreducible] AspisR1.InitialResponses.Close

/-- Completeness hypothesis for a deterministic per-lane list decoder: its returned list
contains every `InitialResponses.Close` codeword of the received word. -/
def ListDecoderComplete
    (Ldec : InitialWord WideExact → List (InitialMessage WideExact)) : Prop :=
  ∀ w : InitialWord WideExact, InitialResponses.Close w ⊆ (Ldec w).toFinset

/-- `ListDecoderComplete` is non-empty (witnessed by enumerating `Close w`). -/
theorem listDecoderComplete_exists :
    ∃ Ldec : InitialWord WideExact → List (InitialMessage WideExact), ListDecoderComplete Ldec := by
  refine ⟨fun w => (InitialResponses.Close w).toList, ?_⟩
  intro w m hm
  exact List.mem_toFinset.mpr (Finset.mem_toList.mpr hm)

/-- Deterministic extractor built from a per-lane list decoder `Ldec`, followed by the
exact same word recovery (`wordsFromRun`), lane merge (`jointCandidates`), and terminal
checked scan (`LiteralComputedCandidateExtract.extract`). -/
def extOfListDecoder {Publication : Type}
    (toIn : Publication → Input) (D : Decoder)
    (Ldec : InitialWord WideExact → List (InitialMessage WideExact)) :
    Extractor (Witness := SpendRelation.Wspend) (Publication := Publication) (Q := Bytes) (A := State) :=
  fun t pub =>
    let inp := toIn pub
    let words := AspisRR.RoundKS79.wordsFromRun AspisRR.RoundKS23.node D (t, ((inp.statement, inp.proof), true))
    (SemanticPublicWire.parsePublic inp.statement.pubBytes).bind fun decoded =>
      let W := LiteralTypedWords.word ExactBaseProjection.embed
        (algebraMap QM31Exact WideExact) words.c1 words.c2
      LiteralComputedCandidateExtract.extract decoded W (fun lane => Ldec (W lane))

/-- If the terminal list scan returns `some w`, then some member trace produced `w`. -/
theorem extractList_some_mem (pub : R0P.Public M31Exact)
    (traces : List (R0P.Trace WideExact)) (w : SpendRelation.Wspend)
    (h : ListWitnessExtract.extractList pub traces = some w) :
    ∃ A ∈ traces, TraceWitnessExtract.extract pub A = some w := by
  induction traces with
  | nil => simp [ListWitnessExtract.extractList] at h
  | cons head tail ih =>
    cases he : TraceWitnessExtract.extract pub head with
    | some w0 =>
      have hw : w0 = w := by simpa [ListWitnessExtract.extractList, he] using h
      subst hw
      exact ⟨head, List.mem_cons_self, he⟩
    | none =>
      have htail : ListWitnessExtract.extractList pub tail = some w := by
        simpa [ListWitnessExtract.extractList, he] using h
      obtain ⟨A, hA, hE⟩ := ih htail
      exact ⟨A, List.mem_cons_of_mem head hA, hE⟩

/-- Terminal list-scan success is monotone in the candidate set (independent of list order). -/
theorem extractList_mono (pub : R0P.Public M31Exact)
    (t1 t2 : List (R0P.Trace WideExact)) (hsub : ∀ A ∈ t1, A ∈ t2)
    (w : SpendRelation.Wspend)
    (h : ListWitnessExtract.extractList pub t1 = some w) :
    ∃ w', ListWitnessExtract.extractList pub t2 = some w' := by
  obtain ⟨A, hA, hE⟩ := extractList_some_mem pub t1 w h
  exact ListWitnessExtract.some_result_of_member pub t2 A (hsub A hA) ⟨w, hE⟩

set_option maxRecDepth 8192 in
/-- Unconditionally (for ANY per-lane lists, complete or not), every surviving joint
candidate lies in `ConcreteBinding.candidates W` (purely from `run_close`). -/
theorem jointCandidates_subset_bindingCandidates
    (W : Fin 29 → InitialWord WideExact)
    (decoded : Fin 29 → List (InitialMessage WideExact)) :
    (AspisWide.GSConcreteInitialRuntimeJointCandidates.jointCandidates W decoded).toFinset ⊆
      ConcreteBinding.candidates W := by
  rw [AspisWide.GSConcreteInitialRuntimeJointCandidates.jointCandidates,
    AspisWide.GSRuntimeInitialJointKeepCore.runtimeCandidates_toFinset
      AspisWide.GSRuntimeInitialDistanceEncoderBridge.initialRuntimeEncoder
      AspisWide.GSRuntimeInitialDistanceEncoderBridge.initialRuntimeEncoder_eq_released]
  intro t ht
  have hz : ∀ u ∈ ({0} : Finset (Fin 29 → InitialMessage WideExact)),
      38230 ≤ (PartialJointList.selectedSupport ∅ W u).card := by
    intro u hu
    have hempty : PartialJointList.selectedSupport ∅ W u = Finset.univ := by
      ext x
      simp only [PartialJointList.selectedSupport, Finset.mem_filter, Finset.mem_univ,
        Finset.notMem_empty, false_implies, implies_true, and_self]
    rw [hempty, Finset.card_univ, Fintype.card_fin]
    omega
  have h := IncrementalCandidateLoop.run_close W (fun i => (decoded i).toFinset)
    (List.finRange 29) ∅ {0} hz t ht
  have hcover : (List.finRange 29).toFinset = Finset.univ :=
    AspisWide.GSConcreteInitialRuntimeJointCandidates.finRange29_covers
  have hsupport : PartialJointList.selectedSupport (Finset.univ : Finset (Fin 29)) W t =
      AspisV6Width29CorrelatedAgreement.width29JointAgreementSet
        AspisWide.InitialEncoder.exactInitialEncoder W t := by
    ext x
    simp only [PartialJointList.selectedSupport,
      AspisV6Width29CorrelatedAgreement.width29JointAgreementSet,
      Finset.mem_filter, Finset.mem_univ, true_and, forall_const]
  change t ∈ InitialResponses.Lambda W
  rw [InitialResponses.mem_Lambda]
  simpa [hcover, hsupport] using h

attribute [local irreducible] AspisR1.ConcreteBinding.candidates
  AspisWide.GSConcreteInitialRuntimeJointCandidates.jointCandidates

/-- Any complete deterministic list decoder `Ldec`, composed with the same lane merge and
terminal scan, dominates `extPub toIn D`. -/
theorem dominates_extOfListDecoder {Publication : Type}
    (toIn : Publication → Input) (D : Decoder)
    (Ldec : InitialWord WideExact → List (InitialMessage WideExact))
    (hcomp : ListDecoderComplete Ldec) :
    Dominates toIn D (extOfListDecoder toIn D Ldec) := by
  rintro t pub ⟨c, w, hw, _⟩
  unfold extPub extF AspisRR.RoundKS83.extractWords at hw
  unfold extOfListDecoder
  dsimp only at hw ⊢
  cases hp : SemanticPublicWire.parsePublic (toIn pub).statement.pubBytes with
  | none =>
    rw [hp, Option.bind_none] at hw
    cases hw
  | some decoded =>
    rw [hp, Option.bind_some] at hw
    rw [Option.bind_some]
    unfold GSByteJointSpendExtractor.extract at hw
    cases hrun : GSConcreteByteDecoderBank.run _ c with
    | none =>
      rw [hrun, Option.bind_none] at hw
      cases hw
    | some out =>
      rw [hrun, Option.bind_some] at hw
      set W := LiteralTypedWords.word ExactBaseProjection.embed
        (algebraMap QM31Exact WideExact)
        (AspisRR.RoundKS79.wordsFromRun AspisRR.RoundKS23.node D
          (t, (((toIn pub).statement, (toIn pub).proof), true))).c1
        (AspisRR.RoundKS79.wordsFromRun AspisRR.RoundKS23.node D
          (t, (((toIn pub).statement, (toIn pub).proof), true))).c2
      have hsub1 := jointCandidates_subset_bindingCandidates W (GSByteJointSpendExtractor.decodedLists W out)
      have heq2 := AspisWide.GSConcreteInitialRuntimeJointCandidates.jointCandidates_to_bindingCandidates
        W (fun lane => Ldec (W lane)) (fun lane => hcomp (W lane))
      have hsubCand : ∀ u ∈ AspisWide.GSConcreteInitialRuntimeJointCandidates.jointCandidates W
          (GSByteJointSpendExtractor.decodedLists W out),
          u ∈ AspisWide.GSConcreteInitialRuntimeJointCandidates.jointCandidates W (fun lane => Ldec (W lane)) := by
        intro u hu
        have hu1 : u ∈ ConcreteBinding.candidates W := hsub1 (List.mem_toFinset.mpr hu)
        have hu2 : u ∈ (AspisWide.GSConcreteInitialRuntimeJointCandidates.jointCandidates W
            (fun lane => Ldec (W lane))).toFinset := by
          rw [heq2]
          exact hu1
        exact List.mem_toFinset.mp hu2
      have hsubTrace : ∀ A ∈ (AspisWide.GSConcreteInitialRuntimeJointCandidates.jointCandidates W
          (GSByteJointSpendExtractor.decodedLists W out)).map CandidateListWitnessExtract.rows,
          A ∈ (AspisWide.GSConcreteInitialRuntimeJointCandidates.jointCandidates W
            (fun lane => Ldec (W lane))).map CandidateListWitnessExtract.rows := by
        intro A hA
        rcases List.mem_map.mp hA with ⟨u, hu, rfl⟩
        exact List.mem_map.mpr ⟨u, hsubCand u hu, rfl⟩
      obtain ⟨w', hw'⟩ := extractList_mono decoded _ _ hsubTrace w hw
      refine ⟨w', hw', decoded, hp, LiteralComputedCandidateExtract.returned_valid decoded W _ w' hw'⟩

/-- The joint candidate list cap of 100 holds for EVERY `Ldec` (even without completeness
or any list-order assumption): it comes from `Close`/joint-agreement filtering (`run_card_le_100`). -/
theorem extOfListDecoder_joint_length_le_100
    (Ldec : InitialWord WideExact → List (InitialMessage WideExact))
    (W : Fin 29 → InitialWord WideExact) :
    (AspisWide.GSConcreteInitialRuntimeJointCandidates.jointCandidates W (fun lane => Ldec (W lane))).length ≤ 100 :=
  AspisWide.GSConcreteInitialRuntimeJointCandidates.jointCandidates_length_le_100 W (fun lane => Ldec (W lane))

/-- The terminal scan count cap of 100 holds for EVERY `Ldec`, independent of list order. -/
theorem extOfListDecoder_scanCount_le_100
    (Ldec : InitialWord WideExact → List (InitialMessage WideExact))
    (decoded : R0P.Public M31Exact) (W : Fin 29 → InitialWord WideExact) :
    LiteralComputedCandidateExtract.scanCount decoded W (fun lane => Ldec (W lane)) ≤ 100 :=
  LiteralComputedCandidateExtract.scanCount_le_100 decoded W (fun lane => Ldec (W lane))

#check @Dominates
#check @freshExtractionFailureG_of_dominates
#check @freshFailureC_of_dominates
#check @dominates_classicalExtractor
#check @listDecoderComplete_exists
#check @extractList_mono
#check @jointCandidates_subset_bindingCandidates
#check @dominates_extOfListDecoder
#check @extOfListDecoder_joint_length_le_100
#check @extOfListDecoder_scanCount_le_100
#print axioms freshExtractionFailureG_of_dominates
#print axioms freshFailureC_of_dominates
#print axioms dominates_classicalExtractor
#print axioms listDecoderComplete_exists
#print axioms extractList_mono
#print axioms jointCandidates_subset_bindingCandidates
#print axioms dominates_extOfListDecoder
#print axioms extOfListDecoder_joint_length_le_100
#print axioms extOfListDecoder_scanCount_le_100

end AspisWX
end
