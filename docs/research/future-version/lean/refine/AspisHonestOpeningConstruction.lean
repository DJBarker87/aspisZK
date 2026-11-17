import AspisHonestOpeningAlpha
import AspisHonestOpeningFinalChecks
import AspisHonestOpeningReader
import AspisHonestCommittedWords

/-! Opening claims and staged readers on the placed trace's coefficients.
This constructs values and words, not a stored input or an oracle transcript. -/
set_option autoImplicit false
noncomputable section
namespace AspisRefine.HonestOpeningConstruction
open AspisR1 AspisWideTower AspisWide.InitialEncoder AspisV8R19.SourceDuplexStep
open AspisV8R15.ExactTowerBase
open HonestOpeningClaims HonestOpeningFolds
attribute [local instance] Classical.propDecidable
attribute [local irreducible] MatchingSupport.AcceptedPairing

def coeffs (d : HonestSpend.Data) : Coeffs := fun c i =>
  HonestPlacedSerialization.cells d c (rowEquiv.symm i)

theorem tuple_read (d : HonestSpend.Data) :
    tuple (coeffs d) = fun c i => ExactBaseProjection.embed (HonestCommittedWords.coeffs d rowEquiv c i) := rfl

theorem word_read (d : HonestSpend.Data) :
    (fun c => exactInitialEncoder (tuple (coeffs d) c)) = HonestCommittedWords.word d rowEquiv := by
  rw [HonestCommittedWords.word_encoded, tuple_read]

def data (d : HonestSpend.Data) (cs : List SemanticCoefficientCodec.LowWide)
    (z0 z1 gamma kappa alpha0 alpha1 : WideExact) (root : State) : SelectedOpeningData.Payloads :=
  payloads (coeffs d) (HonestOpeningRows.rows cs z0 z1) gamma kappa alpha0 alpha1 root

def readerData (p : SelectedOpeningData.Payloads) : HonestOpeningReader.Data :=
  ⟨p.row25, p.row26, p.row27, p.row28, p.row29, p.row30⟩

theorem point_functional {K : Type} [Field K] [Fintype K] [DecidableEq K]
    [Algebra (ZMod AspisCircleGroupOrder.P) K]
    (m : Fin 29 → Fin 1024 → K) (a : Fin 10 → K)
    (extra : Fin 1024 → K) (circle : Fin 2 → Fin 1024 → K) (j : Fin 3) (l : Fin 29) :
    RawFunctionalWeights.rawFunctionals (RingHom.id K)
      (SemanticOpening.rows R0P.copyInactiveRows (SemanticTransport.points a) extra circle)
      ⟨j.val, by omega⟩ (m l) =
      R0P.SemSource.honestClaims (R0P.SemSource.rowsOf rowEquiv m) a j l := by
  change RawFunctionalWeights.rowMap (RingHom.id K)
    (SemanticOpening.rows R0P.copyInactiveRows (SemanticTransport.points a) extra circle
      ⟨j.val+1, by omega⟩) (m l) = _
  rw [SemanticOpening.rows_point, SemanticOpening.rowMap_id_eq_dot,
    dot_tensorPoint_eq_openingWeight, SemanticTransport.reversePoint_points]
  rfl

theorem extra_functional {K : Type} [Field K] [Fintype K] [DecidableEq K]
    [Algebra (ZMod AspisCircleGroupOrder.P) K]
    (m : Fin 29 → Fin 1024 → K) (a : Fin 10 → K)
    (circle : Fin 2 → Fin 1024 → K) (l : Fin 29) :
    RawFunctionalWeights.rawFunctionals (RingHom.id K)
      (SemanticOpening.rows R0P.copyInactiveRows (SemanticTransport.points a)
        (R0P.SemSource.libraWeight a) circle) 3 (m l) =
      R0P.Mask.honestExtra rowEquiv (R0P.SemSource.rowsOf rowEquiv m) a l := by
  change RawFunctionalWeights.rowMap (RingHom.id K) (R0P.SemSource.libraWeight a) (m l) = _
  rw [SemanticOpening.rowMap_id_eq_dot]
  unfold R0P.Mask.honestExtra
  rw [R0P.SemSource.coeffsOf_rowsOf]

theorem honest_claims (d : HonestSpend.Data) (cs : List SemanticCoefficientCodec.LowWide)
    (z0 z1 gamma kappa alpha0 alpha1 : WideExact) (root : State) (j : Fin 6) (l : Fin 29) :
    SelectedOpeningClaims.Y (data d cs z0 z1 gamma kappa alpha0 alpha1 root).row25
      (data d cs z0 z1 gamma kappa alpha0 alpha1 root).row26
      (data d cs z0 z1 gamma kappa alpha0 alpha1 root).row27 j l =
      SelectedOpeningFunctionals.functionals (cs.map Subtype.val) (HonestOpeningRows.circles z0 z1)
        j (tuple (coeffs d) l) := by
  exact (Y_read (coeffs d) (HonestOpeningRows.rows cs z0 z1) j l).trans
    (congrArg (fun f => f j (tuple (coeffs d) l))
      (HonestOpeningRows.functionals_read cs z0 z1).1)

theorem honest_point_claims (d : HonestSpend.Data) (cs : List SemanticCoefficientCodec.LowWide)
    (z0 z1 gamma kappa alpha0 alpha1 : WideExact) (root : State) (j : Fin 3) (l : Fin 29) :
    SelectedOpeningClaims.Y (data d cs z0 z1 gamma kappa alpha0 alpha1 root).row25
      (data d cs z0 z1 gamma kappa alpha0 alpha1 root).row26
      (data d cs z0 z1 gamma kappa alpha0 alpha1 root).row27 ⟨j.val, by omega⟩ l =
      R0P.SemSource.honestClaims (R0P.SemSource.rowsOf rowEquiv (tuple (coeffs d)))
        (SelectedOpeningFunctionals.alpha (cs.map Subtype.val)) j l :=
  (honest_claims d cs z0 z1 gamma kappa alpha0 alpha1 root ⟨j.val, by omega⟩ l).trans
    (point_functional (tuple (coeffs d)) _ _ _ j l)

theorem honest_extra_claims (d : HonestSpend.Data) (cs : List SemanticCoefficientCodec.LowWide)
    (z0 z1 gamma kappa alpha0 alpha1 : WideExact) (root : State) (l : Fin 29) :
    SelectedOpeningClaims.Y (data d cs z0 z1 gamma kappa alpha0 alpha1 root).row25
      (data d cs z0 z1 gamma kappa alpha0 alpha1 root).row26
      (data d cs z0 z1 gamma kappa alpha0 alpha1 root).row27 3 l =
      R0P.Mask.honestExtra rowEquiv (R0P.SemSource.rowsOf rowEquiv (tuple (coeffs d)))
        (SelectedOpeningFunctionals.alpha (cs.map Subtype.val)) l :=
  (honest_claims d cs z0 z1 gamma kappa alpha0 alpha1 root 3 l).trans
    (extra_functional (tuple (coeffs d)) _ _ l)

theorem honest_pairing (d : HonestSpend.Data) (cs : List SemanticCoefficientCodec.LowWide)
    (z0 z1 gamma kappa alpha0 alpha1 : WideExact) (root : State) :
    MatchingSupport.AcceptedPairing (HonestOpeningMatches.matching (coeffs d)
      (HonestOpeningRows.rows cs z0 z1) gamma kappa alpha0 alpha1 root) :=
  HonestOpeningMatches.pairing _ _ _ _ _ _ _

theorem selected_claims (d : HonestSpend.Data) (lam chi : WideExact)
    (zc : Fin 10 → WideExact) (a : Fin 10 → SemanticCoefficientCodec.LowWide)
    (z0 z1 gamma kappa alpha0 alpha1 : WideExact) (root : State) (j : Fin 6) (l : Fin 29) :
    SelectedOpeningClaims.Y
      (data d (List.ofFn (HonestOpeningAlpha.lowPrefix a)) z0 z1 gamma kappa alpha0 alpha1 root).row25
      (data d (List.ofFn (HonestOpeningAlpha.lowPrefix a)) z0 z1 gamma kappa alpha0 alpha1 root).row26
      (data d (List.ofFn (HonestOpeningAlpha.lowPrefix a)) z0 z1 gamma kappa alpha0 alpha1 root).row27 j l =
      SelectedOpeningFunctionals.functionals
        (List.ofFn (HonestSelectedSerialized.challenges lam chi zc a))
        (HonestOpeningRows.circles z0 z1) j (tuple (coeffs d) l) :=
  (Y_read (coeffs d) (HonestOpeningRows.rows (List.ofFn (HonestOpeningAlpha.lowPrefix a)) z0 z1)
    j l).trans (congrArg (fun f => f j (tuple (coeffs d) l))
      (HonestOpeningAlpha.functionals_actual lam chi zc a z0 z1).1)

theorem honest_fold_joins (d : HonestSpend.Data) (cs : List SemanticCoefficientCodec.LowWide)
    (z0 z1 gamma kappa alpha0 alpha1 : WideExact) (root : State) (i : Fin 262144) :
    MatchingSupport.match0 (HonestOpeningMatches.matching (coeffs d)
      (HonestOpeningRows.rows cs z0 z1) gamma kappa alpha0 alpha1 root) i ∧
    MatchingSupport.match1 (HonestOpeningMatches.matching (coeffs d)
      (HonestOpeningRows.rows cs z0 z1) gamma kappa alpha0 alpha1 root) i :=
  ⟨HonestOpeningMatches.match_first _ _ _ _ _ _ _ i,
    HonestOpeningMatches.match_second _ _ _ _ _ _ _ i⟩

theorem honest_final_checks (d : HonestSpend.Data) (cs : List SemanticCoefficientCodec.LowWide)
    (z0 z1 gamma kappa alpha0 alpha1 : WideExact) (root : State)
    (q : Fin 22 → Fin 262144) (rho lam : QM31Exact) (ch : Fin 6 → QM31Exact) :
    let dd := HonestOpeningMatches.matching (coeffs d) (HonestOpeningRows.rows cs z0 z1)
      gamma kappa alpha0 alpha1 root
    AspisAcceptance.FirstBatch (algebraMap QM31Exact WideExact) rho dd q ∧
    (HonestOpeningFinalChecks.rounds6 (algebraMap QM31Exact WideExact) ch dd q rho lam).length = 6 ∧
    AspisAcceptance.FinalCheck (algebraMap QM31Exact WideExact)
      (HonestOpeningFinalChecks.rounds6 (algebraMap QM31Exact WideExact) ch dd q rho lam)
      (dd.p1.eval dd.alpha1)
      (AspisFuture.StageD.rhs2Of (algebraMap QM31Exact WideExact) rho
        (QueryResidualBridge.values dd q)) lam rho dd q :=
  HonestOpeningFinalChecks.constructed_checks (coeffs d) (HonestOpeningRows.rows cs z0 z1)
    gamma kappa alpha0 alpha1 root q rho lam ch

theorem honest_opening_rows_read (d : HonestSpend.Data)
    (cs : List SemanticCoefficientCodec.LowWide) (z0 z1 gamma kappa alpha0 alpha1 : WideExact)
    (root initialRoot : State) (p : SemanticPrefixCodec.Full)
    (semanticCh : Fin 25 → WideExact) (states : Fin 25 → State)
    (ch : Fin 6 → LiteralTranscript.Challenge) :
    let opening := readerData (data d cs z0 z1 gamma kappa alpha0 alpha1 root)
    LiteralOpeningStages.readSecond
      (HonestOpeningReader.rows
        (HonestSemanticReader.messages p initialRoot
          (HonestCommittedWords.c1 d rowEquiv) (HonestCommittedWords.c2 d rowEquiv) semanticCh states)
        opening (V (coeffs d) gamma alpha0) ch) =
      some ⟨⟨⟨⟨opening.row25, opening.row26, opening.row27⟩, opening.row28⟩, opening.row29⟩,
        opening.row30⟩ := by
  apply HonestOpeningReader.readSecond
  exact List.length_ofFn

#print axioms tuple_read
#print axioms word_read
#print axioms point_functional
#print axioms extra_functional
#print axioms honest_claims
#print axioms honest_point_claims
#print axioms honest_extra_claims
#print axioms honest_pairing
#print axioms selected_claims
#print axioms honest_fold_joins
#print axioms honest_final_checks
#print axioms honest_opening_rows_read
end AspisRefine.HonestOpeningConstruction
