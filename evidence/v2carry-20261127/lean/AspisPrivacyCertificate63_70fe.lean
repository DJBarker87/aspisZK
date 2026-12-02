import AspisPrivacyCertificate63_70ex
noncomputable section
namespace PTOP.AspisPrivacyCertificate62
open PTOP.ComposeFactor33P PTOP.ComposeWidths35P PTOP.ComposeSeparation36sP
open PTOP.AspisPrivacyCertificate56aP PTOP.AspisPrivacyCertificate56kP PTOP.AspisPrivacyCertificate57aP
open PVSim PVSim.Causal PVSim.Prelude
open AspisV8R19.DuplexFrames AspisV8R19.SourceDuplexStep
attribute [local instance] Classical.propDecidable Classical.decEq
set_option autoImplicit false
set_option maxRecDepth 2048
attribute [local irreducible] sourceHash35

/-- The remaining original transcript consumer points, preserving every
attempt, rail, row and phase. This is a local read classification. -/
def TranscriptConsumer70 {C D : Type} (s : CallInputs21 C D) (store : Store) (cut : CallResult21)
    (u : Fin 28423216 → State) (sigma : ↥(sourceShared35 s store) → State) (a : Bytes) : Prop :=
  let H := sourceHash35 s store cut u sigma
  let domain := sourceWhole35 s store cut u sigma
  (∃ q : SemanticRail36s H s store domain, semanticRoot36s q = a ∨
    ∃ row, row < q.cap ∧ ∃ phase, rawPhase36s H (semanticAbsorb36s q row) phase = a) ∨
  (∃ q : ArithPoint36s H s store, arithPointAddress36s q = a) ∨
  (∃ q : OpenedAttempt36s H s store, (OpeningFrame5.start s.variant q.semanticState).address = a) ∨
  (∃ q : OpeningRowPoint36s H s store domain, openingPointAddress36s q = a) ∨
  (∃ q : QueryPoint36s H s store, queryPointAddress36s q = a) ∨
  (∃ q : RhoPoint36s H s store, rhoPointAddress36s q = a)

/-- Every original coin-free designated use of any transcript-state answer
is one of these transcript points. Trees, salts, bindings and the entire
prelude are discharged internally using the original source event. -/
theorem transcript_read_class_consumer70 {C D : Type} (s : CallInputs21 C D) (store : Store) (cut : CallResult21)
    (u : Fin 28423216 → State) (sigma : ↥(sourceShared35 s store) → State)
    (guard_added : sourcePublicCheck s.publicInput = true) (precheck_added : publicPrecheck21 s = true)
    (safe_added : ¬sourceBad35 s store cut u sigma)
    (p : TranscriptPoint70 (sourceHash35 s store cut u sigma) s store (sourceWhole35 s store cut u sigma))
    (a : Bytes) (class_added : ReadClass57 s store cut u sigma a)
    (window_added : sourceHash35 s store cut u sigma (transcriptPointAddress70 p) ∈ windows56 s.publicInput.pubBytes.length a)
    (coinfree_added : ¬∃ cn, CoinReadOrigin65 (sourceHash35 s store cut u sigma) s store a
      (sourceHash35 s store cut u sigma (transcriptPointAddress70 p)) cn) :
    TranscriptConsumer70 s store cut u sigma a := by
  have tree_case (q : ForestPoint36s (sourceHash35 s store cut u sigma) s store (sourceWhole35 s store cut u sigma))
      (address_added : forestPointAddress36s q = a) : TranscriptConsumer70 s store cut u sigma a := by
    exact False.elim (transcript_forest_not_window70 s store cut u sigma guard_added safe_added p q (by rwa [address_added]))
  cases class_added with
  | openBinding e address_added =>
    subst a
    exact False.elim (coinfree_added (binding_window_coin70 _ s store guard_added e _ window_added))
  | base cls =>
    cases cls with
    | prelude k target value reached read _ =>
      exact False.elim (coinfree_added (transcript_prelude_window_coin70 s store cut u sigma guard_added precheck_added
        safe_added p k target reached a value read window_added))
    | prefixPt q address_added =>
      cases q with
      | forest q => exact tree_case q address_added
      | start q => exact Or.inl ⟨q,Or.inl address_added⟩
      | row q row bound phase => exact Or.inl ⟨q,Or.inr ⟨row,bound,phase,address_added⟩⟩
    | arith q address_added => exact Or.inr (Or.inl ⟨q,address_added⟩)
    | openStart q address_added => exact Or.inr (Or.inr (Or.inl ⟨q,address_added⟩))
    | openSalt e tree i bound address_added =>
      subst a
      exact False.elim (coinfree_added (salt_window_coin70 _ s store guard_added e tree i bound _ window_added))
    | openTree q address_added => exact tree_case q address_added
    | openRow q address_added => exact Or.inr (Or.inr (Or.inr (Or.inl ⟨q,address_added⟩)))
    | openQuery q address_added => exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨q,address_added⟩))))
    | openRho q address_added _ => exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨q,address_added⟩))))

#print axioms transcript_read_class_consumer70
end PTOP.AspisPrivacyCertificate62
