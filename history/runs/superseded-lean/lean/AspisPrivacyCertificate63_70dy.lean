import AspisPrivacyCertificate63_70dx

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

/-- Every designated use of an original binding-shaped source answer
is an address-specific coin origin. All original native read classes are
covered, without a stability or output-equality premise. -/
theorem binding_read_class_coin70 {C D : Type} (s : CallInputs21 C D) (store : Store) (cut : CallResult21)
    (u : Fin 28427056 → State) (sigma : ↥(sourceShared35 s store) → State)
    (guard_added : sourcePublicCheck s.publicInput = true) (precheck_added : publicPrecheck21 s = true)
    (safe_added : ¬sourceBad35 s store cut u sigma)
    (p : BindingPoint70 (sourceHash35 s store cut u sigma) s store (sourceWhole35 s store cut u sigma))
    (a : Bytes) (class_added : ReadClass57 s store cut u sigma a)
    (window_added : sourceHash35 s store cut u sigma (bindingPointAddress70 p) ∈ windows56 s.publicInput.pubBytes.length a)
    : ∃ cn, CoinReadOrigin65 (sourceHash35 s store cut u sigma) s store a
      (sourceHash35 s store cut u sigma (bindingPointAddress70 p)) cn := by
  have tree_case (q : ForestPoint36s (sourceHash35 s store cut u sigma) s store (sourceWhole35 s store cut u sigma))
      (address_added : forestPointAddress36s q = a) :
      ∃ cn, CoinReadOrigin65 (sourceHash35 s store cut u sigma) s store a
        (sourceHash35 s store cut u sigma (bindingPointAddress70 p)) cn := by
    exact False.elim (binding_forest_not_window70 s store cut u sigma guard_added safe_added p q
      (by rwa [address_added]))
  cases class_added with
  | openBinding e address_added =>
    subst a
    exact binding_window_coin70 _ s store guard_added e _ window_added
  | base cls =>
    cases cls with
    | prelude k target value reached read _ =>
      exact binding_prelude_window_coin70 s store cut u sigma guard_added precheck_added
        safe_added p k target reached a value read window_added
    | prefixPt q address_added =>
      cases q with
      | forest q => exact tree_case q address_added
      | start q =>
        change semanticRoot36s q = a at address_added
        exact False.elim (binding_semantic_start_not_window70 s store cut u sigma guard_added precheck_added safe_added p q
          (by rwa [address_added]))
      | row q row bound phase =>
        change rawPhase36s (sourceHash35 s store cut u sigma) (semanticAbsorb36s q row) phase = a at address_added
        exact False.elim (binding_semantic_row_not_window70 s store cut u sigma guard_added safe_added p q row bound phase
          (by rwa [address_added]))
    | arith q address_added =>
      exact False.elim (binding_arith_not_window70 s store cut u sigma guard_added precheck_added safe_added p q
        (by rwa [address_added]))
    | openStart q address_added =>
      exact False.elim (binding_opening_start_not_window70 s store cut u sigma guard_added precheck_added safe_added p q
        (by rwa [address_added]))
    | openSalt e tree i bound address_added =>
      subst a
      exact salt_window_coin70 _ s store guard_added e tree i bound _ window_added
    | openTree q address_added => exact tree_case q address_added
    | openRow q address_added =>
      exact False.elim (binding_opening_row_not_window70 s store cut u sigma guard_added safe_added p q
        (by rwa [address_added]))
    | openQuery q address_added =>
      exact False.elim (binding_query_not_window70 s store cut u sigma guard_added precheck_added safe_added p q
        (by rwa [address_added]))
    | openRho q address_added _ =>
      exact False.elim (binding_rho_not_window70 s store cut u sigma guard_added precheck_added safe_added p q
        (by rwa [address_added]))

#print axioms binding_read_class_coin70
end PTOP.AspisPrivacyCertificate62
