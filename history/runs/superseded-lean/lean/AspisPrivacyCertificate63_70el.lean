import AspisPrivacyCertificate63_70eg
import AspisPrivacyCertificate63_70ek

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

/-- Exhaustive reverse use: an original absorb answer reaches only its
own squeeze/advance addresses, unless the inventory supplies a coin tag. -/
theorem absorb_read_class_consumer70 {C D : Type} (s : CallInputs21 C D) (store : Store) (cut : CallResult21)
    (u : Fin 28427056 → State) (sigma : ↥(sourceShared35 s store) → State)
    (guard_added : sourcePublicCheck s.publicInput = true) (precheck_added : publicPrecheck21 s = true)
    (safe_added : ¬sourceBad35 s store cut u sigma)
    (p : AbsorbPoint70 (sourceHash35 s store cut u sigma) s store (sourceWhole35 s store cut u sigma))
    (a : Bytes) (class_added : ReadClass57 s store cut u sigma a)
    (window_added : sourceHash35 s store cut u sigma (absorbPointAddress70 p) ∈ windows56 s.publicInput.pubBytes.length a)
    (coinfree_added : ¬∃ cn, CoinReadOrigin65 (sourceHash35 s store cut u sigma) s store a
      (sourceHash35 s store cut u sigma (absorbPointAddress70 p)) cn) :
    PhaseAddress70 (sourceHash35 s store cut u sigma (absorbPointAddress70 p)) a := by
  have tree_case (q : ForestPoint36s (sourceHash35 s store cut u sigma) s store (sourceWhole35 s store cut u sigma))
      (address_added : forestPointAddress36s q = a) :
      PhaseAddress70 (sourceHash35 s store cut u sigma (absorbPointAddress70 p)) a := by
    exact False.elim (absorb_forest_not_window70 s store cut u sigma guard_added safe_added p q (by rwa [address_added]))
  cases class_added with
  | openBinding e address_added =>
    subst a
    exact False.elim (coinfree_added (binding_window_coin70 _ s store guard_added e _ window_added))
  | base cls =>
    cases cls with
    | prelude k target value reached read _ =>
      exact False.elim (coinfree_added (absorb_prelude_window_coin70 s store cut u sigma guard_added precheck_added
        safe_added p k target reached a value read window_added))
    | prefixPt q address_added =>
      cases q with
      | forest q => exact tree_case q address_added
      | start q =>
        change semanticRoot36s q = a at address_added
        exact False.elim (absorb_semantic_start_not_window70 s store cut u sigma guard_added precheck_added safe_added p q
          (by rwa [address_added]))
      | row q row bound phase =>
        change rawPhase36s (sourceHash35 s store cut u sigma) (semanticAbsorb36s q row) phase = a at address_added
        rw [← address_added] at window_added ⊢
        exact absorb_semantic_consumer70 s store cut u sigma guard_added safe_added p q row bound phase window_added
    | arith q address_added =>
      rw [← address_added] at window_added ⊢
      exact absorb_arith_consumer70 s store cut u sigma guard_added precheck_added safe_added p q window_added
    | openStart q address_added =>
      exact False.elim (absorb_opening_start_not_window70 s store cut u sigma guard_added precheck_added safe_added p q
        (by rwa [address_added]))
    | openSalt e tree i bound address_added =>
      subst a
      exact False.elim (coinfree_added (salt_window_coin70 _ s store guard_added e tree i bound _ window_added))
    | openTree q address_added => exact tree_case q address_added
    | openRow q address_added =>
      rw [← address_added] at window_added ⊢
      exact absorb_opening_consumer70 s store cut u sigma guard_added safe_added p q window_added
    | openQuery q address_added =>
      rw [← address_added] at window_added ⊢
      exact absorb_query_consumer70 s store cut u sigma guard_added precheck_added safe_added p q window_added
    | openRho q address_added _ =>
      rw [← address_added] at window_added ⊢
      exact absorb_rho_consumer70 s store cut u sigma guard_added precheck_added safe_added p q window_added

#print axioms absorb_read_class_consumer70
end PTOP.AspisPrivacyCertificate62
