import AspisPrivacyCertificate63_70cy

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

/-- The only coin-free consumer of a bounded original salt answer is its
own original leaf. Attempt, flavour and index are all retained. -/
def SaltConsumer70 {C D : Type} (H : Hash) (s : CallInputs21 C D) (store : Store) (domain : Set Bytes)
    (p : SaltPoint70 H s store domain) (a : Bytes) : Prop :=
  ∃ q : ForestPoint36s H s store domain, forestPointAddress36s q = a ∧
    p.source.source.attempt = q.source.source.attempt ∧ p.source.tree = q.source.tree ∧
    q.level = 0 ∧ p.index = q.index

/-- Exhaustive reverse-use classification for the ORIGINAL whole-call read
classes. ADDED coinfree_added is the exact inventory tag clause. All rails,
query/rho, arithmetic and opening-start alternatives are discharged, without
assuming stability or any output equality. -/
theorem salt_read_class_consumer70 {C D : Type} (s : CallInputs21 C D) (store : Store) (cut : CallResult21)
    (u : Fin 28423216 → State) (sigma : ↥(sourceShared35 s store) → State)
    (guard_added : sourcePublicCheck s.publicInput = true) (precheck_added : publicPrecheck21 s = true)
    (safe_added : ¬sourceBad35 s store cut u sigma)
    (p : SaltPoint70 (sourceHash35 s store cut u sigma) s store (sourceWhole35 s store cut u sigma))
    (a : Bytes) (class_added : ReadClass57 s store cut u sigma a)
    (window_added : sourceHash35 s store cut u sigma (saltPointAddress70 p) ∈ windows56 s.publicInput.pubBytes.length a)
    (coinfree_added : ¬∃ cn, CoinReadOrigin65 (sourceHash35 s store cut u sigma) s store a
      (sourceHash35 s store cut u sigma (saltPointAddress70 p)) cn) :
    SaltConsumer70 (sourceHash35 s store cut u sigma) s store (sourceWhole35 s store cut u sigma) p a := by
  have tree_case (q : ForestPoint36s (sourceHash35 s store cut u sigma) s store (sourceWhole35 s store cut u sigma))
      (address_added : forestPointAddress36s q = a) :
      SaltConsumer70 (sourceHash35 s store cut u sigma) s store (sourceWhole35 s store cut u sigma) p a := by
    refine ⟨q,address_added,?_⟩
    apply salt_forest_window_key70 s store cut u sigma guard_added safe_added p q
    rwa [address_added]
  cases class_added with
  | openBinding e address_added =>
    subst a
    exact False.elim (coinfree_added (binding_window_coin70 _ s store guard_added e _ window_added))
  | base cls =>
    cases cls with
    | prelude k target value reached read _ =>
      exact False.elim (coinfree_added (salt_prelude_window_coin70 s store cut u sigma guard_added precheck_added
        safe_added p k target reached a value read window_added))
    | prefixPt q address_added =>
      cases q with
      | forest q => exact tree_case q address_added
      | start q =>
        change semanticRoot36s q = a at address_added
        exact False.elim (salt_semantic_start_not_window70 s store cut u sigma guard_added precheck_added safe_added p q
          (by rwa [address_added]))
      | row q row bound phase =>
        change rawPhase36s (sourceHash35 s store cut u sigma) (semanticAbsorb36s q row) phase = a at address_added
        exact False.elim (salt_semantic_row_not_window70 s store cut u sigma guard_added safe_added p q row bound phase
          (by rwa [address_added]))
    | arith q address_added =>
      exact False.elim (salt_arith_not_window70 s store cut u sigma guard_added precheck_added safe_added p q
        (by rwa [address_added]))
    | openStart q address_added =>
      exact False.elim (salt_opening_start_not_window70 s store cut u sigma guard_added precheck_added safe_added p q
        (by rwa [address_added]))
    | openSalt e tree i bound address_added =>
      subst a
      exact False.elim (coinfree_added (salt_window_coin70 _ s store guard_added e tree i bound _ window_added))
    | openTree q address_added => exact tree_case q address_added
    | openRow q address_added =>
      exact False.elim (salt_opening_row_not_window70 s store cut u sigma guard_added safe_added p q
        (by rwa [address_added]))
    | openQuery q address_added =>
      exact False.elim (salt_query_not_window70 s store cut u sigma guard_added precheck_added safe_added p q
        (by rwa [address_added]))
    | openRho q address_added _ =>
      exact False.elim (salt_rho_not_window70 s store cut u sigma guard_added precheck_added safe_added p q
        (by rwa [address_added]))

#print axioms salt_read_class_consumer70
end PTOP.AspisPrivacyCertificate62
