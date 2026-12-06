import AspisPrivacyCertificate63_70aq
import AspisPrivacyCertificate63_70ay
import AspisPrivacyCertificate63_70bb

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

/-- Exact possible coin-free consumers of a tree digest: its unique
left-child parent, or the same attempt's C1 semantic-start root. -/
def ForestConsumer70 {C D : Type} (H : Hash) (s : CallInputs21 C D) (store : Store) (domain : Set Bytes)
    (p : ForestPoint36s H s store domain) (a : Bytes) : Prop :=
  (∃ q : ForestPoint36s H s store domain, forestPointAddress36s q = a ∧
    p.source.source.attempt = q.source.source.attempt ∧ p.source.tree = q.source.tree ∧
    q.level = p.level+1 ∧ p.index = 2*q.index) ∨
  (∃ q : SemanticRail36s H s store domain, semanticRoot36s q = a ∧
    p.source.source.attempt = q.attempt ∧ p.source.tree = .c1 ∧ p.level = 18 ∧ p.index = 0)

/-- Exhaustive reverse-use classification for the ORIGINAL whole-call read
classes. ADDED coinfree_added is the exact inventory tag clause. All rails,
query/rho, arithmetic and opening-start alternatives are discharged, without
assuming stability or any output equality. -/
theorem forest_read_class_consumer70 {C D : Type} (s : CallInputs21 C D) (store : Store) (cut : CallResult21)
    (u : Fin 28427056 → State) (sigma : ↥(sourceShared35 s store) → State)
    (guard_added : sourcePublicCheck s.publicInput = true) (precheck_added : publicPrecheck21 s = true)
    (safe_added : ¬sourceBad35 s store cut u sigma)
    (p : ForestPoint36s (sourceHash35 s store cut u sigma) s store (sourceWhole35 s store cut u sigma))
    (a : Bytes) (class_added : ReadClass57 s store cut u sigma a)
    (window_added : sourceHash35 s store cut u sigma (forestPointAddress36s p) ∈ windows56 s.publicInput.pubBytes.length a)
    (coinfree_added : ¬∃ cn, CoinReadOrigin65 (sourceHash35 s store cut u sigma) s store a
      (sourceHash35 s store cut u sigma (forestPointAddress36s p)) cn) :
    ForestConsumer70 (sourceHash35 s store cut u sigma) s store (sourceWhole35 s store cut u sigma) p a := by
  have tree_case (q : ForestPoint36s (sourceHash35 s store cut u sigma) s store (sourceWhole35 s store cut u sigma))
      (address_added : forestPointAddress36s q = a) :
      ForestConsumer70 (sourceHash35 s store cut u sigma) s store (sourceWhole35 s store cut u sigma) p a := by
    apply Or.inl
    refine ⟨q,address_added,?_⟩
    apply forest_window_key70 s store cut u sigma guard_added safe_added p q
    rwa [address_added]
  cases class_added with
  | openBinding e address_added =>
    subst a
    exact False.elim (coinfree_added (binding_window_coin70 _ s store guard_added e _ window_added))
  | base cls =>
    cases cls with
    | prelude k target value reached read _ =>
      exact False.elim (coinfree_added (forest_prelude_window_coin70 s store cut u sigma guard_added precheck_added
        safe_added p k target reached a value read window_added))
    | prefixPt q address_added =>
      cases q with
      | forest q => exact tree_case q address_added
      | start q =>
        change semanticRoot36s q = a at address_added
        apply Or.inr
        refine ⟨q,address_added,?_⟩
        apply forest_semantic_start_window_key70 s store cut u sigma guard_added precheck_added safe_added p q
        rwa [address_added]
      | row q row bound phase =>
        change rawPhase36s (sourceHash35 s store cut u sigma) (semanticAbsorb36s q row) phase = a at address_added
        exact False.elim (forest_semantic_row_not_window70 s store cut u sigma guard_added safe_added p q row bound phase
          (by rwa [address_added]))
    | arith q address_added =>
      exact False.elim (forest_arith_not_window70 s store cut u sigma guard_added precheck_added safe_added p q
        (by rwa [address_added]))
    | openStart q address_added =>
      exact False.elim (forest_opening_start_not_window70 s store cut u sigma guard_added precheck_added safe_added p q
        (by rwa [address_added]))
    | openSalt e tree i bound address_added =>
      subst a
      exact False.elim (coinfree_added (salt_window_coin70 _ s store guard_added e tree i bound _ window_added))
    | openTree q address_added => exact tree_case q address_added
    | openRow q address_added =>
      exact False.elim (forest_opening_row_not_window70 s store cut u sigma guard_added safe_added p q
        (by rwa [address_added]))
    | openQuery q address_added =>
      exact False.elim (forest_query_not_window70 s store cut u sigma guard_added precheck_added safe_added p q
        (by rwa [address_added]))
    | openRho q address_added _ =>
      exact False.elim (forest_rho_not_window70 s store cut u sigma guard_added precheck_added safe_added p q
        (by rwa [address_added]))

#print axioms forest_read_class_consumer70
end PTOP.AspisPrivacyCertificate62
