import AspisPrivacyCertificate63_69gz
noncomputable section
namespace PTOP.AspisPrivacyCertificate62
open PTOP.ComposeTerminal31P PTOP.ComposeFactor33P PTOP.ComposeWidths35P PTOP.ComposeSeparation36sP
open PTOP.AspisPrivacyCertificate50P PTOP.AspisPrivacyCertificate56aP PTOP.AspisPrivacyCertificate56gP
open PTOP.AspisPrivacyCertificate57aP PTOP.AspisPrivacyCertificate57cP PTOP.AspisPrivacyCertificate57fP
open PVSim PVSim.Causal PVSim.Prelude
open AspisV8R19.DuplexFrames AspisV8R19.SourceDuplexStep
attribute [local instance] Classical.propDecidable Classical.decEq
set_option autoImplicit false
set_option maxRecDepth 4096
/-- The binding window has its exact native nonce source. -/
theorem binding_window_origin69 {C D : Type} (H : Hash) (s : CallInputs21 C D) (store : Store)
    (guard_added : sourcePublicCheck s.publicInput = true) (e : SourceEntry36s H s store)
    (w : State) (window_added : w ∈ windows56 s.publicInput.pubBytes.length
      (preludePointFrame36s (PreludePoint36s.poolBinding e)).address) :
    ∃ cn, CoinReadOrigin65 H s store
      (preludePointFrame36s (PreludePoint36s.poolBinding e)).address w cn := by
  rw [windows56_frame s.publicInput guard_added _
    (prelude_point_operands36s H s store (PreludePoint36s.poolBinding e))] at window_added
  change w ∈ [e.entry.sec.nonce] at window_added
  have value_added := List.mem_singleton.mp window_added
  rw [value_added]
  have range_added : e.attempt < 8 := by
    have bound_added := reached_range50 H s 8 0 store e.attempt e.target e.reached
    omega
  exact ⟨_,CoinReadOrigin65.binding e range_added⟩

/-- Every salt window has its exact native entropy-fill source. -/
theorem salt_window_origin69 {C D : Type} (H : Hash) (s : CallInputs21 C D) (store : Store)
    (guard_added : sourcePublicCheck s.publicInput = true) (e : SourceEntry36s H s store)
    (tree : TreeFlavour36s) (j : Nat) (bound_added : j < 2^32)
    (w : State) (window_added : w ∈ windows56 s.publicInput.pubBytes.length
      (preludePointFrame36s (PreludePoint36s.salt e tree j bound_added)).address) :
    ∃ cn, CoinReadOrigin65 H s store
      (preludePointFrame36s (PreludePoint36s.salt e tree j bound_added)).address w cn := by
  rw [windows56_frame s.publicInput guard_added _
    (prelude_point_operands36s H s store (PreludePoint36s.salt e tree j bound_added))] at window_added
  change w ∈ [e.entry.sec.saltSeed] at window_added
  have value_added := List.mem_singleton.mp window_added
  rw [value_added]
  have range_added : e.attempt < 8 := by
    have range_added := reached_range50 H s 8 0 store e.attempt e.target e.reached
    omega
  obtain ⟨i,fill_added,_,_,_⟩ := getSecrets_exact_fill65 _ _ e.entry.sec e.entry.secrets
  exact ⟨_,CoinReadOrigin65.salt e range_added tree j bound_added i fill_added⟩

/-- Complete read-class coin-origin supplier. Every antecedent is an
original actual-read class, designated window or static kind test.
No Good, collision exclusion or cross-run premise is used. -/
theorem read_class_coin_origin69 {C D : Type} (s : CallInputs21 C D) (store : Store)
    (cut : CallResult21) (tape : Fin 28423216 → State) (sigma : ↥(sourceShared35 s store) → State)
    (guard_added : sourcePublicCheck s.publicInput = true) (a : Bytes)
    (class_added : ReadClass57 s store cut tape sigma a)
    (w : State) (window_added : w ∈ windows56 s.publicInput.pubBytes.length a)
    (coin_kind_added : kindCoinRole65 (kindOf35 s.publicInput.pubBytes.length a) ≠ none) :
    ∃ cn, CoinReadOrigin65 (sourceHash35 s store cut tape sigma) s store a w cn := by
  let H := sourceHash35 s store cut tape sigma
  have width_added := (public_guard35 s.publicInput guard_added).1
  have exclude_added (kind : Kind35) (shape_added : Shape35 s.publicInput.pubBytes.length kind a)
      (free_added : kindCoinRole65 kind = none) : False := by
    exact coin_kind_added ((congrArg kindCoinRole65 (kindOf_eq35 _ _ _ width_added shape_added)).trans free_added)
  cases class_added with
  | openBinding e address_added =>
    subst address_added
    exact binding_window_origin69 H s store guard_added e w window_added
  | base class_added =>
    cases class_added with
    | prelude k target v reached_added read_added nonshared_added =>
      have bound_added : k < 8 := by
        have range_added := reached_range50 H s 8 0 store k target reached_added
        omega
      exact prelude_coin_window_origin69 H s store guard_added ⟨k,bound_added⟩ target reached_added
        a v read_added w window_added coin_kind_added
    | prefixPt p address_added =>
      subst address_added
      exact False.elim (exclude_added _ (prefix_point_shape36s H s store _ p) (prefix_coin_free69 p))
    | arith p address_added =>
      subst address_added
      exact False.elim (exclude_added _ (arith_point_shape36s H s store p) (arith_coin_free69 p))
    | openStart p address_added =>
      subst address_added
      exact False.elim (exclude_added _ (opening_start_shape35 _ _ _) rfl)
    | openSalt e tree j bound_added address_added =>
      subst address_added
      exact salt_window_origin69 H s store guard_added e tree j bound_added w window_added
    | openTree p address_added =>
      subst address_added
      exact False.elim (exclude_added _ (forest_point_shape36s H s store _ p) (forest_coin_free69 p))
    | openRow p address_added =>
      subst address_added
      exact False.elim (exclude_added _ (opening_point_shape36s H s store _ p)
        (raw_coin_free69 _ p.phase (opening_coin_free69 (27+p.row))))
    | openQuery p address_added =>
      subst address_added
      exact False.elim (exclude_added _ (query_point_shape36s H s store p) (query_coin_free69 p))
    | openRho p address_added member_added =>
      subst address_added
      exact False.elim (exclude_added _ (rho_point_shape36s H s store p) (raw_coin_free69 .open32 p.phase rfl))
#print axioms binding_window_origin69
#print axioms salt_window_origin69
#print axioms read_class_coin_origin69
end PTOP.AspisPrivacyCertificate62
