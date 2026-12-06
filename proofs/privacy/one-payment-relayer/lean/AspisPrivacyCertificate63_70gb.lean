import AspisPrivacyCertificate63_70fn

noncomputable section
namespace PTOP.AspisPrivacyCertificate62
open PTOP.ComposeFactor33P PTOP.ComposeWidths35P PTOP.ComposeSeparation36sP
open PTOP.AspisPrivacyCertificate50P PTOP.AspisPrivacyCertificate56aP PTOP.AspisPrivacyCertificate56dP PTOP.AspisPrivacyCertificate56eP
open AspisRR.Fixed AspisV8R19.MemoizedProgramLaw
open PVSim PVSim.Causal PVSim.Prelude
open AspisV8R19.DuplexFrames AspisV8R19.SourceDuplexStep
attribute [local instance] Classical.propDecidable Classical.decEq
set_option autoImplicit false
attribute [local irreducible] sourceHash35



/-- Original rho absorb and its final advance, both in the original
whole-answer source domain. This local attachment is not an adopted row. -/
structure RhoEndPoint70 {C D : Type} (H : Hash) (s : CallInputs21 C D) (store : Store)
    (domain : Set Bytes) where
  absorb : Bytes
  shape_added : Shape35 s.publicInput.pubBytes.length .open32 absorb
  absorb_domain_added : absorb ∈ domain
  advance_domain_added : advanceInput (H absorb) ∈ domain

def rhoEndAddress70 {C D : Type} {H : Hash} {s : CallInputs21 C D} {store : Store} {domain : Set Bytes}
    (p : RhoEndPoint70 H s store domain) : Bytes := advanceInput (H p.absorb)

def rhoEndTranscriptPoint70 {C D : Type} {H : Hash} {s : CallInputs21 C D} {store : Store} {domain : Set Bytes}
    (p : RhoEndPoint70 H s store domain) : TranscriptPoint70 H s store domain :=
  ⟨rhoEndAddress70 p,.advance,trivial,advance_shape35 _ _,p.advance_domain_added⟩

/-- A final rho advance answer cannot equal a different-kind answer. -/
theorem rho_end_other_answer_ne70 {C D : Type} (s : CallInputs21 C D) (store : Store) (cut : CallResult21)
    (u : Fin 28423216 → State) (sigma : ↥(sourceShared35 s store) → State)
    (guard_added : sourcePublicCheck s.publicInput = true) (safe_added : ¬sourceBad35 s store cut u sigma)
    (p : RhoEndPoint70 (sourceHash35 s store cut u sigma) s store (sourceWhole35 s store cut u sigma))
    (a : Bytes) (domain_added : a ∈ sourceWhole35 s store cut u sigma)
    (kind : Kind35) (different_added : kind ≠ .advance)
    (shape_added : Shape35 s.publicInput.pubBytes.length kind a) :
    sourceHash35 s store cut u sigma (rhoEndAddress70 p) ≠ sourceHash35 s store cut u sigma a :=
  transcript_other_answer_ne70 s store cut u sigma guard_added safe_added (rhoEndTranscriptPoint70 p)
    a domain_added kind different_added shape_added

/-- Comparing advance answers peels only one symbolic predecessor. Rho's
absorb kind excludes every semantic/opening absorb and scanner predecessor. -/
theorem rho_end_advance_answer_ne70 {C D : Type} (s : CallInputs21 C D) (store : Store) (cut : CallResult21)
    (u : Fin 28423216 → State) (sigma : ↥(sourceShared35 s store) → State)
    (guard_added : sourcePublicCheck s.publicInput = true) (safe_added : ¬sourceBad35 s store cut u sigma)
    (p : RhoEndPoint70 (sourceHash35 s store cut u sigma) s store (sourceWhole35 s store cut u sigma))
    (a : Bytes) (domain_added : a ∈ sourceWhole35 s store cut u sigma)
    (advance_domain_added : advanceInput (sourceHash35 s store cut u sigma a) ∈ sourceWhole35 s store cut u sigma)
    (kind : Kind35) (different_added : kind ≠ .open32)
    (shape_added : Shape35 s.publicInput.pubBytes.length kind a) :
    sourceHash35 s store cut u sigma (rhoEndAddress70 p) ≠
      sourceHash35 s store cut u sigma (advanceInput (sourceHash35 s store cut u sigma a)) := by
  intro equal_added
  have injective_added := source_injective35 s store cut u sigma guard_added safe_added
  have address_added := injective_added p.advance_domain_added advance_domain_added equal_added
  have values_added := (phase_key35 _ _ true true address_added).1
  have inner_added := injective_added p.absorb_domain_added domain_added values_added
  exact different_kinds35 _ (public_guard35 s.publicInput guard_added).1 kind .open32 a p.absorb
    shape_added p.shape_added different_added inner_added.symm

/-- All original semantic/opening rail states exclude the final rho answer;
no concrete recurrence is reduced. -/
theorem rho_end_rail_before_ne70 {C D : Type} (s : CallInputs21 C D) (store : Store) (cut : CallResult21)
    (u : Fin 28423216 → State) (sigma : ↥(sourceShared35 s store) → State)
    (guard_added : sourcePublicCheck s.publicInput = true) (safe_added : ¬sourceBad35 s store cut u sigma)
    (p : RhoEndPoint70 (sourceHash35 s store cut u sigma) s store (sourceWhole35 s store cut u sigma))
    (root : Bytes) (A : Nat → State → Bytes) (cap : Nat)
    (domain_added : RailDomain35 (sourceHash35 s store cut u sigma) (sourceWhole35 s store cut u sigma) root A cap)
    (root_kind : Kind35) (root_different_added : root_kind ≠ .advance)
    (root_shape_added : Shape35 s.publicInput.pubBytes.length root_kind root)
    (absorb_kind : Nat → Kind35)
    (kind_added : ∀ j < cap, absorb_kind j ≠ .open32)
    (shape_added : ∀ j < cap, ∀ state, Shape35 s.publicInput.pubBytes.length (absorb_kind j) (A j state))
    (j : Nat) (bound_added : j ≤ cap) :
    sourceHash35 s store cut u sigma (rhoEndAddress70 p) ≠
      railBefore35 (sourceHash35 s store cut u sigma) root A j := by
  cases j with
  | zero =>
    exact rho_end_other_answer_ne70 s store cut u sigma guard_added safe_added p _ domain_added.1
      root_kind root_different_added root_shape_added
  | succ j =>
    exact rho_end_advance_answer_ne70 s store cut u sigma guard_added safe_added p _
      (domain_added.2 j (by omega)).1 (domain_added.2 j (by omega)).2
      (absorb_kind j) (kind_added j (by omega)) (shape_added j (by omega) _)

/-- All original scanner orbit states exclude the final rho answer. -/
theorem rho_end_orbit_ne70 {C D : Type} (s : CallInputs21 C D) (store : Store) (cut : CallResult21)
    (u : Fin 28423216 → State) (sigma : ↥(sourceShared35 s store) → State)
    (guard_added : sourcePublicCheck s.publicInput = true) (safe_added : ¬sourceBad35 s store cut u sigma)
    (p : RhoEndPoint70 (sourceHash35 s store cut u sigma) s store (sourceWhole35 s store cut u sigma))
    (root : Bytes) (cap : Nat)
    (domain_added : OrbitDomain35 (sourceHash35 s store cut u sigma) (sourceWhole35 s store cut u sigma) root cap)
    (root_shape_added : Shape35 s.publicInput.pubBytes.length .open31 root)
    (j : Nat) (bound_added : j ≤ cap) :
    sourceHash35 s store cut u sigma (rhoEndAddress70 p) ≠
      advanceOrbit35 (sourceHash35 s store cut u sigma) (sourceHash35 s store cut u sigma root) j := by
  cases j with
  | zero =>
    exact rho_end_other_answer_ne70 s store cut u sigma guard_added safe_added p _ domain_added.1
      .open31 (by decide) root_shape_added
  | succ j =>
    intro equal_added
    have injective_added := source_injective35 s store cut u sigma guard_added safe_added
    have outer_added := injective_added p.advance_domain_added (domain_added.2 j (by omega)) equal_added
    have inner_added := (phase_key35 _ _ true true outer_added).1
    cases j with
    | zero =>
      have address_added := injective_added p.absorb_domain_added domain_added.1 inner_added
      exact different_kinds35 _ (public_guard35 s.publicInput guard_added).1 .open32 .open31 _ _
        p.shape_added root_shape_added (by decide) address_added
    | succ j =>
      have address_added := injective_added p.absorb_domain_added (domain_added.2 j (by omega)) inner_added
      exact different_kinds35 _ (public_guard35 s.publicInput guard_added).1 .open32 .advance _ _
        p.shape_added (advance_shape35 _ _) (by decide) address_added

#print axioms rho_end_other_answer_ne70
#print axioms rho_end_advance_answer_ne70
#print axioms rho_end_rail_before_ne70
#print axioms rho_end_orbit_ne70
end PTOP.AspisPrivacyCertificate62
