import AspisPublicationPublicSimulator

noncomputable section
open Classical
namespace ManySpend2.AspisPublication
open AspisV8R19.DuplexFrames AspisV8R19.SourceDuplexStep
open HonestCall.Rev2
set_option autoImplicit false
attribute [local instance] Classical.propDecidable Classical.decEq

/-- Installing native nonpublic patches preserves the public-point invariant
of the actual interpreter table. Dropped patches need no success assumption. -/
theorem install_no_public (owner : Nat) (points : List (Bytes × State))
    (s : OracleState Bytes State)
    (prior : ∀ e ∈ s.patches, ¬ PublicShape e.1)
    (safe : ∀ e ∈ points, ¬ PublicShape e.1) :
    ∀ e ∈ (install owner points s).1.patches, ¬ PublicShape e.1 := by
  induction points generalizing s with
  | nil => exact prior
  | cons p rest ih =>
    have tail : ∀ e ∈ rest, ¬ PublicShape e.1 :=
      fun e he => safe e (List.mem_cons_of_mem _ he)
    cases outcome : classify s p.1 with
    | installed =>
      have next : ∀ e ∈ (p.1,p.2,owner) :: s.patches, ¬ PublicShape e.1 := by
        intro e he
        rcases List.mem_cons.mp he with rfl | he
        · exact safe p (List.mem_cons_self)
        · exact prior e he
      simpa only [install,outcome] using
        ih {s with patches := (p.1,p.2,owner) :: s.patches} next tail
    | readBefore reader =>
      simpa only [install,outcome] using ih s prior tail
    | patchedBefore earlier =>
      simpa only [install,outcome] using ih s prior tail

/-- A valid public point is unchanged even AFTER an entire install call,
including every dropped-patch/collision branch. -/
theorem effective_public_after_install (owner : Nat) (points : List (Bytes × State))
    (s : OracleState Bytes State) (base : Bytes → State) (q : Bytes)
    (isPublic : PublicShape q)
    (prior : ∀ e ∈ s.patches, ¬ PublicShape e.1)
    (safe : ∀ e ∈ points, ¬ PublicShape e.1) :
    effective (install owner points s).1.patches base q = base q :=
  effective_public _ base q isPublic (install_no_public owner points s prior safe)

#print axioms install_no_public
#print axioms effective_public_after_install
end ManySpend2.AspisPublication
