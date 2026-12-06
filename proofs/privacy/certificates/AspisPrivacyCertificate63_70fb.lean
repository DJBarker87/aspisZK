import AspisPrivacyCertificate63_70ex

noncomputable section
namespace PTOP.AspisPrivacyCertificate62
open PTOP.ComposeFactor33P PTOP.ComposeWidths35P PTOP.ComposeSeparation36sP
open PTOP.AspisPrivacyCertificate56aP
open PVSim PVSim.Causal PVSim.Prelude
open AspisV8R19.DuplexFrames AspisV8R19.SourceDuplexStep
attribute [local instance] Classical.propDecidable Classical.decEq
set_option autoImplicit false
attribute [local irreducible] sourceHash35

/-- Exactly the original start/advance kinds still needing output suppliers. -/
def StartAdvanceKind70 (kind : Kind35) : Prop :=
  kind = .semanticStart ∨ kind = .openingStart ∨ kind = .advance

def StartAdvanceSite70 : Site33 → Prop
  | .semanticStart | .openingStart => True
  | .semantic _ phase | .opening _ phase => phase = 2
  | .queryPair _ phase => phase = 1
  | _ => False

theorem start_advance_kind_transcript70 (kind : Kind35) (kind_added : StartAdvanceKind70 kind) :
    TranscriptKind70 kind ∧ ¬AbsorbKind70 kind := by
  rcases kind_added with rfl | rfl | rfl <;> simp only [TranscriptKind70,AbsorbKind70,not_false_eq_true,and_self]

theorem prelude_site_not_start_advance70 {C D : Type} {H : Hash} {s : CallInputs21 C D} {store : Store}
    (p : PreludePoint36s H s store) : ¬StartAdvanceSite70 (preludePointSite36s p).2 := by
  cases p <;> simp only [preludePointSite36s,StartAdvanceSite70,not_false_eq_true]

theorem forest_site_not_start_advance70 {C D : Type} {H : Hash} {s : CallInputs21 C D} {store : Store} {domain : Set Bytes}
    (p : ForestPoint36s H s store domain) : ¬StartAdvanceSite70 (forestPointSite36s p).2 := by
  unfold forestPointSite36s treeSite33
  split_ifs <;> simp only [StartAdvanceSite70,not_false_eq_true]

theorem prefix_site_start_advance_kind70 {C D : Type} {H : Hash} {s : CallInputs21 C D} {store : Store} {domain : Set Bytes}
    (p : PrefixPoint36s H s store domain) (site_added : StartAdvanceSite70 (prefixPointSite36s p).2) :
    StartAdvanceKind70 (prefixPointKind36s p) := by
  cases p with
  | forest q => exact False.elim (forest_site_not_start_advance70 q site_added)
  | start q => exact Or.inl rfl
  | row q row bound phase =>
    change phase.val = 2 at site_added
    simp only [prefixPointKind36s,rawPhaseKind36s,site_added,StartAdvanceKind70]
    exact Or.inr (Or.inr rfl)

theorem arith_site_start_advance_kind70 {C D : Type} {H : Hash} {s : CallInputs21 C D} {store : Store}
    (p : ArithPoint36s H s store) (site_added : StartAdvanceSite70 (arithPointSite36s p).2) :
    StartAdvanceKind70 (arithPointKind36s p) := by
  change p.phase.val = 2 at site_added
  simp only [arithPointKind36s,rawPhaseKind36s,site_added,StartAdvanceKind70]
  exact Or.inr (Or.inr rfl)

theorem opening_site_start_advance_kind70 {C D : Type} {H : Hash} {s : CallInputs21 C D} {store : Store} {domain : Set Bytes}
    (p : OpeningSlotPoint36s H s store domain) (site_added : StartAdvanceSite70 (openingSlotSite36s p).2) :
    StartAdvanceKind70 (openingSlotKind36s p) := by
  cases p with
  | start q => exact Or.inr (Or.inl rfl)
  | salt q => exact False.elim (prelude_site_not_start_advance70 q site_added)
  | tree q => exact False.elim (forest_site_not_start_advance70 q site_added)
  | tail q =>
    cases q with
    | row q =>
      change q.phase.val = 2 at site_added
      simp only [openingSlotKind36s,openingTailKind36s,openingPointKind36s,rawPhaseKind36s,site_added,StartAdvanceKind70]
      exact Or.inr (Or.inr rfl)
    | query q =>
      cases q with
      | root q => exact False.elim site_added
      | pair q i bound phase =>
        change (if phase then 1 else 0) = 1 at site_added
        cases phase
        · contradiction
        · exact Or.inr (Or.inr rfl)
    | rho q =>
      change q.phase.val = 2 at site_added
      simp only [openingSlotKind36s,openingTailKind36s,rawPhaseKind36s,site_added,StartAdvanceKind70]
      exact Or.inr (Or.inr rfl)

#print axioms start_advance_kind_transcript70
#print axioms prelude_site_not_start_advance70
#print axioms forest_site_not_start_advance70
#print axioms prefix_site_start_advance_kind70
#print axioms arith_site_start_advance_kind70
#print axioms opening_site_start_advance_kind70
end PTOP.AspisPrivacyCertificate62
