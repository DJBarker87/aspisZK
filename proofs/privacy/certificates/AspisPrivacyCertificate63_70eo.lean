import AspisPrivacyCertificate63_70ee

noncomputable section
namespace PTOP.AspisPrivacyCertificate62
open PTOP.ComposeFactor33P PTOP.ComposeWidths35P PTOP.ComposeSeparation36sP
open PTOP.AspisPrivacyCertificate56aP
open PVSim PVSim.Causal PVSim.Prelude
open AspisV8R19.DuplexFrames AspisV8R19.SourceDuplexStep
attribute [local instance] Classical.propDecidable Classical.decEq
set_option autoImplicit false
attribute [local irreducible] sourceHash35

/-- Original semantic/opening phase zero and scanner absorb sites. -/
def AbsorbSite70 : Site33 → Prop
  | .semantic _ phase | .opening _ phase => phase = 0
  | .queryAbsorb => True
  | _ => False

theorem semantic_kind_absorb70 (row : Nat) : AbsorbKind70 (semanticKind35 row) := by
  unfold semanticKind35
  split_ifs <;> trivial

theorem opening_kind_absorb70 (row : Nat) : AbsorbKind70 (openingKind35 row) := by
  unfold openingKind35
  split_ifs <;> trivial

theorem prelude_site_not_absorb70 {C D : Type} {H : Hash} {s : CallInputs21 C D} {store : Store}
    (p : PreludePoint36s H s store) : ¬AbsorbSite70 (preludePointSite36s p).2 := by
  cases p <;> simp only [preludePointSite36s,AbsorbSite70,not_false_eq_true]

theorem forest_site_not_absorb70 {C D : Type} {H : Hash} {s : CallInputs21 C D} {store : Store} {domain : Set Bytes}
    (p : ForestPoint36s H s store domain) : ¬AbsorbSite70 (forestPointSite36s p).2 := by
  unfold forestPointSite36s treeSite33
  split_ifs <;> simp only [AbsorbSite70,not_false_eq_true]

theorem prefix_site_absorb_kind70 {C D : Type} {H : Hash} {s : CallInputs21 C D} {store : Store} {domain : Set Bytes}
    (p : PrefixPoint36s H s store domain) (site_added : AbsorbSite70 (prefixPointSite36s p).2) :
    AbsorbKind70 (prefixPointKind36s p) := by
  cases p with
  | forest q => exact False.elim (forest_site_not_absorb70 q site_added)
  | start q => exact False.elim site_added
  | row q row bound phase =>
    change phase.val = 0 at site_added
    simp only [prefixPointKind36s,rawPhaseKind36s,if_pos site_added]
    exact semantic_kind_absorb70 row

theorem arith_site_absorb_kind70 {C D : Type} {H : Hash} {s : CallInputs21 C D} {store : Store}
    (p : ArithPoint36s H s store) (site_added : AbsorbSite70 (arithPointSite36s p).2) :
    AbsorbKind70 (arithPointKind36s p) := by
  change p.phase.val = 0 at site_added
  simp only [arithPointKind36s,rawPhaseKind36s,if_pos site_added]
  exact semantic_kind_absorb70 p.z.row

theorem opening_site_absorb_kind70 {C D : Type} {H : Hash} {s : CallInputs21 C D} {store : Store} {domain : Set Bytes}
    (p : OpeningSlotPoint36s H s store domain) (site_added : AbsorbSite70 (openingSlotSite36s p).2) :
    AbsorbKind70 (openingSlotKind36s p) := by
  cases p with
  | start q => exact False.elim site_added
  | salt q => exact False.elim (prelude_site_not_absorb70 q site_added)
  | tree q => exact False.elim (forest_site_not_absorb70 q site_added)
  | tail q =>
    cases q with
    | row q =>
      change q.phase.val = 0 at site_added
      simp only [openingSlotKind36s,openingTailKind36s,openingPointKind36s,rawPhaseKind36s,if_pos site_added]
      exact opening_kind_absorb70 (27+q.row)
    | query q =>
      cases q with
      | root q => trivial
      | pair q i bound phase => exact False.elim site_added
    | rho q =>
      change q.phase.val = 0 at site_added
      simp only [openingSlotKind36s,openingTailKind36s,rawPhaseKind36s,if_pos site_added]
      trivial

#print axioms semantic_kind_absorb70
#print axioms opening_kind_absorb70
#print axioms prelude_site_not_absorb70
#print axioms forest_site_not_absorb70
#print axioms prefix_site_absorb_kind70
#print axioms arith_site_absorb_kind70
#print axioms opening_site_absorb_kind70
end PTOP.AspisPrivacyCertificate62
