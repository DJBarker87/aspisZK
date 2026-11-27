import AspisPrivacyCertificate63_70t

noncomputable section
namespace PTOP.AspisPrivacyCertificate62
open PTOP.ComposeTerminal31P PTOP.ComposeFactor33P PTOP.ComposeWidths35P PTOP.ComposeSeparation36sP
open PVSim PVSim.Causal PVSim.Prelude
open AspisV8R19.DuplexFrames AspisV8R19.SourceDuplexStep
attribute [local instance] Classical.propDecidable Classical.decEq
set_option autoImplicit false

/-- Static original sites at which the call requests a squeeze answer. -/
def SqueezeSite70 : Site33 → Prop
  | .semantic _ phase | .opening _ phase => phase = 1
  | .queryPair _ phase => phase = 0
  | _ => False

theorem raw_squeeze_kind70 (kind : Kind35) (phase : Fin 3)
    (phase_added : phase.val = 1) : rawPhaseKind36s kind phase = .squeeze := by
  simp only [rawPhaseKind36s,phase_added,show ¬(1:Nat) = 0 by decide,
    show ¬(1:Nat) = 2 by decide,ite_false]

theorem prelude_not_squeeze_site70 {C D : Type} {H : Hash} {s : CallInputs21 C D} {store : Store}
    (p : PreludePoint36s H s store) : ¬SqueezeSite70 (preludePointSite36s p).2 := by
  cases p <;> simp only [preludePointSite36s,SqueezeSite70,not_false_eq_true]

theorem forest_not_squeeze_site70 {C D : Type} {H : Hash} {s : CallInputs21 C D}
    {store : Store} {domain : Set Bytes} (p : ForestPoint36s H s store domain) :
    ¬SqueezeSite70 (forestPointSite36s p).2 := by
  unfold forestPointSite36s treeSite33
  split_ifs <;> simp only [SqueezeSite70,not_false_eq_true]

theorem prefix_squeeze_kind70 {C D : Type} {H : Hash} {s : CallInputs21 C D}
    {store : Store} {domain : Set Bytes} (p : PrefixPoint36s H s store domain)
    (site_added : SqueezeSite70 (prefixPointSite36s p).2) : prefixPointKind36s p = .squeeze := by
  cases p with
  | forest p => exact False.elim (forest_not_squeeze_site70 p site_added)
  | start p => exact False.elim site_added
  | row p i bound phase => exact raw_squeeze_kind70 _ phase site_added

theorem arith_squeeze_kind70 {C D : Type} {H : Hash} {s : CallInputs21 C D}
    {store : Store} (p : ArithPoint36s H s store)
    (site_added : SqueezeSite70 (arithPointSite36s p).2) : arithPointKind36s p = .squeeze :=
  raw_squeeze_kind70 _ p.phase site_added

theorem opening_squeeze_kind70 {C D : Type} {H : Hash} {s : CallInputs21 C D}
    {store : Store} {domain : Set Bytes} (p : OpeningSlotPoint36s H s store domain)
    (site_added : SqueezeSite70 (openingSlotSite36s p).2) : openingSlotKind36s p = .squeeze := by
  cases p with
  | start p => exact False.elim site_added
  | salt p => exact False.elim (prelude_not_squeeze_site70 p site_added)
  | tree p => exact False.elim (forest_not_squeeze_site70 p site_added)
  | tail p =>
    cases p with
    | row p => exact raw_squeeze_kind70 _ p.phase site_added
    | rho p => exact raw_squeeze_kind70 _ p.phase site_added
    | query p =>
      cases p with
      | root p => exact False.elim site_added
      | pair p i bound advance =>
        cases advance
        · rfl
        · exact False.elim (by change (1:Nat) = 0 at site_added; omega)

#print axioms raw_squeeze_kind70
#print axioms prelude_not_squeeze_site70
#print axioms forest_not_squeeze_site70
#print axioms prefix_squeeze_kind70
#print axioms arith_squeeze_kind70
#print axioms opening_squeeze_kind70
end PTOP.AspisPrivacyCertificate62
