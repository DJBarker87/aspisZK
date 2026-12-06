import AspisPrivacyCertificate63_69gz
noncomputable section
namespace PTOP.AspisPrivacyCertificate62
open PTOP.ComposeTerminal31P PTOP.ComposeFactor33P PTOP.ComposeWidths35P PTOP.ComposeSeparation36sP
open PVSim PVSim.Causal PVSim.Prelude
open AspisV8R19.DuplexFrames AspisV8R19.SourceDuplexStep
attribute [local instance] Classical.propDecidable Classical.decEq
set_option autoImplicit false
set_option maxRecDepth 4096
/-- Designated coin roles of the ORIGINAL semantic sites. This is a pure
classification; it changes no inventory, execution or Good event. -/
def siteCoin69 : Site33 → Option SecretRole65
  | .precommit | .poolBinding => some .nonce
  | .maskSeed | .sourceSeed => some .root
  | .salt _ _ => some .saltSeed
  | _ => none

theorem prelude_site_coin69 {C D : Type} {H : Hash} {s : CallInputs21 C D} {store : Store}
    (p : PreludePoint36s H s store) :
    kindCoinRole65 (preludePointKind36s p) = siteCoin69 (preludePointSite36s p).2 := by
  cases p <;> rfl

theorem forest_site_coin69 {C D : Type} {H : Hash} {s : CallInputs21 C D} {store : Store}
    {domain : Set Bytes} (p : ForestPoint36s H s store domain) :
    kindCoinRole65 (forestPointKind36s p) = siteCoin69 (forestPointSite36s p).2 := by
  unfold forestPointKind36s forestPointSite36s treeSite33
  split_ifs <;> cases p.source.tree <;> rfl

theorem prefix_site_coin69 {C D : Type} {H : Hash} {s : CallInputs21 C D} {store : Store}
    {domain : Set Bytes} (p : PrefixPoint36s H s store domain) :
    kindCoinRole65 (prefixPointKind36s p) = siteCoin69 (prefixPointSite36s p).2 := by
  cases p with
  | forest p => exact forest_site_coin69 p
  | start p => rfl
  | row p i bound phase => exact raw_coin_free69 _ phase (semantic_coin_free69 i)

theorem arith_site_coin69 {C D : Type} {H : Hash} {s : CallInputs21 C D} {store : Store}
    (p : ArithPoint36s H s store) :
    kindCoinRole65 (arithPointKind36s p) = siteCoin69 (arithPointSite36s p).2 :=
  raw_coin_free69 _ p.phase (semantic_coin_free69 p.z.row)

theorem query_site_coin69 {C D : Type} {H : Hash} {s : CallInputs21 C D} {store : Store}
    (p : QueryPoint36s H s store) :
    kindCoinRole65 (queryPointKind36s p) = siteCoin69 (queryPointSite36s p).2 := by
  cases p with
  | root p => rfl
  | pair p i bound phase => cases phase <;> rfl

theorem opening_site_coin69 {C D : Type} {H : Hash} {s : CallInputs21 C D} {store : Store}
    {domain : Set Bytes} (p : OpeningSlotPoint36s H s store domain) :
    kindCoinRole65 (openingSlotKind36s p) = siteCoin69 (openingSlotSite36s p).2 := by
  cases p with
  | start p => rfl
  | salt p => exact prelude_site_coin69 p
  | tree p => exact forest_site_coin69 p
  | tail p =>
    cases p with
    | row p => exact raw_coin_free69 _ p.phase (opening_coin_free69 (27+p.row))
    | rho p => exact raw_coin_free69 .open32 p.phase rfl
    | query p => exact query_site_coin69 p
#print axioms prelude_site_coin69
#print axioms forest_site_coin69
#print axioms prefix_site_coin69
#print axioms arith_site_coin69
#print axioms query_site_coin69
#print axioms opening_site_coin69
end PTOP.AspisPrivacyCertificate62
