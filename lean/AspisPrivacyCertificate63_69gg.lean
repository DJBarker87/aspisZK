import AspisPrivacyCertificate63_69cw
noncomputable section
namespace PTOP.AspisPrivacyCertificate62
open PTOP.ComposeTerminal31P PTOP.ComposeFactor33P PTOP.ComposeWidths35P PTOP.ComposeSeparation36sP PTOP.ComposeCollision30P
open PVSim PVSim.Causal PVSim.Prelude
open AspisV8R19.DuplexFrames AspisV8R19.SourceDuplexStep AspisV8R19.MemoizedProgramLaw
attribute [local instance] Classical.propDecidable Classical.decEq
set_option autoImplicit false
set_option maxRecDepth 4096
/-- Whole-answer role determined by the original semantic site; this is a
classification of existing labels, not a changed inventory or producer. -/
def siteWhole69 : Site33 → Option WholeKind30
  | .statement | .maskBlock _ | .dBlock _ => none
  | .precommit | .poolBinding => some .binding
  | .maskSeed | .sourceSeed | .dSeed => some .seed
  | .salt _ _ => some .salt
  | .leaf _ _ | .internal _ _ => some .digest
  | .semantic _ phase | .opening _ phase => if phase = 1 then none else some .transcriptState
  | .queryPair _ phase => if phase = 0 then none else some .transcriptState
  | _ => some .transcriptState
/-- The generic raw three-phase constructor has its original whole role.
ADDED kind_added is only the explicit base constructor classification. -/
theorem raw_whole_kind69 (kind : Kind35) (phase : Fin 3)
    (kind_added : wholeKind35 kind = some .transcriptState) :
    wholeKind35 (rawPhaseKind36s kind phase) =
      if phase.val = 1 then none else some .transcriptState := by
  fin_cases phase
  · exact kind_added
  · rfl
  · rfl
/-- Prelude constructor classification from its original site. -/
theorem prelude_site_whole69 {C D : Type} {H : Hash} {s : CallInputs21 C D} {store : Store}
    (p : PreludePoint36s H s store) :
    wholeKind35 (preludePointKind36s p) = siteWhole69 (preludePointSite36s p).2 := by
  cases p <;> rfl
/-- All three tree flavours, leaves and internal nodes have digest role. -/
theorem forest_site_whole69 {C D : Type} {H : Hash} {s : CallInputs21 C D} {store : Store}
    {domain : Set Bytes} (p : ForestPoint36s H s store domain) :
    wholeKind35 (forestPointKind36s p) = siteWhole69 (forestPointSite36s p).2 := by
  unfold forestPointKind36s forestPointSite36s treeSite33
  split_ifs <;> cases p.source.tree <;> rfl
/-- Prefix trees and semantic rows use only their original site roles. -/
theorem prefix_site_whole69 {C D : Type} {H : Hash} {s : CallInputs21 C D} {store : Store}
    {domain : Set Bytes} (p : PrefixPoint36s H s store domain) :
    wholeKind35 (prefixPointKind36s p) = siteWhole69 (prefixPointSite36s p).2 := by
  cases p with
  | forest p => exact forest_site_whole69 p
  | start p => rfl
  | row p i bound phase => exact raw_whole_kind69 _ phase (semantic_kind_whole35 i)
/-- Arithmetic row base kinds all have the same transcript-state role. -/
theorem arith_site_whole69 {C D : Type} {H : Hash} {s : CallInputs21 C D} {store : Store}
    (p : ArithPoint36s H s store) :
    wholeKind35 (arithPointKind36s p) = siteWhole69 (arithPointSite36s p).2 :=
  raw_whole_kind69 _ p.phase (semantic_kind_whole35 p.z.row)
/-- Query squeeze/advance roles retain the original bool phase. -/
theorem query_site_whole69 {C D : Type} {H : Hash} {s : CallInputs21 C D} {store : Store}
    (p : QueryPoint36s H s store) :
    wholeKind35 (queryPointKind36s p) = siteWhole69 (queryPointSite36s p).2 := by
  cases p with
  | root p => rfl
  | pair p i bound phase => cases phase <;> rfl
/-- Every actual opening point has the whole role of its existing site. -/
theorem opening_site_whole69 {C D : Type} {H : Hash} {s : CallInputs21 C D} {store : Store}
    {domain : Set Bytes} (p : OpeningSlotPoint36s H s store domain) :
    wholeKind35 (openingSlotKind36s p) = siteWhole69 (openingSlotSite36s p).2 := by
  cases p with
  | start p => rfl
  | salt p => exact prelude_site_whole69 p
  | tree p => exact forest_site_whole69 p
  | tail p =>
    cases p with
    | row p => exact raw_whole_kind69 _ p.phase (opening_kind_whole35 (27+p.row))
    | rho p => exact raw_whole_kind69 .open32 p.phase rfl
    | query p => exact query_site_whole69 p
#print axioms raw_whole_kind69
#print axioms prelude_site_whole69
#print axioms forest_site_whole69
#print axioms prefix_site_whole69
#print axioms arith_site_whole69
#print axioms query_site_whole69
#print axioms opening_site_whole69
end PTOP.AspisPrivacyCertificate62
