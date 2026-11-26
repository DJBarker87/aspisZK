import AspisPrivacyCertificate63_69la
noncomputable section
namespace PTOP.AspisPrivacyCertificate62
open PTOP.ComposeMemo29P PTOP.ComposeCollision30P
open PTOP.ComposeFactor38P
open PTOP.ComposeTerminal31P PTOP.ComposeFactor33P PTOP.ComposeWidths35P PTOP.ComposeSeparation36sP
open PTOP.AspisPrivacyCertificate56dP PTOP.AspisPrivacyCertificate56eP
open PTOP.AspisPrivacyCertificate50P PTOP.AspisPrivacyCertificate56aP PTOP.AspisPrivacyCertificate56gP
open PTOP.AspisPrivacyCertificate57aP PTOP.AspisPrivacyCertificate57cP PTOP.AspisPrivacyCertificate57fP
open AspisV8R19.MemoizedProgramLaw
open AspisRR.Fixed
open PVSim PVSim.Causal PVSim.Prelude
open AspisV8R19.DuplexFrames AspisV8R19.SourceDuplexStep
attribute [local instance] Classical.propDecidable Classical.decEq
set_option autoImplicit false
set_option maxRecDepth 4096
attribute [local irreducible] sourceHash35 guarded33 sim62
/-- Pure orbit label independent of the point's bound proof. -/
def queryOrbitSite69 : Nat → Site33
  | 0 => .queryAbsorb
  | n+1 => .queryPair n 1

/-- Canonical original query predecessor site; the scanner phase does not alter it. -/
def queryOperandSite69 {C D : Type} {H : Hash} {s : CallInputs21 C D} {store : Store} :
    QueryPoint36s H s store → Nat × Site33
  | .root p => (p.attempt,.opening 30 2)
  | .pair p i _ _ => (p.attempt,queryOrbitSite69 i)

/-- Query labels determine their designated predecessor labels. -/
theorem query_operand_site_pair69 {C D C' D' : Type} {H H' : Hash}
    {s : CallInputs21 C D} {s' : CallInputs21 C' D'} {store store' : Store}
    (p : QueryPoint36s H s store) (q : QueryPoint36s H' s' store')
    (site_added : queryPointSite36s p = queryPointSite36s q) :
    queryOperandSite69 p = queryOperandSite69 q := by
  cases p with
  | root p =>
    cases q with
    | root q => exact congrArg (fun k => (k,Site33.opening 30 2)) (congrArg Prod.fst site_added)
    | pair q i ib phase => exact Site33.noConfusion (congrArg Prod.snd site_added)
  | pair p i ib phase =>
    cases q with
    | root q => exact Site33.noConfusion (congrArg Prod.snd site_added)
    | pair q j jb phase' =>
      have attempts_added : p.attempt = q.attempt := congrArg Prod.fst site_added
      have index_added := (Site33.queryPair.inj (congrArg Prod.snd site_added)).1
      change (p.attempt,queryOrbitSite69 i) = (q.attempt,queryOrbitSite69 j)
      rw [attempts_added,index_added]

/-- All original query operands have their domain, exact singleton and native source label. -/
theorem query_operand_read_site69 {C D : Type} (s : CallInputs21 C D) (store : Store)
    (cut : CallResult21) (tape : Fin 28427056 → State) (sigma : ↥(sourceShared35 s store) → State)
    (guard_added : sourcePublicCheck s.publicInput = true)
    (precheck_added : publicPrecheck21 s = true)
    (c2width_added : ∀ (r : Ready) (hs : List Semantic.Q) (j : Nat),
      ((backbone21 s).encodeC2 r hs j).length = 128)
    (safe_added : ¬sourceBad35 s store cut tape sigma)
    (p : QueryPoint36s (sourceHash35 s store cut tape sigma) s store) :
    ∃ b, b ∈ sourceWhole35 s store cut tape sigma ∧
      windows56 s.publicInput.pubBytes.length (queryPointAddress36s p) = [sourceHash35 s store cut tape sigma b] ∧
      ∀ e : (Occurrence33 × Bytes) × State,
      e ∈ (eval (nativeLabelHash36s (sourceHash35 s store cut tape sigma)) (guarded33 s store)).1 →
      e.1.2 = b → callSite36s e.1.1 = queryOperandSite69 p := by
  have windows_added := query_window_value69 guard_added p
  cases p with
  | root p =>
    obtain ⟨q,whole_added,site_added,state_added⟩ := query_root_operand_point69 s store cut tape sigma precheck_added p
    refine ⟨openingPointAddress36s q,whole_added,windows_added.trans (congrArg (fun st : State => [st]) state_added),?_⟩
    intro e read_added address_added
    exact (native_opening_row_read_site69 s store cut tape sigma guard_added precheck_added c2width_added safe_added
      q e read_added address_added).trans site_added
  | pair p i ib phase =>
    obtain ⟨q,whole_added,site_added,state_added⟩ := query_orbit_operand_point69 s store cut tape sigma precheck_added p i (by omega)
    refine ⟨queryPointAddress36s q,whole_added,windows_added.trans (congrArg (fun st : State => [st]) state_added),?_⟩
    intro e read_added address_added
    exact (native_query_read_site69 s store cut tape sigma guard_added precheck_added c2width_added safe_added
      q e read_added address_added).trans (site_added.trans (by cases i <;> rfl))

#print axioms query_operand_site_pair69
#print axioms query_operand_read_site69
end PTOP.AspisPrivacyCertificate62
