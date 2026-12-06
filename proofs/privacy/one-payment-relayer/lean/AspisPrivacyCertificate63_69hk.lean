import AspisPrivacyCertificate63_69hi
noncomputable section
namespace PTOP.AspisPrivacyCertificate62
open PTOP.ComposeFactor38P
open PTOP.ComposeTerminal31P PTOP.ComposeFactor33P PTOP.ComposeWidths35P PTOP.ComposeSeparation36sP
open PTOP.AspisPrivacyCertificate50P PTOP.AspisPrivacyCertificate56aP PTOP.AspisPrivacyCertificate56gP
open PTOP.AspisPrivacyCertificate57aP PTOP.AspisPrivacyCertificate57cP PTOP.AspisPrivacyCertificate57fP
open AspisV8R19.MemoizedProgramLaw
open PVSim PVSim.Causal PVSim.Prelude
open AspisV8R19.DuplexFrames AspisV8R19.SourceDuplexStep
attribute [local instance] Classical.propDecidable Classical.decEq
set_option autoImplicit false
set_option maxRecDepth 4096
attribute [local irreducible] sourceHash35 guarded33 sim62
/-- Every original prelude answer predecessor belongs to the ACTUAL source
whole domain. This attaches the pure dependency edge to native execution;
ADDED source equality is only the local predecessor constructor equation. -/
theorem prelude_predecessor_whole69 {C D : Type} (s : CallInputs21 C D) (store : Store)
    (cut : CallResult21) (tape : Fin 28423216 → State) (sigma : ↥(sourceShared35 s store) → State)
    (guard_added : sourcePublicCheck s.publicInput = true)
    (precheck_added : publicPrecheck21 s = true)
    (p q : PreludePoint36s (sourceHash35 s store cut tape sigma) s store)
    (source_added : preludeAnswerSource69 p = some q) :
    (preludePointFrame36s q).address ∈ sourceWhole35 s store cut tape sigma := by
  cases p with
  | maskBlock e i bound =>
    have q_added : PreludePoint36s.maskSeed e = q := Option.some.inj source_added
    subst q
    exact source_mask_domain35 s store cut tape sigma guard_added precheck_added
      e.attempt e.target e.reached e.entry
  | dSeed e =>
    have q_added : PreludePoint36s.sourceSeed e.source = q := Option.some.inj source_added
    subst q
    exact (source_derivation_domains35 s store cut tape sigma guard_added precheck_added
      e.source.attempt e.source.target e.source.reached e.source.entry e.maskWords e.maskOk).1
  | dBlock e i bound =>
    have q_added : PreludePoint36s.dSeed e = q := Option.some.inj source_added
    subst q
    exact (source_derivation_domains35 s store cut tape sigma guard_added precheck_added
      e.source.attempt e.source.target e.source.reached e.source.entry e.maskWords e.maskOk).2.2
  | _ => cases source_added
#print axioms prelude_predecessor_whole69
end PTOP.AspisPrivacyCertificate62
