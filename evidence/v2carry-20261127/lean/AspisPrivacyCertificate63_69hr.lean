import AspisPrivacyCertificate63_69hw
import AspisPrivacyCertificate63_69hp
import AspisPrivacyCertificate63_69hq
import AspisPrivacyCertificate63_69hj
noncomputable section
namespace PTOP.AspisPrivacyCertificate62
open PTOP.ComposeMemo29P PTOP.ComposeCollision30P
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
/-- Every prelude predecessor is attached to its exact ORIGINAL native
label and literal address. ADDED predecessor equality is a local constructor
fact; precheck is the original public validity input. -/
theorem native_prelude_predecessor_label69 {C D : Type} (s0 : CallInputs21 C D) (store : Store)
    (x : ↥(AD57 s0 store) → State) (u : J57 → State)
    (precheck_added : publicPrecheck21 s0 = true)
    (p q : PreludePoint36s (nativeHash68 s0 store x u) (withCoins50 s0 (jointCoins62 u)) store)
    (source_added : preludeAnswerSource69 p = some q) :
    ∃ e ∈ nativeHistory68 s0 store x u,
      e.1.2 = (preludePointFrame36s q).address ∧ callSite36s e.1.1 = preludePointSite36s q := by
  let H := nativeHash68 s0 store x u
  let s := withCoins50 s0 (jointCoins62 u)
  cases p with
  | maskBlock entry index bound =>
    have q_added : PreludePoint36s.maskSeed entry = q := Option.some.inj source_added
    subst q
    let d := sourceEntryData36s H s store entry
    let ctx := entryContext35 H d s0.publicInput entry.entry
    refine ⟨(((entry.attempt,.maskSeed,0),(maskFrame ctx entry.entry.sec.root).address),
      H (maskFrame ctx entry.entry.sec.root).address),?_,rfl,rfl⟩
    apply native_material_member69 s0 store x u precheck_added entry
    exact material_mask_source_read69 H entry.attempt d.encoder d.witness ctx entry.entry.sec entry.entry.nextStore
  | dSeed entry =>
    have q_added : PreludePoint36s.sourceSeed entry.source = q := Option.some.inj source_added
    subst q
    let d := sourceEntryData36s H s store entry.source
    let ctx := entryContext35 H d s0.publicInput entry.source.entry
    have mask_added : (eval H (streamCode false (H (maskFrame ctx entry.source.entry.sec.root).address)
        21345 initial)).2.value = some entry.maskWords := by
      exact sourceD_mask_receipt69 entry
    refine ⟨(((entry.source.attempt,.sourceBinding,0),(sourceFrame ctx entry.source.entry.sec.root).address),
      H (sourceFrame ctx entry.source.entry.sec.root).address),?_,rfl,rfl⟩
    apply native_material_member69 s0 store x u precheck_added entry.source
    exact (material_derivation_source_reads69 H entry.source.attempt d.encoder d.witness ctx
      entry.source.entry.sec entry.source.entry.nextStore entry.maskWords mask_added).1
  | dBlock entry index bound =>
    have q_added : PreludePoint36s.dSeed entry = q := Option.some.inj source_added
    subst q
    let d := sourceEntryData36s H s store entry.source
    let ctx := entryContext35 H d s0.publicInput entry.source.entry
    have mask_added : (eval H (streamCode false (H (maskFrame ctx entry.source.entry.sec.root).address)
        21345 initial)).2.value = some entry.maskWords := by
      exact sourceD_mask_receipt69 entry
    let address := (ExtraFrame.dSeed (H (bindingFrame ctx).address) (H (sourceFrame ctx entry.source.entry.sec.root).address)).address
    refine ⟨(((entry.source.attempt,.dSeed,0),address),H address),?_,rfl,rfl⟩
    apply native_material_member69 s0 store x u precheck_added entry.source
    exact (material_derivation_source_reads69 H entry.source.attempt d.encoder d.witness ctx
      entry.source.entry.sec entry.source.entry.nextStore entry.maskWords mask_added).2
  | _ => cases source_added
#print axioms native_prelude_predecessor_label69
end PTOP.AspisPrivacyCertificate62
