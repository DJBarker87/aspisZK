import AspisPrivacyCertificate63_69dw
import AspisPrivacyCertificate63_68ck

noncomputable section
namespace PTOP.AspisPrivacyCertificate62
open PTOP.ComposeTerminal31P PTOP.ComposeFactor33P PTOP.ComposeSeparation36sP PTOP.ComposeWidths35P
open PTOP.AspisPrivacyCertificate50P PTOP.AspisPrivacyCertificate57cP PTOP.AspisPrivacyCertificate57fP
open PVSim PVSim.Causal PVSim.Prelude
open AspisV8R19.DuplexFrames AspisV8R19.SourceDuplexStep AspisV8R19.MemoizedProgramLaw AspisV8R19.OracleProgramOps
attribute [local instance] Classical.propDecidable Classical.decEq
set_option autoImplicit false
set_option maxRecDepth 4096
attribute [local irreducible] attempt33 material33

/-- The first native material run starts after exactly two reads. ADDED
entry_added is the actual first-attempt source entry; the history attachment
and starting offset are supplied without a two-endpoint premise. -/
theorem native_first_material_segment69 {C D : Type} (s0 : CallInputs21 C D) (store : Store)
    (x : ↥(AD57 s0 store) → State) (u : J57 → State)
    (precheck_added : publicPrecheck21 s0 = true)
    (entry_added : MaterialEntry35 (nativeHash68 s0 store x u)
      (attemptData7 (backbone21 (withCoins50 s0 (jointCoins62 u))).data 0 store) s0.publicInput) :
    let H := nativeHash68 s0 store x u
    let d := attemptData7 (backbone21 (withCoins50 s0 (jointCoins62 u))).data 0 store
    ∃ header after, nativeHistory68 s0 store x u = header ++
      (eval (nativeLabelHash36s H) (material33 0 d.encoder d.witness
        (entryContext35 H d s0.publicInput entry_added) entry_added.sec entry_added.nextStore)).1 ++ after ∧
      header.length = 2 := by
  dsimp only
  obtain ⟨after,prefix_added⟩ := labelled_prelude_prefix68 (nativeHash68 s0 store x u)
    (withCoins50 s0 (jointCoins62 u)) store precheck_added
  change nativeHistory68 s0 store x u = _ at prefix_added
  obtain ⟨header,material_added,count_added⟩ := prelude_material_segment69
    (nativeHash68 s0 store x u) 0
    (attemptData7 (backbone21 (withCoins50 s0 (jointCoins62 u))).data 0 store) s0.publicInput entry_added
  change (eval (nativeLabelHash36s (nativeHash68 s0 store x u))
    (labelledPrelude36s (withCoins50 s0 (jointCoins62 u)) 0 store)).1 = _ at material_added
  rw [material_added] at prefix_added
  exact ⟨header,after,prefix_added,count_added⟩

#print axioms native_first_material_segment69
end PTOP.AspisPrivacyCertificate62
