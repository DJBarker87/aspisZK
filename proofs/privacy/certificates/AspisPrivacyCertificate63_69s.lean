import AspisPrivacyCertificate63_69p

noncomputable section
namespace PTOP.AspisPrivacyCertificate62
open PTOP.ComposeTerminal31P PTOP.ComposeFactor33P PTOP.ComposeFactor38P
open PTOP.ComposeWidths35P PTOP.ComposeSeparation36sP
open PTOP.AspisPrivacyCertificate50P PTOP.AspisPrivacyCertificate57cP
open PTOP.AspisPrivacyCertificate57fP PTOP.AspisPrivacyCertificate58dP
open PVSim PVSim.Causal PVSim.Prelude PrivacyGame PrivacyGame.Chain
open AspisV8R19.DuplexFrames AspisV8R19.SourceDuplexStep
open AspisV8R19.MemoizedProgramLaw
attribute [local instance] Classical.propDecidable Classical.decEq
set_option autoImplicit false
attribute [local irreducible] guarded33 sim62 sourceHash35

/-- Internal output selection preserves the complete native chronological log. -/
theorem extended_native_log69 {C D Pi : Type} (s : CallInputs21 C D) (store : Store)
    (publish0 : Publication → Pi) (H : Hash) :
    (eval H (erase33 (extendedCode62 s store publish0))).1 =
      (eval H (honestCallGuarded21 s store)).1 := by
  rw [erase_eval36s,extendedCode62,eval_outputProgram63]
  exact (congrArg Prod.fst (labelled_guarded_native36s H s store)).symm

/-- General native direct-reader identity for the simulator, including the
publication and all carried replay pairs. It adds no run/fit premise. -/
theorem sim_native_emission69 {C D Pi : Type} (s0 : CallInputs21 C D) (store : Store)
    (publish0 : Publication → Pi) (x : ↥(AD57 s0 store) → State) (u : J57 → State) :
    (sim62 s0 store publish0 (sharedHash62 s0 store x) u).2 =
      some (nativeEmitX62 (withCoins50 s0 (jointCoins62 u)) publish0 (nativeHash68 s0 store x u)
        (eval (nativeLabelHash36s (nativeHash68 s0 store x u))
          (guarded33 (withCoins50 s0 (jointCoins62 u)) store))) := by
  let s := withCoins50 s0 (jointCoins62 u)
  let H := nativeHash68 s0 store x u
  have fits_added := sim_log_fits68 s0 store publish0 (sharedHash62 s0 store x) u
  have log_added := sim_source_log65 s0 store publish0 (sharedHash62 s0 store x) u
  rw [sharedHash_anchor64] at log_added
  change (sim62 s0 store publish0 (sharedHash62 s0 store x) u).1 =
    (eval H (honestCallGuarded21 s store)).1 at log_added
  rw [log_added,← extended_native_log69 s store publish0 H] at fits_added
  have fit_added := memo_eval_fit64 (fun b => b = s0.publicInput.pubBytes)
    (sharedHash62 s0 store x) H (tapeOf58 u) (erase33 (extendedCode62 s store publish0))
    (fun _ => none) 0 fits_added
  rw [sim_code63]
  unfold AspisRR.Round147.run
  rw [AspisRR.Round146.direct_fresh]
  rw [fit_added]
  rw [erase_eval36s]
  exact congrArg some (native_extended_eval63 s0 store publish0 (jointCoins62 u) H)

#print axioms extended_native_log69
#print axioms sim_native_emission69
end PTOP.AspisPrivacyCertificate62
