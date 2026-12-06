import AspisPrivacyCertificate63_69gl
noncomputable section
namespace PTOP.AspisPrivacyCertificate62
open PTOP.ComposeFactor38P PTOP.AspisPrivacyCertificate58dP
open PTOP.ComposeTerminal31P PTOP.ComposeFactor33P PTOP.ComposeWidths35P PTOP.ComposeSeparation36sP
open PTOP.AspisPrivacyCertificate50P PTOP.AspisPrivacyCertificate57cP PTOP.AspisPrivacyCertificate57fP
open PVSim PVSim.Causal PVSim.Prelude
open AspisV8R19.DuplexFrames AspisV8R19.SourceDuplexStep AspisV8R19.MemoizedProgramLaw
attribute [local instance] Classical.propDecidable Classical.decEq
set_option autoImplicit false
set_option maxRecDepth 4096
attribute [local irreducible] sourceHash35 guarded33 sim62
/-- The physical first-touch flag list is exactly cache consumption
reconstructed from the actual native log. No Good or cross-run premise. -/
theorem native_trace_flags69 {C D Pi : Type} (s0 : CallInputs21 C D) (store : Store)
    (publish0 : Publication → Pi) (x : ↥(AD57 s0 store) → State) (u : J57 → State) :
    (AspisRR.Round147.trace (fun b => b = s0.publicInput.pubBytes) (sharedHash62 s0 store x)
      (tapeOf58 u) (hitCode62 s0 store publish0 (jointCoins62 u)) (fun _ => none) 0).map Prod.snd =
    logConsumed66 (fun b => b = s0.publicInput.pubBytes) (fun _ => none)
      (sim62 s0 store publish0 (sharedHash62 s0 store x) u).1 := by
  let s := withCoins50 s0 (jointCoins62 u)
  have native_log_added : (eval (nativeHash68 s0 store x u) (honestCallGuarded21 s store)).1 =
      (sim62 s0 store publish0 (sharedHash62 s0 store x) u).1 := by
    rw [labelled_guarded_native36s]
    exact (sim_native_history68 s0 store publish0 x u).symm
  have fit_added := sim_log_fits68 s0 store publish0 (sharedHash62 s0 store x) u
  rw [← native_log_added] at fit_added
  have flags_added := trace_fits66 (fun b => b = s0.publicInput.pubBytes) (sharedHash62 s0 store x)
    (nativeHash68 s0 store x u) (tapeOf58 u) (honestCallGuarded21 s store) (fun _ => none) 0 fit_added
  rw [native_log_added] at flags_added
  rw [hitCode_def63]
  unfold extendedCode62
  rw [trace_outputProgram66,erase_honest38]
  exact flags_added

/-- Physical source consumption at every index is invariant under the
original Good/class/overlap hypotheses. No consumption or label premise. -/
theorem native_consumed_same_class69 {C D Pi : Type} (s0 : CallInputs21 C D) (store : Store)
    (publish0 : Publication → Pi) (x : ↥(AD57 s0 store) → State) (u v : J57 → State)
    (guard_added : sourcePublicCheck s0.publicInput = true) (precheck_added : publicPrecheck21 s0 = true)
    (c2width_added : ∀ (r : Ready) (hs : List Semantic.Q) (j : Nat),
      ((backbone21 s0).encodeC2 r hs j).length = 128)
    (left_good_added : Good65 s0 store publish0 Dc67 x u)
    (right_good_added : Good65 s0 store publish0 Dc67 x v)
    (class_added : classMap62 s0 store x u = classMap62 s0 store x v)
    (overlap_added : ∀ j, j ∉ commonInventory69 s0 store publish0 x u →
      j ∉ commonInventory69 s0 store publish0 x v → u j = v j) (i : Nat) :
    tapeConsumed64 s0 store publish0 x u i ↔ tapeConsumed64 s0 store publish0 x v i := by
  have flags_added := native_cache_same_class69 s0 store publish0 x u v guard_added precheck_added c2width_added
    left_good_added right_good_added class_added overlap_added
  rw [← native_trace_flags69 s0 store publish0 x u,← native_trace_flags69 s0 store publish0 x v] at flags_added
  unfold tapeConsumed64
  have at_added := congrArg (fun bs : List Bool => bs[i]?) flags_added
  simp only [List.getElem?_map] at at_added
  rw [at_added]
#print axioms native_trace_flags69
#print axioms native_consumed_same_class69
end PTOP.AspisPrivacyCertificate62
