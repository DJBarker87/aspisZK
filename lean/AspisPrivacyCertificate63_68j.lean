import AspisPrivacyCertificate63_68i

noncomputable section
open Classical
namespace PTOP.AspisPrivacyCertificate62
open PTOP.ComposeTerminal31P PTOP.ComposeSeparation36sP PTOP.ComposeWidths35P
open PTOP.AspisPrivacyCertificate56gP
open PTOP.AspisPrivacyCertificate50P PTOP.AspisPrivacyCertificate57cP
open PTOP.AspisPrivacyCertificate57fP PTOP.AspisPrivacyCertificate58dP
open PVSim PVSim.Causal PVSim.Prelude
open AspisV8R19.DuplexFrames AspisV8R19.SourceDuplexStep
open AspisV8R19.MemoizedProgramLaw AspisV8PairedCommitment
attribute [local instance] Classical.propDecidable Classical.decEq
set_option autoImplicit false
set_option maxRecDepth 4096
set_option maxHeartbeats 800000

theorem sim_sanity_log68 {C D Pi : Type} (s0 : CallInputs21 C D) (publish0 : Publication → Pi)
    (precheck_added : publicPrecheck21 s0 = true)
    (available0_added : (s0.data 0).available 0 = true)
    (available1_added : (s0.data 1).available 0 = true) (changed : Bool) :
    (sim62 s0 sanityStore68 publish0 (sharedHash62 s0 sanityStore68 (fun _ => word36s 7))
      (sanityPoint68 changed)).1 = sanityLog68 s0.publicInput s0.variant changed := by
  rw [sim_fits_log64 s0 sanityStore68 publish0 (fun _ => word36s 7) (sanityPoint68 changed)
    (sanityHash68 s0.publicInput s0.variant)
    (sanity_native_fits68 s0 precheck_added available0_added available1_added changed)]
  exact (native_sanity68 s0 precheck_added available0_added available1_added changed).1

theorem sim_sanity_terminal68 {C D Pi : Type} (s0 : CallInputs21 C D) (publish0 : Publication → Pi)
    (precheck_added : publicPrecheck21 s0 = true)
    (available0_added : (s0.data 0).available 0 = true)
    (available1_added : (s0.data 1).available 0 = true) (changed : Bool) :
    (sim62 s0 sanityStore68 publish0 (sharedHash62 s0 sanityStore68 (fun _ => word36s 7))
      (sanityPoint68 changed)).2 = some (.inl .reservation) := by
  exact sim_fits_terminal64 s0 sanityStore68 publish0 (fun _ => word36s 7) (sanityPoint68 changed)
    (sanityHash68 s0.publicInput s0.variant) .reservation
    (sanity_native_fits68 s0 precheck_added available0_added available1_added changed)
    (native_sanity68 s0 precheck_added available0_added available1_added changed).2.1

theorem sanity_same_class68 {C D : Type} (s0 : CallInputs21 C D)
    (precheck_added : publicPrecheck21 s0 = true)
    (available0_added : (s0.data 0).available 0 = true)
    (available1_added : (s0.data 1).available 0 = true) :
    classMap62 s0 sanityStore68 (fun _ => word36s 7) (sanityPoint68 false) =
      classMap62 s0 sanityStore68 (fun _ => word36s 7) (sanityPoint68 true) := by
  exact classMap_fits_congr64 s0 sanityStore68 (fun _ => word36s 7) (sanityPoint68 false) (sanityPoint68 true)
    (sanityHash68 s0.publicInput s0.variant) (sanityHash68 s0.publicInput s0.variant) precheck_added
    (sanity_native_fits68 s0 precheck_added available0_added available1_added false)
    (sanity_native_fits68 s0 precheck_added available0_added available1_added true)
    ((native_sanity68 s0 precheck_added available0_added available1_added false).2.2.trans
      (native_sanity68 s0 precheck_added available0_added available1_added true).2.2.symm)

/-- Both physical patterns are identical; the second precommit is fresh.
This fixes exactly the twentieth-pass cached/fresh test on distinct nonces. -/
theorem sanity_cache_pattern68 (x : AspisRR.Public) (v : Fin 256)
    (guard_added : sourcePublicCheck x = true) (changed : Bool) :
    logConsumed66 (fun b => b = x.pubBytes) (fun _ => none) (sanityLog68 x v changed) =
      [false,true,true,true,true,false,true] := by
  let a : Fin 7 → Bytes := fun i => (sanityFrame68 x v i).address
  have inj_added : Function.Injective a := sanityFrame_injective68 x v guard_added
  have eq_added (i j : Fin 7) : a i = a j ↔ i = j := inj_added.eq_iff
  rw [sanityLog_explicit68 x v guard_added changed]
  change logConsumed66 (fun b => b = a 0) (fun _ => none)
    [(a 0,word36s 7),(a 1,indexState66 1),(a 2,indexState66 2),(a 3,rejectBlock64),
      (a 4,secondReject66),(a 0,word36s 7),(a (if changed then 6 else 5),indexState66 6)] = _
  cases changed <;> simp [logConsumed66,put,eq_added]

/-- Direct test of the weakened output comparison on two Good, same-class
endpoints changing only one nonce. This input takes a reservation terminal;
it does not provide the separate requested successful-publication test. -/
theorem distinct_retry_sanity68 {C D Pi : Type} (s0 : CallInputs21 C D)
    (publish0 : Publication → Pi) (precheck_added : publicPrecheck21 s0 = true)
    (available0_added : (s0.data 0).available 0 = true)
    (available1_added : (s0.data 1).available 0 = true) :
    let x : ↥(AD57 s0 sanityStore68) → State := fun _ => word36s 7
    Good65 s0 sanityStore68 publish0 Dc67 x (sanityPoint68 false) ∧
    Good65 s0 sanityStore68 publish0 Dc67 x (sanityPoint68 true) ∧
    classMap62 s0 sanityStore68 x (sanityPoint68 false) = classMap62 s0 sanityStore68 x (sanityPoint68 true) ∧
    (sim62 s0 sanityStore68 publish0 (sharedHash62 s0 sanityStore68 x) (sanityPoint68 false)).2 =
      (sim62 s0 sanityStore68 publish0 (sharedHash62 s0 sanityStore68 x) (sanityPoint68 true)).2 ∧
    (∀ j, j ≠ .inr (1,.nonce) → sanityPoint68 false j = sanityPoint68 true j) ∧
    (∀ changed, logConsumed66 (fun b => b = s0.publicInput.pubBytes) (fun _ => none)
      (sim62 s0 sanityStore68 publish0 (sharedHash62 s0 sanityStore68 x) (sanityPoint68 changed)).1 =
      [false,true,true,true,true,false,true]) := by
  dsimp only
  refine ⟨sanityPoint_good68 _ _ _ _ false,sanityPoint_good68 _ _ _ _ true,
    sanity_same_class68 s0 precheck_added available0_added available1_added,?_,sanityPoint_outside68,?_⟩
  · rw [sim_sanity_terminal68 s0 publish0 precheck_added available0_added available1_added false,
      sim_sanity_terminal68 s0 publish0 precheck_added available0_added available1_added true]
  · intro changed
    rw [sim_sanity_log68 s0 publish0 precheck_added available0_added available1_added changed]
    exact sanity_cache_pattern68 _ _ (Bool.and_eq_true_iff.mp precheck_added).2 changed

/-- Run the same test with the final publication callback enabled or disabled.
Both executions terminate earlier on reservation; no publishing run is claimed. -/
def publicationSwitch68 {C D : Type} (s : CallInputs21 C D) (enabled : Bool) : CallInputs21 C D :=
  {s with publicCheck := fun _ => enabled}

theorem sanity_publication_switch68 {C D Pi : Type} (s0 : CallInputs21 C D)
    (publish0 : Publication → Pi) (enabled changed : Bool)
    (precheck_added : publicPrecheck21 s0 = true)
    (available0_added : (s0.data 0).available 0 = true)
    (available1_added : (s0.data 1).available 0 = true) :
    (sim62 (publicationSwitch68 s0 enabled) sanityStore68 publish0
      (sharedHash62 (publicationSwitch68 s0 enabled) sanityStore68 (fun _ => word36s 7))
      (sanityPoint68 changed)).2 = some (.inl .reservation) :=
  sim_sanity_terminal68 (publicationSwitch68 s0 enabled) publish0 precheck_added available0_added available1_added changed

#print axioms sim_sanity_log68
#print axioms sim_sanity_terminal68
#print axioms sanity_same_class68
#print axioms sanity_cache_pattern68
#print axioms distinct_retry_sanity68
#print axioms sanity_publication_switch68
end PTOP.AspisPrivacyCertificate62
