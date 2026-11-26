import AspisPrivacyCertificate63_68bd

noncomputable section
namespace PTOP.AspisPrivacyCertificate62
open PTOP.ComposeTerminal31P PTOP.ComposeFactor33P PTOP.ComposeSeparation36sP PTOP.ComposeWidths35P
open PTOP.AspisPrivacyCertificate50P PTOP.AspisPrivacyCertificate57cP PTOP.AspisPrivacyCertificate57fP
open PTOP.AspisPrivacyCertificate58dP
open PVSim PVSim.Causal PVSim.Prelude
open AspisV8R19.DuplexFrames AspisV8R19.SourceDuplexStep
open AspisV8R19.MemoizedProgramLaw
attribute [local instance] Classical.propDecidable Classical.decEq
set_option autoImplicit false
set_option maxHeartbeats 800000
set_option maxRecDepth 4096
attribute [local irreducible] sim62 sourceHash35

theorem sim_log_fits68 {C D Pi : Type} (s0 : CallInputs21 C D) (store : Store)
    (publish0 : Publication → Pi) (H : Hash) (u : J57 → State) :
    memoFits64 (fun a => a = s0.publicInput.pubBytes) H (tapeOf58 u) (fun _ => none) 0
      (sim62 s0 store publish0 H u).1 := by
  rw [sim62_log58]
  unfold sim58 AspisRR.Round147.run
  rw [AspisRR.Round146.direct_fresh]
  exact direct_log_fits68 _ _ _ _ _ _

theorem sim_fresh_value68 {C D Pi : Type} (s0 : CallInputs21 C D) (store : Store)
    (publish0 : Publication → Pi) (H : Hash) (u : J57 → State)
    (i : Nat) (range_added : i < 28427056) (a : Bytes) (b : State)
    (read_added : (sim62 s0 store publish0 H u).1[i]? = some (a,b))
    (nonshared_added : a ≠ s0.publicInput.pubBytes)
    (fresh_added : cacheAfter67 (fun _ => none) ((sim62 s0 store publish0 H u).1.take i) a = none) :
    b = u (.inl ⟨i,range_added⟩) := by
  have value_added := fitting_slot_value68 (fun a => a = s0.publicInput.pubBytes) H (tapeOf58 u)
    (sim62 s0 store publish0 H u).1 (fun _ => none) 0 i a b (sim_log_fits68 s0 store publish0 H u) read_added
  simpa only [fresh_added,Option.getD_none,if_neg nonshared_added,Nat.zero_add,tapeOf58,dif_pos range_added]
    using value_added.symm

theorem distinct_nonbinding_fresh68 {C D Pi : Type} (s0 : CallInputs21 C D) (store : Store)
    (publish0 : Publication → Pi) (x : ↥(AD57 s0 store) → State) (u : J57 → State)
    (guard_added : sourcePublicCheck s0.publicInput = true) (precheck_added : publicPrecheck21 s0 = true)
    (c2width_added : ∀ (r : Ready) (hs : List Semantic.Q) (j : Nat),
      ((backbone21 s0).encodeC2 r hs j).length = 128)
    (good_added : Good65 s0 store publish0 Dc67 x u) (i : Nat) (a : (Occurrence33 × Bytes) × State)
    (read_added : (nativeHistory68 s0 store x u)[i]? = some a)
    (nonshared_added : a.1.2 ≠ s0.publicInput.pubBytes)
    (nonbinding_added : (callSite36s a.1.1).2 ≠ .poolBinding) :
    cacheAfter67 (fun _ => none)
      ((sim62 s0 store publish0 (sharedHash62 s0 store x) u).1.take i) a.1.2 = none := by
  by_contra cached_added
  obtain ⟨j,b,_,_,_,_,binding_added,_⟩ := distinct_cached_structural68 s0 store publish0 x u
    guard_added precheck_added c2width_added good_added i a read_added nonshared_added cached_added
  exact nonbinding_added binding_added

/-- Every non-shared non-binding read of the actual Good/distinct native
history is a fresh tape draw at its physical index. Cached binding rereads
remain governed by the earliest-producer theorem. -/
theorem native_nonbinding_value68 {C D Pi : Type} (s0 : CallInputs21 C D) (store : Store)
    (publish0 : Publication → Pi) (x : ↥(AD57 s0 store) → State) (u : J57 → State)
    (guard_added : sourcePublicCheck s0.publicInput = true) (precheck_added : publicPrecheck21 s0 = true)
    (c2width_added : ∀ (r : Ready) (hs : List Semantic.Q) (j : Nat),
      ((backbone21 s0).encodeC2 r hs j).length = 128)
    (good_added : Good65 s0 store publish0 Dc67 x u)
    (i : Nat) (range_added : i < 28427056) (a : (Occurrence33 × Bytes) × State)
    (read_added : (nativeHistory68 s0 store x u)[i]? = some a)
    (nonshared_added : a.1.2 ≠ s0.publicInput.pubBytes)
    (nonbinding_added : (callSite36s a.1.1).2 ≠ .poolBinding) :
    a.2 = u (.inl ⟨i,range_added⟩) := by
  have fresh_added := distinct_nonbinding_fresh68 s0 store publish0 x u guard_added precheck_added
    c2width_added good_added i a read_added nonshared_added nonbinding_added
  apply sim_fresh_value68 s0 store publish0 (sharedHash62 s0 store x) u i range_added a.1.2 a.2
    _ nonshared_added fresh_added
  rw [sim_native_history68,List.getElem?_map,read_added]
  rfl

#print axioms sim_log_fits68
#print axioms sim_fresh_value68
#print axioms distinct_nonbinding_fresh68
#print axioms native_nonbinding_value68
end PTOP.AspisPrivacyCertificate62
