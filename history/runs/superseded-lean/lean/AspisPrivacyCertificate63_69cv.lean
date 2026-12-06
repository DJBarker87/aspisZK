import AspisPrivacyCertificate63_69cq

noncomputable section
namespace PTOP.AspisPrivacyCertificate62
open PTOP.ComposeTerminal31P PTOP.ComposeFactor33P PTOP.ComposeFactor38P
open PTOP.ComposeWidths35P PTOP.ComposeSeparation36sP
open PTOP.AspisPrivacyCertificate50P PTOP.AspisPrivacyCertificate57cP PTOP.AspisPrivacyCertificate57fP
open PVSim PVSim.Causal PVSim.Prelude PrivacyGame PrivacyGame.Chain
open AspisV8R19.DuplexFrames AspisV8R19.SourceDuplexStep AspisV8R19.MemoizedProgramLaw
attribute [local instance] Classical.propDecidable Classical.decEq
set_option autoImplicit false
set_option maxRecDepth 4096
attribute [local irreducible] guarded33 sourceHash35

/-- The source position reader is the actual labelled native history at
EVERY joint point. No Good, label comparison or execution premise is added. -/
theorem source_position_eval69 {C D : Type} (s0 : CallInputs21 C D) (store : Store)
    (x : ↥(AD57 s0 store) → State) (u : J57 → State) :
    let s := withCoins50 s0 (jointCoins62 u)
    let sigma : ↥(sourceShared35 s store) → State := fun _ => x (anchor57 s0 store)
    ∃ r, posRun38 (sourceShared35 s store) (enc38 s store) sigma 28427056 (guarded33 s store)
      (fun _ => none) (fun t => u (.inl t)) = some r ∧
      eval (nativeLabelHash36s (nativeHash68 s0 store x u)) (guarded33 s store) =
        (r.evs.map (fun e => (e.ra,e.val)),r.out) := by
  let s := withCoins50 s0 (jointCoins62 u)
  let sigma : ↥(sourceShared35 s store) → State := fun _ => x (anchor57 s0 store)
  let tape : Fin 28427056 → State := fun t => u (.inl t)
  let U : Nat → State := fun j => if h : j < 28427056 then tape ⟨j,h⟩ else zero
  have tape_eq_added : tape = fun t : Fin 28427056 => U (0+t.val) := by
    funext t; simp [U,t.isLt]
  obtain ⟨r,pos_added⟩ := pos_total38 (s := s) (store := store) (sigma := sigma) tape
  refine ⟨r,pos_added,?_⟩
  have run_added := pos_run38 (sourceShared35 s store) (enc38 s store) sigma U 28427056 0
    (guarded33 s store) (fun _ => none)
  rw [← tape_eq_added,pos_added] at run_added
  apply eval_run38 (sourceShared35 s store) (enc38 s store) (fun t _ => U t)
    sigma (nativeHash68 s0 store x u) 28427056 0 (guarded33 s store) (fun _ => none) r run_added.symm
  intro e member_added
  rw [show nativeHash68 s0 store x u e.ra.2 = _ from hash_cache38 s store sigma tape r pos_added e.ra.2]
  have cached_added := cache_events38 (sourceShared35 s store) (enc38 s store)
    (fun t _ => U t) sigma _ _ _ _ r (by intro a ha b hb; cases hb) run_added.symm e member_added
  have address_added := evs_addr38 (sourceShared35 s store) (enc38 s store)
    (fun t _ => U t) sigma _ _ _ _ r run_added.symm e member_added
  rw [← address_added,cached_added]
  rfl

/-- Projection to the actual native history; no execution premise. -/
theorem source_position_native69 {C D : Type} (s0 : CallInputs21 C D) (store : Store)
    (x : ↥(AD57 s0 store) → State) (u : J57 → State) :
    let s := withCoins50 s0 (jointCoins62 u)
    let sigma : ↥(sourceShared35 s store) → State := fun _ => x (anchor57 s0 store)
    ∃ r, posRun38 (sourceShared35 s store) (enc38 s store) sigma 28427056 (guarded33 s store)
      (fun _ => none) (fun t => u (.inl t)) = some r ∧
      nativeHistory68 s0 store x u = r.evs.map (fun e => (e.ra,e.val)) := by
  obtain ⟨r,run_added,eval_added⟩ := source_position_eval69 s0 store x u
  exact ⟨r,run_added,congrArg Prod.fst eval_added⟩

#print axioms source_position_eval69
#print axioms source_position_native69
end PTOP.AspisPrivacyCertificate62
