import AspisPrivacyCertificate63_65s

noncomputable section
open Classical
namespace PTOP.AspisPrivacyCertificate62
open PTOP.ComposeTerminal31P PTOP.ComposeWidths35P PTOP.ComposeFactor33P PTOP.ComposeFactor38P
open PTOP.ComposeSeparation36sP PTOP.AspisPrivacyCertificate50P
open PTOP.AspisPrivacyCertificate57cP PTOP.AspisPrivacyCertificate57fP
open PTOP.AspisPrivacyCertificate58bP PTOP.AspisPrivacyCertificate58dP
open PVSim PVSim.Causal PVSim.Prelude PrivacyGame PrivacyGame.Chain
open AspisV8R19.DuplexFrames AspisV8R19.SourceDuplexStep
open AspisV8R19.MemoizedProgramLaw
attribute [local instance] Classical.propDecidable Classical.decEq
set_option autoImplicit false
set_option maxRecDepth 4096
set_option maxHeartbeats 800000
attribute [local irreducible] guarded33 sourceHash35

/-- Pure projection identity, isolated before transporting the source context. -/
theorem jointCoins_eta65 (v : J57 → State) : jointCoins62 v = (fun cn => v (.inr cn)) := rfl

/-- Exact original log at the fixed native first-touch hash, with the shared
answer fixed to the actual oracle. No existential shared-context witness or
new readback premise is retained. -/
theorem sim_source_log65 {C D Pi : Type} (s0 : CallInputs21 C D) (store : Store)
    (publish0 : Publication → Pi) (x : Bytes → State) (v : J57 → State) :
    (sim62 s0 store publish0 x v).1 =
      (eval (sourceHash35 (withCoins50 s0 (jointCoins62 v)) store (cut38 store)
        (fun t => v (.inl t)) (fun _ => x s0.publicInput.pubBytes))
        (honestCallGuarded21 (withCoins50 s0 (jointCoins62 v)) store)).1 := by
  let s := withCoins50 s0 (fun cn => v (Sum.inr cn))
  let sg : ↥(sourceShared35 s store) → State := fun _ => x s0.publicInput.pubBytes
  let U := tapeOf58 v
  have hu : (fun t : Fin 28427056 => v (Sum.inl t)) = fun t : Fin 28427056 => U (0 + t.val) := by
    funext t; simp [U, tapeOf58, t.isLt]
  obtain ⟨r, hr0⟩ := pos_total38 (s := s) (store := store) (sigma := sg) (fun t : Fin 28427056 => v (Sum.inl t))
  have hr1 : posRun38 (sourceShared35 s store) (enc38 s store) sg 28427056 (guarded33 s store) (fun _ => none)
      (fun t : Fin 28427056 => U (0 + t.val)) = some r := by rw [← hu]; exact hr0
  have hrun := (pos_run38 (sourceShared35 s store) (enc38 s store) sg U 28427056 0 (guarded33 s store)
    (fun _ => none))
  rw [hr1] at hrun
  -- the simulator's log is the event log
  have hsim := run_posRun58 (sourceShared35 s store) (enc38 s store) (sourceAddresses35 s store)
    s0.publicInput.pubBytes x (inj2_58 s0 store (fun cn => v (Sum.inr cn))) (mem2_58 s0 store (fun cn => v (Sum.inr cn)))
    sg (by intro b hb h2; have hb2 := (mem2_58 s0 store (fun cn => v (Sum.inr cn)) b hb).1 h2; simp only [sg]; rw [hb2]) U 28427056 0 (guarded33 s store) (fun _ => none) (fun _ => none) r
    (by rw [erase_honest38]; exact source_cover35 s store) (fun _ _ => rfl) (Or.inl rfl) hr1
  have hlog : (sim58 s0 store x v).1 = r.evs.map (fun e => (e.ra.2, e.val)) := by
    unfold sim58
    unfold AspisRR.Round147.run
    rw [AspisRR.Round146.direct_fresh]
    have := hsim
    rw [erase_honest38] at this
    rw [this]
  have hhash : ∀ e ∈ r.evs, sourceHash35 s store ⟨store, .exhausted, []⟩ (fun t => v (Sum.inl t)) sg e.ra.2 = e.val := by
    intro e he
    refine (hash_cache38 s store sg (fun t : Fin 28427056 => v (Sum.inl t)) r hr0 e.ra.2).trans ?_
    have ev := cache_events38 (sourceShared35 s store) (enc38 s store) (fun t _ => U t) sg _ _ _ _ r
      (by intro a ha b hb; cases hb) hrun.symm e he
    have ad := evs_addr38 (sourceShared35 s store) (enc38 s store) (fun t _ => U t) sg _ _ _ _ r hrun.symm e he
    rw [← ad, ev]
    rfl
  have lab := eval_run38 (sourceShared35 s store) (enc38 s store) (fun t _ => U t) sg
    (sourceHash35 s store ⟨store, .exhausted, []⟩ (fun t => v (Sum.inl t)) sg) 28427056 0 (guarded33 s store)
    (fun _ => none) r hrun.symm hhash
  rw [sim62_log58,hlog,jointCoins_eta65]
  have native := erase_eval36s (sourceHash35 s store ⟨store,.exhausted,[]⟩ (fun t => v (.inl t)) sg)
    (guarded33 s store)
  rw [lab,erase_honest38] at native
  simpa only [s,sg,jointCoins62,cut38,List.map_map,unlabelRead36s,Function.comp_def] using (congrArg Prod.fst native).symm

#print axioms jointCoins_eta65
#print axioms sim_source_log65
end PTOP.AspisPrivacyCertificate62
