import AspisPrivacyCertificate63_64y01

noncomputable section
open Classical
namespace PTOP.AspisPrivacyCertificate62
open PTOP.ComposeTerminal31P PTOP.ComposeFactor33P PTOP.ComposeFactor38P
open PTOP.ComposeWidths35P PTOP.ComposeSeparation36sP
open PTOP.AspisPrivacyCertificate58bP
open PTOP.AspisPrivacyCertificate50P PTOP.AspisPrivacyCertificate57cP
open PTOP.AspisPrivacyCertificate57fP PTOP.AspisPrivacyCertificate58dP
open PVSim PVSim.Causal PVSim.Prelude
open PrivacyGame PrivacyGame.Chain
open AspisV8R19.DuplexFrames AspisV8R19.SourceDuplexStep
open AspisV8R19.MemoizedProgramLaw AspisV8R19.OracleProgramOps
attribute [local instance] Classical.propDecidable Classical.decEq
set_option autoImplicit false
set_option maxRecDepth 4096
set_option maxHeartbeats 800000
attribute [local irreducible] guarded33 sourceHash35

/-- A fitting native trace is also the class map's first-touch reconstruction.
ADDED fits_added fixes the deterministic finite tape; collisions are allowed. -/
theorem source_eval_fits64 {C D : Type} (s0 : CallInputs21 C D) (store : Store)
    (x : ↥(AD57 s0 store) → State) (u : J57 → State) (native : Hash)
    (fits_added : memoFits64 (fun b => b = s0.publicInput.pubBytes) (sharedHash62 s0 store x)
      (tapeOf58 u) (fun _ => none) 0
      (eval native (honestCallGuarded21 (withCoins50 s0 (jointCoins62 u)) store)).1) :
    let s := withCoins50 s0 (jointCoins62 u)
    let sigma : ↥(sourceShared35 s store) → State := fun _ => x (anchor57 s0 store)
    eval (sourceHash35 s store (cut38 store) (fun t => u (.inl t)) sigma)
      (honestCallGuarded21 s store) = eval native (honestCallGuarded21 s store) := by
  let s := withCoins50 s0 (jointCoins62 u)
  let sg : ↥(sourceShared35 s store) → State := fun _ => x (anchor57 s0 store)
  let U := tapeOf58 u
  have hu : (fun t : Fin 28423216 => u (.inl t)) = fun t : Fin 28423216 => U (0+t.val) := by
    funext t
    simp only [U,tapeOf58,Nat.zero_add,dif_pos t.isLt]
  obtain ⟨r,hr0⟩ := pos_total38 (s := s) (store := store) (sigma := sg) (fun t => u (.inl t))
  have hr1 : posRun38 (sourceShared35 s store) (enc38 s store) sg 28423216 (guarded33 s store)
      (fun _ => none) (fun t : Fin 28423216 => U (0+t.val)) = some r := by
    rw [← hu]
    exact hr0
  have hrun := pos_run38 (sourceShared35 s store) (enc38 s store) sg U 28423216 0
    (guarded33 s store) (fun _ => none)
  rw [hr1] at hrun
  have hsim := run_posRun58 (sourceShared35 s store) (enc38 s store) (sourceAddresses35 s store)
    s0.publicInput.pubBytes (sharedHash62 s0 store x)
    (inj2_58 s0 store (jointCoins62 u)) (mem2_58 s0 store (jointCoins62 u))
    sg (by
      intro b hb shared_added
      have same := (mem2_58 s0 store (jointCoins62 u) b hb).1 shared_added
      change x (anchor57 s0 store) = sharedHash62 s0 store x b
      rw [same]
      exact (sharedHash_anchor64 s0 store x).symm)
    U 28423216 0 (guarded33 s store) (fun _ => none) (fun _ => none) r
    (by rw [erase_honest38]; exact source_cover35 s store)
    (fun _ _ => rfl) (Or.inl rfl) hr1
  rw [erase_honest38] at hsim
  have fit := memo_eval_fit64 (fun b => b = s0.publicInput.pubBytes) (sharedHash62 s0 store x)
    native U (honestCallGuarded21 s store) (fun _ => none) 0 fits_added
  have native_eq : eval native (honestCallGuarded21 s store) =
      (r.evs.map (fun e => (e.ra.2,e.val)),r.out) := by
    have both := fit.symm.trans hsim
    exact option_pair_inj64 _ _ both
  have hhash : ∀ e ∈ r.evs,
      sourceHash35 s store (cut38 store) (fun t => u (.inl t)) sg e.ra.2 = e.val := by
    intro e member_added
    rw [hash_cache38 s store sg (fun t => u (.inl t)) r hr0]
    have cached := cache_events38 (sourceShared35 s store) (enc38 s store) (fun t _ => U t) sg
      _ _ _ _ r (by intro a ha b hb; cases hb) hrun.symm e member_added
    have address := evs_addr38 (sourceShared35 s store) (enc38 s store) (fun t _ => U t) sg
      _ _ _ _ r hrun.symm e member_added
    rw [← address,cached]
    rfl
  have labelled := eval_run38 (sourceShared35 s store) (enc38 s store) (fun t _ => U t) sg
    (sourceHash35 s store (cut38 store) (fun t => u (.inl t)) sg) 28423216 0
    (guarded33 s store) (fun _ => none) r hrun.symm hhash
  change eval _ (honestCallGuarded21 s store) = _
  rw [← erase_honest38,erase_eval36s,labelled]
  rw [erase_honest38,native_eq]
  simp only [List.map_map,unlabelRead36s,Function.comp_def]

#print axioms source_eval_fits64
end PTOP.AspisPrivacyCertificate62
