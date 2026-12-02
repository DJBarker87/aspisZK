import AspisPrivacyCertificate63_69cy
import AspisPrivacyCertificate63_65al
noncomputable section
namespace PTOP.AspisPrivacyCertificate62
open PTOP.AspisPrivacyCertificate58bP
open PTOP.ComposeTerminal31P PTOP.ComposeFactor33P PTOP.ComposeFactor38P
open PTOP.ComposeWidths35P PTOP.ComposeSeparation36sP PTOP.ComposeCollision30P
open PTOP.AspisPrivacyCertificate58dP
open PTOP.AspisPrivacyCertificate50P PTOP.AspisPrivacyCertificate57cP PTOP.AspisPrivacyCertificate57fP
open PVSim PVSim.Causal PVSim.Prelude PrivacyGame PrivacyGame.Chain
open AspisV8R19.DuplexFrames AspisV8R19.SourceDuplexStep AspisV8R19.MemoizedProgramLaw
attribute [local instance] Classical.propDecidable Classical.decEq
set_option autoImplicit false
set_option maxRecDepth 4096
attribute [local irreducible] guarded33 sourceHash35

/-- The same native position run supplies the full source first-touch flag
list of the extended call. All execution and encoding relations are internal;
no Good or cross-run premise is used. -/
theorem source_position_flags69 {C D Pi : Type} (s0 : CallInputs21 C D) (store : Store)
    (publish0 : Publication → Pi) (x : ↥(AD57 s0 store) → State) (u : J57 → State) :
    let s := withCoins50 s0 (jointCoins62 u)
    let sigma : ↥(sourceShared35 s store) → State := fun _ => x (anchor57 s0 store)
    ∃ r, posRun38 (sourceShared35 s store) (enc38 s store) sigma 28423216 (guarded33 s store)
      (fun _ => none) (fun t => u (.inl t)) = some r ∧
      nativeHistory68 s0 store x u = r.evs.map (fun e => (e.ra,e.val)) ∧
      (AspisRR.Round147.trace (fun b => b = s0.publicInput.pubBytes) (sharedHash62 s0 store x)
        (tapeOf58 u) (hitCode62 s0 store publish0 (jointCoins62 u)) (fun _ => none) 0).map Prod.snd =
        r.evs.map Ev38.first := by
  let s := withCoins50 s0 (jointCoins62 u)
  let sg : ↥(sourceShared35 s store) → State := fun _ => x (anchor57 s0 store)
  let U := tapeOf58 u
  obtain ⟨r,run,history_added⟩ := source_position_native69 s0 store x u
  have tape : (fun t : Fin 28423216 => U (0+t.val)) = (fun t => u (.inl t)) := by
    funext t
    simp only [U,tapeOf58,Nat.zero_add,dif_pos t.isLt]
  have extended := pos_outputProgram62 (sourceShared35 s store) (enc38 s store) sg
    28423216 (guarded33 s store) (fun _ => none) (fun t => u (.inl t)) r (emit62 s publish0) run
  have extended_run : posRun38 (sourceShared35 s store) (enc38 s store) sg 28423216
      (extendedCode62 s store publish0) (fun _ => none) (fun t => U (0+t.val)) =
      some ⟨emit62 s publish0 (r.evs.map (fun e => (e.ra,e.val)),r.out),r.cache,r.evs⟩ := by
    rw [tape]
    unfold extendedCode62
    exact extended
  have support : ComposeP.addresses 28423216 (erase33 (extendedCode62 s store publish0)) ⊆ sourceAddresses35 s store := by
    unfold extendedCode62
    rw [addresses_outputProgram62,erase_honest38]
    exact source_cover35 s store
  have flags := trace_posRun65 (sourceShared35 s store) (enc38 s store) (sourceAddresses35 s store)
    s0.publicInput.pubBytes (sharedHash62 s0 store x) (inj2_58 s0 store (jointCoins62 u))
    (mem2_58 s0 store (jointCoins62 u)) sg
    (by
      intro b hb h2
      have eq := (mem2_58 s0 store (jointCoins62 u) b hb).1 h2
      simp only [sg]
      rw [eq,sharedHash_anchor64]) U 28423216 0 (extendedCode62 s store publish0)
    (fun _ => none) (fun _ => none) _ support (fun _ _ => rfl) (Or.inl rfl) extended_run
  refine ⟨r,run,history_added,?_⟩
  rw [hitCode_def63]
  exact flags
#print axioms source_position_flags69
end PTOP.AspisPrivacyCertificate62
