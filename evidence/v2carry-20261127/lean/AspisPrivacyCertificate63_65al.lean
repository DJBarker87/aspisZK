import AspisPrivacyCertificate63_65ak

noncomputable section
open Classical
namespace PTOP.AspisPrivacyCertificate62
open PTOP.ComposeTerminal31P PTOP.ComposeFactor33P PTOP.ComposeFactor38P PTOP.ComposeWidths35P
open PTOP.ComposeMemo29P PTOP.ComposeCollision30P
open PTOP.AspisPrivacyCertificate50P PTOP.AspisPrivacyCertificate57cP PTOP.AspisPrivacyCertificate57fP
open PTOP.AspisPrivacyCertificate58bP PTOP.AspisPrivacyCertificate58dP
open PVSim PVSim.Causal PVSim.Prelude PrivacyGame PrivacyGame.Chain
open AspisV8R19.DuplexFrames AspisV8R19.SourceDuplexStep
attribute [local instance] Classical.propDecidable Classical.decEq
set_option autoImplicit false
set_option maxRecDepth 4096
set_option maxHeartbeats 800000
attribute [local irreducible] guarded33 sourceHash35 sim62 extendedCode62

/-- Every classified native source producer is a physically consumed slot
of the actual extended call. No Good restriction or collision premise. -/
theorem source_producer_consumed65 {C D Pi : Type} (s0 : CallInputs21 C D) (store : Store)
    (publish0 : Publication → Pi) (x : ↥(AD57 s0 store) → State) (u : J57 → State)
    (w : State) (i : Fin 28423216)
    (producer_added : SourceProducerValue65 (withCoins50 s0 (jointCoins62 u)) store (cut38 store)
      (fun t => u (.inl t)) (fun _ => x (anchor57 s0 store)) w i) :
    tapeConsumed64 s0 store publish0 x u i.val := by
  let s := withCoins50 s0 (jointCoins62 u)
  let sg : ↥(sourceShared35 s store) → State := fun _ => x (anchor57 s0 store)
  let U := tapeOf58 u
  obtain ⟨r,run⟩ := pos_total38 (s := s) (store := store) (sigma := sg) (fun t => u (.inl t))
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
  obtain ⟨a,kind,touch,_,_⟩ := producer_added
  have touches := (touch_run38 (sourceShared35 s store) sg (enc38 s store) id (cut38 store)
    28423216 (guarded33 s store) (fun _ => none) (fun t => u (.inl t)) r run i).1
  rw [erase_honest38] at touches
  change firstTouches30 (sourceShared35 s store)
    (observationTree29 (enc38 s store) id (cut38 store) 28423216 (honestCallGuarded21 s store))
    (fun _ => none) (fun t => u (.inl t)) sg i = some a at touch
  rw [touch] at touches
  obtain ⟨e,pos,first,_⟩ := (touchAt_some38 r.evs i.val a).mp touches.symm
  have at_i := congrArg (fun l : List Bool => l[i.val]?) flags
  simp only [List.getElem?_map,pos,Option.map_some,first] at at_i
  unfold tapeConsumed64
  rw [hitCode_def63]
  exact at_i

#print axioms source_producer_consumed65
end PTOP.AspisPrivacyCertificate62
