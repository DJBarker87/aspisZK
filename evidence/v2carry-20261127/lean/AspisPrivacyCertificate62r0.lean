import AspisPrivacyCertificate62q0

noncomputable section
open Classical
namespace PTOP.AspisPrivacyCertificate62
open PTOP.ComposeFactor33P PTOP.ComposeFactor38P PTOP.ComposeMemo29P PTOP.ComposeWidths35P
open PTOP.ComposeCollision30P PTOP.ComposeTerminal31P
open PTOP.AspisPrivacyCertificate50P PTOP.AspisPrivacyCertificate57cP
open PTOP.AspisPrivacyCertificate58bP
open PVSim PVSim.Causal PVSim.Prelude
open PrivacyGame PrivacyGame.Chain
open AspisV8R19.DuplexFrames AspisV8R19.SourceDuplexStep
attribute [local instance] Classical.propDecidable Classical.decEq
set_option autoImplicit false
set_option maxRecDepth 4096
set_option synthInstance.maxSize 4096
set_option maxHeartbeats 800000
attribute [local irreducible] guarded33

def collision62 {C D Pi : Type} (s0 : CallInputs21 C D) (store : Store) (publish0 : Publication → Pi)
    (c : PC50) (sigma : ↥(S57 s0 store) → State) (u : Fin 28423216 → State) : Prop :=
  AnswerCollision30 (S57 s0 store) (gameTree62 s0 store publish0 c) sigma
    (wholeClassifier35 s0.publicInput.pubBytes.length Subtype.val (S57 s0 store)
      (gameTree62 s0 store publish0 c) sigma) u

/-- Recording and output selection retain exactly the old collision event. -/
theorem collision_extended_old62 {C D Pi : Type} (s0 : CallInputs21 C D) (store : Store)
    (publish0 : Publication → Pi) (c : PC50) (sigma : ↥(S57 s0 store) → State)
    (u : Fin 28423216 → State) :
    collision62 s0 store publish0 c sigma u ↔
      AnswerCollision30 (S57 s0 store) (gameTree57 s0 store id c) sigma
        (wholeClassifier35 s0.publicInput.pubBytes.length Subtype.val (S57 s0 store)
          (gameTree57 s0 store id c) sigma) u := by
  obtain ⟨r,hr⟩ := pos_guarded_total62 (S57 s0 store) (enc57 s0 store) sigma (withCoins50 s0 c) store u
  let kind : ↥(AD57 s0 store) → Option WholeKind30 :=
    fun a => wholeKind35 (kindOf35 s0.publicInput.pubBytes.length a.val)
  have old := coll_events38 (S57 s0 store) sigma (enc57 s0 store) id (cut38 store) kind
    28423216 (guarded33 (withCoins50 s0 c) store) u r hr
  have enlargedRun := pos_outputProgram62 (S57 s0 store) (enc57 s0 store) sigma 28423216
    (guarded33 (withCoins50 s0 c) store) (fun _ => none) u r (emit62 (withCoins50 s0 c) publish0) hr
  let rExt : Res38 ↥(AD57 s0 store) (Observation31 (Pi × List (Bytes × State))) :=
    ⟨emit62 (withCoins50 s0 c) publish0 (r.evs.map (fun e => (e.ra,e.val)),r.out),r.cache,r.evs⟩
  have enlargedRunTyped : posRun38 (S57 s0 store) (enc57 s0 store) sigma 28423216
      (extendedCode62 (withCoins50 s0 c) store publish0) (fun _ => none) u = some rExt := enlargedRun
  have enlarged := coll_events38 (O := Observation31 (Pi × List (Bytes × State)))
    (Z := Observation31 (Pi × List (Bytes × State))) (S57 s0 store) sigma (enc57 s0 store)
    (fun o : Observation31 (Pi × List (Bytes × State)) => o) (.inr none) kind
    28423216 (extendedCode62 (withCoins50 s0 c) store publish0) u rExt enlargedRunTyped
  have left : collision62 s0 store publish0 c sigma u ↔ CollEv38 kind r.evs := by
    unfold collision62 gameTree62 wholeClassifier35
    convert enlarged using 1 <;> rfl
  have right : AnswerCollision30 (S57 s0 store) (gameTree57 s0 store id c) sigma
      (wholeClassifier35 s0.publicInput.pubBytes.length Subtype.val (S57 s0 store)
        (gameTree57 s0 store id c) sigma) u ↔ CollEv38 kind r.evs := by
    unfold gameTree57 wholeClassifier35
    rw [← erase_honest38 (withCoins50 s0 c) store]
    convert old using 1 <;> rfl
  exact left.trans right.symm

/-- Carrier transport of the entire trace-selected output, with the original
cache. ADDED named premise `lane_run_added` is the source position execution. -/
theorem fresh_extended_couple62 {C D Pi : Type} (s0 : CallInputs21 C D) (store : Store)
    (publish0 : Publication → Pi) (c : PC50) (h : ↥(AD57 s0 store) → State)
    (u : Fin 28423216 → State) (r : Res38 (AdS38 (withCoins50 s0 c) store) CallResult21)
    (lane_run_added : posRun38 (sourceShared35 (withCoins50 s0 c) store) (enc38 (withCoins50 s0 c) store)
      (fun _ => h (anchor57 s0 store)) 28423216 (guarded33 (withCoins50 s0 c) store) (fun _ => none) u = some r) :
    (fresh (S57 s0 store) (gameTree62 s0 store publish0 c) (fun _ => none) u
      (sharedContext (S57 s0 store) h)).output = emit62 (withCoins50 s0 c) publish0
        (r.evs.map (fun e => (e.ra,e.val)),r.out) ∧
    ∀ b ∈ sourceAddresses35 (withCoins50 s0 c) store,
      (fresh (S57 s0 store) (gameTree62 s0 store publish0 c) (fun _ => none) u
        (sharedContext (S57 s0 store) h)).cache (enc57 s0 store b) = r.cache (enc38 (withCoins50 s0 c) store b) := by
  have recorded := pos_recordRoles62 (sourceShared35 (withCoins50 s0 c) store) (enc38 (withCoins50 s0 c) store)
    (fun _ => h (anchor57 s0 store)) 28423216 (guarded33 (withCoins50 s0 c) store) (fun _ => none) u r lane_run_added
  have coupled := tapeEval_posRun_couple58 (S57 s0 store) (sourceShared35 (withCoins50 s0 c) store)
    (enc57 s0 store) (enc38 (withCoins50 s0 c) store) (sourceAddresses35 (withCoins50 s0 c) store)
    s0.publicInput.pubBytes (emit62 (withCoins50 s0 c) publish0) (.inr none)
    (inj1_58 s0 store c) (inj2_58 s0 store c) (mem1_58 s0 store c) (mem2_58 s0 store c)
    (sharedContext (S57 s0 store) h) (fun _ => h (anchor57 s0 store)) (sig_58 s0 store c h)
    28423216 (recordRoles62 (guarded33 (withCoins50 s0 c) store)) (fun _ => none) (fun _ => none) u
    ⟨(r.evs.map (fun e => (e.ra,e.val)),r.out),r.cache,r.evs⟩
    (by rw [addresses_recordRoles62,erase_honest38]; exact source_cover35 (withCoins50 s0 c) store)
    (fun _ _ => rfl) recorded
  simpa only [gameTree_record62,toTree_fresh29] using coupled

#print axioms collision_extended_old62
#print axioms fresh_extended_couple62
end PTOP.AspisPrivacyCertificate62
