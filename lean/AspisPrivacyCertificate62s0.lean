import AspisPrivacyCertificate62q0

noncomputable section
open Classical
namespace PTOP.AspisPrivacyCertificate62
open PTOP.ComposeFactor33P PTOP.ComposeFactor38P PTOP.ComposeMemo29P PTOP.ComposeWidths35P
open PTOP.AspisPrivacyCertificate50P PTOP.AspisPrivacyCertificate57cP PTOP.AspisPrivacyCertificate57eP
open PVSim PVSim.Causal PVSim.Prelude
open PrivacyGame PrivacyGame.Chain
open AspisV8R19.DuplexFrames AspisV8R19.SourceDuplexStep
attribute [local instance] Classical.propDecidable Classical.decEq
set_option autoImplicit false
set_option maxRecDepth 4096
set_option maxHeartbeats 800000

/-- Recording and pure emission retain the exact set of non-shared reads. -/
theorem tape_outputProgram_reads62 {Addr O P : Type} [Fintype Addr] (S : Finset Addr)
    (ad : Bytes → Addr) (sigma : ↥S → State) (cutO : O) (cutP : P) :
    ∀ (n : Nat) (p : Code33 O) (emit : Trace62 × O → P) (c : Cache Addr State) (u : Fin n → State),
    (tapeEval29 S ad id cutP n (erase33 (outputProgram62 p emit)) c u sigma).reads =
      (tapeEval29 S ad id cutO n (erase33 p) c u sigma).reads := by
  intro n
  induction n with
  | zero => intro p emit c u; cases p <;> rfl
  | succ n ih =>
    intro p emit c u
    cases p with
    | done o => exact ih (.done o) emit c (Fin.tail u)
    | ask ra k =>
      rw [outputProgram_ask62]
      let b := read33 S c sigma (ad ra.2) (u 0)
      let c' := Function.update c (ad ra.2) (some b)
      let emit' := fun r : Trace62 × O => emit ((ra,b)::r.1,r.2)
      have tailEq := ih (k b) emit' c' (Fin.tail u)
      change (if ad ra.2 ∈ S then
        (tapeEval29 S ad id cutP n (erase33 (outputProgram62 (k b) emit')) c' (Fin.tail u) sigma).reads
        else insert (ad ra.2) (tapeEval29 S ad id cutP n (erase33 (outputProgram62 (k b) emit')) c' (Fin.tail u) sigma).reads) =
        (if ad ra.2 ∈ S then (tapeEval29 S ad id cutO n (erase33 (k b)) c' (Fin.tail u) sigma).reads
        else insert (ad ra.2) (tapeEval29 S ad id cutO n (erase33 (k b)) c' (Fin.tail u) sigma).reads)
      rw [tailEq]

/-- Exact read-set transport from the old real call to its extended output. -/
theorem fresh_reads_extended62 {C D Pi : Type} (s0 : CallInputs21 C D) (store : Store)
    (publish0 : Publication → Pi) (c : PC50) (sigma : ↥(S57 s0 store) → State)
    (u : Fin 28427056 → State) :
    (fresh (S57 s0 store) (gameTree62 s0 store publish0 c) (fun _ => none) u sigma).reads =
      (fresh (S57 s0 store) (gameTree57 s0 store id c) (fun _ => none) u sigma).reads := by
  unfold gameTree62 gameTree57
  rw [toTree_fresh29,toTree_fresh29,← erase_honest38 (withCoins50 s0 c) store]
  exact tape_outputProgram_reads62 (S57 s0 store) (enc57 s0 store) sigma (cut38 store) (.inr none)
    28427056 (guarded33 (withCoins50 s0 c) store) (emit62 (withCoins50 s0 c) publish0) (fun _ => none) u

/-- The game's PreAny operand cover is unchanged at the extended observation. -/
theorem preCover62 {C D Pi : Type} (s0 : CallInputs21 C D) (store : Store)
    (publish0 : Publication → Pi) (guard : sourcePublicCheck s0.publicInput = true)
    (c2width : ∀ (r : Ready) (hs : List Semantic.Q) (i : Nat), ((backbone21 s0).encodeC2 r hs i).length = 128)
    (x : Space ↥(AD57 s0 store) State PC50 28427056) :
    ∀ a ∈ (freshRun (S57 s0 store) (gameTree62 s0 store publish0) x).reads,
      ∃ w ∈ PTOP.AspisPrivacyCertificate56aP.windows56 s0.publicInput.pubBytes.length a.val,
        (∃ i : Fin 28427056, x.2.2 i = w) ∨ (∃ cn : CoinCoord50, x.2.1 cn = w) := by
  intro a ha
  change a ∈ (fresh (S57 s0 store) (gameTree62 s0 store publish0 x.2.1) (fun _ => none) x.2.2
    (sharedContext (S57 s0 store) x.1)).reads at ha
  rw [fresh_reads_extended62] at ha
  exact preCover57 s0 store id guard c2width x a ha

#print axioms tape_outputProgram_reads62
#print axioms fresh_reads_extended62
#print axioms preCover62
end PTOP.AspisPrivacyCertificate62
