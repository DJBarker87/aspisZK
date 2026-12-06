import AspisPrivacyCertificate63t6h
import AspisPrivacyCertificate63t6i

noncomputable section
open Classical
namespace PTOP.AspisPrivacyCertificate62
open PTOP.AspisPrivacyCertificate57cP PTOP.ComposeTerminal31P
open PVSim PVSim.Causal PVSim.Prelude
open PrivacyGame PrivacyGame.Chain
open AspisV8R19.DuplexFrames AspisV8R19.SourceDuplexStep
open AspisV8R19.MemoizedProgramLaw
attribute [local instance] Classical.propDecidable Classical.decEq
set_option autoImplicit false
set_option maxRecDepth 4096
open PTOP.AspisPrivacyCertificate58dP
open AspisV8PairedCommitment
open PTOP.ComposeFactor33P
open PTOP.AspisPrivacyCertificate50P PTOP.AspisPrivacyCertificate57fP
open PTOP.ComposeFactor38P
open PTOP.ComposeMemo29P PTOP.AspisPrivacyCertificate58dP PTOP.ComposeWidths35P
attribute [local irreducible] guarded33 gameTree62 extendedCode62 emit62 Finset.univ toCode58 AspisRR.Round146.fresh sim62
set_option maxHeartbeats 800000
set_option maxErrors 1
/-- Concrete raw result by named symbolic joins and literal arguments. -/
theorem raw_position63 {C D Pi : Type} (s0 : CallInputs21 C D) (store : Store)
    (publish0 : Publication → Pi) (x : ↥(AD57 s0 store) → State) (u : J57 → State) :
    ∃ r : Res38 ↥(AD57 s0 store) CallResult21,
      posRun38 (S57 s0 store) (enc57 s0 store) (sharedContext (S57 s0 store) x) 28423216
        (guarded33 (withCoins50 s0 (jointCoins62 u)) store) (fun _ => none) (fun i => u (.inl i)) = some r ∧
      (sim62 s0 store publish0 (sharedHash62 s0 store x) u) =
        (r.evs.map (fun e => (e.ra.2,e.val)),some (emit62 (withCoins50 s0 (jointCoins62 u)) publish0
          (r.evs.map (fun e => (e.ra,e.val)),r.out))) := by
  obtain ⟨r,hr⟩ := pos_guarded_total62 (S57 s0 store) (enc57 s0 store) (sharedContext (S57 s0 store) x)
    (withCoins50 s0 (jointCoins62 u)) store (fun i => u (.inl i))
  have extended := pos_extended63 (S57 s0 store) (enc57 s0 store) (sharedContext (S57 s0 store) x)
    (withCoins50 s0 (jointCoins62 u)) store publish0 28423216 (fun i => u (.inl i)) r hr
  have rawEq := round_pos63 (S57 s0 store) (enc57 s0 store) (AD57 s0 store) s0.publicInput.pubBytes
    (sharedHash62 s0 store x) (enc57_injective63 s0 store) (enc57_mem_S s0 store)
    (sharedContext (S57 s0 store) x) (fun b _ h => shared_faithful63 s0 store x b h)
    (tapeOf58 u) 28423216 (extendedCode62 (withCoins50 s0 (jointCoins62 u)) store publish0)
    (fun i => u (.inl i))
    ⟨emit62 (withCoins50 s0 (jointCoins62 u)) publish0 (r.evs.map (fun e => (e.ra,e.val)),r.out),r.cache,r.evs⟩
    (extended_support63 s0 store publish0 (jointCoins62 u)) (tape_joint63 u) extended
  exact ⟨r,hr,sim_result63 s0 store publish0 x u _ _ rawEq⟩

#print axioms raw_position63
end PTOP.AspisPrivacyCertificate62
