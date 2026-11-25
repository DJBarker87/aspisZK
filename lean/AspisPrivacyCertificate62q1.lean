import AspisPrivacyCertificate62q2

noncomputable section
open Classical
namespace PTOP.AspisPrivacyCertificate62
open PTOP.ComposeFactor33P PTOP.ComposeFactor38P PTOP.ComposeMemo29P PTOP.ComposeWidths35P
open PTOP.AspisPrivacyCertificate50P PTOP.AspisPrivacyCertificate57cP PTOP.AspisPrivacyCertificate57fP
open PTOP.AspisPrivacyCertificate58aP PTOP.AspisPrivacyCertificate58bP PTOP.AspisPrivacyCertificate58dP
open PTOP.AspisPrivacyCertificate39P PTOP.ComposeTerminal31P
open PVSim PVSim.Causal PVSim.Prelude
open PrivacyGame PrivacyGame.Chain
open AspisV8R19.DuplexFrames AspisV8R19.SourceDuplexStep
open AspisV8R19.MemoizedProgramLaw
attribute [local instance] Classical.propDecidable Classical.decEq
set_option autoImplicit false
set_option maxRecDepth 4096
set_option maxHeartbeats 800000

/-- The real-call simulator with exactly the extended public output. -/
def sim62 {C D Pi : Type} (s0 : CallInputs21 C D) (store : Store) (publish0 : Publication → Pi)
    (x : Bytes → State) (v : J57 → State) :=
  AspisRR.Round147.run (fun b => b = s0.publicInput.pubBytes) x (tapeOf58 v)
    (toCode58 (erase33 (extendedCode62 (withCoins50 s0 (fun cn => v (Sum.inr cn))) store publish0)))

/-- The replay-carrying simulator has the exact original log, with its order
and duplicates. This is an equality for every tape, including collision tapes. -/
theorem sim62_log58 {C D Pi : Type} (s0 : CallInputs21 C D) (store : Store) (publish0 : Publication → Pi)
    (x : Bytes → State) (v : J57 → State) :
    (sim62 s0 store publish0 x v).1 = (sim58 s0 store x v).1 := by
  unfold sim62 sim58 AspisRR.Round147.run
  rw [AspisRR.Round146.direct_fresh,AspisRR.Round146.direct_fresh]
  rw [← erase_honest38 (withCoins50 s0 (fun cn => v (Sum.inr cn))) store]
  exact run_outputProgram_log62 (fun b => b = s0.publicInput.pubBytes) x (tapeOf58 v)
    (guarded33 (withCoins50 s0 (fun cn => v (Sum.inr cn))) store)
    (emit62 (withCoins50 s0 (fun cn => v (Sum.inr cn))) publish0) (fun _ => none) 0

/-- The original logRead58 is transported by exact log equality. No added
readback premise and no removed replay charge. -/
theorem logRead62 {C D Pi : Type} (s0 : CallInputs21 C D) (store : Store) (publish0 : Publication → Pi)
    (x : Bytes → State) (v : J57 → State) (i : Bytes) (hne : i ≠ s0.publicInput.pubBytes)
    (hc : AspisRR.Round139.freshCache (fun b => b = s0.publicInput.pubBytes) (sim62 s0 store publish0 x v).1 i ≠ none) :
    ∃ (sigma : ↥(sourceShared35 (withCoins50 s0 (fun cn => v (Sum.inr cn))) store) → State)
      (e : (Occurrence33 × Bytes) × State),
      e ∈ (eval (PTOP.ComposeSeparation36sP.nativeLabelHash36s
        (sourceHash35 (withCoins50 s0 (fun cn => v (Sum.inr cn))) store ⟨store,.exhausted,[]⟩
          (fun t => v (Sum.inl t)) sigma))
        (guarded33 (withCoins50 s0 (fun cn => v (Sum.inr cn))) store)).1 ∧ e.1.2 = i := by
  rw [sim62_log58] at hc
  exact logRead58 x v i hne hc

/-- Whole-call windows for the simulator with the real extended output;
all original reads and every carried replay pair remain accounted for. -/
theorem wholeCallCover62 {C D Pi : Type} (s0 : CallInputs21 C D) (store : Store) (publish0 : Publication → Pi)
    (guard : sourcePublicCheck s0.publicInput = true)
    (c2width : ∀ (r : Ready) (hs : List Semantic.Q) (i : Nat), ((backbone21 s0).encodeC2 r hs i).length = 128)
    (reads : Observation31 (Pi × List (Bytes × State)) → List (Bytes × State)) :
    WholeCallCover39 (fun b => b = s0.publicInput.pubBytes) reads (sim62 s0 store publish0)
      (fun _ _ => (Finset.univ : Finset J57)) (fun j i => windows57 s0.publicInput.pubBytes.length j i) :=
  wholeCallCover57 s0 store guard c2width reads (sim62 s0 store publish0)
    (fun x v i hne hc _ => logRead62 s0 store publish0 x v i hne hc)

#print axioms sim62_log58
#print axioms logRead62
#print axioms wholeCallCover62
end PTOP.AspisPrivacyCertificate62
