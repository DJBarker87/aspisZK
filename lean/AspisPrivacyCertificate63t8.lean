import AspisPrivacyCertificate63t6b
import AspisPrivacyCertificate63t7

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
open PTOP.AspisPrivacyCertificate39P
attribute [local irreducible] guarded33 gameTree62 extendedCode62 Finset.univ
/-- The concrete game Hidden predicate and programmed oracle are the raw
Round147 ones at every observer address. No added premise. -/
theorem hidden_programmed63 {C D Pi : Type} (s0 : CallInputs21 C D) (store : Store)
    (publish0 : Publication → Pi) (x : ↥(AD57 s0 store) → State) (u : J57 → State) :
    let r := freshRun (S57 s0 store) (gameTree62 s0 store publish0)
      (x,jointCoins62 u,fun i => u (.inl i))
    let v := sim62 s0 store publish0 (sharedHash62 s0 store x) u
    (fun a : ↥(AD57 s0 store) => AspisRR.Round139.Hidden (fun b => b = s0.publicInput.pubBytes)
      (canonicalDetO39 (fun b => b = s0.publicInput.pubBytes) outputReads62) v.2
      (AspisRR.Round139.freshCache (fun b => b = s0.publicInput.pubBytes) v.1) a.val) =
      Hidden (S57 s0 store) (detGame62 s0 store) r.output r.cache ∧
    (fun a : ↥(AD57 s0 store) => AspisRR.Round139.programmed
      (canonicalDetO39 (fun b => b = s0.publicInput.pubBytes) outputReads62) v.2
      (sharedHash62 s0 store x) a.val) = programmed (detGame62 s0 store) r.output x := by
  let r := freshRun (S57 s0 store) (gameTree62 s0 store publish0)
    (x,jointCoins62 u,fun i => u (.inl i))
  let v := sim62 s0 store publish0 (sharedHash62 s0 store x) u
  have cp := fresh_sim_cache63 s0 store publish0 x u
  have out : v.2 = some r.output := cp.1
  have det : ∀ a : ↥(AD57 s0 store),
      canonicalDetO39 (fun b => b = s0.publicInput.pubBytes) outputReads62 v.2 a.val =
        detGame62 s0 store r.output a := by
    intro a
    rw [out]
    rfl
  have enc : ∀ a : ↥(AD57 s0 store), enc57 s0 store a.val = a := by
    intro a
    exact Subtype.ext (enc57_val s0 store a.val a.property)
  have pub : ∀ a : ↥(AD57 s0 store), a ∈ S57 s0 store ↔ a.val = s0.publicInput.pubBytes := by
    intro a
    simpa only [enc a] using enc57_mem_S s0 store a.val a.property
  constructor
  · funext a
    apply propext
    change (a.val ≠ s0.publicInput.pubBytes ∧
      AspisRR.Round139.freshCache (fun b => b = s0.publicInput.pubBytes) v.1 a.val ≠ none ∧
      canonicalDetO39 (fun b => b = s0.publicInput.pubBytes) outputReads62 v.2 a.val = none) ↔ _
    rw [det a,cp.2 a]
    by_cases hs : a ∈ S57 s0 store
    · simp [Hidden,hs,(pub a).mp hs,r,freshRun]
    · have hn : a.val ≠ s0.publicInput.pubBytes := fun h => hs ((pub a).mpr h)
      simp [Hidden,hs,hn,r,freshRun]
  · funext a
    change (canonicalDetO39 (fun b => b = s0.publicInput.pubBytes) outputReads62 v.2 a.val).getD
      (x (enc57 s0 store a.val)) = (detGame62 s0 store r.output a).getD (x a)
    rw [det a,enc a]

#print axioms hidden_programmed63
end PTOP.AspisPrivacyCertificate62
