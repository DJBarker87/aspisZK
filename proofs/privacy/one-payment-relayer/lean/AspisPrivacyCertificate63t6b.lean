import AspisPrivacyCertificate63t6c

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
attribute [local irreducible] guarded33 gameTree62 extendedCode62
/-- Concrete raw/finite cache identity, using the accepted symbolic cache
lemma without normalizing the concrete call. No added premise. -/
theorem fresh_sim_cache63 {C D Pi : Type} (s0 : CallInputs21 C D) (store : Store)
    (publish0 : Publication → Pi) (x : ↥(AD57 s0 store) → State) (u : J57 → State) :
    let r := fresh (S57 s0 store) (gameTree62 s0 store publish0 (jointCoins62 u))
      (fun _ => none) (fun i => u (.inl i)) (sharedContext (S57 s0 store) x)
    (sim62 s0 store publish0 (sharedHash62 s0 store x) u).2 = some r.output ∧
    ∀ a : ↥(AD57 s0 store),
      AspisRR.Round139.freshCache (fun b => b = s0.publicInput.pubBytes)
        (sim62 s0 store publish0 (sharedHash62 s0 store x) u).1 a.val =
        if a ∈ S57 s0 store then none else r.cache a := by
  obtain ⟨r,hr,raw,cache,out⟩ := fresh_sim_position63 s0 store publish0 x u
  constructor
  · rw [raw,out]
  intro a
  have inj : ∀ b ∈ AD57 s0 store, ∀ b' ∈ AD57 s0 store,
      enc57 s0 store b = enc57 s0 store b' → b = b' := by
    intro b hb b' hb' he
    have h := congrArg Subtype.val he
    simpa only [enc57_val s0 store b hb,enc57_val s0 store b' hb'] using h
  have support : ComposeP.addresses 28423216
      (erase33 (guarded33 (withCoins50 s0 (jointCoins62 u)) store)) ⊆ AD57 s0 store := by
    rw [erase_honest38]
    exact (source_cover35 (withCoins50 s0 (jointCoins62 u)) store).trans
      (sourceAddresses_sub57 s0 store (jointCoins62 u))
  have pure := pos_raw_cache63 (S57 s0 store) (enc57 s0 store) (sharedContext (S57 s0 store) x)
    (AD57 s0 store) inj 28423216 (guarded33 (withCoins50 s0 (jointCoins62 u)) store)
    (fun i => u (.inl i)) r support hr a.val a.property
  have enc : enc57 s0 store a.val = a := Subtype.ext (enc57_val s0 store a.val a.property)
  rw [enc] at pure
  have pubA : a ∈ S57 s0 store ↔ a.val = s0.publicInput.pubBytes := by
    simpa only [enc] using enc57_mem_S s0 store a.val a.property
  rw [raw,cache]
  simp only [AspisRR.Round139.freshCache]
  rw [pure]
  by_cases ha : a ∈ S57 s0 store
  · simp only [if_pos ha,if_pos (pubA.mp ha)]
  · have hn : a.val ≠ s0.publicInput.pubBytes := fun h => ha (pubA.mpr h)
    simp only [if_neg ha,if_neg hn]

#print axioms fresh_sim_cache63
end PTOP.AspisPrivacyCertificate62
