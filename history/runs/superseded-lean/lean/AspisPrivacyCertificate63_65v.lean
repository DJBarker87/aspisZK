import AspisPrivacyCertificate63_65u1

noncomputable section
open Classical
namespace PTOP.AspisPrivacyCertificate62
open PTOP.ComposeTerminal31P PTOP.ComposeWidths35P PTOP.ComposeFactor33P
open PTOP.AspisPrivacyCertificate50P
open PVSim PVSim.Causal PVSim.Prelude
open AspisV8R19.DuplexFrames AspisV8R19.SourceDuplexStep
open AspisV8R19.MemoizedProgramLaw
attribute [local instance] Classical.propDecidable Classical.decEq
set_option autoImplicit false
set_option maxRecDepth 4096
set_option maxHeartbeats 800000

/-- Structural provenance before the old tape-value projection: a designated
prelude operand is an actually selected secret field or the answer at a
specific native whole-operand address. No collision exclusion is needed.
All antecedents are the original prelude input and reached-read conditions. -/
theorem prelude_operand_provenance65 {C D : Type} (s : CallInputs21 C D) (store : Store) (cut : CallResult21)
    (u : Fin 28427056 → State) (sigma : ↥(sourceShared35 s store) → State)
    (guard : sourcePublicCheck s.publicInput = true) (precheck : publicPrecheck21 s = true)
    (k : Nat) (target : Store)
    (reached : Reached35 (sourceHash35 s store cut u sigma) s 8 0 store k target)
    (a : Bytes) (v : State)
    (hr : (a, v) ∈ (eval (sourceHash35 s store cut u sigma)
      (preludeProgram14m (attemptData7 (backbone21 s).data k target) s.publicInput)).1)
    (w : State) (hw : w ∈ windows50 s.publicInput a) :
    (∃ sec, getSecrets (s.data k).coins (s.data k).available = .ok sec ∧
        (w = sec.nonce ∨ w = sec.root ∨ w = sec.saltSeed)) ∨
      ∃ b : Bytes, b ∈ sourceWhole35 s store cut u sigma ∧
        sourceHash35 s store cut u sigma b = w := by
  obtain ⟨f, hfT, hfa, _⟩ := prelude_log_mem50 (sourceHash35 s store cut u sigma)
    (attemptData7 (backbone21 s).data k target) s.publicInput a v hr
  have hpub : PublicOperands35 s.publicInput f :=
    prelude_trace_public50 ⟨s.publicInput, (attemptData7 (backbone21 s).data k target).variant⟩ _ _ _ _ _ _ f hfT
  subst hfa
  have hdes := windows_elim50 s.publicInput guard f hpub w hw
  cases hs : getSecrets (s.data k).coins (s.data k).available with
  | error os =>
    exfalso
    have hs' : getSecrets (attemptData7 (backbone21 s).data k target).coins
        (attemptData7 (backbone21 s).data k target).available = Except.error os := hs
    simp only [prelude, hs'] at hfT
    simp at hfT
  | ok sec =>
    have prov := prelude_prov50 ⟨s.publicInput, (attemptData7 (backbone21 s).data k target).variant⟩ _ _
      (sourceHash35 s store cut u sigma) _ _ _ sec hs f hfT
    cases f with
    | statement p => simp [designated50] at hdes
    | precommit p v' dg n =>
      simp only [designated50, Option.some.injEq] at hdes
      simp only [ProvOK50] at prov
      exact Or.inl ⟨sec, rfl, Or.inl (hdes.symm.trans prov)⟩
    | maskSeed b dg n r =>
      simp only [designated50, Option.some.injEq] at hdes
      simp only [ProvOK50] at prov
      exact Or.inl ⟨sec, rfl, Or.inr (Or.inl (hdes.symm.trans prov))⟩
    | sourceSeed b dg n r =>
      simp only [designated50, Option.some.injEq] at hdes
      simp only [ProvOK50] at prov
      exact Or.inl ⟨sec, rfl, Or.inr (Or.inl (hdes.symm.trans prov))⟩
    | attemptBinding b dg n =>
      simp only [designated50, Option.some.injEq] at hdes
      simp only [ProvOK50] at prov
      exact Or.inl ⟨sec, rfl, Or.inl (hdes.symm.trans prov)⟩
    | salt b n tag i sd =>
      simp only [designated50, Option.some.injEq] at hdes
      simp only [ProvOK50] at prov
      exact Or.inl ⟨sec, rfl, Or.inr (Or.inr (hdes.symm.trans prov))⟩
    | dSeed b sd =>
      simp only [designated50, Option.some.injEq] at hdes
      simp only [ProvOK50] at prov
      obtain ⟨f', hf'T, hk, he⟩ := prov
      have hread := prelude_trace_read50 (sourceHash35 s store cut u sigma)
        (attemptData7 (backbone21 s).data k target) s.publicInput f' hf'T
      have hpub' := prelude_trace_public50 ⟨s.publicInput, (attemptData7 (backbone21 s).data k target).variant⟩
        _ _ _ _ _ _ f' hf'T
      have dom := source_prelude_whole35 s store cut u sigma guard precheck k target reached f' hpub' .seed
        (by rw [hk]; rfl) hread
      exact Or.inr ⟨f'.address, dom, by rw [← hdes, he]; rfl⟩
    | expand src sd c =>
      simp only [designated50, Option.some.injEq] at hdes
      cases src
      · simp only [ProvOK50] at prov
        obtain ⟨f', hf'T, hk, he⟩ := prov
        have hread := prelude_trace_read50 (sourceHash35 s store cut u sigma)
          (attemptData7 (backbone21 s).data k target) s.publicInput f' hf'T
        have hpub' := prelude_trace_public50 ⟨s.publicInput, (attemptData7 (backbone21 s).data k target).variant⟩
          _ _ _ _ _ _ f' hf'T
        have dom := source_prelude_whole35 s store cut u sigma guard precheck k target reached f' hpub' .seed
          (by rw [hk]; rfl) hread
        exact Or.inr ⟨f'.address, dom, by rw [← hdes, he]; rfl⟩
      · simp only [ProvOK50] at prov
        obtain ⟨f', hf'T, hk, he⟩ := prov
        have hread := prelude_trace_read50 (sourceHash35 s store cut u sigma)
          (attemptData7 (backbone21 s).data k target) s.publicInput f' hf'T
        have hpub' := prelude_trace_public50 ⟨s.publicInput, (attemptData7 (backbone21 s).data k target).variant⟩
          _ _ _ _ _ _ f' hf'T
        have dom := source_prelude_whole35 s store cut u sigma guard precheck k target reached f' hpub' .seed
          (by rw [hk]; rfl) hread
        exact Or.inr ⟨f'.address, dom, by rw [← hdes, he]; rfl⟩


#print axioms prelude_operand_provenance65
end PTOP.AspisPrivacyCertificate62
