import AspisPrivacyCertificate63_70ak

noncomputable section
open Classical
namespace PTOP.AspisPrivacyCertificate62
open PTOP.ComposeTerminal31P PTOP.ComposeWidths35P PTOP.ComposeFactor33P PTOP.ComposeSeparation36sP
open PTOP.AspisPrivacyCertificate50P
open PVSim PVSim.Causal PVSim.Prelude
open AspisV8R19.DuplexFrames AspisV8R19.SourceDuplexStep
open AspisV8R19.MemoizedProgramLaw
attribute [local instance] Classical.propDecidable Classical.decEq
set_option autoImplicit false
set_option maxRecDepth 4096
set_option maxHeartbeats 800000

/-- A tree digest in an actual prelude operand window can ONLY be an
address-specific coin origin. Seed-source alternatives are excluded by the
original charged source safety. ADDED facts are that safety and the tree/value
attachment; no coin inequality or output closure is assumed. -/
theorem prelude_forest_operand_coin70 {C D : Type} (s : CallInputs21 C D) (store : Store) (cut : CallResult21)
    (u : Fin 28423216 → State) (sigma : ↥(sourceShared35 s store) → State)
    (guard : sourcePublicCheck s.publicInput = true) (precheck : publicPrecheck21 s = true)
    (k : Nat) (target : Store)
    (reached : Reached35 (sourceHash35 s store cut u sigma) s 8 0 store k target)
    (a : Bytes) (v : State)
    (hr : (a, v) ∈ (eval (sourceHash35 s store cut u sigma)
      (preludeProgram14m (attemptData7 (backbone21 s).data k target) s.publicInput)).1)
    (safe_added : ¬sourceBad35 s store cut u sigma)
    (p : ForestPoint36s (sourceHash35 s store cut u sigma) s store (sourceWhole35 s store cut u sigma))
    (w : State) (hw : w ∈ windows50 s.publicInput a)
    (value_added : w = sourceHash35 s store cut u sigma (forestPointAddress36s p)) :
    ∃ cn, PreludeCoinRead65 (sourceHash35 s store cut u sigma) s store a w cn := by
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
    have hk : k < 8 := by
      have range := reached_range50 _ _ 8 0 store k target reached
      omega
    obtain ⟨i,fill,_,_,_⟩ := getSecrets_exact_fill65 (s.data k).coins (s.data k).available sec hs
    have make (role : SecretRole65) (kind : frameCoinRole65 f = some role)
        (value : w = roleValue65 sec role) :
        ∃ cn, PreludeCoinRead65 (sourceHash35 s store cut u sigma) s store f.address w cn := by
      exact ⟨(⟨k,hk⟩,roleField65 role i),target,sec,f,role,i,reached,hs,fill,hfT,rfl,kind,rfl,value⟩
    cases f with
    | statement p => simp [designated50] at hdes
    | precommit p v' dg n =>
      simp only [designated50, Option.some.injEq] at hdes
      simp only [ProvOK50] at prov
      exact make .nonce rfl (hdes.symm.trans prov)
    | maskSeed b dg n r =>
      simp only [designated50, Option.some.injEq] at hdes
      simp only [ProvOK50] at prov
      exact make .root rfl (hdes.symm.trans prov)
    | sourceSeed b dg n r =>
      simp only [designated50, Option.some.injEq] at hdes
      simp only [ProvOK50] at prov
      exact make .root rfl (hdes.symm.trans prov)
    | attemptBinding b dg n =>
      simp only [designated50, Option.some.injEq] at hdes
      simp only [ProvOK50] at prov
      exact make .nonce rfl (hdes.symm.trans prov)
    | salt b n tag i sd =>
      simp only [designated50, Option.some.injEq] at hdes
      simp only [ProvOK50] at prov
      exact make .saltSeed rfl (hdes.symm.trans prov)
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
      exact False.elim ((forest_seed_answer_ne70 s store cut u sigma guard safe_added p f'.address dom
        (extraKind35 f') (by rw [hk]; first | exact Or.inl rfl | exact Or.inr (Or.inl rfl) | exact Or.inr (Or.inr rfl))
        (extra_shape35 s.publicInput guard f' hpub'))
        ((by rw [← hdes,he]; rfl : sourceHash35 s store cut u sigma f'.address = w).trans value_added))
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
        exact False.elim ((forest_seed_answer_ne70 s store cut u sigma guard safe_added p f'.address dom
        (extraKind35 f') (by rw [hk]; first | exact Or.inl rfl | exact Or.inr (Or.inl rfl) | exact Or.inr (Or.inr rfl))
        (extra_shape35 s.publicInput guard f' hpub'))
        ((by rw [← hdes,he]; rfl : sourceHash35 s store cut u sigma f'.address = w).trans value_added))
      · simp only [ProvOK50] at prov
        obtain ⟨f', hf'T, hk, he⟩ := prov
        have hread := prelude_trace_read50 (sourceHash35 s store cut u sigma)
          (attemptData7 (backbone21 s).data k target) s.publicInput f' hf'T
        have hpub' := prelude_trace_public50 ⟨s.publicInput, (attemptData7 (backbone21 s).data k target).variant⟩
          _ _ _ _ _ _ f' hf'T
        have dom := source_prelude_whole35 s store cut u sigma guard precheck k target reached f' hpub' .seed
          (by rw [hk]; rfl) hread
        exact False.elim ((forest_seed_answer_ne70 s store cut u sigma guard safe_added p f'.address dom
        (extraKind35 f') (by rw [hk]; first | exact Or.inl rfl | exact Or.inr (Or.inl rfl) | exact Or.inr (Or.inr rfl))
        (extra_shape35 s.publicInput guard f' hpub'))
        ((by rw [← hdes,he]; rfl : sourceHash35 s store cut u sigma f'.address = w).trans value_added))


#print axioms prelude_forest_operand_coin70
end PTOP.AspisPrivacyCertificate62
