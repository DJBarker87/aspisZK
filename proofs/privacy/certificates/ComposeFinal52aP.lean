import ComposeReadback50eP
/- Pass 36 pivot port of lean/ComposeFinal52a.lean (sha256 a10cac3310db222f): module/namespace suffix P, specification pivot twins, explicit pivot parameter. Edits against the old file are listed in COMPOSE-RESULT, thirty-sixth pass. -/

/-! Thirty-fifth pass (ComposeFinal52aP).  NEW file; imports ComposeReadback50eP only; no existing file edited.
Premises of stop_final50 at the instance: the C2 width and the public precheck at instance23, aTyped, and the
representation laws (addLaw, baseLimb) at the canonical representation canonicalRep22. -/
noncomputable section
open Classical
open scoped BigOperators
namespace PTOP.ComposeFinal52P
variable (pivot : Fin 10 → Bool)
open PTOP.ComposeSeparation36sP PTOP.ComposeFactor37P PTOP.ComposeFactor38P PTOP.ComposeFactor39P
open PTOP.ComposeChallenge40P PTOP.ComposeStagedMatch41P PTOP.ComposeInstance42P PTOP.ComposeInstance43P
open PTOP.ComposeInstance44P PTOP.ComposeStop45P PTOP.ComposeStop46P PTOP.ComposeReadback47P PTOP.ComposeReadback49P PTOP.ComposeReadback49cP
open ComposeWidths35P ComposeSeparation34P ComposeFactor33P ComposeCollision30P
open ComposeMemo29P ComposeTerminal31P ComposeStaged32P ComposeObligations26P
open ComposeArithmetic22P ComposeArithmetic25P ComposeArithmetic27P ComposeSplit28P
open ProtocolRecords EarlyRows LateRowsPivot TypedSpecPivot SpecAttemptPivot FoldCoset
open ComposeArithmetic17P ComposeArithmetic18P ComposeArithmetic23P ComposeArithmetic24P LinkModel LinkModelPivot
open AspisV8R19.DuplexFrames AspisV8R19.SourceDuplexStep
open AspisV8R19.MemoizedProgramLaw AspisV8R19.OracleProgramOps
open AspisRR.Repaired AspisRR.Fixed
open PVSim PVSim.Causal PVSim.Prelude PVSim.PreludeJoin
open PVSim.Round23 PVSim.Round23.Provenance PVSim.ConsumerBridge
open PrivacyGame PrivacyGame.Chain TypedAssemblyPivot CausalWitness20P T1AssemblyPivot CallLawPivot
open PTOP.SpecAttempt (Public)
attribute [local instance] Classical.propDecidable Classical.decEq
set_option autoImplicit false
set_option maxHeartbeats 800000
set_option maxRecDepth 4096
set_option synthInstance.maxSize 4096
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
set_option linter.deprecated false
attribute [local irreducible] PVSim.Causal.preludeCode PVSim.Causal.treeCode PVSim.Causal.semanticCode
local infix:25 " ≃ₑ " => _root_.Equiv

section Shapes52
variable {F E : Type} [Field F] [Field E]
  (g : Public F E (SemanticChallenges22 F) 10 64 22) (base : Subfield F)
  (layout : TraceLayoutObligation23 pivot g (TraceModelP.elig pivot g) (TraceModelP.depR pivot g))
  (words : CanonicalWords18 base) (tower : TowerBasis base) (rep : Q4 ≃ₑ F) (ext : E5 ≃ₑ E)
  (pre : Columns F 10) (index : Nat) (variant : R0P.Variant)
  (terminal : (Fin 3 → Fin 17 → F) → List F → SemanticChallenges22 F → F)
  (data : Nat → AttemptData) (publicInput : AspisRR.Public) (history : AspisRR.History)
  (domain queryPoint : Nat → F × F) (foldPoint : Nat → E × E) (earlyGuard : List Q4 → Bool)
  (traceGuard guard4 : PublicChallenges7 → Bool)
  (allocateWeights : OpeningMaterial21 → E5 → Bool) (allocateEvaluation : Vector5 256 → Bool)

theorem rawQ_length52 (q : Q4) : (rawQ23 q).length = 16 := by simp [rawQ23, le]

/-- (P) The C2 payload width is 128 at the instance. -/
theorem c2width52 :
    ∀ (r : Ready) (hs : List Semantic.Q) (i : Nat),
      ((backbone21 (instance23 pivot g base layout words tower rep ext pre index variant terminal data publicInput history
        domain queryPoint foldPoint earlyGuard traceGuard guard4 allocateWeights allocateEvaluation)).encodeC2 r hs i).length
        = 128 := by
  intro r hs i
  change (encodeC223 pivot g base layout words tower rep pre index variant domain (restrictReady21 r) hs i).length = 128
  unfold encodeC223
  simp only [List.length_flatMap, List.length_append, rawQ_length52]
  simp

/-- (P) The public precheck at the instance is the source public check (variant 2 by construction). -/
theorem precheck52 (guard : sourcePublicCheck publicInput = true) :
    publicPrecheck21 (instance23 pivot g base layout words tower rep ext pre index variant terminal data publicInput history
        domain queryPoint foldPoint earlyGuard traceGuard guard4 allocateWeights allocateEvaluation) = true := by
  unfold publicPrecheck21
  simp only [Bool.and_eq_true, decide_eq_true_eq]
  exact ⟨rfl, guard⟩

end Shapes52

/-- (P) aTyped: every A-source column of a free source is base-valued on the typed lanes (< 26). -/
theorem aTyped52 {F : Type} [Field F] (base : Subfield F) :
    ∀ a, ConcreteSources.aSource base 10 a ∈ typedColumns base := by
  intro a l hl x
  change (if h : 16 ≤ l.val ∧ l.val < 26 then (a.1 ⟨l.val - 16, by omega⟩ x : F)
    else if l.val = 27 then a.2.1 x else if l.val = 28 then a.2.2 x else 0) ∈ base
  have hl' : l.val < 26 := hl
  split_ifs with h1 h2 h3
  · exact (a.1 ⟨l.val - 16, by omega⟩ x).2
  · omega
  · omega
  · exact base.zero_mem


section Rep52
variable {F : Type} [Field F] [Fintype F] (base : Subfield F) (words : CanonicalWords18 base)
  (tower : TowerBasis base)

include words in
/-- The canonical word set has p elements, so the characteristic of F is p. -/
theorem charP52 : ((SerialSampler.p : ℕ) : F) = 0 := by
  have hq : CharP F (ringChar F) := ringChar.charP F
  generalize ringChar F = q at hq
  have hq0 : q ≠ 0 := CharP.char_ne_zero_of_finite F q
  have hp : 0 < SerialSampler.p := by unfold SerialSampler.p; norm_num
  have hple : SerialSampler.p ≤ q := by
    by_contra hlt
    have hlt' : q < SerialSampler.p := not_le.mp hlt
    have e : words.decode (⟨q, hlt'⟩ : SerialSampler.FieldValue) = words.decode ⟨0, hp⟩ := by
      apply Subtype.ext
      rw [words.value, words.value]
      simp [CharP.cast_eq_zero F q]
    have := congrArg Fin.val (words.decode.injective e)
    exact hq0 this
  have hmem : ((SerialSampler.p : ℕ) : F) ∈ base := by
    have h1 : (((SerialSampler.p - 1 : ℕ)) : F) ∈ base := by
      have := (words.decode ⟨SerialSampler.p - 1, by omega⟩).2
      rwa [words.value] at this
    have h2 : ((SerialSampler.p : ℕ) : F) = ((SerialSampler.p - 1 : ℕ) : F) + 1 := by
      rw [← Nat.cast_succ]; congr 1
    rw [h2]; exact base.add_mem h1 base.one_mem
  obtain ⟨w, hw⟩ : ∃ w : SerialSampler.FieldValue, (words.decode w : F) = ((SerialSampler.p : ℕ) : F) :=
    ⟨words.decode.symm ⟨_, hmem⟩, by simp⟩
  rw [words.value] at hw
  have hmod := (CharP.natCast_eq_natCast F q).1 hw
  have hwlt : w.val < SerialSampler.p := w.isLt
  have hpq : SerialSampler.p = q := by
    by_contra hne
    have hlt : SerialSampler.p < q := lt_of_le_of_ne hple hne
    unfold Nat.ModEq at hmod
    rw [Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt hlt] at hmod
    omega
  rw [hpq]; exact CharP.cast_eq_zero F q

/-- (P) baseLimb at the canonical representation: the first limb of a base element decodes to the element. -/
theorem baseLimb52 : ∀ x : F, x ∈ base →
    (words.decode (((canonicalRep22 base words tower).symm x) 0) : F) = x := by
  intro x hx
  have e := tower.embedded ⟨x, hx⟩ 0
  simp only [if_true] at e
  have : ((canonicalRep22 base words tower).symm x) 0 = words.decode.symm (tower.coords x 0) := rfl
  rw [this, Equiv.apply_symm_apply]
  exact congrArg (fun y : base => (y : F)) e

/-- (P) addLaw at the canonical representation. -/
theorem addLaw52 : ∀ a b : Q4, canonicalRep22 base words tower (Semantic.add a b) =
    canonicalRep22 base words tower a + canonicalRep22 base words tower b := by
  intro a b
  have h : ∀ i, words.decode (Semantic.add a b i) = words.decode (a i) + words.decode (b i) := by
    intro i
    apply Subtype.ext
    have e1 := words.value (Semantic.add a b i)
    have e2 := words.value (a i)
    have e3 := words.value (b i)
    have hv : (Semantic.add a b i).val = ((a i).val + (b i).val) % SerialSampler.p := rfl
    rw [AddMemClass.coe_add, e1, e2, e3, hv]
    have := congrArg (Nat.cast : ℕ → F) (Nat.mod_add_div ((a i).val + (b i).val) SerialSampler.p)
    push_cast at this
    rw [charP52 base words, zero_mul, add_zero] at this
    push_cast
    exact this
  change tower.coords.toEquiv.symm (fun i => words.decode (Semantic.add a b i)) =
    tower.coords.toEquiv.symm (fun i => words.decode (a i)) + tower.coords.toEquiv.symm (fun i => words.decode (b i))
  have h2 : (fun i => words.decode (Semantic.add a b i)) =
      (fun i => words.decode (a i)) + (fun i => words.decode (b i)) := funext h
  rw [h2]
  exact map_add tower.coords.symm _ _

end Rep52

#print axioms charP52
#print axioms baseLimb52
#print axioms addLaw52
#print axioms c2width52
#print axioms precheck52
#print axioms aTyped52

end PTOP.ComposeFinal52P
end
