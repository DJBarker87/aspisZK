import FreshProjections
noncomputable section
open Classical
open scoped BigOperators
namespace PTOP.AspisPrivacyCertificate62
open PTOP.ComposeReplayX
variable (pivot : Fin 10 → Bool)
open PTOP.ComposeReadback50P PTOP.ComposeSeparation36sP PTOP.ComposeFactor37P PTOP.ComposeFactor38P PTOP.ComposeFactor39P
open PTOP.ComposeChallenge40P PTOP.ComposeStagedMatch41P PTOP.ComposeInstance42P PTOP.ComposeInstance43P
open PTOP.ComposeInstance44P PTOP.ComposeReadback47P PTOP.ComposeReadback49P PTOP.ComposeReadback49cP
open ComposeWidths35P ComposeSeparation34P ComposeFactor33P ComposeCollision30P
open ComposeMemo29P ComposeTerminal31P ComposeStaged32P ComposeObligations26P
open ComposeArithmetic22P ComposeArithmetic25P ComposeArithmetic27P ComposeSplit28P
open ProtocolRecords EarlyRows LateRowsPivot TypedSpecPivot SpecAttemptPivot FoldCoset
open ComposeArithmetic17P ComposeArithmetic18P ComposeArithmetic23P ComposeArithmetic24P LinkModel LinkModelPivot
open AspisV8R19.DuplexFrames AspisV8R19.SourceDuplexStep
open AspisV8R19.MemoizedProgramLaw AspisV8R19.OracleProgramOps
open AspisRR.Repaired AspisRR.Fixed
open PVSim PVSim.Causal PVSim.Prelude PVSim.PreludeJoin
open PTOP.SpecAttempt (Public)
open PVSim.Round23 PVSim.Round23.Provenance PVSim.ConsumerBridge
open PrivacyGame PrivacyGame.Chain TypedAssemblyPivot CausalWitness20P T1AssemblyPivot CallLawPivot
attribute [local instance] Classical.propDecidable Classical.decEq
set_option autoImplicit false
set_option maxHeartbeats 800000
set_option maxRecDepth 4096
set_option synthInstance.maxSize 4096
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
set_option linter.deprecated false
attribute [local irreducible] PVSim.Causal.preludeCode PVSim.Causal.treeCode PVSim.Causal.semanticCode PVSim.Causal.c2Code3 PVSim.Semantic.c2Input
local infix:25 " ≃ₑ " => _root_.Equiv


open PTOP.CallLaw31V

open PTOP.ComposeStopV PTOP.CausalWitness20V PTOP.ComposeStaged32V
attribute [local irreducible] pubOf50 publishX attachAttemptX replayLogX
set_option maxRecDepth 16384

open PTOP.CallNearV
open PTOP.AspisPrivacyCertificate55gP

open PTOP.ComposeFinal53 PTOP.ComposeStop45P PTOP.ComposeStop46P PTOP.ComposeFinalV PTOP.ComposeFinal52P PTOP.ComposeStopV PTOP.ComposeModelV




open PTOP.AspisPrivacyCertificate50P PTOP.AspisPrivacyCertificate57cP PTOP.AspisPrivacyCertificate58cP PTOP.ComposeReplayX

open PTOP.AspisPrivacyCertificate57fP
open PTOP.AspisPrivacyCertificate39P PTOP.AspisPrivacyCertificate51P PTOP.AspisPrivacyCertificate55fP PTOP.AspisPrivacyCertificate56cP
open scoped BigOperators
attribute [local irreducible] baselineInput62 nativeG063 Finset.sum mass weightK51 Fintype.card Finset.univ
attribute [-instance] Subtype.instDecidableEq
namespace AdaptiveAspis


open PrivacyGame.Chain.Carrier
open PTOP.AspisPrivacyCertificate56aP
variable {F E : Type} [Field F] [Field E] [Fintype F] [Fintype E]
variable {pivot : Fin 10 → Bool} {I : Type} [Fintype I] [Nonempty I]
variable (a : I → AspisData pivot F E) {Pi : Type} (publish0 : Publication → Pi)
attribute [local irreducible] gameFinite62 nativeEmitX62


theorem alias_local (i : I) (h : AU a → State) (c : PC50) (u : Fin (callSlots a) → State) :
    PrivacyGame.Chain.Alias (shared a i) (game a publish0 i) (h,c,u) ↔
      PrivacyGame.Chain.Alias (S57 (a i).s (a i).store) (gameFinite62 (a i).s (a i).store publish0)
        (restrictTable a i h,c,u) := by
  simp only [PrivacyGame.Chain.Alias,freshRun,fresh_aliased]

theorem real_union (i : I) (h : AU a → State) (c : PC50) :
    real (game a publish0 i c) h = observationIn a publish0 i
      (real (gameFinite62 (a i).s (a i).store publish0 c) (restrictTable a i h)) :=
  Carrier.real_lift _ _ _ h

theorem native_union (i : I) (h : AU a → State) (c : PC50) :
    real (game a publish0 i c) h = observationIn a publish0 i
      (encodeObs62 (a i).s (a i).store publish0
        (nativeEmitX62 (withCoins50 (a i).s c) publish0
          (fun b => restrictTable a i h (enc57 (a i).s (a i).store b))
          (eval (nativeLabelHash36s (fun b => restrictTable a i h (enc57 (a i).s (a i).store b)))
            (guarded33 (withCoins50 (a i).s c) (a i).store)))) := by
  rw [real_union]
  congr 1
  rw [← native_finite_real63]
  apply Subtype.ext
  symm
  exact encodeObs_val62 _ _ _ _ (real (gameFinite62 (a i).s (a i).store publish0 c) (restrictTable a i h)).property

theorem preCover_union (i : I) (guard : sourcePublicCheck (a i).s.publicInput = true)
    (width : ∀ (r : Ready) (hs : List Semantic.Q) (k : Nat),
      ((backbone21 (a i).s).encodeC2 r hs k).length = 128)
    (h : AU a → State) (c : PC50) (u : Fin (callSlots a) → State) :
    ∀ x ∈ (freshRun (shared a i) (game a publish0 i) (h,c,u)).reads,
      ∃ w ∈ windows56 (a i).s.publicInput.pubBytes.length x.val,
        (∃ j : Fin (callSlots a), u j = w) ∨ (∃ cn : CoinCoord50, c cn = w) := by
  intro x hx
  change x ∈ (fresh (shared a i) (game a publish0 i c) (fun _ => none) u (sharedContext (shared a i) h)).reads at hx
  rw [fresh_reads] at hx
  obtain ⟨y,hy,rfl⟩ := Finset.mem_image.mp hx
  rw [address_val]
  exact preCoverFinite62 (a i).s (a i).store publish0 guard width (restrictTable a i h,c,u) y hy

theorem aliasBound_union (i : I) (h : AU a → State) (c : PC50) :
    mass (uniform : (Fin (callSlots a) → State) → ℚ)
      (fun u => PrivacyGame.Chain.Alias (shared a i) (game a publish0 i) (h,c,u)) ≤ (0 : ℚ)/1 := by
  have he := mass_event_congr62 (uniform : (Fin (callSlots a) → State) → ℚ) _ _
    (fun u => alias_local a publish0 i h c u)
  rw [he]
  exact aliasBoundFinite62 (a i).s (a i).store publish0 (restrictTable a i h,c)

theorem collisionBound_union (i : I) (h : AU a → State) (c : PC50) :
    mass (uniform : (Fin (callSlots a) → State) → ℚ) (collision a publish0 i h c) ≤ Coll30 :=
  collisionBound62 (a i).s (a i).store publish0 (restrictTable a i h,c)

#print axioms address_mem
#print axioms observation_mem
#print axioms address_injective
#print axioms observation_injective
#print axioms address_overlap
#print axioms observation_overlap
#print axioms restrict_apply
#print axioms restrict_anchor
#print axioms shared_image
#print axioms shared_mem_bytes
#print axioms shared_local
#print axioms det_local
#print axioms fresh_union
#print axioms fresh_output
#print axioms fresh_reads
#print axioms fresh_aliased
#print axioms fresh_cache_local
#print axioms fresh_cache_outside
#print axioms alias_local
#print axioms real_union
#print axioms native_union
#print axioms preCover_union
#print axioms aliasBound_union
#print axioms collisionBound_union
end AdaptiveAspis
end PTOP.AspisPrivacyCertificate62
end
