import CoverSelectedWords

/-! Selected field masks are retained by a real byte-oracle prelude. This is
an execution construction, not merely an arbitrary labelled-answer path. -/
noncomputable section
open Classical
namespace ManySpend.Cover
open V1Close PTOP PTOP.ComposeArithmetic17P PTOP.ComposeArithmetic18P
open PTOP.ComposeArithmetic23P PTOP.ComposeInstance42P PTOP.ComposeInstance44P
open PTOP.ComposeFactor33P PTOP.LinkModelPivot
open PVSim PVSim.Causal PVSim.Prelude PVSim.PreludeJoin
open AspisV8R19.SourceDuplexStep AspisV8R19.DuplexFrames
open AspisV8R19.MemoizedProgramLaw
set_option autoImplicit false
set_option maxHeartbeats 500000
set_option maxRecDepth 2048
attribute [local irreducible] preludeCode treeCode semanticCode stream publicJoint jointOf23

variable {F E : Type} [Field F] [Field E] [Fintype F] [Fintype E]

/-- Any chosen mask pair, not just the public sampler's original masks,
is realized by an accepted native prelude. The successful public joint tape
supplies nonempty balanced fibres; public entry supplies entropy/reservation. -/
theorem selected_masks_prelude {C D : Type} (pivot : Fin 10 → Bool)
    (g : SpecAttempt.Public F E (ComposeArithmetic22P.SemanticChallenges22 F) 10 64 22)
    (base : Subfield F) (words : CanonicalWords18 base)
    (layout : TraceLayoutObligation23 pivot g (TraceModelP.elig pivot g) (TraceModelP.depR pivot g))
    (tower : LinkModel.TowerBasis base) (s : CallInputs21 C D) (store : Store)
    (hpre : publicPrecheck21 s = true) (entry : EntersMaterial44 s store)
    (u : ReceivedTape18 42690 8192)
    (success : publicJoint pivot g base words layout tower u ≠ none)
    (masks : ConcreteSources.A base 10 × BIndependent pivot g base (TraceModelP.elig pivot g)) :
    let d := attemptData7 (backbone21 s).data 0 store
    ∃ (H : Hash) (ready : Prelude.Ready),
      (eval H (preludeProgram14m d s.publicInput)).2.outcome = .Accepted ready ∧
      readySources23 pivot g base layout words tower (restrictReady21 ready) = some masks := by
  intro d
  obtain ⟨j,hj⟩ := native_joint_of_public_success pivot g base words layout tower
    s store hpre entry u success masks
  let u' := jTape42 s store j
  have joint := hj
  unfold joint42 jointOf23 SerialSampler.forget at joint
  obtain ⟨raw,hr,masks_eq⟩ := Option.map_eq_some_iff.mp joint
  have hz : receivedPair18 zero zero 42690 8192 u' = some raw := by
    rw [receivedPair_eq18 zero zero 42690 8192 (by norm_num) (by norm_num)
      (by norm_num) (by norm_num)]
    rw [receivedPair_eq18 0 0 42690 8192 (by norm_num) (by norm_num)
      (by norm_num) (by norm_num)] at hr
    exact hr
  obtain ⟨sec,hsec,hfresh⟩ := env_none44 _ _ _ entry
  obtain ⟨H,ready,ha,hms,hds,_⟩ := selected_words_prelude d s.publicInput sec hsec hfresh u' raw hz
  refine ⟨H,finiteReady ready,ha,?_⟩
  rw [finiteReady_restrict21]
  have r : restrictReady21 ready =
      ⟨ready.payload,List.ofFn (fun i => (raw.1 i).val),List.ofFn (fun i => (raw.2 i).val)⟩ := by
    unfold restrictReady21
    rw [hms,hds]
  rw [r,ready_words23]
  exact congrArg some masks_eq

end ManySpend.Cover
end
#print axioms ManySpend.Cover.selected_masks_prelude

