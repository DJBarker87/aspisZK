import AspisPrivacyCertificate56cP
/- Certificate P lexical pivot port of lean/AspisPrivacyCertificate56d.lean (sha256 23f5934e341578f5): module/namespace suffix P, specification pivot twins, explicit pivot parameter. Edits against the old file are listed in COMPOSE-RESULT, thirty-sixth pass. -/

/-! Certificate pass 9, part d (suffix 56): OPERAND COVER of the forest points and the semantic-rail points of
the real call, on the labelled classification of the composition lane (ComposeSeparation36P points).

For a point `p` whose address is `forestPointAddress36s p` / `prefixPointAddress36s p`, the window of the address
(the designated operand, read off the address bytes by `windows56`) is the answer of an earlier READ of the
call that lies in the whole domain `sourceWhole35`, hence (source_whole_coordinate50) a tape cell `u i`.  No new
premise: the premises are those of the composition lane's points (public check, precheck, reached attempt).
This is the point-level content of ForestReadback49 (forest points) and of the semantic part of
NonForestCover49. -/
noncomputable section
open Classical
open scoped BigOperators
namespace PTOP.AspisPrivacyCertificate56dP
variable (pivot : Fin 10 → Bool)
open PTOP.AspisPrivacyInstance48P PTOP.ComposeFactor39P PTOP.ComposeCollision30P PTOP.ComposeTerminal31P
open PTOP.AspisPrivacyCertificate48P PTOP.AspisPrivacyCertificate39P PTOP.AspisPrivacyCertificate49P
open PTOP.AspisPrivacyCertificate50P PTOP.AspisPrivacyCertificate51P
open PTOP.AspisPrivacyCertificate56aP
open PTOP.ComposeSeparation36sP PTOP.ComposeFactor37P PTOP.ComposeFactor38P PTOP.ComposeFactor39P
open ProtocolRecords EarlyRows LateRowsPivot TypedSpecPivot CausalWitness20P LinkModel LinkModelPivot SpecAttemptPivot
open PTOP.LateRows hiding Endpoints Full Late Originals RepeatEquations Tail URecord aProject bProject balance_a balance_b baseOriginalBatch basePreparedParts baseSevenPrepared batch_functional batch_functional_lift batched batchedLift chartP circleL coefficient columnDot columnDotLift columnRecord column_complete complete_record earlyP endpoints equation_pack extraCoefficients extractU extract_full extract_inject fibreL fibre_lift foldResidual foldResidual_apply fullE fullL fullM fullN fullOffset fullRecord fullRhs fullU fullVP full_complete full_end_count full_end_support full_split functional_expansion functionals hom_two inactiveP injectLane injectU lateMap liftVec lineBasis_lift opened_compensation original_batch originals own_u_zero preparedParts queryOriginals queryOriginals_repeated rawVector raw_mle repeatV repeat_record restV restrict_inject row28_lift row28_zero seven_prepared slotsMap sourceColumns source_u source_value specified_slots transport_equation
open PTOP.SpecAttempt hiding Output V boundaryValid geo law mem_support obs pubLaw pubLaw_none publish sE sL sM sN sOffset sRhs sU sVP specPass specPass_public specValid spec_complete spec_count spec_field_privacy spec_public_sampler support terminalDegree uniform_support value weights
open ComposeWidths35P ComposeSeparation34P ComposeFactor33P ComposeCollision30P
open ComposeMemo29P ComposeTerminal31P ComposeStaged32P ComposeObligations26P
open AspisV8R19.DuplexFrames AspisV8R19.SourceDuplexStep
open AspisV8R19.MemoizedProgramLaw AspisV8R19.OracleProgramOps
open AspisRR.Repaired AspisRR.Fixed
open PVSim PVSim.Causal PVSim.Prelude PVSim.PreludeJoin PVSim.Round23.Provenance
open PrivacyGame PrivacyGame.Chain
attribute [local instance] Classical.propDecidable Classical.decEq
set_option autoImplicit false
set_option maxHeartbeats 800000
set_option maxRecDepth 2048
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false

section Points
variable {C D : Type} (s : CallInputs21 C D) (store : Store) (cut : CallResult21)
  (u : Fin 28427056 → State) (sigma : ↥(sourceShared35 s store) → State)

/-- The cover of one read address: its window has an element that is a tape cell. -/
def TapeCover56 (a : Bytes) : Prop :=
  ∃ w ∈ windows56 s.publicInput.pubBytes.length a, ∃ i : Fin 28427056, u i = w

/-- Any address of the whole domain has its ANSWER as a tape cell. -/
theorem answer_tape56 (guard : sourcePublicCheck s.publicInput = true) (b : Bytes)
    (hb : b ∈ sourceWhole35 s store cut u sigma) :
    ∃ i : Fin 28427056, u i = sourceHash35 s store cut u sigma b :=
  source_whole_coordinate50 s store cut u sigma guard b hb

theorem winOff_leaf56 (P : Nat) (t : TreeFlavour36s) :
    winOff56 P (treeKind36s t) = some (leafSaltOff56 (if t = .c1 then 480 else 128)) := by
  cases t <;> rfl

theorem winOff_rawPhase56 (P : Nat) (k : Kind35) (hk : winOff56 P k = some 0) (phase : Fin 3) :
    winOff56 P (rawPhaseKind36s k phase) = some 0 := by
  unfold rawPhaseKind36s
  split_ifs <;> first | exact hk | rfl

theorem winOff_semanticKind56 (P : Nat) (row : Nat) : winOff56 P (semanticKind35 row) = some 0 := by
  unfold semanticKind35
  split_ifs <;> rfl

theorem winOff_openingKind56 (P : Nat) (row : Nat) : winOff56 P (openingKind35 row) = some 0 := by
  unfold openingKind35
  split_ifs <;> rfl

/-- FOREST POINTS: a leaf's window is its salt (the answer of the salt read), a parent's window is its left
child's answer. -/
theorem forest_point_cover56 (guard : sourcePublicCheck s.publicInput = true)
    (p : ForestPoint36s (sourceHash35 s store cut u sigma) s store (sourceWhole35 s store cut u sigma)) :
    TapeCover56 s u (forestPointAddress36s p) := by
  have pw := (public_guard35 s.publicInput guard).1
  have sh := forest_point_shape36s (sourceHash35 s store cut u sigma) s store _ p
  unfold TapeCover56
  rw [windows_of_kind56 _ _ _ pw sh]
  have dom := p.source.reads
  by_cases hl : p.level = 0
  · have hk : forestPointKind36s p = treeKind36s p.source.tree := by simp [forestPointKind36s, hl]
    rw [hk, winOff_leaf56]
    have ib : p.index < PModel.width 18 0 := by have := p.indexBound; rw [hl] at this; exact this
    have addr : forestPointAddress36s p = saltedLeafAddress (treeTag36s p.source.tree)
        (p.source.forest.payload p.index)
        (sourceHash35 s store cut u sigma (forestSaltAddress35 p.source.forest p.index)) := by
      unfold forestPointAddress36s
      rw [hl]
      simp only [forestAddress35, p.source.tag]
    have hw := p.source.payloadWidth p.index ib
    have salt := leaf_salt_read56 (treeTag36s p.source.tree) (p.source.forest.payload p.index)
      (sourceHash35 s store cut u sigma (forestSaltAddress35 p.source.forest p.index))
    rw [← hw] at *
    obtain ⟨i, hi⟩ := answer_tape56 s store cut u sigma guard _ (dom.1 p.index ib)
    refine ⟨_, ?_, i, hi⟩
    simp only [Option.toList_some, List.map_cons, List.map_nil, List.mem_singleton]
    rw [addr, hw, salt]
  · obtain ⟨l, hl'⟩ : ∃ l, p.level = l + 1 := Nat.exists_eq_succ_of_ne_zero hl
    have hk : forestPointKind36s p = .parent := by simp [forestPointKind36s, hl]
    rw [hk]
    have lt : l < 18 := by have := p.levelBound; omega
    have lb : l ≤ 18 := le_of_lt lt
    have ib : 2 * p.index < PModel.width 18 l := (child_bounds35 18 l p.index lt
      (by have := p.indexBound; rw [hl'] at this; exact this)).1
    have addr : forestPointAddress36s p = nodeAddress
        (sourceHash35 s store cut u sigma (forestAddress35 (sourceHash35 s store cut u sigma) p.source.forest l (2 * p.index)))
        (sourceHash35 s store cut u sigma (forestAddress35 (sourceHash35 s store cut u sigma) p.source.forest l (2 * p.index + 1))) := by
      unfold forestPointAddress36s
      rw [hl']
      rfl
    obtain ⟨i, hi⟩ := answer_tape56 s store cut u sigma guard _ (dom.2 l lb (2 * p.index) ib)
    refine ⟨_, ?_, i, hi⟩
    simp only [winOff56, Option.toList_some, List.map_cons, List.map_nil, List.mem_singleton]
    rw [addr, parent_left_read56]

end Points

end PTOP.AspisPrivacyCertificate56dP

#print axioms PTOP.AspisPrivacyCertificate56dP.forest_point_cover56
