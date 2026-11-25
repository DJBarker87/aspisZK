import ComposeFinal52aP
/- Pass 36 pivot port of lean/ComposeFinal52b.lean (sha256 42f192ece66b3758): module/namespace suffix P, specification pivot twins, explicit pivot parameter. Edits against the old file are listed in COMPOSE-RESULT, thirty-sixth pass. -/

/-! Thirty-fifth pass (ComposeFinal52bP).  NEW file; imports ComposeFinal52aP only; no existing file edited.
L4: the prefix-coordinate cover premises h0 h1 of stop_bound_exec46 are not needed: an executed helper-pole attempt of a
collision-free run covers both coordinates (helper_cover52), so the pole branch of the stop event forces h0 and h1, and
the other branch is the checked cut (stop_bound_exec52).  Geometry and chart: stage-form -> stage-free point form. -/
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

/-! ### (L4) the two prefix coordinates are covered whenever a helper pole is executed -/
section Cover52
variable {C D : Type} {s : CallInputs21 C D} {store : Store} {sigma : ↥(sourceShared35 s store) → State}

theorem helper_cover52 (t : Fin 8 → Slice38 s store) (G : Glob38 s store sigma (rhoT38 s store t))
    (r : AttemptReceipt21) (member : r ∈ G.g.out.attempts)
    (hout : r.result.outcome = .refused .helperPole) :
    (Block33.prefixTranscript, sqPrefix40 0) ∈ indexCover33 (guarded33 s store) ∧
    (Block33.prefixTranscript, sqPrefix40 1) ∈ indexCover33 (guarded33 s store) := by
  let H := sourceHash35 s store (cut38 store) (replay38 s store G.g) sigma
  have mem' : r ∈ (eval H (honestCallGuarded21 s store)).2.attempts := by
    rw [out_eq39 G]; exact member
  have call : (eval H (honestCallGuarded21 s store)).2 = (eval H (callCode21 s 8 0 store)).2 := by
    unfold honestCallGuarded21 honestCall21
    rw [if_pos G.precheck]
  rw [call] at mem'
  obtain ⟨usedStore, reached, actual⟩ := receipt_reached39 H s 8 0 store r mem'
  have hout' : (eval H (attemptCode21 s r.index usedStore)).2.outcome = .refused .helperPole := by
    rw [actual]; exact hout
  obtain ⟨a, v, a', v', e1, e2, ⟨u, hu⟩, ⟨u', hu'⟩, hh⟩ := helper_slots46 H s r.index usedStore hout'
  have s0 : sqPrefix40 0 = A40 + 1 := by unfold sqPrefix40; simp
  have s1 : sqPrefix40 1 = A40 + 4 := by unfold sqPrefix40; simp
  have c1 := slot_cover40 G r.index usedStore reached .prefixTranscript (Or.inl rfl) (A40+1) (a, v) e1
  have c2 := slot_cover40 G r.index usedStore reached .prefixTranscript (Or.inl rfl) (A40+4) (a', v') e2
  rw [s0, s1]
  exact ⟨c1, c2⟩

end Cover52

section Bound52
variable {F : Type} [Field F] [Fintype F] {C D : Type} (s : CallInputs21 C D) (store : Store)
  (sigma : ↥(sourceShared35 s store) → State) {Pi : Type} (publish0 : PVSim.Causal.Publication → Pi)

/-- An executed helper-pole attempt off BadT38 covers both prefix coordinates. -/
theorem exec_pole_cover52
    (guard : sourcePublicCheck s.publicInput = true) (precheck : publicPrecheck21 s = true)
    (c2width : ∀ (r : Ready) (hs : List Semantic.Q) (i : Nat), ((backbone21 s).encodeC2 r hs i).length = 128)
    (j : Fin 8) (t : Fin 8 → Slice38 s store) (nb : ¬ BadT38 s store sigma t)
    (hx : ExecStop46 s store sigma publish0 j t) (hp : PoleCut45 s store sigma j.val (t j)) :
    (Block33.prefixTranscript, sqPrefix40 0) ∈ indexCover33 (guarded33 s store) ∧
    (Block33.prefixTranscript, sqPrefix40 1) ∈ indexCover33 (guarded33 s store) := by
  obtain ⟨g0, hg0⟩ := guarded_total38 s store (fun (_ : Nat) (ra : Occurrence33) => rhoT38 s store t ra) sigma
  have hc' : ¬ CollEv38 (kfn38 s store) g0.evs := fun h => nb ⟨g0, hg0, h⟩
  let G : Glob38 s store sigma (rhoT38 s store t) := ⟨g0, hg0, guard, precheck, c2width, hc'⟩
  have hprev : ∀ i', i' < j.val → ∃ why,
      (iaOut38 s store sigma (rhoT38 s store t) i' (stAt38 s store (dig38 s store sigma) i')).outcome =
        .refused why := by
    intro i' hi'
    have hi8 : i' < 8 := by have := j.isLt; omega
    have h1 := hx.1 ⟨i', hi8⟩ hi'
    have e := ia_slice38 s store sigma publish0 t ⟨i', hi8⟩
    unfold iaModel38 at e
    exact retry_att31_43 publish0 _ (Eq.mp (congrArg retry31 e.symm) h1)
  obtain ⟨r, member, hri⟩ := exists_receipt43 G j.val j.isLt hprev
  obtain ⟨hk, hia⟩ := receipts_ia41 G r member
  have hout : r.result.outcome = .refused .helperPole := by
    rw [← hia, hri, iaOut_slice38 s store sigma t j]
    exact hp
  exact helper_cover52 t G r member hout

/-- stop_bound_exec46 WITHOUT the cover premises h0 h1 (same bound, same other premises). -/
theorem stop_bound_exec52 (rep : PVSim.Causal.Q4 ≃ₑ F) (pre : Columns F 10) (index : ℕ) (variant : R0P.Variant)
    (hhelper : ∀ lam chi, s.helper lam chi = .error .activePole →
      ¬ helperClear23 pre index variant (rep lam) (rep chi))
    (guard : sourcePublicCheck s.publicInput = true) (precheck : publicPrecheck21 s = true)
    (c2width : ∀ (r : Ready) (hs : List Semantic.Q) (i : Nat), ((backbone21 s).encodeC2 r hs i).length = 128)
    (epsChk : ℚ)
    (hChk : ∀ j : Fin 8, mass (uniform : JointTape22 (TCs42 s store) (JIndex33 (guarded33 s store) → State)
        (TRIndex33 (guarded33 s store) → State) → ℚ) (fun x => CheckedCut45 s store sigma j.val x) ≤ epsChk) :
    StopBoundExec46 s store sigma publish0 (((4096 * fibre45 : ℕ) : ℚ) / (256^32 : ℕ) + epsChk) := by
  by_cases hcov : (Block33.prefixTranscript, sqPrefix40 0) ∈ indexCover33 (guarded33 s store) ∧
      (Block33.prefixTranscript, sqPrefix40 1) ∈ indexCover33 (guarded33 s store)
  · exact stop_bound_exec46 s store sigma publish0 rep pre index variant hhelper guard precheck c2width
      hcov.1 hcov.2 epsChk hChk
  · intro j
    have hw : ∀ t, 0 ≤ (uniform : (Fin 8 → Slice38 s store) → ℚ) t := fun _ => by unfold uniform; positivity
    have hk : mass (uniform : Slice38 s store → ℚ) (fun x => CheckedCut45 s store sigma j.val x) ≤ epsChk := hChk j
    have hf : (0 : ℚ) ≤ ((4096 * fibre45 : ℕ) : ℚ) / (256^32 : ℕ) := by positivity
    calc mass (uniform : (Fin 8 → Slice38 s store) → ℚ)
          (fun t => ¬ BadT38 s store sigma t ∧ ExecStop46 s store sigma publish0 j t)
        ≤ mass (uniform : (Fin 8 → Slice38 s store) → ℚ)
          (fun t => CheckedCut45 s store sigma j.val (t j)) :=
          mass_mono _ hw (fun t ht => by
            rcases stop_split45 s store sigma j.val (t j) ht.2.2 with hp | hc
            · exact absurd (exec_pole_cover52 s store sigma publish0 guard precheck c2width j t ht.1 ht.2 hp) hcov
            · exact hc)
      _ = mass (uniform : Slice38 s store → ℚ) (fun x => CheckedCut45 s store sigma j.val x) :=
          mass_coord46 (S := Slice38 s store) j (fun x => CheckedCut45 s store sigma j.val x)
      _ ≤ epsChk := hk
      _ ≤ _ := le_add_of_nonneg_left hf

end Bound52

#print axioms helper_cover52
#print axioms exec_pole_cover52
#print axioms stop_bound_exec52

/-! ### geometry and chart: the stage-form premises follow from stage-free statements about the fixed domain -/
section Geo52
variable {F E : Type} [Field F] [Field E]

/-- (X) the public weight statement at one domain index, stated without any stage: the opening weight of the
circle point (queryPoint n) at every coefficient position is in the base field. -/
def GeoPoint52 (g : Public F E (SemanticChallenges22 F) 10 64 22) (base : Subfield F)
    (queryPoint : Nat → F × F) : Prop :=
  ∀ n : Nat, n < 2^18 → ∀ (s : Fin 4) (j : Fin (4*(4*64))),
    fibreL (queryPoint n).1 (queryPoint n).2 (coefficient g.order (Pi.single (g.order j) 1)) s ∈ base

/-- (X) the chart statement at one domain index, without any stage. -/
def ChartPoint52 (domain queryPoint : Nat → F × F) : Prop :=
  ∀ n : Nat, n < 2^18 → ∀ k : Fin 4, domain (4*n+k.val) = fibrePoint24 (queryPoint n).1 (queryPoint n).2 k

theorem getD_lt52 (qs : List Nat) (h : ∀ q0 ∈ qs, q0 < 2^18) (i : Nat) : qs.getD i 0 < 2^18 := by
  by_cases hi : i < qs.length
  · rw [List.getD_eq_getElem _ _ hi]
    exact h _ (List.getElem_mem hi)
  · rw [List.getD_eq_default _ _ (by omega)]
    norm_num

theorem geometry_of_point52 (g : Public F E (SemanticChallenges22 F) 10 64 22) (base : Subfield F)
    (rep : Q4 ≃ₑ F) (ext : E5 ≃ₑ E) (queryPoint : Nat → F × F) (foldPoint : Nat → E × E)
    (hg : GeoPoint52 g base queryPoint) (c : PublicChallenges7) (hq : ∀ q0 ∈ c.queries, q0 < 2^18) :
    geoBase base (challengeOf22 g rep ext queryPoint foldPoint c) := by
  intro i s j
  exact hg _ (getD_lt52 c.queries hq i.val) s j

theorem chart_of_point52 (g : Public F E (SemanticChallenges22 F) 10 64 22)
    (rep : Q4 ≃ₑ F) (ext : E5 ≃ₑ E) (domain queryPoint : Nat → F × F) (foldPoint : Nat → E × E)
    (hc : ChartPoint52 domain queryPoint) (c : PublicChallenges7) (hq : ∀ q0 ∈ c.queries, q0 < 2^18) :
    ∀ i : Fin 22, ∀ k : Fin 4, domain (4*c.queries.getD i.val 0+k.val) = fibrePoint24
      ((challengeOf22 g rep ext queryPoint foldPoint c).cx i)
      ((challengeOf22 g rep ext queryPoint foldPoint c).cy i) k := by
  intro i k
  exact hc _ (getD_lt52 c.queries hq i.val) k

end Geo52

#print axioms getD_lt52
#print axioms geometry_of_point52
#print axioms chart_of_point52

end PTOP.ComposeFinal52P
end
