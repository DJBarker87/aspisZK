import ComposeStagedMatch41P
/- Pass 36 pivot port of lean/ComposeInstance42.lean (sha256 95309a96cdcb8756): module/namespace suffix P, specification pivot twins, explicit pivot parameter. Edits against the old file are listed in COMPOSE-RESULT, thirty-sixth pass. -/

/-! Twenty-ninth pass: the stagedAttempt32 pivot instance for honestCallGuarded21 (ComposeInstance42P).
NEW file; imports ComposeStagedMatch41P only; no existing file edited.
DESIGN CHOICES (disclosed):
 * The challenge carrier of the instance is the transcript-challenge role slice itself, C := TCIndex33 .. -> State, with
   cOf := id and issued := the public issue map composed with decodeTC40.  Then every gate, the witness W and the
   arithmetic cut are functions of the actual TC slice, and no independence of the native outcome from the
   undecoded TC coordinates is needed for the definition.  (The ruling of the twenty-seventh pass took
   C := ControlChallenges32; the decoder is unchanged, only the carrier is finer.)
 * The arithmetic cut function is the literal classification of the native single-attempt outcome iaOut38 at the
   actual slice (cutOf42), so ClassCoverage32 holds for the event stop42 := "some site cuts" and the eps bound of
   the diagonal stop is the retained premise, not an instance parameter.
-/
noncomputable section
open Classical
open scoped BigOperators
namespace PTOP.ComposeInstance42P
variable (pivot : Fin 10 → Bool)
open PTOP.ComposeSeparation36sP PTOP.ComposeFactor37P PTOP.ComposeFactor38P PTOP.ComposeFactor39P
open PTOP.ComposeChallenge40P PTOP.ComposeStagedMatch41P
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
open PVSim.Round23 PVSim.Round23.Provenance
open PrivacyGame PrivacyGame.Chain CausalWitness20P T1AssemblyPivot CallLawPivot
attribute [local instance] Classical.propDecidable Classical.decEq
set_option autoImplicit false
set_option maxHeartbeats 800000
set_option maxRecDepth 2048
set_option synthInstance.maxSize 4096
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
set_option linter.deprecated false
attribute [local irreducible] PVSim.Causal.preludeCode PVSim.Causal.treeCode PVSim.Causal.semanticCode

section Defs42
variable {C D : Type} (s : CallInputs21 C D) (store : Store)
  (sigma : ↥(sourceShared35 s store) → State)

/-- The challenge carrier: the transcript-challenge role coordinates of one attempt. -/
abbrev TCs42 := TCIndex33 (guarded33 s store) → State

/-- The J role slice read as a position-indexed received tape (zero off the index set). -/
def jReader42 (x : JIndex33 (guarded33 s store) → State) (b : Block33) (i : Nat) : State :=
  if h : ∃ r : JIndex33 (guarded33 s store), r.val.val = (b,i) then x h.choose else 0

def jTape42 (x : JIndex33 (guarded33 s store) → State) : ReceivedTape18 42750 8192 :=
  (fun i => jReader42 s store x .maskStream i.val, fun j => jReader42 s store x .dStream j.val)

/-- The environment of attempt k at the threaded store: the prelude terminal (entropy / reservation), and the
late allocation bits fixed to the named exclusion LateAllocationFailureOutsideModel32. -/
def env42 (k : Nat) : Environment32 Unit :=
  ⟨fun _ => environment31 (s.data k).coins (s.data k).available (stAt38 s store (dig38 s store sigma) k),
    fun _ => true, fun _ => true⟩

theorem env42_exclusion (k : Nat) :
    LateAllocationFailureOutsideModel32 (env42 s store sigma k) (fun _ _ => true) :=
  ⟨fun _ => ⟨rfl,rfl⟩,fun _ _ => rfl⟩

/-- Literal classification of a native attempt outcome by arithmetic site (the checked tags are the
arithmetic class; entropy and reservation are environment, never a cut). -/
def cutOf42 (r : AttemptResult21) : ArithmeticSite32 → Option ArithmeticCut32
  | .semantic => match r.outcome with
      | .refused .helperPole => some .helperPole
      | .terminal .helperPublic => some (.checked .helperPublic)
      | .terminal .padding => some (.checked .padding)
      | .terminal .helperLength => some (.checked .helperLength)
      | .terminal .helperSum => some (.checked .helperSum)
      | _ => none
  | .boundaries => match r.outcome with
      | .terminal (.boundary i) => some (.checked (.boundary i))
      | _ => none
  | .terminal => match r.outcome with
      | .terminal .terminal => some (.checked .terminal)
      | _ => none
  | .weights => match r.outcome with
      | .terminal .weightsAllocation => some (.checked .weightsAllocation)
      | _ => none
  | .evaluation => match r.outcome with
      | .terminal .evaluationAllocation => some (.checked .evaluationAllocation)
      | _ => none

/-- The arithmetic cut function of the instance: the cut classification of the native single-attempt
outcome at the actual slice (tc, j, tr) of attempt k. -/
def arith42 {F : Type} {n : Nat} (k : Nat) :
    Columns F n → TCs42 s store → (JIndex33 (guarded33 s store) → State) × (TRIndex33 (guarded33 s store) → State) →
    ArithmeticSite32 → Option ArithmeticCut32 :=
  fun _ tc jr site =>
    cutOf42 (iaOut38 s store sigma (rhoT38 s store (fun _ => (tc,jr.1,jr.2))) k
      (stAt38 s store (dig38 s store sigma) k)) site

def stop42 {F : Type} {n : Nat} : Columns F n → TCs42 s store → Prop :=
  fun T tc => ∃ k jr site, arith42 s store sigma (F := F) (n := n) k T tc jr site ≠ none

theorem cutOf42_class (r : AttemptResult21) (site : ArithmeticSite32) (tag : Terminal21)
    (h : cutOf42 r site = some (.checked tag)) : arithmeticClass31 tag := by
  unfold cutOf42 at h
  split at h <;> (try split at h) <;> (try split at h) <;>
    first | (simp at h; subst h; simp [arithmeticClass31]) | (simp at h)

end Defs42

local infix:25 " ≃ₑ " => _root_.Equiv

section Inst42
variable {F E : Type} [Field F] [Field E] [Fintype F]
  (g : Public F E (SemanticChallenges22 F) 10 64 22) (base : Subfield F)
  (words : CanonicalWords18 base) (rep : Q4 ≃ₑ F) (ext : E5 ≃ₑ E)
  (layout : TraceLayoutObligation23 pivot g (TraceModelP.elig pivot g) (TraceModelP.depR pivot g))
  (tower : TowerBasis base) (pre : Columns F 10) (index : Nat) (variant : R0P.Variant)
  (terminal : (Fin 3 → Fin 17 → F) → List F → SemanticChallenges22 F → F)
  (queryPoint : Nat → F × F) (foldPoint : Nat → E × E)
  {C D : Type} (s : CallInputs21 C D) (store : Store)
  (sigma : ↥(sourceShared35 s store) → State)

/-- The public issue map applied to the decoded challenge of the TC slice. -/
def issued42 (tc : TCs42 s store) : Public F E (SemanticChallenges22 F) 10 64 22 :=
  issued40 (challengeOf22 g rep ext queryPoint foldPoint) (decodeTC40 (guarded33 s store) tc)

/-- The challenge-indexed witness of CausalWitness20P (early challenges only). -/
def W42 (tc : TCs42 s store) : Columns F 10 :=
  instanceWitness22 pivot g rep ext pre index variant queryPoint foldPoint
    (unpack_public27 (decodeTC40 (guarded33 s store) tc).1)

theorem hW42 (hpre : pre ∈ typedColumns base) (tc : TCs42 s store) :
    W42 pivot g rep ext pre index variant queryPoint foldPoint s store tc ∈ typedColumns base :=
  instance_witness_typed27 pivot g base rep ext pre index variant queryPoint foldPoint _ hpre

/-- The joint decoder on the J role slice.  The seeds are irrelevant (receivedPair_eq18). -/
def joint42 (x : JIndex33 (guarded33 s store) → State) :
    Option (ConcreteSources.A base 10 × BIndependent pivot g base (TraceModelP.elig pivot g)) :=
  jointOf23 pivot g base (TraceModelP.elig pivot g) (TraceModelP.depR pivot g) layout words tower 0 0 42750 8192 (jTape42 s store x)

/-- Gates of the instance: the source gates of the 21 call on the decoded TC slice. -/
def gates42 : Gates32 (TCs42 s store) where
  extraMask9 tc := (sourceGates32 s).extraMask9 (decodeTC40 (guarded33 s store) tc)
  distinctCircles tc := (sourceGates32 s).distinctCircles (decodeTC40 (guarded33 s store) tc)
  queryAccepted tc := (sourceGates32 s).queryAccepted (decodeTC40 (guarded33 s store) tc)
  traceGuard tc := (sourceGates32 s).traceGuard (decodeTC40 (guarded33 s store) tc)
  guard4 tc := (sourceGates32 s).guard4 (decodeTC40 (guarded33 s store) tc)

/-- ClassCoverage32 of the cut function at the stop event "some site of some attempt cuts". -/
theorem coverage42 (hpre : pre ∈ typedColumns base) (k : Nat) :
    ClassCoverage32 (stop42 s store sigma (F := F) (n := 10)) (arith42 s store sigma (F := F) (n := 10) k)
      (W42 pivot g rep ext pre index variant queryPoint foldPoint s store) := by
  constructor
  · intro site tc jr h
    exact ⟨k,jr,site,by rw [h]; simp⟩
  · intro site tag tc jr h
    refine ⟨?_,⟨k,jr,site,by rw [h]; simp⟩⟩
    exact cutOf42_class _ site tag h

end Inst42


section Publish42
variable {F E : Type} [Field F] [Field E] [Fintype F]
  (g : Public F E (SemanticChallenges22 F) 10 64 22) (base : Subfield F)
  (words : CanonicalWords18 base) (rep : Q4 ≃ₑ F) (ext : E5 ≃ₑ E)
  {C D : Type} (s : CallInputs21 C D) (store : Store)
  (sigma : ↥(sourceShared35 s store) → State)

/-- The native single-attempt run of attempt k at slice x publishes `pub`. -/
def PubIs42 (k : Nat) (x : Slice38 s store) (pub : PVSim.Causal.Publication) : Prop :=
  (iaOut38 s store sigma (rhoT38 s store (fun _ => x)) k (stAt38 s store (dig38 s store sigma) k)).outcome =
    .published pub

/-- NAMED ADDED PREMISE (not proved here).  The publication of a native attempt is determined by its challenge
slice, its record value (the decoded field records) and its TR coordinates.  Source of the content: the readback of
the published roots, openings and paths from the TR coordinates at the sites selected by the decoded query
positions (assemble8); that readback is not built in this development. -/
def PubDet42 : Prop :=
  ∀ k k' x x' pub pub', PubIs42 s store sigma k x pub → PubIs42 s store sigma k' x' pub' →
    x.1 = x'.1 → x.2.2 = x'.2.2 →
    decodeRecords23 g base words rep ext pub = decodeRecords23 g base words rep ext pub' → pub = pub'

/-- The model publication map.  Off the image of the native attempts it returns `dflt` (never consulted by a
matched run). -/
def publish42 {Pi : Type} (publish0 : PVSim.Causal.Publication → Pi) (dflt : Pi)
    (cu : TCs42 s store × (URecord F 22 × V F E 10 64 22))
    (tr : TRIndex33 (guarded33 s store) → State) : Pi :=
  if h : ∃ (pub : PVSim.Causal.Publication) (k : Nat) (x : Slice38 s store),
      PubIs42 s store sigma k x pub ∧ x.1 = cu.1 ∧ x.2.2 = tr ∧ decodeRecords23 g base words rep ext pub = cu.2
  then publish0 h.choose else dflt

end Publish42

section Staged42
variable {F E : Type} [Field F] [Field E] [Fintype F]
  (g : Public F E (SemanticChallenges22 F) 10 64 22) (base : Subfield F)
  (words : CanonicalWords18 base) (rep : Q4 ≃ₑ F) (ext : E5 ≃ₑ E)
  (layout : TraceLayoutObligation23 pivot g (TraceModelP.elig pivot g) (TraceModelP.depR pivot g))
  (tower : TowerBasis base) (pre : Columns F 10) (index : Nat) (variant : R0P.Variant)
  (terminal : (Fin 3 → Fin 17 → F) → List F → SemanticChallenges22 F → F)
  (queryPoint : Nat → F × F) (foldPoint : Nat → E × E) (hpre : pre ∈ typedColumns base)
  {C D : Type} (s : CallInputs21 C D) (store : Store)
  (sigma : ↥(sourceShared35 s store) → State) {Pi : Type} [Fintype Pi]
  (publish0 : PVSim.Causal.Publication → Pi) (dflt : Pi)

/-- THE INSTANCE: stagedAttempt32 for honestCallGuarded21, attempt k. -/
def stagedInst42 (k : Nat) :
    JointTape22 (TCs42 s store) (JIndex33 (guarded33 s store) → State) (TRIndex33 (guarded33 s store) → State) →
      Outcome31 Pi :=
  stagedAttempt32 pivot base (ConcreteSources.aSource base 10)
    (ConcreteSources2Pivot.bSource2 pivot g base (TraceModelP.elig pivot g) (TraceModelP.depR pivot g)) terminal
    (ConcreteSources2Pivot.bTyped pivot g base (TraceModelP.elig pivot g) (TraceModelP.depR pivot g))
    (issued42 g rep ext queryPoint foldPoint s store) id
    (joint42 pivot g base words layout tower s store)
    (publish42 g base words rep ext s store sigma publish0 dflt)
    (env42 s store sigma k) (gates42 s store) ()
    (arith42 s store sigma k) (W42 pivot g rep ext pre index variant queryPoint foldPoint s store)
    (hW42 pivot g base rep ext pre index variant queryPoint foldPoint s store hpre)

end Staged42


section Match42
variable {C D : Type} {s : CallInputs21 C D} {store : Store} {sigma : ↥(sourceShared35 s store) → State}

theorem jReader42_eq (t : Fin 8 → Slice38 s store) (k : Nat) (b : Block33) (j : Nat)
    (hr : (b, j) ∈ indexCover33 (guarded33 s store)) (hb : b = .maskStream ∨ b = .dStream) :
    jReader42 s store (t ⟨k % 8, Nat.mod_lt _ (by omega)⟩).2.1 b j = rhoT38 s store t (k, b, j) := by
  have ht : ¬ tcIndex33 (b, j) := by rcases hb with rfl | rfl <;> simp [tcIndex33, site33]
  have hj : jIndex33 (b, j) := by rcases hb with rfl | rfl <;> simp [jIndex33, site33]
  have ex : ∃ r : JIndex33 (guarded33 s store), r.val.val = (b, j) := ⟨⟨⟨(b, j), hr⟩, ht, hj⟩, rfl⟩
  unfold jReader42
  rw [dif_pos ex]
  have e : ex.choose = ⟨⟨(b, j), hr⟩, ht, hj⟩ := Subtype.ext (Subtype.ext ex.choose_spec)
  rw [e]
  simp [rhoT38, role_split33, reindexFull33, role_split29, role_split28, fullEncode33, indexEncode33, hr,
    indexPartition33, ht, hj]

/-- The environment-terminal branch of the instance: stagedAttempt32 = attemptF38 on every slice. -/
theorem env_match42 {F E : Type} [Field F] [Field E] [Fintype F]
    (g : Public F E (SemanticChallenges22 F) 10 64 22) (base : Subfield F)
    (words : CanonicalWords18 base) (rep : Q4 ≃ₑ F) (ext : E5 ≃ₑ E)
    (layout : TraceLayoutObligation23 pivot g (TraceModelP.elig pivot g) (TraceModelP.depR pivot g))
    (tower : TowerBasis base) (pre : Columns F 10) (index : Nat) (variant : R0P.Variant)
    (terminal : (Fin 3 → Fin 17 → F) → List F → SemanticChallenges22 F → F)
    (queryPoint : Nat → F × F) (foldPoint : Nat → E × E) (hpre : pre ∈ typedColumns base)
    {Pi : Type} [Fintype Pi] (publish0 : PVSim.Causal.Publication → Pi) (dflt : Pi)
    (k : Nat) (tag : Terminal21)
    (henv : environment31 (s.data k).coins (s.data k).available (stAt38 s store (dig38 s store sigma) k) = some tag)
    (x : Slice38 s store) :
    attemptF38 s store sigma publish0 () k x =
      stagedInst42 pivot g base words rep ext layout tower pre index variant terminal queryPoint foldPoint hpre
        s store sigma publish0 dflt k x := by
  rw [env_branch39 s store sigma publish0 k tag henv x]
  simp only [stagedInst42, stagedAttempt32, env42, henv, Option.elim_some]

end Match42


section JointLink42
variable {C D : Type} {s : CallInputs21 C D} {store : Store} {sigma : ↥(sourceShared35 s store) → State}
  {ρ : Occurrence33 → State}
local notation "DR" ρ => (fun (_ : Nat) (ra : Occurrence33) => ρ ra)

theorem joint_seed42 {F E Ch : Type} [Field F] [Field E] [Fintype F]
    (c : Public F E Ch 10 64 22) (base : Subfield F)
    (layout : TraceLayoutObligation23 pivot c (TraceModelP.elig pivot c) (TraceModelP.depR pivot c))
    (words : CanonicalWords18 base) (tower : TowerBasis base) (ms ds ms' ds' : State)
    (u : ReceivedTape18 42750 8192) :
    jointOf23 pivot c base (TraceModelP.elig pivot c) (TraceModelP.depR pivot c) layout words tower ms ds 42750 8192 u =
    jointOf23 pivot c base (TraceModelP.elig pivot c) (TraceModelP.depR pivot c) layout words tower ms' ds' 42750 8192 u := by
  unfold jointOf23 SerialSampler.forget
  rw [receivedPair_eq18 ms ds 42750 8192 (by norm_num) (by norm_num) (by norm_num) (by norm_num),
    receivedPair_eq18 ms' ds' 42750 8192 (by norm_num) (by norm_num) (by norm_num) (by norm_num)]

/-- The joint decode of the stream tapes of the labelled hash equals the joint decode of ANY received tape
that agrees with those streams on the positions the material actually reads. -/
theorem joint_attempt42 {F E Ch : Type} [Field F] [Field E] [Fintype F]
    (g : Public F E Ch 10 64 22) (base : Subfield F)
    (layout : TraceLayoutObligation23 pivot g (TraceModelP.elig pivot g) (TraceModelP.depR pivot g))
    (words : CanonicalWords18 base) (tower : TowerBasis base)
    (H : Hash) (c : Context) (sec : Secrets) (u : ReceivedTape18 42750 8192)
    (hmask : ∀ j : Fin 42750, j.val < (materialBlockReads36s H c sec .maskStream).length →
      streamTape25 H false (maskSeedOf17 H c sec) 42750 j = u.1 j)
    (hd : ∀ j : Fin 8192, j.val < (materialBlockReads36s H c sec .dStream).length →
      streamTape25 H true (dSeedOf17 H c sec) 8192 j = u.2 j) :
    jointOf23 pivot g base (TraceModelP.elig pivot g) (TraceModelP.depR pivot g) layout words tower
      (maskSeedOf17 H c sec) (dSeedOf17 H c sec) 42750 8192
      (streamTape25 H false (maskSeedOf17 H c sec) 42750,streamTape25 H true (dSeedOf17 H c sec) 8192) =
    jointOf23 pivot g base (TraceModelP.elig pivot g) (TraceModelP.depR pivot g) layout words tower
      (maskSeedOf17 H c sec) (dSeedOf17 H c sec) 42750 8192 u := by
  have mlist : materialBlockReads36s H c sec .maskStream =
      (eval H (streamCode false (maskSeedOf17 H c sec) 21375 initial)).1 := material_mask_list36s H c sec
  have hmask' := answerOut_role39 H false (maskSeedOf17 H c sec) 21375 42750 (by omega) (by norm_num) (by norm_num)
    u.1 (fun j hj => hmask j (by rw [mlist]; exact hj))
  have hd' : SerialSampler.answerOut 16 21375 42750 (streamTape25 H false (maskSeedOf17 H c sec) 42750) = none ∨
      SerialSampler.answerOut 16 4096 8192 (streamTape25 H true (dSeedOf17 H c sec) 8192) =
        SerialSampler.answerOut 16 4096 8192 u.2 := by
    by_cases hnone : SerialSampler.answerOut 16 21375 42750 (streamTape25 H false (maskSeedOf17 H c sec) 42750) = none
    · exact Or.inl hnone
    · right
      have dlist := dlist39 H c sec hnone
      exact answerOut_role39 H true (dSeedOf17 H c sec) 4096 8192 (by omega) (by norm_num) (by norm_num)
        u.2 (fun j hj => hd j (by rw [dlist]; exact hj))
  exact joint_pair39 pivot g base layout words tower (maskSeedOf17 H c sec) (dSeedOf17 H c sec)
    (streamTape25 H false (maskSeedOf17 H c sec) 42750,streamTape25 H true (dSeedOf17 H c sec) 8192)
    u hmask' hd'

theorem mat_event42 (G : Glob38 s store sigma ρ) (a : Nat) (target : Store)
    (reached : Reached35 (sourceHash35 s store (cut38 store) (replay38 s store G.g) sigma) s 8 0 store a target)
    (q : MaterialEntry35 (sourceHash35 s store (cut38 store) (replay38 s store G.g) sigma)
      (attemptData7 (backbone21 s).data a target) s.publicInput)
    (b : Block33) (hb : b = .maskStream ∨ b = .dStream) (j : Nat)
    (ib : j < (materialBlockReads36s (sourceHash35 s store (cut38 store) (replay38 s store G.g) sigma)
        (entryContext35 (sourceHash35 s store (cut38 store) (replay38 s store G.g) sigma)
          (attemptData7 (backbone21 s).data a target) s.publicInput q) q.sec b).length) :
    (b, j) ∈ indexCover33 (guarded33 s store) := by
  obtain ⟨e,hmem,hlab,_⟩ := material_event39 _ a (attemptData7 (backbone21 s).data a target).encoder
    (attemptData7 (backbone21 s).data a target).witness _ q.sec q.nextStore b j ib
  have inc := material_in_guarded39 _ s store G.precheck a target reached q e hmem
  rw [labelled38 s store sigma (DR ρ) G.g G.hg] at inc
  obtain ⟨ev,hev,rfl⟩ := List.mem_map.mp inc
  have := event_cover40 G ev hev
  rw [hlab] at this
  exact this

end JointLink42


section JointLink42b
variable {C D : Type} {s : CallInputs21 C D} {store : Store} {sigma : ↥(sourceShared35 s store) → State}

/-- The joint decoder of the instance, on the J slice of attempt a, equals the joint decoder of the role
coordinates `jRole39` of the global run (hence the one used in native_instance27 pivot / records_role39 pivot). -/
theorem joint_link42 {F E : Type} [Field F] [Field E] [Fintype F]
    (g : Public F E (SemanticChallenges22 F) 10 64 22) (base : Subfield F)
    (words : CanonicalWords18 base)
    (layout : TraceLayoutObligation23 pivot g (TraceModelP.elig pivot g) (TraceModelP.depR pivot g))
    (tower : TowerBasis base)
    (t : Fin 8 → Slice38 s store) (G : Glob38 s store sigma (rhoT38 s store t))
    (a : Nat) (target : Store)
    (reached : Reached35 (sourceHash35 s store (cut38 store) (replay38 s store G.g) sigma) s 8 0 store a target)
    (q : MaterialEntry35 (sourceHash35 s store (cut38 store) (replay38 s store G.g) sigma)
      (attemptData7 (backbone21 s).data a target) s.publicInput) :
    joint42 pivot g base words layout tower s store (t ⟨a % 8, Nat.mod_lt _ (by omega)⟩).2.1 =
      jointOf23 pivot g base (TraceModelP.elig pivot g) (TraceModelP.depR pivot g) layout words tower
        (maskSeedOf17 (sourceHash35 s store (cut38 store) (replay38 s store G.g) sigma)
          (entryContext35 (sourceHash35 s store (cut38 store) (replay38 s store G.g) sigma)
            (attemptData7 (backbone21 s).data a target) s.publicInput q) q.sec)
        (dSeedOf17 (sourceHash35 s store (cut38 store) (replay38 s store G.g) sigma)
          (entryContext35 (sourceHash35 s store (cut38 store) (replay38 s store G.g) sigma)
            (attemptData7 (backbone21 s).data a target) s.publicInput q) q.sec) 42750 8192
        (jRole39 (rhoT38 s store t) a) := by
  have jr := jrole39 G a target reached q
  have ja := joint_attempt39 pivot g base layout words tower _ (entryContext35 _ _ s.publicInput q) q.sec
    (rhoT38 s store t) a (fun j hj => (jr j).1 hj) (fun j hj => (jr j).2 hj)
  have jb := joint_attempt42 pivot g base layout words tower _ (entryContext35 _ _ s.publicInput q) q.sec
    (jTape42 s store (t ⟨a % 8, Nat.mod_lt _ (by omega)⟩).2.1)
    (by
      intro j hj
      have cov := mat_event42 G a target reached q .maskStream (Or.inl rfl) j.val hj
      have e1 := (jr j.val).1 hj
      show block17 _ false _ j.val = jReader42 s store _ .maskStream j.val
      rw [jReader42_eq t a .maskStream j.val cov (Or.inl rfl)]
      exact e1.1.symm)
    (by
      intro j hj
      have cov := mat_event42 G a target reached q .dStream (Or.inr rfl) j.val hj
      have e1 := (jr j.val).2 hj
      show block17 _ true _ j.val = jReader42 s store _ .dStream j.val
      rw [jReader42_eq t a .dStream j.val cov (Or.inr rfl)]
      exact e1.1.symm)
  unfold joint42
  rw [joint_seed42 pivot g base layout words tower 0 0 _ _ (jTape42 s store (t ⟨a % 8, Nat.mod_lt _ (by omega)⟩).2.1)]
  exact jb.symm.trans ja
end JointLink42b


section RecordsInstance42
open ComposeArithmetic24P ComposeArithmetic25P ComposeArithmetic27P
variable {C D : Type} {s : CallInputs21 C D} {store : Store} {sigma : ↥(sourceShared35 s store) → State}

/-- records_role39 with the joint decoder of the INSTANCE (`joint42` on the J slice of the attempt) in place of
the role-coordinate tape `jRole39`. -/
theorem records_role42 {F E : Type} [Field F] [Field E] [Fintype F]
    (g : Public F E (SemanticChallenges22 F) 10 64 22) (base : Subfield F)
    (layout : TraceLayoutObligation23 pivot g (TraceModelP.elig pivot g) (TraceModelP.depR pivot g))
    (words : CanonicalWords18 base) (tower : TowerBasis base)
    (t : Fin 8 → Slice38 s store) (G : Glob38 s store sigma (rhoT38 s store t))
    (r : AttemptReceipt21) (pub : PVSim.Causal.Publication)
    (member : r ∈ G.g.out.attempts) (published : r.result.outcome = .published pub)
    (R : ∀ usedStore : Store, Stage27 (sourceHash35 s store (cut38 store) (replay38 s store G.g) sigma)
        (attemptInput27 (sourceHash35 s store (cut38 store) (replay38 s store G.g) sigma) s r.index usedStore)
        (attemptData7 (backbone21 s).data r.index usedStore) pub →
      ConcreteSources.A base 10 × BIndependent pivot g base (TraceModelP.elig pivot g) → Prop)
    (nat : ∀ usedStore : Store,
      ∀ q : Stage27 (sourceHash35 s store (cut38 store) (replay38 s store G.g) sigma)
        (attemptInput27 (sourceHash35 s store (cut38 store) (replay38 s store G.g) sigma) s r.index usedStore)
        (attemptData7 (backbone21 s).data r.index usedStore) pub,
      ∃ sec, getSecrets (attemptData7 (backbone21 s).data r.index usedStore).coins
          (attemptData7 (backbone21 s).data r.index usedStore).available = .ok sec ∧
        let H := sourceHash35 s store (cut38 store) (replay38 s store G.g) sigma
        let ctx := preludeContext26 H ⟨s.publicInput,(attemptData7 (backbone21 s).data r.index usedStore).variant⟩ sec
        ∃ p, jointOf23 pivot g base (TraceModelP.elig pivot g) (TraceModelP.depR pivot g) layout words tower
            (maskSeedOf17 H ctx sec) (dSeedOf17 H ctx sec) 42750 8192
            (streamTape25 H false (maskSeedOf17 H ctx sec) 42750,streamTape25 H true (dSeedOf17 H ctx sec) 8192) = some p ∧ R usedStore q p) :
    ∃ (usedStore : Store) (q : Stage27 (sourceHash35 s store (cut38 store) (replay38 s store G.g) sigma)
        (attemptInput27 (sourceHash35 s store (cut38 store) (replay38 s store G.g) sigma) s r.index usedStore)
        (attemptData7 (backbone21 s).data r.index usedStore) pub),
      Reached35 (sourceHash35 s store (cut38 store) (replay38 s store G.g) sigma) s 8 0 store r.index usedStore ∧
      ∃ p, joint42 pivot g base words layout tower s store (t ⟨r.index % 8, Nat.mod_lt _ (by omega)⟩).2.1 = some p ∧
        R usedStore q p := by
  let H := sourceHash35 s store (cut38 store) (replay38 s store G.g) sigma
  have mem' : r ∈ (eval H (honestCallGuarded21 s store)).2.attempts := by
    rw [out_eq39 G]; exact member
  have call : (eval H (honestCallGuarded21 s store)).2 = (eval H (callCode21 s 8 0 store)).2 := by
    unfold honestCallGuarded21 honestCall21
    rw [if_pos G.precheck]
  rw [call] at mem'
  obtain ⟨usedStore,reached,actual⟩ := receipt_reached39 H s 8 0 store r mem'
  have hp : (eval H (attemptCode21 s r.index usedStore)).2.outcome = .published pub := by
    rw [actual]; exact published
  obtain ⟨stage⟩ := stages27 H s r.index usedStore pub hp
  have acc : (eval H (preludeProgram14m (attemptData7 (backbone21 s).data r.index usedStore) s.publicInput)).2.outcome =
      .Accepted stage.ready := stage.accepted
  obtain ⟨sec,ns,raw,hs,hr,hmat,hready⟩ := prelude_material26 H _ s.publicInput stage.ready acc
  let q : MaterialEntry35 H (attemptData7 (backbone21 s).data r.index usedStore) s.publicInput :=
    ⟨sec,ns,hs,hr⟩
  obtain ⟨sec',hs',p,hj,hR⟩ := nat usedStore stage
  have hsec : sec = sec' := (Except.ok.inj (hs.symm.trans hs'))
  subst hsec
  have jr := jrole39 G r.index usedStore reached q
  have ja := joint_attempt39 pivot g base layout words tower H (entryContext35 H _ s.publicInput q) sec
    (rhoT38 s store t) r.index (fun j hj => (jr j).1 hj) (fun j hj => (jr j).2 hj)
  have jl := joint_link42 pivot g base words layout tower t G r.index usedStore reached q
  exact ⟨usedStore,stage,reached,p,jl.trans (ja.symm.trans hj),hR⟩

theorem records_value_instance42 {F E : Type} [Field F] [Field E] [Fintype F]
    (s : CallInputs21 (ArithmeticColumns23 F) (Columns F 10)) (store : Store)
    (sigma : ↥(sourceShared35 s store) → State)
    (g : Public F E (SemanticChallenges22 F) 10 64 22) (base : Subfield F)
    (words : CanonicalWords18 base) (rep : Q4 ≃ₑ F) (ext : E5 ≃ₑ E)
    (layout : TraceLayoutObligation23 pivot g (TraceModelP.elig pivot g) (TraceModelP.depR pivot g))
    (tower : TowerBasis base) (pre : Columns F 10) (index : Nat) (variant : R0P.Variant)
    (terminal : (Fin 3 → Fin 17 → F) → List F → SemanticChallenges22 F → F)
    (allocateWeights : OpeningMaterial21 → E5 → Bool) (allocateEvaluation : Vector5 256 → Bool)
    (data : Nat → AttemptData) (publicInput : AspisRR.Public) (history : AspisRR.History)
    (domain queryPoint : Nat → F × F) (foldPoint : Nat → E × E) (earlyGuard : List Q4 → Bool)
    (traceGuard guard4 : PublicChallenges7 → Bool)
    (installed : s = instance23 pivot g base layout words tower rep ext pre index variant terminal data publicInput history
      domain queryPoint foldPoint earlyGuard traceGuard guard4 allocateWeights allocateEvaluation)
    (t : Fin 8 → Slice38 s store) (G : Glob38 s store sigma (rhoT38 s store t))
    (r : AttemptReceipt21) (pub : PVSim.Causal.Publication)
    (member : r ∈ G.g.out.attempts) (published : r.result.outcome = .published pub)
    (terminalShape : TraceReadsP.TerminalShape pivot g) (w26 : ∀ x, g.w 26 x = 0)
    (addLaw : ∀ a b : Q4, rep (Semantic.add a b) = rep a + rep b)
    (hpre : pre ∈ typedColumns base)
    (geometry : ∀ (usedStore : Store) (q : Stage27 (sourceHash35 s store (cut38 store) (replay38 s store G.g) sigma)
        (attemptInput27 (sourceHash35 s store (cut38 store) (replay38 s store G.g) sigma) s r.index usedStore)
        (attemptData7 (backbone21 s).data r.index usedStore) pub),
      geoBase base (challengeOf22 g rep ext queryPoint foldPoint q.received))
    (chart : ∀ (usedStore : Store) (q : Stage27 (sourceHash35 s store (cut38 store) (replay38 s store G.g) sigma)
        (attemptInput27 (sourceHash35 s store (cut38 store) (replay38 s store G.g) sigma) s r.index usedStore)
        (attemptData7 (backbone21 s).data r.index usedStore) pub), ∀ i : Fin 22, ∀ k : Fin 4,
      domain (4*q.received.queries.getD i.val 0+k.val) = fibrePoint24
        ((challengeOf22 g rep ext queryPoint foldPoint q.received).cx i)
        ((challengeOf22 g rep ext queryPoint foldPoint q.received).cy i) k)
    (baseLimb : ∀ x : F, x ∈ base → (words.decode ((rep.symm x) 0) : F) = x) :
    ∃ (usedStore : Store) (q : Stage27 (sourceHash35 s store (cut38 store) (replay38 s store G.g) sigma)
        (attemptInput27 (sourceHash35 s store (cut38 store) (replay38 s store G.g) sigma) s r.index usedStore)
        (attemptData7 (backbone21 s).data r.index usedStore) pub),
      Reached35 (sourceHash35 s store (cut38 store) (replay38 s store G.g) sigma) s 8 0 store r.index usedStore ∧
      ∃ p, joint42 pivot g base words layout tower s store (t ⟨r.index % 8, Nat.mod_lt _ (by omega)⟩).2.1 = some p ∧
        readySources23 pivot g base layout words tower (restrictReady21 q.ready) = some p ∧
        decodeRecords23 g base words rep ext pub =
          ((valueT pivot base (ConcreteSources.aSource base 10)
            (ConcreteSources2Pivot.bSource2 pivot g base (TraceModelP.elig pivot g) (TraceModelP.depR pivot g)) terminal
            (challengeOf22 g rep ext queryPoint foldPoint q.received)
            (ConcreteSources2Pivot.bTyped pivot g base (TraceModelP.elig pivot g) (TraceModelP.depR pivot g))
            (instanceWitness22 pivot g rep ext pre index variant queryPoint foldPoint q.received)
            (instance_witness_typed27 pivot g base rep ext pre index variant queryPoint foldPoint q.received hpre) p).1.val,
          (valueT pivot base (ConcreteSources.aSource base 10)
            (ConcreteSources2Pivot.bSource2 pivot g base (TraceModelP.elig pivot g) (TraceModelP.depR pivot g)) terminal
            (challengeOf22 g rep ext queryPoint foldPoint q.received)
            (ConcreteSources2Pivot.bTyped pivot g base (TraceModelP.elig pivot g) (TraceModelP.depR pivot g))
            (instanceWitness22 pivot g rep ext pre index variant queryPoint foldPoint q.received)
            (instance_witness_typed27 pivot g base rep ext pre index variant queryPoint foldPoint q.received hpre) p).2) := by
  refine records_role42 pivot g base layout words tower t G r pub member published
    (fun usedStore q p => readySources23 pivot g base layout words tower (restrictReady21 q.ready) = some p ∧
      decodeRecords23 g base words rep ext pub =
        ((valueT pivot base (ConcreteSources.aSource base 10)
            (ConcreteSources2Pivot.bSource2 pivot g base (TraceModelP.elig pivot g) (TraceModelP.depR pivot g)) terminal
            (challengeOf22 g rep ext queryPoint foldPoint q.received)
            (ConcreteSources2Pivot.bTyped pivot g base (TraceModelP.elig pivot g) (TraceModelP.depR pivot g))
            (instanceWitness22 pivot g rep ext pre index variant queryPoint foldPoint q.received)
            (instance_witness_typed27 pivot g base rep ext pre index variant queryPoint foldPoint q.received hpre) p).1.val,
          (valueT pivot base (ConcreteSources.aSource base 10)
            (ConcreteSources2Pivot.bSource2 pivot g base (TraceModelP.elig pivot g) (TraceModelP.depR pivot g)) terminal
            (challengeOf22 g rep ext queryPoint foldPoint q.received)
            (ConcreteSources2Pivot.bTyped pivot g base (TraceModelP.elig pivot g) (TraceModelP.depR pivot g))
            (instanceWitness22 pivot g rep ext pre index variant queryPoint foldPoint q.received)
            (instance_witness_typed27 pivot g base rep ext pre index variant queryPoint foldPoint q.received hpre) p).2)) ?_
  intro usedStore q
  obtain ⟨sec,a,b,hs,hj,hready,hv⟩ := native_instance27 pivot g base words rep ext layout tower pre index variant terminal
    allocateWeights allocateEvaluation data publicInput history domain queryPoint foldPoint earlyGuard traceGuard guard4
    (sourceHash35 s store (cut38 store) (replay38 s store G.g) sigma) s r.index usedStore pub q installed
    terminalShape w26 addLaw 42750 8192 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (instance_witness_typed27 pivot g base rep ext pre index variant queryPoint foldPoint q.received hpre)
    (geometry usedStore q) (chart usedStore q) baseLimb
  exact ⟨sec,hs,(a,b),hj,hready,hv⟩

end RecordsInstance42


section PostMatch42
open ComposeArithmetic24P ComposeArithmetic25P ComposeArithmetic27P

theorem att31_refused42 {Pi : Type} (publish0 : PVSim.Causal.Publication → Pi) (r : AttemptResult21) (why : Refusal21)
    (h : r.outcome = .refused why) : att31 publish0 r = .inr none := by
  unfold att31; rw [h]

theorem cutOf42_post (r : AttemptResult21) (post : PostOut41 r.outcome) (site : ArithmeticSite32) :
    cutOf42 r site = none := by
  unfold PostOut41 at post
  cases ho : r.outcome with
  | refused why => cases why <;> simp [ho] at post <;> cases site <;> simp [cutOf42, ho]
  | terminal why => simp [ho] at post
  | published pub => cases site <;> simp [cutOf42, ho]

end PostMatch42


section PublishEq42
variable {F E : Type} [Field F] [Field E] [Fintype F]
  (g : Public F E (SemanticChallenges22 F) 10 64 22) (base : Subfield F)
  (words : CanonicalWords18 base) (rep : Q4 ≃ₑ F) (ext : E5 ≃ₑ E)
  {C D : Type} (s : CallInputs21 C D) (store : Store)
  (sigma : ↥(sourceShared35 s store) → State) {Pi : Type}
  (publish0 : PVSim.Causal.Publication → Pi) (dflt : Pi)

/-- Under PubDet42 the model publication map returns the observation of the actual native publication. -/
theorem publish42_eq (det : PubDet42 g base words rep ext s store sigma)
    (k : Nat) (x : Slice38 s store) (pub : PVSim.Causal.Publication)
    (hpub : PubIs42 s store sigma k x pub) (uv : URecord F 22 × V F E 10 64 22)
    (heq : decodeRecords23 g base words rep ext pub = uv) :
    publish42 g base words rep ext s store sigma publish0 dflt (x.1, uv) x.2.2 = publish0 pub := by
  unfold publish42
  have ex : ∃ (pub' : PVSim.Causal.Publication) (k' : Nat) (x' : Slice38 s store),
      PubIs42 s store sigma k' x' pub' ∧ x'.1 = (x.1, uv).1 ∧ x'.2.2 = x.2.2 ∧
        decodeRecords23 g base words rep ext pub' = (x.1, uv).2 := ⟨pub,k,x,hpub,rfl,rfl,heq⟩
  rw [dif_pos ex]
  congr 1
  obtain ⟨k',x',h2,h3,h4,h5⟩ := ex.choose_spec
  exact det k' k x' x ex.choose pub h2 hpub h3 h4 (h5.trans heq.symm)

end PublishEq42

section PostMatch42b
open ComposeArithmetic24P ComposeArithmetic25P ComposeArithmetic27P

set_option maxRecDepth 16384 in
/-- (2, post-scanner exits) On every receipt of the global role run that exits after the query scanner
(publication, or a traceGuard / guard4 / publicCheck refusal), the independent-attempt model equals the INSTANCE
of stagedAttempt32 pivot on that attempt's slice.  Added premises: PubDet42 (publication determined by challenge slice,
records and TR slice); the retained native_instance27 pivot premises. -/
theorem post_match42 {F E : Type} [Field F] [Field E] [Fintype F]
    (s : CallInputs21 (ArithmeticColumns23 F) (Columns F 10)) (store : Store)
    (sigma : ↥(sourceShared35 s store) → State)
    (g : Public F E (SemanticChallenges22 F) 10 64 22) (base : Subfield F)
    (words : CanonicalWords18 base) (rep : Q4 ≃ₑ F) (ext : E5 ≃ₑ E)
    (layout : TraceLayoutObligation23 pivot g (TraceModelP.elig pivot g) (TraceModelP.depR pivot g))
    (tower : TowerBasis base) (pre : Columns F 10) (index : Nat) (variant : R0P.Variant)
    (terminal : (Fin 3 → Fin 17 → F) → List F → SemanticChallenges22 F → F)
    (allocateWeights : OpeningMaterial21 → E5 → Bool) (allocateEvaluation : Vector5 256 → Bool)
    (data : Nat → AttemptData) (publicInput : AspisRR.Public) (history : AspisRR.History)
    (domain queryPoint : Nat → F × F) (foldPoint : Nat → E × E) (earlyGuard : List Q4 → Bool)
    (traceGuard guard4 : PublicChallenges7 → Bool)
    (installed : s = instance23 pivot g base layout words tower rep ext pre index variant terminal data publicInput history
      domain queryPoint foldPoint earlyGuard traceGuard guard4 allocateWeights allocateEvaluation)
    {Pi : Type} [Fintype Pi] (publish0 : PVSim.Causal.Publication → Pi) (dflt : Pi)
    (det : PubDet42 g base words rep ext s store sigma)
    (t : Fin 8 → Slice38 s store) (G : Glob38 s store sigma (rhoT38 s store t))
    (r : AttemptReceipt21) (member : r ∈ G.g.out.attempts) (post : PostOut41 r.result.outcome)
    (terminalShape : TraceReadsP.TerminalShape pivot g) (w26 : ∀ x, g.w 26 x = 0)
    (addLaw : ∀ a b : Q4, rep (Semantic.add a b) = rep a + rep b)
    (hpre : pre ∈ typedColumns base)
    (geometry : ∀ pub, r.result.outcome = .published pub →
      ∀ (usedStore : Store) (q : Stage27 (sourceHash35 s store (cut38 store) (replay38 s store G.g) sigma)
        (attemptInput27 (sourceHash35 s store (cut38 store) (replay38 s store G.g) sigma) s r.index usedStore)
        (attemptData7 (backbone21 s).data r.index usedStore) pub),
      geoBase base (challengeOf22 g rep ext queryPoint foldPoint q.received))
    (chart : ∀ pub, r.result.outcome = .published pub →
      ∀ (usedStore : Store) (q : Stage27 (sourceHash35 s store (cut38 store) (replay38 s store G.g) sigma)
        (attemptInput27 (sourceHash35 s store (cut38 store) (replay38 s store G.g) sigma) s r.index usedStore)
        (attemptData7 (backbone21 s).data r.index usedStore) pub), ∀ i : Fin 22, ∀ k : Fin 4,
      domain (4*q.received.queries.getD i.val 0+k.val) = fibrePoint24
        ((challengeOf22 g rep ext queryPoint foldPoint q.received).cx i)
        ((challengeOf22 g rep ext queryPoint foldPoint q.received).cy i) k)
    (baseLimb : ∀ x : F, x ∈ base → (words.decode ((rep.symm x) 0) : F) = x) :
    ∃ hk : r.index < 8, attemptF38 s store sigma publish0 () r.index (t ⟨r.index,hk⟩) =
      stagedInst42 pivot g base words rep ext layout tower pre index variant terminal queryPoint foldPoint hpre
        s store sigma publish0 dflt r.index (t ⟨r.index,hk⟩) := by
  obtain ⟨hk,hia⟩ := receipts_ia41 G r member
  refine ⟨hk,?_⟩
  obtain ⟨hk1,pub1,hall⟩ := fullstage_match41 t G publish0 r member post
  obtain ⟨hx9,hdc,hqa,hF0,_⟩ := hall
  have hF : attemptF38 s store sigma publish0 () r.index (t ⟨r.index,hk⟩) =
      postDecision41 s publish0 (unpack_public27 (decodeTC40 (guarded33 s store) (t ⟨r.index,hk⟩).1).1) pub1 := hF0
  have hres0 : iaOut38 s store sigma (rhoT38 s store (fun _ => t ⟨r.index,hk⟩)) r.index
      (stAt38 s store (dig38 s store sigma) r.index) = r.result :=
    (iaOut_slice38 s store sigma t ⟨r.index,hk⟩ _).symm.trans hia
  have harith : ∀ site, arith42 s store sigma r.index (F := F) (n := 10)
      (W42 pivot g rep ext pre index variant queryPoint foldPoint s store (t ⟨r.index,hk⟩).1)
      (t ⟨r.index,hk⟩).1 ((t ⟨r.index,hk⟩).2.1,(t ⟨r.index,hk⟩).2.2) site = none := by
    intro site
    unfold arith42
    have e : ((t ⟨r.index,hk⟩).1,(t ⟨r.index,hk⟩).2.1,(t ⟨r.index,hk⟩).2.2) = t ⟨r.index,hk⟩ := rfl
    simp only [e]
    rw [hres0]
    exact cutOf42_post _ post site
  have hpc : ∀ c, s.publicCheck c = decide (specPassT pivot base (ConcreteSources.aSource base 10)
      (ConcreteSources2Pivot.bSource2 pivot g base (TraceModelP.elig pivot g) (TraceModelP.depR pivot g))
      (challengeOf22 g rep ext queryPoint foldPoint c)
      (ConcreteSources2Pivot.bTyped pivot g base (TraceModelP.elig pivot g) (TraceModelP.depR pivot g))) := by
    intro c
    rw [installed]
    exact pass_instance23 pivot g base layout words tower rep ext pre index variant terminal data publicInput history
      domain queryPoint foldPoint earlyGuard traceGuard guard4 allocateWeights allocateEvaluation c
  have henv : environment31 (s.data r.index).coins (s.data r.index).available
      (stAt38 s store (dig38 s store sigma) r.index) = none := by
    cases h : environment31 (s.data r.index).coins (s.data r.index).available
        (stAt38 s store (dig38 s store sigma) r.index) with
    | none => rfl
    | some tag =>
      exfalso
      have e := env_branch39 s store sigma publish0 r.index tag h (t ⟨r.index,hk⟩)
      rw [hF] at e
      unfold postDecision41 at e
      split at e <;> try split at e
      all_goals (try split at e)
      all_goals simp at e
  have ia : iaModel38 publish0 s store sigma (rhoT38 s store t) r.index () =
      attemptF38 s store sigma publish0 () r.index (t ⟨r.index,hk⟩) := ia_slice38 s store sigma publish0 t ⟨r.index,hk⟩
  have hatt : attemptF38 s store sigma publish0 () r.index (t ⟨r.index,hk⟩) = att31 publish0 r.result := by
    rw [← ia]; unfold iaModel38; rw [hia]
  unfold stagedInst42 stagedAttempt32
  simp only [env42, henv, Option.elim_none, id]
  have gx : (gates42 s store).extraMask9 (t ⟨r.index,hk⟩).1 = true := hx9
  have gd : (gates42 s store).distinctCircles (t ⟨r.index,hk⟩).1 = true := hdc
  have gq : (gates42 s store).queryAccepted (t ⟨r.index,hk⟩).1 = true := hqa
  cases hout : r.result.outcome with
  | terminal why => simp [PostOut41, hout] at post
  | refused why =>
    have hn : attemptF38 s store sigma publish0 () r.index (t ⟨r.index,hk⟩) = .inr none := by
      rw [hatt]; exact att31_refused42 publish0 r.result why hout
    rw [hn]
    rw [hn] at hF
    rcases hj : joint42 pivot g base words layout tower s store (t ⟨r.index,hk⟩).2.1 with _ | p
    · simp
    · simp only [Option.elim_some, afterSample32, atCut32, harith, Option.elim_none, gx, gd, gq,
        Bool.not_true, Bool.false_eq_true, ite_false]
      have hnone : postDecision41 s publish0
          (unpack_public27 (decodeTC40 (guarded33 s store) (t ⟨r.index,hk⟩).1).1) pub1 = .inr none := hF.symm
      have gtg : (gates42 s store).traceGuard (t ⟨r.index,hk⟩).1 =
          s.traceGuard (unpack_public27 (decodeTC40 (guarded33 s store) (t ⟨r.index,hk⟩).1).1) := rfl
      have gg4 : (gates42 s store).guard4 (t ⟨r.index,hk⟩).1 =
          s.guard4 (unpack_public27 (decodeTC40 (guarded33 s store) (t ⟨r.index,hk⟩).1).1) := rfl
      rw [gtg, gg4]
      cases htg : s.traceGuard (unpack_public27 (decodeTC40 (guarded33 s store) (t ⟨r.index,hk⟩).1).1)
      · simp
      · cases hg4 : s.guard4 (unpack_public27 (decodeTC40 (guarded33 s store) (t ⟨r.index,hk⟩).1).1)
        · simp
        · have hpcv : s.publicCheck (unpack_public27 (decodeTC40 (guarded33 s store) (t ⟨r.index,hk⟩).1).1) = false := by
            cases hh : s.publicCheck (unpack_public27 (decodeTC40 (guarded33 s store) (t ⟨r.index,hk⟩).1).1)
            · rfl
            · simp [postDecision41, htg, hg4, hh] at hnone
          have hns := hpc (unpack_public27 (decodeTC40 (guarded33 s store) (t ⟨r.index,hk⟩).1).1)
          rw [hpcv] at hns
          have hns' : ¬ specPassT pivot base (ConcreteSources.aSource base 10)
              (ConcreteSources2Pivot.bSource2 pivot g base (TraceModelP.elig pivot g) (TraceModelP.depR pivot g))
              (challengeOf22 g rep ext queryPoint foldPoint
                (unpack_public27 (decodeTC40 (guarded33 s store) (t ⟨r.index,hk⟩).1).1))
              (ConcreteSources2Pivot.bTyped pivot g base (TraceModelP.elig pivot g) (TraceModelP.depR pivot g)) := by
            intro h; simp [h] at hns
          simp [CausalWitness20P.obs20, obsT, issued42, issued40, hns']
  | published pub =>
    have hatt' : attemptF38 s store sigma publish0 () r.index (t ⟨r.index,hk⟩) = .inr (some (publish0 pub)) := by
      rw [hatt]; unfold att31; rw [hout]
    obtain ⟨usedStore,q,reached,p,hj,hrdy,heq⟩ := records_value_instance42 pivot s store sigma g base words rep ext
      layout tower pre index variant terminal allocateWeights allocateEvaluation data publicInput history domain
      queryPoint foldPoint earlyGuard traceGuard guard4 installed t G r pub member hout terminalShape w26 addLaw hpre
      (geometry pub hout) (chart pub hout) baseLimb
    have hm : (⟨r.index % 8, Nat.mod_lt _ (by omega)⟩ : Fin 8) = ⟨r.index,hk⟩ := Fin.ext (Nat.mod_eq_of_lt hk)
    have hu := unpack_decodeTC40 t G r.index usedStore reached pub q
    rw [hm] at hu hj
    set uc := unpack_public27 (decodeTC40 (guarded33 s store) (t ⟨r.index,hk⟩).1).1 with huc
    rw [← hu] at heq
    have hF' := hF
    rw [hatt'] at hF'
    have h3 : s.traceGuard uc = true ∧ s.guard4 uc = true ∧ s.publicCheck uc = true := by
      unfold postDecision41 at hF'
      cases h1 : s.traceGuard uc <;> cases h2 : s.guard4 uc <;> cases h3 : s.publicCheck uc <;>
        simp [h1,h2,h3] at hF' ⊢
    obtain ⟨htg,hg4,hpcv⟩ := h3
    have hspec : specPassT pivot base (ConcreteSources.aSource base 10)
        (ConcreteSources2Pivot.bSource2 pivot g base (TraceModelP.elig pivot g) (TraceModelP.depR pivot g))
        (issued42 g rep ext queryPoint foldPoint s store (t ⟨r.index,hk⟩).1)
        (ConcreteSources2Pivot.bTyped pivot g base (TraceModelP.elig pivot g) (TraceModelP.depR pivot g)) := by
      have := hpc uc
      rw [hpcv] at this
      exact of_decide_eq_true this.symm
    have gtg : (gates42 s store).traceGuard (t ⟨r.index,hk⟩).1 = s.traceGuard uc := rfl
    have gg4 : (gates42 s store).guard4 (t ⟨r.index,hk⟩).1 = s.guard4 uc := rfl
    rw [hatt']
    simp only [hj, Option.elim_some, afterSample32, atCut32, harith, Option.elim_none, gx, gd, gq,
      Bool.not_true, Bool.false_eq_true, ite_false]
    rw [gtg, gg4, htg, hg4]
    simp only [Bool.not_true, Bool.false_eq_true, ite_false]
    unfold CausalWitness20P.obs20 obsT
    rw [if_pos hspec]
    simp only [publishT, Option.elim_some]
    exact congrArg (fun z => Sum.inr (some z))
      (publish42_eq g base words rep ext s store sigma publish0 dflt det r.index (t ⟨r.index,hk⟩) pub
        (by unfold PubIs42; rw [hres0, hout]) _ heq).symm

end PostMatch42b


section RefusalMatch42
open ComposeArithmetic24P ComposeArithmetic25P ComposeArithmetic27P
variable {F E : Type} [Field F] [Field E] [Fintype F]
  (g : Public F E (SemanticChallenges22 F) 10 64 22) (base : Subfield F)
  (words : CanonicalWords18 base) (rep : Q4 ≃ₑ F) (ext : E5 ≃ₑ E)
  (layout : TraceLayoutObligation23 pivot g (TraceModelP.elig pivot g) (TraceModelP.depR pivot g))
  (tower : TowerBasis base) (pre : Columns F 10) (index : Nat) (variant : R0P.Variant)
  (terminal : (Fin 3 → Fin 17 → F) → List F → SemanticChallenges22 F → F)
  (queryPoint : Nat → F × F) (foldPoint : Nat → E × E) (hpre : pre ∈ typedColumns base)
  {C D : Type} (s : CallInputs21 C D) (store : Store)
  (sigma : ↥(sourceShared35 s store) → State) {Pi : Type} [Fintype Pi]
  (publish0 : PVSim.Causal.Publication → Pi) (dflt : Pi)

/-- Common setup of the receipt-level matches: the slice, its native result, and the environment is not terminal
whenever the native result is a refusal. -/
theorem refusal_setup42 (t : Fin 8 → Slice38 s store) (G : Glob38 s store sigma (rhoT38 s store t))
    (r : AttemptReceipt21) (member : r ∈ G.g.out.attempts) (why : Refusal21)
    (hout : r.result.outcome = .refused why) :
    ∃ hk : r.index < 8,
      attemptF38 s store sigma publish0 () r.index (t ⟨r.index,hk⟩) = .inr none ∧
      environment31 (s.data r.index).coins (s.data r.index).available
        (stAt38 s store (dig38 s store sigma) r.index) = none ∧
      (∀ site, arith42 s store sigma r.index (F := F) (n := 10)
        (W42 pivot g rep ext pre index variant queryPoint foldPoint s store (t ⟨r.index,hk⟩).1)
        (t ⟨r.index,hk⟩).1 ((t ⟨r.index,hk⟩).2.1,(t ⟨r.index,hk⟩).2.2) site =
          cutOf42 r.result site) := by
  obtain ⟨hk,hia⟩ := receipts_ia41 G r member
  refine ⟨hk,?_⟩
  have hres0 : iaOut38 s store sigma (rhoT38 s store (fun _ => t ⟨r.index,hk⟩)) r.index
      (stAt38 s store (dig38 s store sigma) r.index) = r.result :=
    (iaOut_slice38 s store sigma t ⟨r.index,hk⟩ _).symm.trans hia
  have ia : iaModel38 publish0 s store sigma (rhoT38 s store t) r.index () =
      attemptF38 s store sigma publish0 () r.index (t ⟨r.index,hk⟩) := ia_slice38 s store sigma publish0 t ⟨r.index,hk⟩
  have hatt : attemptF38 s store sigma publish0 () r.index (t ⟨r.index,hk⟩) = att31 publish0 r.result := by
    rw [← ia]; unfold iaModel38; rw [hia]
  have hn : attemptF38 s store sigma publish0 () r.index (t ⟨r.index,hk⟩) = .inr none := by
    rw [hatt]; exact att31_refused42 publish0 r.result why hout
  refine ⟨hn,?_,?_⟩
  · cases h : environment31 (s.data r.index).coins (s.data r.index).available
        (stAt38 s store (dig38 s store sigma) r.index) with
    | none => rfl
    | some tag =>
      exfalso
      have e := env_branch39 s store sigma publish0 r.index tag h (t ⟨r.index,hk⟩)
      rw [hn] at e
      simp at e
  · intro site
    unfold arith42
    have e : ((t ⟨r.index,hk⟩).1,(t ⟨r.index,hk⟩).2.1,(t ⟨r.index,hk⟩).2.2) = t ⟨r.index,hk⟩ := rfl
    simp only [e]
    rw [hres0]

set_option maxRecDepth 16384 in
/-- (2, refusal exits with a gate or cut) helperPole, extraMask9, equalCirclePoints, queryExhausted. -/
theorem refusal_match42 (t : Fin 8 → Slice38 s store) (G : Glob38 s store sigma (rhoT38 s store t))
    (r : AttemptReceipt21) (member : r ∈ G.g.out.attempts)
    (hout : r.result.outcome = .refused .helperPole ∨ r.result.outcome = .refused .extraMask9 ∨
      r.result.outcome = .refused .equalCirclePoints ∨ r.result.outcome = .refused .queryExhausted) :
    ∃ hk : r.index < 8, attemptF38 s store sigma publish0 () r.index (t ⟨r.index,hk⟩) =
      stagedInst42 pivot g base words rep ext layout tower pre index variant terminal queryPoint foldPoint hpre
        s store sigma publish0 dflt r.index (t ⟨r.index,hk⟩) := by
  have why : ∃ why, r.result.outcome = .refused why := by
    rcases hout with h | h | h | h <;> exact ⟨_,h⟩
  obtain ⟨w,hw⟩ := why
  obtain ⟨hk,hn,henv,harith⟩ := refusal_setup42 pivot g rep ext pre index variant queryPoint foldPoint s store sigma
    publish0 t G r member w hw
  refine ⟨hk,?_⟩
  unfold stagedInst42 stagedAttempt32
  simp only [env42, henv, Option.elim_none, id]
  rw [hn]
  rcases hj : joint42 pivot g base words layout tower s store (t ⟨r.index,hk⟩).2.1 with _ | p
  · simp
  · rcases hout with h | h | h | h
    · have hs : arith42 s store sigma r.index (F := F) (n := 10)
          (W42 pivot g rep ext pre index variant queryPoint foldPoint s store (t ⟨r.index,hk⟩).1)
          (t ⟨r.index,hk⟩).1 ((t ⟨r.index,hk⟩).2.1,(t ⟨r.index,hk⟩).2.2) .semantic = some .helperPole := by
        rw [harith]; simp [cutOf42, h]
      simp only [Option.elim_some, afterSample32, atCut32]
      rw [hs]
      rfl
    · have hnone : ∀ site, arith42 s store sigma r.index (F := F) (n := 10)
          (W42 pivot g rep ext pre index variant queryPoint foldPoint s store (t ⟨r.index,hk⟩).1)
          (t ⟨r.index,hk⟩).1 ((t ⟨r.index,hk⟩).2.1,(t ⟨r.index,hk⟩).2.2) site = none := by
        intro site; rw [harith]; cases site <;> simp [cutOf42, h]
      obtain ⟨hk2,hx⟩ := extra_gate41 t G r member h
      have gx : (gates42 s store).extraMask9 (t ⟨r.index,hk⟩).1 = false := hx
      simp only [Option.elim_some, afterSample32, atCut32, hnone, Option.elim_none, gx, Bool.not_false, ite_true]
    · have hnone : ∀ site, arith42 s store sigma r.index (F := F) (n := 10)
          (W42 pivot g rep ext pre index variant queryPoint foldPoint s store (t ⟨r.index,hk⟩).1)
          (t ⟨r.index,hk⟩).1 ((t ⟨r.index,hk⟩).2.1,(t ⟨r.index,hk⟩).2.2) site = none := by
        intro site; rw [harith]; cases site <;> simp [cutOf42, h]
      obtain ⟨hk2,hx,hd⟩ := circle_gate41 t G r member h
      have gx : (gates42 s store).extraMask9 (t ⟨r.index,hk⟩).1 = true := hx
      have gd : (gates42 s store).distinctCircles (t ⟨r.index,hk⟩).1 = false := hd
      simp only [Option.elim_some, afterSample32, atCut32, hnone, Option.elim_none, gx, gd, Bool.not_false,
        Bool.not_true, Bool.false_eq_true, ite_true, ite_false]
    · have hnone : ∀ site, arith42 s store sigma r.index (F := F) (n := 10)
          (W42 pivot g rep ext pre index variant queryPoint foldPoint s store (t ⟨r.index,hk⟩).1)
          (t ⟨r.index,hk⟩).1 ((t ⟨r.index,hk⟩).2.1,(t ⟨r.index,hk⟩).2.2) site = none := by
        intro site; rw [harith]; cases site <;> simp [cutOf42, h]
      obtain ⟨hk2,hx,hd,hq⟩ := exh_gate41 t G r member h
      have gx : (gates42 s store).extraMask9 (t ⟨r.index,hk⟩).1 = true := hx
      have gd : (gates42 s store).distinctCircles (t ⟨r.index,hk⟩).1 = true := hd
      have gq : (gates42 s store).queryAccepted (t ⟨r.index,hk⟩).1 = false := hq
      simp only [Option.elim_some, afterSample32, atCut32, hnone, Option.elim_none, gx, gd, gq, Bool.not_false,
        Bool.not_true, Bool.false_eq_true, ite_true, ite_false, env42]

end RefusalMatch42


section Accepted42
open ComposeArithmetic24P ComposeArithmetic25P ComposeArithmetic27P
variable {C D : Type}

/-- The exits that come from a rejected prelude. -/
def PreludeOut42 : AttemptOutcome21 → Prop
  | .refused .maskExhausted => True
  | .refused .dExhausted => True
  | .terminal .entropyOS => True
  | .terminal .entropyZero => True
  | .terminal .reservation => True
  | _ => False

theorem finish_prelude42 (s : CallInputs21 C D) (d : AttemptData) (pad : Semantic.Padding)
    (rs : List (Bytes × State)) (o : Result6) (h : ¬ PreludeOut42 (finishAttempt21 s d pad rs o).outcome) :
    ∃ ready, (prefixRun7 d s.publicInput rs s.helper pad (backbone21 s).encodeC2 (backbone21 s).maskSum).1.outcome =
      .Accepted ready := by
  unfold finishAttempt21 at h
  dsimp only at h
  generalize hp : prefixRun7 d s.publicInput rs s.helper pad (backbone21 s).encodeC2 (backbone21 s).maskSum = p at *
  cases ho : p.1.outcome with
  | Rejected why => cases why <;> simp [ho, preludeFailure21, PreludeOut42] at h
  | Accepted ready => exact ⟨ready, rfl⟩

set_option maxRecDepth 16384 in
theorem attempt_accepted42 (H : Hash) (s : CallInputs21 C D) (k : Nat) (store : Store)
    (h : ¬ PreludeOut42 (eval H (attemptCode21 s k store)).2.outcome) :
    ∃ ready, (eval H (preludeProgram14m (attemptData7 (backbone21 s).data k store) s.publicInput)).2.outcome =
      .Accepted ready := by
  let b := backbone21 s
  let d := attemptData7 b.data k store
  let pad := paddingAt14m H b (padding21 s) d
  let body := eval H (honestCode6 (fun _ : Unit => d) () s.publicInput s.history
    s.helper pad b.encodeC2 b.maskSum b.arith4 b.arith5)
  have hb : eval H (attemptCode21 s k store) =
      (body.1,finishAttempt21 s d pad body.1 body.2) := attempt_body26 H s k store
  rw [hb] at h
  obtain ⟨ready,ha⟩ := finish_prelude42 s d pad body.1 body.2 h
  have hid := prefixRun7_identification9 d s.publicInput s.history H s.helper pad
    b.encodeC2 b.maskSum b.arith4 b.arith5
  change prefixRun7 d s.publicInput body.1 s.helper pad b.encodeC2 b.maskSum = _ at hid
  rw [hid] at ha
  simp only [prefixExecution9,eval_bind] at ha
  cases ho : (preludeRun26 H {b with padding := pad} d).2.outcome with
  | Rejected why =>
    change (eval H (preludeCode ⟨s.publicInput,d.variant⟩ d.witness d.coins d.encoder
      d.available d.store)).2.outcome = .Rejected why at ho
    simp only [ho,eval_done26] at ha
    cases ha
  | Accepted actual =>
    exact ⟨actual,ho⟩

end Accepted42


section JointSome42
open ComposeArithmetic24P ComposeArithmetic25P ComposeArithmetic27P
variable {C D : Type} {s : CallInputs21 C D} {store : Store} {sigma : ↥(sourceShared35 s store) → State}

/-- If the prelude of an attempt of the global role run is accepted, the instance's joint decoder succeeds on
the J slice of that attempt. -/
theorem joint_some42 {F E : Type} [Field F] [Field E] [Fintype F]
    (g : Public F E (SemanticChallenges22 F) 10 64 22) (base : Subfield F)
    (words : CanonicalWords18 base)
    (layout : TraceLayoutObligation23 pivot g (TraceModelP.elig pivot g) (TraceModelP.depR pivot g))
    (tower : TowerBasis base)
    (t : Fin 8 → Slice38 s store) (G : Glob38 s store sigma (rhoT38 s store t))
    (a : Nat) (target : Store)
    (reached : Reached35 (sourceHash35 s store (cut38 store) (replay38 s store G.g) sigma) s 8 0 store a target)
    (ready : Ready)
    (hacc : (eval (sourceHash35 s store (cut38 store) (replay38 s store G.g) sigma)
      (preludeProgram14m (attemptData7 (backbone21 s).data a target) s.publicInput)).2.outcome = .Accepted ready) :
    ∃ p, joint42 pivot g base words layout tower s store (t ⟨a % 8, Nat.mod_lt _ (by omega)⟩).2.1 = some p := by
  let H := sourceHash35 s store (cut38 store) (replay38 s store G.g) sigma
  obtain ⟨sec,ns,raw,hs,hr,hmat,hready⟩ := prelude_material26 H _ s.publicInput ready hacc
  let q : MaterialEntry35 H (attemptData7 (backbone21 s).data a target) s.publicInput := ⟨sec,ns,hs,hr⟩
  obtain ⟨sec',p,hs',hj,_⟩ := prelude_joint26 pivot g base layout words tower H _ s.publicInput ready hacc
    42750 8192 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have hsec : sec = sec' := (Except.ok.inj (hs.symm.trans hs'))
  subst hsec
  have jr := jrole39 G a target reached q
  have ja := joint_attempt39 pivot g base layout words tower H (entryContext35 H _ s.publicInput q) sec
    (rhoT38 s store t) a (fun j hj => (jr j).1 hj) (fun j hj => (jr j).2 hj)
  have jl := joint_link42 pivot g base words layout tower t G a target reached q
  exact ⟨p,jl.trans (ja.symm.trans hj)⟩

end JointSome42


section TerminalMatch42
open ComposeArithmetic24P ComposeArithmetic25P ComposeArithmetic27P
variable {F E : Type} [Field F] [Field E] [Fintype F]
  (g : Public F E (SemanticChallenges22 F) 10 64 22) (base : Subfield F)
  (words : CanonicalWords18 base) (rep : Q4 ≃ₑ F) (ext : E5 ≃ₑ E)
  (layout : TraceLayoutObligation23 pivot g (TraceModelP.elig pivot g) (TraceModelP.depR pivot g))
  (tower : TowerBasis base) (pre : Columns F 10) (index : Nat) (variant : R0P.Variant)
  (terminal : (Fin 3 → Fin 17 → F) → List F → SemanticChallenges22 F → F)
  (queryPoint : Nat → F × F) (foldPoint : Nat → E × E) (hpre : pre ∈ typedColumns base)
  {C D : Type} (s : CallInputs21 C D) (store : Store)
  (sigma : ↥(sourceShared35 s store) → State) {Pi : Type} [Fintype Pi]
  (publish0 : PVSim.Causal.Publication → Pi) (dflt : Pi)

/-- Setup valid for every exit of a receipt: the index bound, attemptF38 = att31 of the native result, and the
arithmetic cut function at the slice is the classification of that result. -/
theorem setup42 (t : Fin 8 → Slice38 s store) (G : Glob38 s store sigma (rhoT38 s store t))
    (r : AttemptReceipt21) (member : r ∈ G.g.out.attempts) :
    ∃ hk : r.index < 8,
      attemptF38 s store sigma publish0 () r.index (t ⟨r.index,hk⟩) = att31 publish0 r.result ∧
      (∀ site, arith42 s store sigma r.index (F := F) (n := 10)
        (W42 pivot g rep ext pre index variant queryPoint foldPoint s store (t ⟨r.index,hk⟩).1)
        (t ⟨r.index,hk⟩).1 ((t ⟨r.index,hk⟩).2.1,(t ⟨r.index,hk⟩).2.2) site = cutOf42 r.result site) := by
  obtain ⟨hk,hia⟩ := receipts_ia41 G r member
  refine ⟨hk,?_,?_⟩
  · have ia : iaModel38 publish0 s store sigma (rhoT38 s store t) r.index () =
        attemptF38 s store sigma publish0 () r.index (t ⟨r.index,hk⟩) :=
      ia_slice38 s store sigma publish0 t ⟨r.index,hk⟩
    rw [← ia]; unfold iaModel38; rw [hia]
  · intro site
    have hres0 : iaOut38 s store sigma (rhoT38 s store (fun _ => t ⟨r.index,hk⟩)) r.index
        (stAt38 s store (dig38 s store sigma) r.index) = r.result :=
      (iaOut_slice38 s store sigma t ⟨r.index,hk⟩ _).symm.trans hia
    unfold arith42
    have e : ((t ⟨r.index,hk⟩).1,(t ⟨r.index,hk⟩).2.1,(t ⟨r.index,hk⟩).2.2) = t ⟨r.index,hk⟩ := rfl
    simp only [e]
    rw [hres0]

set_option maxRecDepth 16384 in
/-- (2, semantic and boundary terminal exits) helperPublic, padding, helperLength, helperSum and boundary r. -/
theorem terminal_match42 (t : Fin 8 → Slice38 s store) (G : Glob38 s store sigma (rhoT38 s store t))
    (r : AttemptReceipt21) (member : r ∈ G.g.out.attempts) (tag : Terminal21)
    (hout : r.result.outcome = .terminal tag)
    (hclass : tag = .helperPublic ∨ tag = .padding ∨ tag = .helperLength ∨ tag = .helperSum ∨
      ∃ i, tag = .boundary i) :
    ∃ hk : r.index < 8, attemptF38 s store sigma publish0 () r.index (t ⟨r.index,hk⟩) =
      stagedInst42 pivot g base words rep ext layout tower pre index variant terminal queryPoint foldPoint hpre
        s store sigma publish0 dflt r.index (t ⟨r.index,hk⟩) := by
  obtain ⟨hk,hatt,harith⟩ := setup42 pivot g rep ext pre index variant queryPoint foldPoint s store sigma publish0 t G r member
  refine ⟨hk,?_⟩
  cases henv : environment31 (s.data r.index).coins (s.data r.index).available
      (stAt38 s store (dig38 s store sigma) r.index) with
  | some tag' =>
    exact env_match42 pivot g base words rep ext layout tower pre index variant terminal queryPoint
      foldPoint hpre publish0 dflt r.index tag' henv (t ⟨r.index,hk⟩)
  | none =>
    obtain ⟨usedStore,reached,actual⟩ := receipt_setup41 G r member
    have hnp : ¬ PreludeOut42 (eval (sourceHash35 s store (cut38 store) (replay38 s store G.g) sigma)
        (attemptCode21 s r.index usedStore)).2.outcome := by
      rw [actual]
      simp only [hout]
      rcases hclass with h | h | h | h | ⟨i,h⟩ <;> subst h <;> simp [PreludeOut42]
    obtain ⟨ready,hacc⟩ := attempt_accepted42 _ s r.index usedStore hnp
    obtain ⟨p,hj⟩ := joint_some42 pivot g base words layout tower t G r.index usedStore reached ready hacc
    have hm : (⟨r.index % 8, Nat.mod_lt _ (by omega)⟩ : Fin 8) = ⟨r.index,hk⟩ := Fin.ext (Nat.mod_eq_of_lt hk)
    rw [hm] at hj
    unfold stagedInst42 stagedAttempt32
    simp only [env42, henv, Option.elim_none, id]
    rw [hj, hatt]
    simp only [Option.elim_some, afterSample32, atCut32]
    unfold att31
    rw [hout]
    rcases hclass with h | h | h | h | ⟨i,h⟩
    · subst h
      rw [harith .semantic]; simp [cutOf42, hout, arithmeticOutput32]
    · subst h
      rw [harith .semantic]; simp [cutOf42, hout, arithmeticOutput32]
    · subst h
      rw [harith .semantic]; simp [cutOf42, hout, arithmeticOutput32]
    · subst h
      rw [harith .semantic]; simp [cutOf42, hout, arithmeticOutput32]
    · subst h
      rw [harith .semantic, harith .boundaries]; simp [cutOf42, hout, arithmeticOutput32]

end TerminalMatch42


section CallNear42
variable {F E : Type} [Field F] [Field E] [Fintype F] [Fintype E]
  (g : Public F E (SemanticChallenges22 F) 10 64 22) (base : Subfield F)
  (words : CanonicalWords18 base) (rep : Q4 ≃ₑ F) (ext : E5 ≃ₑ E)
  (layout : TraceLayoutObligation23 pivot g (TraceModelP.elig pivot g) (TraceModelP.depR pivot g))
  (tower : TowerBasis base) (pre : Columns F 10) (index : Nat) (variant : R0P.Variant)
  (terminal : (Fin 3 → Fin 17 → F) → List F → SemanticChallenges22 F → F)
  (queryPoint : Nat → F × F) (foldPoint : Nat → E × E) (hpre : pre ∈ typedColumns base)
  {C D : Type} (s : CallInputs21 C D) (store : Store)
  (sigma : ↥(sourceShared35 s store) → State) {Pi : Type} [Fintype Pi]
  (publish0 : PVSim.Causal.Publication → Pi) (dflt : Pi)

/-- The instance fed to call_near_public32 (the staged public law of the call with the instance's gates, joint
decoder, arithmetic cuts and witness).  The retained premises are exactly those of call_near_public32 pivot together with
the environment fallback (env42_exclusion) and the cover proved in coverage42 pivot: aTyped, degree, balanced (the joint
decoder on the J SLICE carrier), valid20 pivot at the instance witness, and the mass bound `bound` of the stop event. -/
theorem call_near_inst42
    (aTyped : ∀ a, ConcreteSources.aSource base 10 a ∈ typedColumns base)
    (degree : ∀ c, specPassT pivot base (ConcreteSources.aSource base 10)
      (ConcreteSources2Pivot.bSource2 pivot g base (TraceModelP.elig pivot g) (TraceModelP.depR pivot g))
      (issued42 g rep ext queryPoint foldPoint s store c)
      (ConcreteSources2Pivot.bTyped pivot g base (TraceModelP.elig pivot g) (TraceModelP.depR pivot g)) →
      terminalDegree terminal (issued42 g rep ext queryPoint foldPoint s store c))
    (balanced : ∀ p q, Nat.card {t // joint42 pivot g base words layout tower s store t = some p} =
      Nat.card {t // joint42 pivot g base words layout tower s store t = some q})
    (eps : ℚ)
    (valid : CausalWitness20P.valid20 pivot base (ConcreteSources.aSource base 10)
      (ConcreteSources2Pivot.bSource2 pivot g base (TraceModelP.elig pivot g) (TraceModelP.depR pivot g)) terminal
      (ConcreteSources2Pivot.bTyped pivot g base (TraceModelP.elig pivot g) (TraceModelP.depR pivot g))
      (issued42 g rep ext queryPoint foldPoint s store)
      (W42 pivot g rep ext pre index variant queryPoint foldPoint s store))
    (bound : mass (push uniform (id : TCs42 s store → TCs42 s store))
      (fun c => stop42 s store sigma (F := F) (n := 10)
        (W42 pivot g rep ext pre index variant queryPoint foldPoint s store c) c) ≤ eps)
    (fuel k : Nat) :
    Near (push uniform (stagedCall32 (fun (pc : Unit) j => stagedAttempt32 pivot base (ConcreteSources.aSource base 10)
        (ConcreteSources2Pivot.bSource2 pivot g base (TraceModelP.elig pivot g) (TraceModelP.depR pivot g)) terminal
        (ConcreteSources2Pivot.bTyped pivot g base (TraceModelP.elig pivot g) (TraceModelP.depR pivot g))
        (issued42 g rep ext queryPoint foldPoint s store) id (joint42 pivot g base words layout tower s store)
        (publish42 g base words rep ext s store sigma publish0 dflt)
        ((fun j => env42 s store sigma j) j) ((fun _ => gates42 s store) j) pc
        ((fun j => arith42 s store sigma j (F := F) (n := 10)) j)
        (W42 pivot g rep ext pre index variant queryPoint foldPoint s store)
        (hW42 pivot g base rep ext pre index variant queryPoint foldPoint s store hpre)) () fuel k))
      (callLaw31 (fun j => attemptLaw32 pivot base (ConcreteSources.aSource base 10)
        (ConcreteSources2Pivot.bSource2 pivot g base (TraceModelP.elig pivot g) (TraceModelP.depR pivot g)) terminal
        (ConcreteSources2Pivot.bTyped pivot g base (TraceModelP.elig pivot g) (TraceModelP.depR pivot g))
        (issued42 g rep ext queryPoint foldPoint s store) id (joint42 pivot g base words layout tower s store)
        (publish42 g base words rep ext s store sigma publish0 dflt) (env42 s store sigma j) (gates42 s store) ())
        retry31 fuel k) (fuel*eps) :=
  call_near_public32 pivot base (ConcreteSources.aSource base 10)
    (ConcreteSources2Pivot.bSource2 pivot g base (TraceModelP.elig pivot g) (TraceModelP.depR pivot g)) terminal
    (ConcreteSources2Pivot.bTyped pivot g base (TraceModelP.elig pivot g) (TraceModelP.depR pivot g))
    (issued42 g rep ext queryPoint foldPoint s store) id (joint42 pivot g base words layout tower s store)
    (publish42 g base words rep ext s store sigma publish0 dflt) aTyped degree balanced
    (fun j => env42 s store sigma j) (fun _ => gates42 s store) ()
    (stop42 s store sigma (F := F) (n := 10)) (fun j => arith42 s store sigma j (F := F) (n := 10))
    (W42 pivot g rep ext pre index variant queryPoint foldPoint s store)
    (hW42 pivot g base rep ext pre index variant queryPoint foldPoint s store hpre)
    (fun j => coverage42 pivot g base rep ext pre index variant queryPoint foldPoint s store sigma hpre j)
    eps valid bound fuel k

end CallNear42

#print axioms issued42
#print axioms W42
#print axioms joint42
#print axioms stagedInst42
#print axioms coverage42
#print axioms env_match42
#print axioms joint_link42
#print axioms joint_some42
#print axioms attempt_accepted42
#print axioms records_role42
#print axioms records_value_instance42
#print axioms publish42_eq
#print axioms post_match42
#print axioms refusal_match42
#print axioms terminal_match42
#print axioms call_near_inst42

end PTOP.ComposeInstance42P
end
