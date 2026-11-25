import ComposeInstance42P
/- Pass 36 pivot port of lean/ComposeInstance43.lean (sha256 bffa1b4f821076ca): module/namespace suffix P, specification pivot twins, explicit pivot parameter. Edits against the old file are listed in COMPOSE-RESULT, thirty-sixth pass. -/

/-! Thirtieth pass: staged match complete (ComposeInstance43P).
NEW file; imports ComposeInstance42P only; no existing file edited.
(R2) issued_reads_tc43 pivot: the issued public, the five gates and the witness of the instance read only the TC slice,
     and only the 49 positions of reads40.
(R3) the stop event is the actual cut event of attempt k at its own slice (StopCut43); coverage43,
     staged_off_stop43 pivot, call_near_public43 pivot / call_near_inst43 pivot; the mass bound is the NAMED target StopBound43.
(4)  the converse of prelude_joint26 pivot and joint42 pivot = none on the maskExhausted / dExhausted exits.
-/
noncomputable section
open Classical
open scoped BigOperators
namespace PTOP.ComposeInstance43P
variable (pivot : Fin 10 → Bool)
open PTOP.ComposeSeparation36sP PTOP.ComposeFactor37P PTOP.ComposeFactor38P PTOP.ComposeFactor39P
open PTOP.ComposeChallenge40P PTOP.ComposeStagedMatch41P PTOP.ComposeInstance42P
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

local infix:25 " ≃ₑ " => _root_.Equiv

/-! ### (R2) the challenge carrier is the TC role slice and only the TC slice is read -/
section R2
variable {F E : Type} [Field F] [Field E] [Fintype F]
  (g : Public F E (SemanticChallenges22 F) 10 64 22)
  (rep : Q4 ≃ₑ F) (ext : E5 ≃ₑ E)
  (pre : Columns F 10) (index : Nat) (variant : R0P.Variant)
  (queryPoint : Nat → F × F) (foldPoint : Nat → E × E)
  {C D : Type} (s : CallInputs21 C D) (store : Store)

theorem decodeTC_reads43 (tc tc' : TCs42 s store)
    (h : ∀ q ∈ reads40, tcReader40 (guarded33 s store) tc q.1 q.2 = tcReader40 (guarded33 s store) tc' q.1 q.2) :
    decodeTC40 (guarded33 s store) tc = decodeTC40 (guarded33 s store) tc' :=
  decode_reads40 _ _ h

/-- issued43 = issued42, every gate of gates42, and the witness W42 factor through the 49 positions `reads40`
of the transcript-challenge role slice (nothing of the J or TR slices is read). -/
theorem issued_reads_tc43 (tc tc' : TCs42 s store)
    (h : ∀ q ∈ reads40, tcReader40 (guarded33 s store) tc q.1 q.2 = tcReader40 (guarded33 s store) tc' q.1 q.2) :
    issued42 g rep ext queryPoint foldPoint s store tc = issued42 g rep ext queryPoint foldPoint s store tc' ∧
    (gates42 s store).extraMask9 tc = (gates42 s store).extraMask9 tc' ∧
    (gates42 s store).distinctCircles tc = (gates42 s store).distinctCircles tc' ∧
    (gates42 s store).queryAccepted tc = (gates42 s store).queryAccepted tc' ∧
    (gates42 s store).traceGuard tc = (gates42 s store).traceGuard tc' ∧
    (gates42 s store).guard4 tc = (gates42 s store).guard4 tc' ∧
    W42 pivot g rep ext pre index variant queryPoint foldPoint s store tc =
      W42 pivot g rep ext pre index variant queryPoint foldPoint s store tc' := by
  have e := decodeTC_reads43 s store tc tc' h
  refine ⟨?_,?_,?_,?_,?_,?_,?_⟩
  · simp only [issued42, e]
  · simp only [gates42, e]
  · simp only [gates42, e]
  · simp only [gates42, e]
  · simp only [gates42, e]
  · simp only [gates42, e]
  · simp only [W42, e]

end R2

/-! ### (R3) the stop event is the cut event of the attempt at its own coordinates -/
section Stop43
variable {C D : Type} (s : CallInputs21 C D) (store : Store) (sigma : ↥(sourceShared35 s store) → State)

/-- The arithmetic cut classification of attempt k at its own slice x = (tc, j, tr). -/
def cut43 (k : Nat) (x : Slice38 s store) : ArithmeticSite32 → Option ArithmeticCut32 :=
  cutOf42 (iaOut38 s store sigma (rhoT38 s store (fun _ => x)) k (stAt38 s store (dig38 s store sigma) k))

/-- StopCut43 k x: attempt k, run on its own slice x, ends at an arithmetic cut (helper pole, a checked
semantic / boundary / terminal check, or a weights / evaluation allocation site).  It is the exact event on which
the staged attempt can differ from the public staged attempt; it is a predicate of the whole slice x. -/
def StopCut43 (k : Nat) (x : Slice38 s store) : Prop := ∃ site, cut43 s store sigma k x site ≠ none

theorem arith42_eq_cut43 {F : Type} {n : Nat} (k : Nat) (T : Columns F n) (tc : TCs42 s store)
    (jr : (JIndex33 (guarded33 s store) → State) × (TRIndex33 (guarded33 s store) → State)) :
    arith42 s store sigma k T tc jr = cut43 s store sigma k (tc, jr.1, jr.2) := rfl

def ClassCoverage43 {X : Type} (stop : X → Prop) (cut : X → ArithmeticSite32 → Option ArithmeticCut32) : Prop :=
  (∀ x site, cut x site = some .helperPole → stop x) ∧
  (∀ x site tag, cut x site = some (.checked tag) → arithmeticClass31 tag ∧ stop x)

theorem coverage43 (k : Nat) : ClassCoverage43 (StopCut43 s store sigma k) (cut43 s store sigma k) := by
  constructor
  · intro x site h
    exact ⟨site, by rw [h]; simp⟩
  · intro x site tag h
    refine ⟨?_, ⟨site, by rw [h]; simp⟩⟩
    exact cutOf42_class _ site tag h

end Stop43

section Attempt43
variable {F E A B Ch C TC J TR Pi PC : Type}
  [Field F] [Field E] [AddCommGroup A] [AddCommGroup B]
  [Fintype F] [Fintype E] [Fintype A] [Fintype B] [Fintype C]
  [Fintype TC] [Fintype J] [Fintype TR] [Fintype Pi]
  [Nonempty TC] [Nonempty J] [Nonempty TR] {n m nq : Nat} (pivot : Fin n → Bool)
  (base : Subfield F) (aSource : A →+ Columns F n) (bSource : B →+ Columns F n)
  (terminal : (Fin 3 → Fin 17 → F) → List F → Ch → F)
  (bTyped : ∀ b, bSource b ∈ typedColumns base)
  (issued : C → Public F E Ch n m nq) (cOf : TC → C)
  (joint : J → Option (A × B))
  (publish : C × (URecord F nq × V F E n m nq) → TR → Pi)

/-- Off an event on the slice itself (not on the challenge only), the staged attempt equals the public one. -/
theorem off_stop43 (e : Environment32 PC) (g : Gates32 C) (pc : PC)
    (arith : Columns F n → C → (J × TR) → ArithmeticSite32 → Option ArithmeticCut32)
    (W : C → Columns F n) (hW : ∀ c, W c ∈ typedColumns base)
    (stopT : JointTape22 TC J TR → Prop)
    (cover : ∀ t, ¬ stopT t → arith (W (cOf t.1)) (cOf t.1) t.2 = fun _ => none)
    (t : JointTape22 TC J TR) (safe : ¬ stopT t) :
    stagedAttempt32 pivot base aSource bSource terminal bTyped issued cOf joint publish e g pc arith W hW t =
      publicStagedAttempt32 pivot base aSource bSource terminal bTyped issued cOf joint publish e g pc W hW t := by
  have ha := cover t safe
  cases he : e.prelude pc <;> cases hj : joint t.2.1 <;>
    simp [stagedAttempt32,publicStagedAttempt32,render32,he,hj,ha,afterSample32,atCut32,lateControl32] <;>
    split_ifs <;> rfl

theorem call_congr_off43 {X O : Type} (f g : Nat → X → O) (r : O → Prop)
    (bad : Nat → X → Prop) (off : ∀ k x, ¬ bad k x → f k x = g k x)
    (n k : Nat) (t : Fin n → X) (safe : ¬ ∃ i : Fin n, bad (k + i.val) (t i)) :
    call31 f r n k t = call31 g r n k t := by
  induction n generalizing k with
  | zero => rfl
  | succ n ih =>
    have h0 : ¬ bad k (t 0) := fun h => safe ⟨0, by simpa using h⟩
    have ht : ¬ ∃ i : Fin n, bad (k + 1 + i.val) (Fin.tail t i) := by
      rintro ⟨i, h⟩
      apply safe
      refine ⟨i.succ, ?_⟩
      have e : k + (i.succ : Fin (n+1)).val = k + 1 + i.val := by simp [Fin.val_succ]; omega
      rw [e]
      exact h
    simp only [call31, off k _ h0]
    rw [ih (k+1) (Fin.tail t) ht]

theorem call_coupling43 {X O : Type} [Fintype X] [Nonempty X] [Fintype O]
    (f g : Nat → X → O) (r : O → Prop) (bad : Nat → X → Prop)
    (off : ∀ k x, ¬ bad k x → f k x = g k x) (eps : ℚ) (n k : Nat)
    (bound : ∀ j, k ≤ j → j < k + n → mass uniform (bad j) ≤ eps) :
    Near (push uniform (call31 f r n k))
      (callLaw31 (fun j => push uniform (g j)) r n k) (n*eps) := by
  rw [← call_product31 g r n k]
  apply near_coupling uniform uniform_nonneg _ _ (fun t => ∃ i : Fin n, bad (k + i.val) (t i))
  · intro t safe
    exact call_congr_off43 f g r bad off n k t safe
  · calc
      _ ≤ ∑ i : Fin n, mass uniform (fun t : Fin n → X => bad (k + i.val) (t i)) :=
        mass_exists_le uniform uniform_nonneg _
      _ ≤ ∑ _i : Fin n, eps := Finset.sum_le_sum (fun i _ => by
          rw [coordinate_mass]; exact bound (k + i.val) (by omega) (by omega))
      _ = n*eps := by simp

/-- Call-level nearness with the stop event on the attempt's own slice and indexed by the attempt. -/
theorem call_near_public43
    (aTyped : ∀ a, aSource a ∈ typedColumns base)
    (degree : ∀ c, specPassT pivot base aSource bSource (issued c) bTyped → terminalDegree terminal (issued c))
    (balanced : ∀ p q, Nat.card {t // joint t = some p} = Nat.card {t // joint t = some q})
    (e : Nat → Environment32 PC) (g : Nat → Gates32 C) (pc : PC)
    (arith : Nat → Columns F n → C → (J × TR) → ArithmeticSite32 → Option ArithmeticCut32)
    (W : C → Columns F n) (hW : ∀ c, W c ∈ typedColumns base)
    (stopT : Nat → JointTape22 TC J TR → Prop)
    (cover : ∀ j t, ¬ stopT j t → arith j (W (cOf t.1)) (cOf t.1) t.2 = fun _ => none)
    (eps : ℚ) (valid : valid20 pivot base aSource bSource terminal bTyped issued W)
    (fuel k : Nat)
    (bound : ∀ j, k ≤ j → j < k + fuel → mass (uniform : JointTape22 TC J TR → ℚ) (stopT j) ≤ eps) :
    Near (push uniform (stagedCall32
      (fun pc j => stagedAttempt32 pivot base aSource bSource terminal bTyped issued cOf joint publish
        (e j) (g j) pc (arith j) W hW) pc fuel k))
      (callLaw31 (fun j => attemptLaw32 pivot base aSource bSource terminal bTyped issued cOf joint publish
        (e j) (g j) pc) retry31 fuel k) (fuel*eps) := by
  let f := fun j => stagedAttempt32 pivot base aSource bSource terminal bTyped issued cOf joint publish
    (e j) (g j) pc (arith j) W hW
  let h := fun j => publicStagedAttempt32 pivot base aSource bSource terminal bTyped issued cOf joint publish
    (e j) (g j) pc W hW
  have hc := call_coupling43 f h retry31 stopT
    (fun j t safe => off_stop43 pivot base aSource bSource terminal bTyped issued cOf joint publish
      (e j) (g j) pc (arith j) W hW (stopT j) (cover j) t safe) eps fuel k bound
  have laws : (fun j => push uniform (h j)) =
      (fun j => attemptLaw32 pivot base aSource bSource terminal bTyped issued cOf joint publish (e j) (g j) pc) := by
    funext j
    exact attempt_public_law32 pivot base aSource bSource terminal bTyped issued cOf joint publish
      aTyped degree balanced (e j) (g j) pc W hW valid
  rw [laws] at hc
  exact hc

end Attempt43

section CallInst43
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

/-- THE NAMED MASS TARGET (not proved here).  For every attempt index j of the call window [k, k+fuel):
the uniform mass, on the joint slice (tc, j, tr) of attempt j, of the event "attempt j ends at an arithmetic cut"
is at most eps.  Coordinates read: the whole role slice of attempt j, namely the TC coordinates of the reads40 block
(alpha rounds 3j+1, circle rows 31 and 34, prefix rows, opening rows) that the cut classification consumes, the J
coordinates (mask / D stream positions that the material reads), and every TR coordinate that the native run of
attempt j reads before the cut (nothing is claimed about which of them are actually consulted). -/
def StopBound43 (eps : ℚ) (k fuel : Nat) : Prop :=
  ∀ j, k ≤ j → j < k + fuel →
    mass (uniform : JointTape22 (TCs42 s store) (JIndex33 (guarded33 s store) → State)
      (TRIndex33 (guarded33 s store) → State) → ℚ) (fun x => StopCut43 s store sigma j x) ≤ eps

theorem staged_off_stop43 (j : Nat) (x : Slice38 s store) (safe : ¬ StopCut43 s store sigma j x) :
    stagedInst42 pivot g base words rep ext layout tower pre index variant terminal queryPoint foldPoint hpre
      s store sigma publish0 dflt j x =
    publicStagedAttempt32 pivot base (ConcreteSources.aSource base 10)
      (ConcreteSources2Pivot.bSource2 pivot g base (TraceModelP.elig pivot g) (TraceModelP.depR pivot g)) terminal
      (ConcreteSources2Pivot.bTyped pivot g base (TraceModelP.elig pivot g) (TraceModelP.depR pivot g))
      (issued42 g rep ext queryPoint foldPoint s store) id (joint42 pivot g base words layout tower s store)
      (publish42 g base words rep ext s store sigma publish0 dflt) (env42 s store sigma j) (gates42 s store) ()
      (W42 pivot g rep ext pre index variant queryPoint foldPoint s store)
      (hW42 pivot g base rep ext pre index variant queryPoint foldPoint s store hpre) x := by
  apply off_stop43 pivot base (ConcreteSources.aSource base 10)
    (ConcreteSources2Pivot.bSource2 pivot g base (TraceModelP.elig pivot g) (TraceModelP.depR pivot g)) terminal
    (ConcreteSources2Pivot.bTyped pivot g base (TraceModelP.elig pivot g) (TraceModelP.depR pivot g))
    (issued42 g rep ext queryPoint foldPoint s store) id (joint42 pivot g base words layout tower s store)
    (publish42 g base words rep ext s store sigma publish0 dflt) (env42 s store sigma j) (gates42 s store) ()
    (arith42 s store sigma j (F := F) (n := 10))
    (W42 pivot g rep ext pre index variant queryPoint foldPoint s store)
    (hW42 pivot g base rep ext pre index variant queryPoint foldPoint s store hpre)
    (fun x => StopCut43 s store sigma j x) _ x safe
  intro t ht
  funext site
  by_contra hne
  exact ht ⟨site, hne⟩

theorem call_near_inst43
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
    (fuel k : Nat) (bound : StopBound43 s store sigma eps k fuel) :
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
        retry31 fuel k) (fuel*eps) := by
  refine call_near_public43 pivot base (ConcreteSources.aSource base 10)
    (ConcreteSources2Pivot.bSource2 pivot g base (TraceModelP.elig pivot g) (TraceModelP.depR pivot g)) terminal
    (ConcreteSources2Pivot.bTyped pivot g base (TraceModelP.elig pivot g) (TraceModelP.depR pivot g))
    (issued42 g rep ext queryPoint foldPoint s store) id (joint42 pivot g base words layout tower s store)
    (publish42 g base words rep ext s store sigma publish0 dflt) aTyped degree balanced
    (fun j => env42 s store sigma j) (fun _ => gates42 s store) ()
    (fun j => arith42 s store sigma j (F := F) (n := 10))
    (W42 pivot g rep ext pre index variant queryPoint foldPoint s store)
    (hW42 pivot g base rep ext pre index variant queryPoint foldPoint s store hpre)
    (fun j x => StopCut43 s store sigma j x) ?_ eps valid fuel k bound
  intro j t ht
  funext site
  by_contra hne
  exact ht ⟨site, hne⟩

end CallInst43


/-! ### (4) the converse of prelude_joint26 pivot: rejected preludes and joint42 pivot = none -/
section Prelude43

theorem material_rejection_why43 (H : Hash) (enc : Encoder) (w : Witness) (c : Context) (sec : Secrets)
    (store : Store) (why : Rejection)
    (h : (material H enc w c sec store).outcome = .Rejected why) :
    why = .maskExhausted ∨ why = .dExhausted := by
  unfold PVSim.Prelude.material at h
  dsimp only at h
  split at h
  · simp at h; exact Or.inl h.symm
  · split at h
    · simp at h; exact Or.inr h.symm
    · simp at h

theorem semanticCode_notprelude43 (H : Hash) (x : AspisRR.Public) (a : Nat) (c : Coins) (store : Store)
    (r : Ready) (s0 : State) (prior : List EEvent) (helper : Semantic.Helper) (pad : Semantic.Pad)
    (enc : Semantic.EncodeC2) (mask : Semantic.MaskSum) (why : Rejection) :
    (eval H (semanticCode x a c store r s0 prior helper pad enc mask)).2.outcome ≠ .stopped (.prelude why) := by
  unfold PVSim.Causal.semanticCode
  rw [eval_bind_output27, eval_bind_output27]
  dsimp only
  generalize (eval H (stepCode3 x s0 0 0 [])).2 = z0
  generalize (eval H (stepCode3 x z0.state 1 0 [])).2 = z1
  rcases hh : helper z0.value z1.value with why' | raw
  · simp [hh, eval]
  · rcases hp : pad raw with u | hs
    · simp [hh, hp, eval]
    · by_cases hl : hs.length = 1024
      · by_cases hz : Semantic.sum hs = Semantic.zero
        · simp [hh, hp, hl, hz, eval_bind_output27, eval]
        · simp [hh, hp, hl, hz, eval]
      · simp [hh, hp, hl, eval]

theorem prefixRun7_notprelude43 (d : AttemptData) (x : AspisRR.Public) (rs : List (Bytes × State))
    (helper : Semantic.Helper) (padding : Semantic.Padding) (enc : Semantic.EncodeC2) (mask : Semantic.MaskSum)
    (run : Semantic.Run) (h : (prefixRun7 d x rs helper padding enc mask).2 = some run) (why : Rejection) :
    run.outcome ≠ .stopped (.prelude why) := by
  unfold prefixRun7 at h
  dsimp only at h
  split at h
  · cases h
  · cases h
    exact semanticCode_notprelude43 _ _ _ _ _ _ _ _ _ _ _ _ why

theorem postQuery_notPreludeOut43 {C D : Type} (s : CallInputs21 C D) (c : PublicChallenges7)
    (p : Publication) : ¬ PreludeOut42 (postQuery21 s c p) := by
  unfold postQuery21
  split_ifs <;> simp [PreludeOut42]

theorem finish_accepted43 {C D : Type} (s : CallInputs21 C D) (d : AttemptData)
    (pad : Semantic.Padding) (rs : List (Bytes × State)) (o : Result6) (ready : Ready)
    (ha : (prefixRun7 d s.publicInput rs s.helper pad (backbone21 s).encodeC2 (backbone21 s).maskSum).1.outcome =
      .Accepted ready) :
    ¬ PreludeOut42 (finishAttempt21 s d pad rs o).outcome := by
  intro hx
  generalize hout : (finishAttempt21 s d pad rs o).outcome = out at hx
  unfold finishAttempt21 at hout
  dsimp only at hout
  generalize hp : prefixRun7 d s.publicInput rs s.helper pad (backbone21 s).encodeC2 (backbone21 s).maskSum = p at *
  cases ho : p.1.outcome with
  | Rejected why => rw [ho] at ha; cases ha
  | Accepted ready' =>
    cases hr : p.2 with
    | none => simp [ho,hr] at hout; subst hout; simp [PreludeOut42] at hx
    | some run =>
      cases hs : run.outcome with
      | stopped why =>
        cases why with
        | prelude why => exact prefixRun7_notprelude43 d s.publicInput rs s.helper pad _ _ run (by rw [hp]; exact hr) why hs
        | helper why => cases why <;> simp [ho,hr,hs,semanticFailure21] at hout <;> subst hout <;> simp [PreludeOut42] at hx
        | padding => simp [ho,hr,hs,semanticFailure21] at hout; subst hout; simp [PreludeOut42] at hx
        | helperLength => simp [ho,hr,hs,semanticFailure21] at hout; subst hout; simp [PreludeOut42] at hx
        | helperSum => simp [ho,hr,hs,semanticFailure21] at hout; subst hout; simp [PreludeOut42] at hx
      | success sem =>
        simp only [ho,hr,hs] at hout
        cases cut : o.priorResult.cut with
        | «prefix» => simp [cut] at hout; subst hout; simp [PreludeOut42] at hx
        | sumcheck why => cases why <;> simp [cut] at hout <;> subst hout <;> simp [PreludeOut42] at hx
        | equalCirclePoints => simp [cut] at hout; subst hout; simp [PreludeOut42] at hx
        | success =>
          simp only [cut] at hout
          cases hop : o.opening with
          | none => simp [hop] at hout; subst hout; simp [PreludeOut42] at hx
          | some op =>
            simp only [hop] at hout
            cases ocut : op.cut <;> try (simp [ocut] at hout; subst hout; simp [PreludeOut42] at hx; done)
            cases hsc : o.priorResult.sumcheck with
            | none => simp [hsc,ocut] at hout; subst hout; simp [PreludeOut42] at hx
            | some sc =>
              cases hcir : o.priorResult.circle with
              | none => simp [hsc,hcir,ocut] at hout; subst hout; simp [PreludeOut42] at hx
              | some circ =>
                simp only [hsc,hcir,ocut] at hout
                cases hc : challenges7 sem sc circ op with
                | none => simp [hc,ocut] at hout; subst hout; simp [PreludeOut42] at hx
                | some c =>
                  simp only [hc,ocut] at hout
                  subst hout
                  exact absurd hx (postQuery_notPreludeOut43 s c _)

theorem prefix_prelude43 {C D : Type} (d : AttemptData) (x : AspisRR.Public) (h : AspisRR.History) (H : Hash)
    (helper : Semantic.Helper) (padding : Semantic.Padding)
    (enc : Semantic.EncodeC2) (mask : Semantic.MaskSum) (a4 : Arith4 C) (a5 : Arith5 D) :
    (prefixRun7 d x (eval H (honestCode6 (fun _ : Unit => d) () x h helper padding enc mask a4 a5)).1
      helper padding enc mask).1 =
    (eval H (preludeCode ⟨x,d.variant⟩ d.witness d.coins d.encoder d.available d.store)).2 := by
  rw [prefixRun7_identification9]
  unfold prefixExecution9
  rw [eval_bind_output27]
  generalize (eval H (preludeCode ⟨x,d.variant⟩ d.witness d.coins d.encoder d.available d.store)).2 = p
  dsimp only
  rcases ho : p.outcome with why | r
  · simp [eval]
  · simp [eval_bind_output27, eval]

theorem accepted_not_prelude43 {C D : Type} (H : Hash) (s : CallInputs21 C D) (k : Nat) (store : Store)
    (ready : Ready)
    (ho : (eval H (preludeProgram14m (attemptData7 (backbone21 s).data k store) s.publicInput)).2.outcome =
      .Accepted ready) :
    ¬ PreludeOut42 (eval H (attemptCode21 s k store)).2.outcome := by
  let b := backbone21 s
  let d := attemptData7 b.data k store
  let pad := paddingAt14m H b (padding21 s) d
  let body := eval H (honestCode6 (fun _ : Unit => d) () s.publicInput s.history
    s.helper pad b.encodeC2 b.maskSum b.arith4 b.arith5)
  have hb : eval H (attemptCode21 s k store) =
      (body.1,finishAttempt21 s d pad body.1 body.2) := attempt_body26 H s k store
  rw [hb]
  dsimp only
  apply finish_accepted43 s d pad body.1 body.2 ready
  have hid := prefix_prelude43 d s.publicInput s.history H s.helper pad b.encodeC2 b.maskSum b.arith4 b.arith5
  change (prefixRun7 d s.publicInput body.1 s.helper pad b.encodeC2 b.maskSum).1.outcome = _
  rw [hid]
  exact ho

theorem attempt_rejected43 {C D : Type} (H : Hash) (s : CallInputs21 C D) (k : Nat) (store : Store)
    (h : PreludeOut42 (eval H (attemptCode21 s k store)).2.outcome) :
    ∃ why, (eval H (preludeProgram14m (attemptData7 (backbone21 s).data k store) s.publicInput)).2.outcome =
      .Rejected why ∧ (eval H (attemptCode21 s k store)).2.outcome = preludeFailure21 why := by
  cases ho : (eval H (preludeProgram14m (attemptData7 (backbone21 s).data k store) s.publicInput)).2.outcome with
  | Rejected why => exact ⟨why, rfl, attempt_prelude_rejected31 H s k store why ho⟩
  | Accepted ready => exact absurd h (accepted_not_prelude43 H s k store ready ho)

theorem prelude_rejected43 (H : Hash) (d : AttemptData) (x : AspisRR.Public) (why : Rejection)
    (h : (eval H (preludeProgram14m d x)).2.outcome = .Rejected why) :
    (∃ os, getSecrets d.coins d.available = .error os ∧
        why = (if os then Rejection.entropyOS else Rejection.entropyZero)) ∨
    (∃ sec, getSecrets d.coins d.available = .ok sec ∧
        reserve (preludeContext26 H ⟨x,d.variant⟩ sec).digest sec.nonce d.store = none ∧ why = .reservation) ∨
    (∃ sec ns, getSecrets d.coins d.available = .ok sec ∧
        reserve (preludeContext26 H ⟨x,d.variant⟩ sec).digest sec.nonce d.store = some ns ∧
        (material H (eraseEncoder d.encoder) d.witness (preludeContext26 H ⟨x,d.variant⟩ sec) sec ns).outcome =
          .Rejected why ∧ (why = .maskExhausted ∨ why = .dExhausted)) := by
  rw [preludeProgram14m, preludeCode_eval] at h
  unfold PVSim.Prelude.prelude at h
  cases hs : getSecrets d.coins d.available with
  | error os =>
    left
    refine ⟨os, rfl, ?_⟩
    simp only [hs, finiteResult, finiteOutcome] at h
    exact (Outcome.Rejected.inj h).symm
  | ok sec =>
    simp only [hs] at h
    cases hn : reserve (answer H (ExtraFrame.statement x.pubBytes)) sec.nonce d.store with
    | none =>
      right; left
      simp only [hn, finiteResult, finiteOutcome] at h
      exact ⟨sec, rfl, hn, (Outcome.Rejected.inj h).symm⟩
    | some ns =>
      right; right
      simp only [hn, finiteResult, finiteOutcome] at h
      have hm : (material H (eraseEncoder d.encoder) d.witness (preludeContext26 H ⟨x,d.variant⟩ sec) sec ns).outcome =
          .Rejected why := by
        have h2 : finiteOutcome (material H (eraseEncoder d.encoder) d.witness
            (preludeContext26 H ⟨x,d.variant⟩ sec) sec ns).outcome = .Rejected why := h
        cases hm : (material H (eraseEncoder d.encoder) d.witness (preludeContext26 H ⟨x,d.variant⟩ sec) sec ns).outcome with
        | Rejected w => rw [hm] at h2; simp [finiteOutcome] at h2; rw [h2]
        | Accepted r => rw [hm] at h2; simp [finiteOutcome] at h2
      exact ⟨sec, ns, rfl, hn, hm, material_rejection_why43 _ _ _ _ _ _ _ hm⟩

end Prelude43

section JointNone43
variable {F E : Type} [Field F] [Field E] [Fintype F]
  (g : Public F E (SemanticChallenges22 F) 10 64 22) (base : Subfield F)
  (words : CanonicalWords18 base)
  (layout : TraceLayoutObligation23 pivot g (TraceModelP.elig pivot g) (TraceModelP.depR pivot g))
  (tower : TowerBasis base)

/-- The converse of the joint part of prelude_joint26: a mask or D exhaustion of the material makes the joint
decoder of the actual stream tapes fail. -/
theorem material_joint_none43 (H : Hash) (enc : Encoder) (w : Witness) (ctx : Context) (sec : Secrets)
    (store : Store) (why : Rejection)
    (hr : (material H enc w ctx sec store).outcome = .Rejected why)
    (hw : why = .maskExhausted ∨ why = .dExhausted) :
    jointOf23 pivot g base (TraceModelP.elig pivot g) (TraceModelP.depR pivot g) layout words tower
      (maskSeedOf17 H ctx sec) (dSeedOf17 H ctx sec) 42750 8192
      (streamTape25 H false (maskSeedOf17 H ctx sec) 42750,streamTape25 H true (dSeedOf17 H ctx sec) 8192) = none := by
  have hrej := material_rejections17 H enc w ctx sec store 42750 8192
    (streamTape25 H false (maskSeedOf17 H ctx sec) 42750) (streamTape25 H true (dSeedOf17 H ctx sec) 8192)
    (by norm_num) (by norm_num) (fun _ => rfl) (fun _ => rfl)
  unfold jointOf23 SerialSampler.forget
  rw [receivedPair_eq18 _ _ _ _ (by norm_num) (by norm_num) (by norm_num) (by norm_num)]
  rcases hw with rfl | rfl
  · have hm := hrej.1.mp hr
    simp [SerialSampler.pairSampler, hm]
  · obtain ⟨hs, hd⟩ := hrej.2.mp hr
    cases hma : SerialSampler.answerOut 16 21375 42750 (streamTape25 H false (maskSeedOf17 H ctx sec) 42750) with
    | none => simp [SerialSampler.pairSampler, hma]
    | some m => simp [SerialSampler.pairSampler, hma, hd]

end JointNone43


/-! ### (4) exits of a rejected prelude: maskExhausted / dExhausted refusals and the environment terminals -/
section Exhausted43
variable {C D : Type} {s : CallInputs21 C D} {store : Store} {sigma : ↥(sourceShared35 s store) → State}

theorem exhausted_joint43 {F E : Type} [Field F] [Field E] [Fintype F]
    (g : Public F E (SemanticChallenges22 F) 10 64 22) (base : Subfield F)
    (words : CanonicalWords18 base)
    (layout : TraceLayoutObligation23 pivot g (TraceModelP.elig pivot g) (TraceModelP.depR pivot g))
    (tower : TowerBasis base)
    (t : Fin 8 → Slice38 s store) (G : Glob38 s store sigma (rhoT38 s store t))
    (r : AttemptReceipt21) (member : r ∈ G.g.out.attempts)
    (hout : r.result.outcome = .refused .maskExhausted ∨ r.result.outcome = .refused .dExhausted) :
    ∃ hk : r.index < 8, joint42 pivot g base words layout tower s store (t ⟨r.index,hk⟩).2.1 = none := by
  obtain ⟨hk,_⟩ := receipts_ia41 G r member
  refine ⟨hk,?_⟩
  obtain ⟨usedStore,reached,actual⟩ := receipt_setup41 G r member
  let H := sourceHash35 s store (cut38 store) (replay38 s store G.g) sigma
  have ho : (eval H (attemptCode21 s r.index usedStore)).2.outcome = r.result.outcome := by rw [actual]
  have hP : PreludeOut42 (eval H (attemptCode21 s r.index usedStore)).2.outcome := by
    rw [ho]; rcases hout with h | h <;> rw [h] <;> trivial
  obtain ⟨why, hrej, hfail⟩ := attempt_rejected43 H s r.index usedStore hP
  rw [ho] at hfail
  have hw : why = .maskExhausted ∨ why = .dExhausted := by
    rcases hout with h | h <;> rw [h] at hfail <;> cases why <;>
      first | exact Or.inl rfl | exact Or.inr rfl | (exfalso; simp [preludeFailure21] at hfail)
  rcases prelude_rejected43 H (attemptData7 (backbone21 s).data r.index usedStore) s.publicInput why hrej with
    ⟨os, _, hwhy⟩ | ⟨sec, _, _, hwhy⟩ | ⟨sec, ns, hs, hres, hm, _⟩
  · exfalso
    rcases hw with h | h <;> (rw [h] at hwhy; cases os <;> simp at hwhy)
  · exfalso
    subst hwhy
    rcases hw with h | h <;> cases h
  · let q : MaterialEntry35 H (attemptData7 (backbone21 s).data r.index usedStore) s.publicInput :=
      ⟨sec,ns,hs,hres⟩
    have jr := jrole39 G r.index usedStore reached q
    have ja := joint_attempt39 pivot g base layout words tower H (entryContext35 H _ s.publicInput q) q.sec
      (rhoT38 s store t) r.index (fun j hj => (jr j).1 hj) (fun j hj => (jr j).2 hj)
    have jl := joint_link42 pivot g base words layout tower t G r.index usedStore reached q
    have hj := material_joint_none43 pivot g base words layout tower H _ _ _ sec ns why hm hw
    have hm' : (⟨r.index % 8, Nat.mod_lt _ (by omega)⟩ : Fin 8) = ⟨r.index,hk⟩ := Fin.ext (Nat.mod_eq_of_lt hk)
    have hfin := jl.trans (ja.symm.trans hj)
    rw [hm'] at hfin
    exact hfin

theorem setup43 {F E : Type} [Field F] [Field E] [Fintype F]
    (g : Public F E (SemanticChallenges22 F) 10 64 22) (rep : Q4 ≃ₑ F) (ext : E5 ≃ₑ E)
    (pre : Columns F 10) (index : Nat) (variant : R0P.Variant)
    (queryPoint : Nat → F × F) (foldPoint : Nat → E × E)
    {Pi : Type} (publish0 : PVSim.Causal.Publication → Pi)
    (t : Fin 8 → Slice38 s store) (G : Glob38 s store sigma (rhoT38 s store t))
    (r : AttemptReceipt21) (member : r ∈ G.g.out.attempts) :
    ∃ hk : r.index < 8,
      attemptF38 s store sigma publish0 () r.index (t ⟨r.index,hk⟩) = att31 publish0 r.result ∧
      iaOut38 s store sigma (rhoT38 s store (fun _ => t ⟨r.index,hk⟩)) r.index
        (stAt38 s store (dig38 s store sigma) r.index) = r.result := by
  obtain ⟨hk,hia⟩ := receipts_ia41 G r member
  refine ⟨hk,?_,?_⟩
  · have ia : iaModel38 publish0 s store sigma (rhoT38 s store t) r.index () =
        attemptF38 s store sigma publish0 () r.index (t ⟨r.index,hk⟩) :=
      ia_slice38 s store sigma publish0 t ⟨r.index,hk⟩
    rw [← ia]; unfold iaModel38; rw [hia]
  · exact (iaOut_slice38 s store sigma t ⟨r.index,hk⟩ _).symm.trans hia

set_option maxRecDepth 16384 in
theorem exhausted_match43 {F E : Type} [Field F] [Field E] [Fintype F]
    (g : Public F E (SemanticChallenges22 F) 10 64 22) (base : Subfield F)
    (words : CanonicalWords18 base) (rep : Q4 ≃ₑ F) (ext : E5 ≃ₑ E)
    (layout : TraceLayoutObligation23 pivot g (TraceModelP.elig pivot g) (TraceModelP.depR pivot g))
    (tower : TowerBasis base) (pre : Columns F 10) (index : Nat) (variant : R0P.Variant)
    (terminal : (Fin 3 → Fin 17 → F) → List F → SemanticChallenges22 F → F)
    (queryPoint : Nat → F × F) (foldPoint : Nat → E × E) (hpre : pre ∈ typedColumns base)
    {Pi : Type} [Fintype Pi] (publish0 : PVSim.Causal.Publication → Pi) (dflt : Pi)
    (t : Fin 8 → Slice38 s store) (G : Glob38 s store sigma (rhoT38 s store t))
    (r : AttemptReceipt21) (member : r ∈ G.g.out.attempts)
    (hout : r.result.outcome = .refused .maskExhausted ∨ r.result.outcome = .refused .dExhausted) :
    ∃ hk : r.index < 8, attemptF38 s store sigma publish0 () r.index (t ⟨r.index,hk⟩) =
      stagedInst42 pivot g base words rep ext layout tower pre index variant terminal queryPoint foldPoint hpre
        s store sigma publish0 dflt r.index (t ⟨r.index,hk⟩) := by
  obtain ⟨hk,hatt,_⟩ := setup43 g rep ext pre index variant queryPoint foldPoint publish0 t G r member
  obtain ⟨hk2,hj⟩ := exhausted_joint43 pivot g base words layout tower t G r member hout
  refine ⟨hk,?_⟩
  cases henv : environment31 (s.data r.index).coins (s.data r.index).available
      (stAt38 s store (dig38 s store sigma) r.index) with
  | some tag' =>
    exact env_match42 pivot g base words rep ext layout tower pre index variant terminal queryPoint
      foldPoint hpre publish0 dflt r.index tag' henv (t ⟨r.index,hk⟩)
  | none =>
    unfold stagedInst42 stagedAttempt32
    simp only [env42, henv, Option.elim_none, id]
    rw [hj, hatt]
    simp only [Option.elim_none]
    rcases hout with h | h <;> (unfold att31; rw [h])

theorem env_exit43 (H : Hash) (k : Nat) (st : Store) (tag : Terminal21)
    (htag : tag = .entropyOS ∨ tag = .entropyZero ∨ tag = .reservation)
    (h : (eval H (attemptCode21 s k st)).2.outcome = .terminal tag) :
    environment31 (s.data k).coins (s.data k).available st = some tag := by
  have hP : PreludeOut42 (eval H (attemptCode21 s k st)).2.outcome := by
    rw [h]; rcases htag with rfl | rfl | rfl <;> trivial
  obtain ⟨why, hrej, hfail⟩ := attempt_rejected43 H s k st hP
  rw [h] at hfail
  rcases prelude_rejected43 H (attemptData7 (backbone21 s).data k st) s.publicInput why hrej with
    ⟨os, hs, hwhy⟩ | ⟨sec, hs, hres, hwhy⟩ | ⟨sec, ns, hs, hres, hm, hw⟩
  · have hs' : getSecrets (s.data k).coins (s.data k).available = .error os := hs
    rw [environment_error31 _ _ _ os hs']
    cases os <;> simp at hwhy <;> subst hwhy <;> simp [preludeFailure21] at hfail <;> simp [hfail]
  · have hs' : getSecrets (s.data k).coins (s.data k).available = .ok sec := hs
    subst hwhy
    simp [preludeFailure21] at hfail
    have hc : ∃ old ∈ st, old.2 = sec.nonce := by
      have hres' : reserve (preludeContext26 H ⟨s.publicInput,(attemptData7 (backbone21 s).data k st).variant⟩ sec).digest
          sec.nonce st = none := hres
      unfold reserve at hres'
      split_ifs at hres' with hc
      exact hc
    simp only [environment31, hs']
    rw [if_pos hc, hfail]
  · exfalso
    rcases hw with rfl | rfl <;> simp [preludeFailure21] at hfail

end Exhausted43


section JointIff43
variable {C D : Type} {s : CallInputs21 C D} {store : Store} {sigma : ↥(sourceShared35 s store) → State}

/-- (4, "exactly") On every receipt that is not an environment exit (entropy / reservation), the joint decoder of the
instance fails on the J slice exactly when the exit is maskExhausted / dExhausted. -/
theorem joint_none_iff43 {F E : Type} [Field F] [Field E] [Fintype F]
    (g : Public F E (SemanticChallenges22 F) 10 64 22) (base : Subfield F)
    (words : CanonicalWords18 base)
    (layout : TraceLayoutObligation23 pivot g (TraceModelP.elig pivot g) (TraceModelP.depR pivot g))
    (tower : TowerBasis base)
    (t : Fin 8 → Slice38 s store) (G : Glob38 s store sigma (rhoT38 s store t))
    (r : AttemptReceipt21) (member : r ∈ G.g.out.attempts) (hk : r.index < 8)
    (hnenv : ∀ tag, r.result.outcome = .terminal tag → ¬ (tag = .entropyOS ∨ tag = .entropyZero ∨ tag = .reservation)) :
    joint42 pivot g base words layout tower s store (t ⟨r.index,hk⟩).2.1 = none ↔
      (r.result.outcome = .refused .maskExhausted ∨ r.result.outcome = .refused .dExhausted) := by
  constructor
  · intro hnone
    by_contra hne
    obtain ⟨usedStore,reached,actual⟩ := receipt_setup41 G r member
    have hnp : ¬ PreludeOut42 (eval (sourceHash35 s store (cut38 store) (replay38 s store G.g) sigma)
        (attemptCode21 s r.index usedStore)).2.outcome := by
      rw [actual]
      rcases hco : r.result.outcome with why | tag | pub
      · cases why
        · exact absurd (Or.inl hco) hne
        · exact absurd (Or.inr hco) hne
        all_goals simp [PreludeOut42]
      · have h1 := hnenv tag hco
        cases tag <;> first | (simp [PreludeOut42]; done) | (exfalso; apply h1; simp)
      · simp [PreludeOut42]
    obtain ⟨ready,hacc⟩ := attempt_accepted42 _ s r.index usedStore hnp
    obtain ⟨p,hj⟩ := joint_some42 pivot g base words layout tower t G r.index usedStore reached ready hacc
    have hm : (⟨r.index % 8, Nat.mod_lt _ (by omega)⟩ : Fin 8) = ⟨r.index,hk⟩ := Fin.ext (Nat.mod_eq_of_lt hk)
    rw [hm] at hj
    rw [hj] at hnone
    cases hnone
  · intro hout
    obtain ⟨hk2,h⟩ := exhausted_joint43 pivot g base words layout tower t G r member hout
    exact h

end JointIff43

/-! ### (5) the terminal exit and the weights / evaluation allocation exits -/
section Reach43
open ComposeArithmetic24P ComposeArithmetic27P

theorem sumcheck_last_extra43 {C : Type} (a : Arith4 C) (columns : C) (sem : Semantic.Success)
    (x : AspisRR.Public) (H : Hash) (n r : Nat) (c : Cursor4) (o : SumResult4)
    (path : SumPath4 a columns sem x H n r c o) :
    n ≠ 0 → (∀ r', o.cut ≠ some (.boundary r')) → (∀ r', o.cut ≠ some (.extraMask r')) →
    a.extraMaskOk (r+n-1) o.cursor.alpha = true := by
  induction path with
  | terminal r c => intro h; exact absurd rfl h
  | boundary n r c hb => intro _ h1 _; exact absurd rfl (h1 r)
  | extra n r c hb he => intro _ _ h2; exact absurd rfl (h2 r)
  | next n r c o hb he tail ih =>
    intro _ h1 h2
    rcases Nat.eq_zero_or_pos n with rfl | hn
    · cases tail
      simpa [prepend4,acceptedRound4,challenged4] using he
    · have := ih (by omega) (by simpa [prepend4] using h1) (by simpa [prepend4] using h2)
      simpa [prepend4,show r + 1 + n - 1 = r + (n+1) - 1 by omega] using this

def ReachOut43 : AttemptOutcome21 → Prop
  | .terminal .terminal => True
  | .terminal .weightsAllocation => True
  | .terminal .evaluationAllocation => True
  | _ => False

theorem postQuery_not_reach43 {C D : Type} (s : CallInputs21 C D) (c : PublicChallenges7)
    (p : Publication) : ¬ ReachOut43 (postQuery21 s c p) := by
  unfold postQuery21
  split_ifs <;> simp [ReachOut43]

theorem finish_reach43 {C D : Type} (s : CallInputs21 C D) (d : AttemptData)
    (pad : Semantic.Padding) (rs : List (Bytes × State)) (o : Result6)
    (hx : ReachOut43 (finishAttempt21 s d pad rs o).outcome) :
    ∃ (ready : Ready) (run : Semantic.Run) (sem : Semantic.Success),
      (prefixRun7 d s.publicInput rs s.helper pad (backbone21 s).encodeC2 (backbone21 s).maskSum).1.outcome = .Accepted ready ∧
      (prefixRun7 d s.publicInput rs s.helper pad (backbone21 s).encodeC2 (backbone21 s).maskSum).2 = some run ∧
      run.outcome = .success sem ∧
      ((finishAttempt21 s d pad rs o).outcome = .terminal .terminal → o.priorResult.cut = .sumcheck .terminal) ∧
      (((finishAttempt21 s d pad rs o).outcome = .terminal .weightsAllocation ∨
        (finishAttempt21 s d pad rs o).outcome = .terminal .evaluationAllocation) →
        o.priorResult.cut = .success ∧ ∃ op, o.opening = some op ∧
          (op.cut = .weightsAllocation ∨ op.cut = .evaluationAllocation)) := by
  generalize hout : (finishAttempt21 s d pad rs o).outcome = out at hx ⊢
  unfold finishAttempt21 at hout
  dsimp only at hout
  generalize hp : prefixRun7 d s.publicInput rs s.helper pad (backbone21 s).encodeC2 (backbone21 s).maskSum = p at *
  cases ho : p.1.outcome with
  | Rejected why => cases why <;> simp [ho,preludeFailure21] at hout <;> subst hout <;> simp [ReachOut43] at hx
  | Accepted ready =>
    cases hr : p.2 with
    | none => simp [ho,hr] at hout; subst hout; simp [ReachOut43] at hx
    | some run =>
      cases hs : run.outcome with
      | stopped why =>
        cases why with
        | prelude why => cases why <;> simp [ho,hr,hs,semanticFailure21,preludeFailure21] at hout <;> subst hout <;> simp [ReachOut43] at hx
        | helper why => cases why <;> simp [ho,hr,hs,semanticFailure21] at hout <;> subst hout <;> simp [ReachOut43] at hx
        | padding => simp [ho,hr,hs,semanticFailure21] at hout; subst hout; simp [ReachOut43] at hx
        | helperLength => simp [ho,hr,hs,semanticFailure21] at hout; subst hout; simp [ReachOut43] at hx
        | helperSum => simp [ho,hr,hs,semanticFailure21] at hout; subst hout; simp [ReachOut43] at hx
      | success sem =>
        simp only [ho,hr,hs] at hout
        refine ⟨ready,run,sem,rfl,rfl,hs,?_⟩
        cases cut : o.priorResult.cut with
        | «prefix» => simp [cut] at hout; subst hout; simp [ReachOut43] at hx
        | sumcheck why =>
          cases why with
          | boundary r => simp [cut] at hout; subst hout; simp [ReachOut43] at hx
          | extraMask r => simp [cut] at hout; subst hout; simp [ReachOut43] at hx
          | terminal =>
            simp [cut] at hout; subst hout
            exact ⟨fun _ => rfl, fun h => by rcases h with h | h <;> cases h⟩
        | equalCirclePoints => simp [cut] at hout; subst hout; simp [ReachOut43] at hx
        | success =>
          simp only [cut] at hout
          cases hop : o.opening with
          | none => simp [hop] at hout; subst hout; simp [ReachOut43] at hx
          | some op =>
            simp only [hop] at hout
            cases ocut : op.cut <;> try (simp [ocut] at hout; subst hout; simp [ReachOut43] at hx; done)
            · simp [ocut] at hout; subst hout
              exact ⟨(fun h => by cases h), fun _ => ⟨rfl, op, rfl, Or.inl ocut⟩⟩
            · simp [ocut] at hout; subst hout
              exact ⟨(fun h => by cases h), fun _ => ⟨rfl, op, rfl, Or.inr ocut⟩⟩
            · exfalso
              cases hsc : o.priorResult.sumcheck with
              | none => simp [hsc,ocut] at hout; subst hout; simp [ReachOut43] at hx
              | some sc =>
                cases hcir : o.priorResult.circle with
                | none => simp [hsc,hcir,ocut] at hout; subst hout; simp [ReachOut43] at hx
                | some circ =>
                  simp only [hsc,hcir,ocut] at hout
                  cases hc : challenges7 sem sc circ op with
                  | none => simp [hc,ocut] at hout; subst hout; simp [ReachOut43] at hx
                  | some c =>
                    simp only [hc,ocut] at hout
                    subst hout
                    exact postQuery_not_reach43 s c _ hx

set_option maxRecDepth 16384 in
theorem terminal_prefix43 {C D : Type} (H : Hash) (s : CallInputs21 C D) (k : Nat) (store : Store)
    (ho : (eval H (attemptCode21 s k store)).2.outcome = .terminal .terminal) :
    ∃ q : ArithmeticPrefix35 H s k store, q.result.cut = some .terminal := by
  have hx : ReachOut43 (eval H (attemptCode21 s k store)).2.outcome := by rw [ho]; trivial
  let b := backbone21 s
  let d := attemptData7 b.data k store
  let pad := paddingAt14m H b (padding21 s) d
  let body := eval H (honestCode6 (fun _ : Unit => d) () s.publicInput s.history
    s.helper pad b.encodeC2 b.maskSum b.arith4 b.arith5)
  have hb : eval H (attemptCode21 s k store) =
      (body.1,finishAttempt21 s d pad body.1 body.2) := attempt_body26 H s k store
  rw [hb] at hx ho
  dsimp only at hx ho
  obtain ⟨ready,run,sem,ha,hv,hs,i1,i2⟩ := finish_reach43 s d pad body.1 body.2 hx
  have hcut := i1 ho
  have hid := prefixRun7_identification9 d s.publicInput s.history H s.helper pad
    b.encodeC2 b.maskSum b.arith4 b.arith5
  change prefixRun7 d s.publicInput body.1 s.helper pad b.encodeC2 b.maskSum = _ at hid
  rw [hid] at ha hv
  simp only [prefixExecution9,eval_bind] at ha hv
  cases ho' : (preludeRun26 H {b with padding := pad} d).2.outcome with
  | Rejected why =>
    change (eval H (preludeCode ⟨s.publicInput,d.variant⟩ d.witness d.coins d.encoder
      d.available d.store)).2.outcome = .Rejected why at ho'
    simp only [ho',eval_done26] at ha
    cases ha
  | Accepted actual =>
    have hacc := ho'
    change (eval H (preludeCode ⟨s.publicInput,d.variant⟩ d.witness d.coins d.encoder d.available d.store)).2.outcome =
      .Accepted actual at hacc
    simp only [hacc,eval_bind,eval_done26] at hv
    have he : (semanticRun26 H {b with padding := pad} d actual).2 = run := Option.some.inj hv
    have hsem : (semanticRun26 H {b with padding := pad} d actual).2.outcome = .success sem := by
      rw [he]; exact hs
    have hm := (prefix_materials26 H (attemptInput27 H s k store) d actual sem ho' hsem).1
    have entered : sourceMaterial335 H s k store =
        some (restrictMaterial4 ⟨s.publicInput,d.variant,d.witness,actual,sem⟩) := by
      simp only [sourceMaterial335, sourcePrefix335]
      exact hm
    obtain ⟨act,path,hc1,hc2⟩ := sumcut_body41 H (attemptInput27 H s k store) d actual sem ho' hsem
    exact ⟨⟨_,entered,act,path⟩, hc1 _ hcut⟩

set_option maxRecDepth 16384 in
theorem alloc_prefix43 {C D : Type} (H : Hash) (s : CallInputs21 C D) (k : Nat) (store : Store)
    (ho : (eval H (attemptCode21 s k store)).2.outcome = .terminal .weightsAllocation ∨
      (eval H (attemptCode21 s k store)).2.outcome = .terminal .evaluationAllocation) :
    ∃ q : ArithmeticPrefix35 H s k store, q.result.cut = none ∧
      (eval H (circleCode (backbone21 s).arith4
        ((backbone21 s).arith4.columns (restrictMaterial4 q.material)) s.publicInput q.result.cursor)).2.z0 ≠
      (eval H (circleCode (backbone21 s).arith4
        ((backbone21 s).arith4.columns (restrictMaterial4 q.material)) s.publicInput q.result.cursor)).2.z1 := by
  have hx : ReachOut43 (eval H (attemptCode21 s k store)).2.outcome := by
    rcases ho with h | h <;> rw [h] <;> trivial
  let b := backbone21 s
  let d := attemptData7 b.data k store
  let pad := paddingAt14m H b (padding21 s) d
  let body := eval H (honestCode6 (fun _ : Unit => d) () s.publicInput s.history
    s.helper pad b.encodeC2 b.maskSum b.arith4 b.arith5)
  have hb : eval H (attemptCode21 s k store) =
      (body.1,finishAttempt21 s d pad body.1 body.2) := attempt_body26 H s k store
  rw [hb] at hx ho
  dsimp only at hx ho
  obtain ⟨ready,run,sem,ha,hv,hs,i1,i2⟩ := finish_reach43 s d pad body.1 body.2 hx
  have hcut := (i2 ho).1
  have hid := prefixRun7_identification9 d s.publicInput s.history H s.helper pad
    b.encodeC2 b.maskSum b.arith4 b.arith5
  change prefixRun7 d s.publicInput body.1 s.helper pad b.encodeC2 b.maskSum = _ at hid
  rw [hid] at ha hv
  simp only [prefixExecution9,eval_bind] at ha hv
  cases ho' : (preludeRun26 H {b with padding := pad} d).2.outcome with
  | Rejected why =>
    change (eval H (preludeCode ⟨s.publicInput,d.variant⟩ d.witness d.coins d.encoder
      d.available d.store)).2.outcome = .Rejected why at ho'
    simp only [ho',eval_done26] at ha
    cases ha
  | Accepted actual =>
    have hacc := ho'
    change (eval H (preludeCode ⟨s.publicInput,d.variant⟩ d.witness d.coins d.encoder d.available d.store)).2.outcome =
      .Accepted actual at hacc
    simp only [hacc,eval_bind,eval_done26] at hv
    have he : (semanticRun26 H {b with padding := pad} d actual).2 = run := Option.some.inj hv
    have hsem : (semanticRun26 H {b with padding := pad} d actual).2.outcome = .success sem := by
      rw [he]; exact hs
    have hm := (prefix_materials26 H (attemptInput27 H s k store) d actual sem ho' hsem).1
    have entered : sourceMaterial335 H s k store =
        some (restrictMaterial4 ⟨s.publicInput,d.variant,d.witness,actual,sem⟩) := by
      simp only [sourceMaterial335, sourcePrefix335]
      exact hm
    obtain ⟨act,path,hnone,hdist⟩ := full_body41 H (attemptInput27 H s k store) d actual sem ho' hsem hcut
    exact ⟨⟨_,entered,act,path⟩,hnone,hdist⟩

end Reach43

section ReachGates43
open ComposeArithmetic24P ComposeArithmetic27P
variable {C D : Type} {s : CallInputs21 C D} {store : Store} {sigma : ↥(sourceShared35 s store) → State}

/-- (terminal exit) the extra-mask gate PASSES at the decoded TC slice of a receipt that stops at the terminal check. -/
theorem terminal_gate43 (t : Fin 8 → Slice38 s store) (G : Glob38 s store sigma (rhoT38 s store t))
    (r : AttemptReceipt21) (member : r ∈ G.g.out.attempts)
    (hout : r.result.outcome = .terminal .terminal) :
    ∃ hk : r.index < 8,
      (sourceGates32 s).extraMask9 (decodeTC40 (guarded33 s store) (t ⟨r.index,hk⟩).1) = true := by
  obtain ⟨hk,_⟩ := receipts_ia41 G r member
  refine ⟨hk,?_⟩
  obtain ⟨usedStore,reached,actual⟩ := receipt_setup41 G r member
  let H := sourceHash35 s store (cut38 store) (replay38 s store G.g) sigma
  have ho : (eval H (attemptCode21 s r.index usedStore)).2.outcome = .terminal .terminal := by
    rw [actual]; exact hout
  obtain ⟨q,hq⟩ := terminal_prefix43 H s r.index usedStore ho
  have hf := sumcheck_last_extra43 _ _ _ _ _ 10 0 _ q.result q.path (by omega)
    (by rw [hq]; intro r' h; cases h) (by rw [hq]; intro r' h; cases h)
  have hf' : s.arith4.extraMaskOk q.result.cursor.alpha = true := by
    simpa [backbone21,liftArith421] using hf
  have cnt := (sumcheck_count4 _ _ _ _ _ _ _ _ _ q.path).1
  have hlen : q.result.rows.length = 10 := by simpa [sumCount4,hq] using cnt
  have rb := sumcheck_readback4 _ _ _ _ _ _ _ _ _ q.path
  have alen : q.result.cursor.alpha.length = 10 := by
    rw [rb]; simp [initialCursor4,hlen]
  have hal : q.result.cursor.alpha =
      List.ofFn (alpha40 (tcReader40 (guarded33 s store) (t ⟨r.index % 8, Nat.mod_lt _ (by omega)⟩).1)) := by
    apply list_ofFn_eq40 _ _ alen
    intro i
    exact arith_alpha_tc41 t G r.index usedStore reached q i (by omega)
  have hm : (⟨r.index % 8,Nat.mod_lt _ (by omega)⟩ : Fin 8) = ⟨r.index,hk⟩ := Fin.ext (Nat.mod_eq_of_lt hk)
  rw [hm] at hal
  show s.arith4.extraMaskOk (unpack_public27 (decodeTC40 (guarded33 s store) (t ⟨r.index,hk⟩).1).1).alpha = true
  have : (unpack_public27 (decodeTC40 (guarded33 s store) (t ⟨r.index,hk⟩).1).1).alpha =
      q.result.cursor.alpha := by
    rw [hal]; rfl
  rw [this]
  exact hf'

/-- (allocation exits) the extra-mask and the distinct-circles gates both PASS at the decoded TC slice. -/
theorem alloc_gate43 (t : Fin 8 → Slice38 s store) (G : Glob38 s store sigma (rhoT38 s store t))
    (r : AttemptReceipt21) (member : r ∈ G.g.out.attempts)
    (hout : r.result.outcome = .terminal .weightsAllocation ∨ r.result.outcome = .terminal .evaluationAllocation) :
    ∃ hk : r.index < 8,
      (sourceGates32 s).extraMask9 (decodeTC40 (guarded33 s store) (t ⟨r.index,hk⟩).1) = true ∧
      (sourceGates32 s).distinctCircles (decodeTC40 (guarded33 s store) (t ⟨r.index,hk⟩).1) = true := by
  obtain ⟨hk,_⟩ := receipts_ia41 G r member
  refine ⟨hk,?_⟩
  obtain ⟨usedStore,reached,actual⟩ := receipt_setup41 G r member
  let H := sourceHash35 s store (cut38 store) (replay38 s store G.g) sigma
  have ho : (eval H (attemptCode21 s r.index usedStore)).2.outcome = .terminal .weightsAllocation ∨
      (eval H (attemptCode21 s r.index usedStore)).2.outcome = .terminal .evaluationAllocation := by
    rw [actual]; exact hout
  obtain ⟨q,hcut,hz⟩ := alloc_prefix43 H s r.index usedStore ho
  have hf := sumcheck_last_extra41 _ _ _ _ _ 10 0 _ q.result q.path (by omega) hcut
  have hf' : s.arith4.extraMaskOk q.result.cursor.alpha = true := by
    simpa [backbone21,liftArith421] using hf
  have cnt := (sumcheck_count4 _ _ _ _ _ _ _ _ _ q.path).1
  have hlen : q.result.rows.length = 10 := by simpa [sumCount4,hcut] using cnt
  have rb := sumcheck_readback4 _ _ _ _ _ _ _ _ _ q.path
  have alen : q.result.cursor.alpha.length = 10 := by
    rw [rb]; simp [initialCursor4,hlen]
  have hal : q.result.cursor.alpha =
      List.ofFn (alpha40 (tcReader40 (guarded33 s store) (t ⟨r.index % 8, Nat.mod_lt _ (by omega)⟩).1)) := by
    apply list_ofFn_eq40 _ _ alen
    intro i
    exact arith_alpha_tc41 t G r.index usedStore reached q i (by omega)
  have hc := arith_circle_tc41 t G r.index usedStore reached q hcut
  have hm : (⟨r.index % 8,Nat.mod_lt _ (by omega)⟩ : Fin 8) = ⟨r.index,hk⟩ := Fin.ext (Nat.mod_eq_of_lt hk)
  rw [hm] at hal hc
  refine ⟨?_,?_⟩
  · show s.arith4.extraMaskOk (unpack_public27 (decodeTC40 (guarded33 s store) (t ⟨r.index,hk⟩).1).1).alpha = true
    have : (unpack_public27 (decodeTC40 (guarded33 s store) (t ⟨r.index,hk⟩).1).1).alpha =
        q.result.cursor.alpha := by
      rw [hal]; rfl
    rw [this]
    exact hf'
  · show decide ((decodeTC40 (guarded33 s store) (t ⟨r.index,hk⟩).1).1.z0 ≠
      (decodeTC40 (guarded33 s store) (t ⟨r.index,hk⟩).1).1.z1) = true
    have e : (decodeTC40 (guarded33 s store) (t ⟨r.index,hk⟩).1).1.z0 ≠
        (decodeTC40 (guarded33 s store) (t ⟨r.index,hk⟩).1).1.z1 := by
      show z0v40 (tcReader40 (guarded33 s store) (t ⟨r.index,hk⟩).1) ≠
        z1v40 (tcReader40 (guarded33 s store) (t ⟨r.index,hk⟩).1)
      rw [← hc.1,← hc.2]
      exact hz
    exact decide_eq_true e

end ReachGates43


/-! ### (5, 6) environment exits, terminal / allocation matches, and the match on EVERY exit -/
section Match43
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

set_option maxRecDepth 16384 in
/-- (5, environment terminals) entropyOS / entropyZero / reservation: the environment of the instance is the same
decision at the threaded store, read off the independent-attempt run itself. -/
theorem env_exit_match43 (t : Fin 8 → Slice38 s store) (G : Glob38 s store sigma (rhoT38 s store t))
    (r : AttemptReceipt21) (member : r ∈ G.g.out.attempts) (tag : Terminal21)
    (htag : tag = .entropyOS ∨ tag = .entropyZero ∨ tag = .reservation)
    (hout : r.result.outcome = .terminal tag) :
    ∃ hk : r.index < 8, attemptF38 s store sigma publish0 () r.index (t ⟨r.index,hk⟩) =
      stagedInst42 pivot g base words rep ext layout tower pre index variant terminal queryPoint foldPoint hpre
        s store sigma publish0 dflt r.index (t ⟨r.index,hk⟩) := by
  obtain ⟨hk,hatt,hres0⟩ := setup43 g rep ext pre index variant queryPoint foldPoint publish0 t G r member
  refine ⟨hk,?_⟩
  obtain ⟨A,hA⟩ := ia_total38 (s := s) (store := store) (sigma := sigma)
    (ρ := rhoT38 s store (fun _ => t ⟨r.index,hk⟩)) r.index (stAt38 s store (dig38 s store sigma) r.index)
  have hAout : iaOut38 s store sigma (rhoT38 s store (fun _ => t ⟨r.index,hk⟩)) r.index
      (stAt38 s store (dig38 s store sigma) r.index) = A.out := by
    unfold iaOut38; rw [hA]
  have ao := (attempt_out38 s store sigma (fun _ ra => rhoT38 s store (fun _ => t ⟨r.index,hk⟩) ra) 28427056 0
    r.index (stAt38 s store (dig38 s store sigma) r.index) (fun _ => none) A
    (by intro a ha b hb; cases hb) hA).1
  have hout' : (eval (hashOf38 (sourceShared35 s store) (enc38 s store) sigma A)
      (attemptCode21 s r.index (stAt38 s store (dig38 s store sigma) r.index))).2.outcome = .terminal tag := by
    rw [← ao, ← hAout, hres0, hout]
  have henv := env_exit43 _ r.index _ tag htag hout'
  exact env_match42 pivot g base words rep ext layout tower pre index variant terminal queryPoint foldPoint hpre
    publish0 dflt r.index tag henv (t ⟨r.index,hk⟩)

set_option maxRecDepth 16384 in
/-- (5) the `terminal` exit and the two allocation exits. -/
theorem reach_match43 (t : Fin 8 → Slice38 s store) (G : Glob38 s store sigma (rhoT38 s store t))
    (r : AttemptReceipt21) (member : r ∈ G.g.out.attempts)
    (hout : r.result.outcome = .terminal .terminal ∨ r.result.outcome = .terminal .weightsAllocation ∨
      r.result.outcome = .terminal .evaluationAllocation) :
    ∃ hk : r.index < 8, attemptF38 s store sigma publish0 () r.index (t ⟨r.index,hk⟩) =
      stagedInst42 pivot g base words rep ext layout tower pre index variant terminal queryPoint foldPoint hpre
        s store sigma publish0 dflt r.index (t ⟨r.index,hk⟩) := by
  have terminal_core {PC C Pi : Type} (e : Environment32 PC) (gates : Gates32 C)
      (pc : PC) (c : C) (pub : PVSim.Causal.Publication → Pi) (out : AttemptResult21)
      (cuts : ArithmeticSite32 → Option ArithmeticCut32) (final : Outcome31 Pi)
      (ho : out.outcome = .terminal .terminal) (hx : gates.extraMask9 c = true)
      (hc : ∀ site, cuts site = cutOf42 out site) :
      att31 pub out = afterSample32 e gates pc c cuts final := by
    as_aux_lemma =>
      simp [att31, afterSample32, atCut32, hc, cutOf42, ho, arithmeticOutput32, hx]
  have allocation_core {PC C Pi : Type} (e : Environment32 PC) (gates : Gates32 C)
      (pc : PC) (c : C) (pub : PVSim.Causal.Publication → Pi) (out : AttemptResult21)
      (cuts : ArithmeticSite32 → Option ArithmeticCut32) (final : Outcome31 Pi)
      (tag : Terminal21) (which : tag = .weightsAllocation ∨ tag = .evaluationAllocation)
      (ho : out.outcome = .terminal tag) (hx : gates.extraMask9 c = true)
      (hd : gates.distinctCircles c = true) (hw : e.weights pc = true)
      (he : e.evaluation pc = true) (hc : ∀ site, cuts site = cutOf42 out site) :
      att31 pub out = afterSample32 e gates pc c cuts final := by
    as_aux_lemma =>
      rcases which with rfl | rfl <;>
        simp [att31, afterSample32, atCut32, hc, cutOf42, ho, arithmeticOutput32, hx, hd, hw, he]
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
      rcases hout with h | h | h <;> rw [h] <;> simp [PreludeOut42]
    obtain ⟨ready,hacc⟩ := attempt_accepted42 _ s r.index usedStore hnp
    obtain ⟨p,hj⟩ := joint_some42 pivot g base words layout tower t G r.index usedStore reached ready hacc
    have hm : (⟨r.index % 8, Nat.mod_lt _ (by omega)⟩ : Fin 8) = ⟨r.index,hk⟩ := Fin.ext (Nat.mod_eq_of_lt hk)
    rw [hm] at hj
    unfold stagedInst42 stagedAttempt32
    simp only [env42, henv, Option.elim_none, id]
    rw [hj, hatt]
    simp only [Option.elim_some]
    rcases hout with h | h | h
    · obtain ⟨hk2,gx⟩ := terminal_gate43 t G r member h
      have gx' : (gates42 s store).extraMask9 (t ⟨r.index,hk⟩).1 = true := gx
      exact terminal_core (env42 s store sigma r.index) (gates42 s store) ()
        (t ⟨r.index,hk⟩).1 publish0 r.result _ _ h gx' harith
    · obtain ⟨hk2,gx,gd⟩ := alloc_gate43 t G r member (Or.inl h)
      have gx' : (gates42 s store).extraMask9 (t ⟨r.index,hk⟩).1 = true := gx
      have gd' : (gates42 s store).distinctCircles (t ⟨r.index,hk⟩).1 = true := gd
      exact allocation_core (env42 s store sigma r.index) (gates42 s store) ()
        (t ⟨r.index,hk⟩).1 publish0 r.result _ _ .weightsAllocation (by simp) h gx' gd' rfl rfl harith
    · obtain ⟨hk2,gx,gd⟩ := alloc_gate43 t G r member (Or.inr h)
      have gx' : (gates42 s store).extraMask9 (t ⟨r.index,hk⟩).1 = true := gx
      have gd' : (gates42 s store).distinctCircles (t ⟨r.index,hk⟩).1 = true := gd
      exact allocation_core (env42 s store sigma r.index) (gates42 s store) ()
        (t ⟨r.index,hk⟩).1 publish0 r.result _ _ .evaluationAllocation (by simp) h gx' gd' rfl rfl harith

end Match43


/-! ### (6) the receipt-level match on EVERY exit -/
section StagedMatch43
open ComposeArithmetic24P ComposeArithmetic25P ComposeArithmetic27P

set_option maxRecDepth 16384 in
/-- (6) attemptF38 = stagedInst42 on the attempt slice of EVERY receipt of the global role run, whatever its exit.
Premises: those of post_match42 pivot (the ADDED PubDet42 of the twenty-ninth pass, retained and not removed; the
native_instance27 pivot typing premises); nothing new. -/
theorem staged_match43 {F E : Type} [Field F] [Field E] [Fintype F]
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
    (r : AttemptReceipt21) (member : r ∈ G.g.out.attempts)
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
  have post_case : PostOut41 r.result.outcome →
      ∃ hk : r.index < 8, attemptF38 s store sigma publish0 () r.index (t ⟨r.index,hk⟩) =
        stagedInst42 pivot g base words rep ext layout tower pre index variant terminal queryPoint foldPoint hpre
          s store sigma publish0 dflt r.index (t ⟨r.index,hk⟩) := fun post =>
    post_match42 pivot s store sigma g base words rep ext layout tower pre index variant terminal allocateWeights
      allocateEvaluation data publicInput history domain queryPoint foldPoint earlyGuard traceGuard guard4 installed
      publish0 dflt det t G r member post terminalShape w26 addLaw hpre geometry chart baseLimb
  cases hout : r.result.outcome with
  | refused why =>
    cases why with
    | maskExhausted =>
      exact exhausted_match43 pivot g base words rep ext layout tower pre index variant terminal queryPoint foldPoint
        hpre publish0 dflt t G r member (Or.inl hout)
    | dExhausted =>
      exact exhausted_match43 pivot g base words rep ext layout tower pre index variant terminal queryPoint foldPoint
        hpre publish0 dflt t G r member (Or.inr hout)
    | helperPole =>
      exact refusal_match42 pivot g base words rep ext layout tower pre index variant terminal queryPoint foldPoint hpre
        s store sigma publish0 dflt t G r member (Or.inl hout)
    | extraMask9 =>
      exact refusal_match42 pivot g base words rep ext layout tower pre index variant terminal queryPoint foldPoint hpre
        s store sigma publish0 dflt t G r member (Or.inr (Or.inl hout))
    | equalCirclePoints =>
      exact refusal_match42 pivot g base words rep ext layout tower pre index variant terminal queryPoint foldPoint hpre
        s store sigma publish0 dflt t G r member (Or.inr (Or.inr (Or.inl hout)))
    | queryExhausted =>
      exact refusal_match42 pivot g base words rep ext layout tower pre index variant terminal queryPoint foldPoint hpre
        s store sigma publish0 dflt t G r member (Or.inr (Or.inr (Or.inr hout)))
    | traceGuard => exact post_case (by rw [hout]; trivial)
    | guard4 => exact post_case (by rw [hout]; trivial)
    | publicCheck => exact post_case (by rw [hout]; trivial)
  | terminal why =>
    cases why with
    | entropyOS =>
      exact env_exit_match43 pivot g base words rep ext layout tower pre index variant terminal queryPoint foldPoint hpre
        s store sigma publish0 dflt t G r member _ (Or.inl rfl) hout
    | entropyZero =>
      exact env_exit_match43 pivot g base words rep ext layout tower pre index variant terminal queryPoint foldPoint hpre
        s store sigma publish0 dflt t G r member _ (Or.inr (Or.inl rfl)) hout
    | reservation =>
      exact env_exit_match43 pivot g base words rep ext layout tower pre index variant terminal queryPoint foldPoint hpre
        s store sigma publish0 dflt t G r member _ (Or.inr (Or.inr rfl)) hout
    | helperPublic =>
      exact terminal_match42 pivot g base words rep ext layout tower pre index variant terminal queryPoint foldPoint hpre
        s store sigma publish0 dflt t G r member _ hout (Or.inl rfl)
    | padding =>
      exact terminal_match42 pivot g base words rep ext layout tower pre index variant terminal queryPoint foldPoint hpre
        s store sigma publish0 dflt t G r member _ hout (Or.inr (Or.inl rfl))
    | helperLength =>
      exact terminal_match42 pivot g base words rep ext layout tower pre index variant terminal queryPoint foldPoint hpre
        s store sigma publish0 dflt t G r member _ hout (Or.inr (Or.inr (Or.inl rfl)))
    | helperSum =>
      exact terminal_match42 pivot g base words rep ext layout tower pre index variant terminal queryPoint foldPoint hpre
        s store sigma publish0 dflt t G r member _ hout (Or.inr (Or.inr (Or.inr (Or.inl rfl))))
    | boundary i =>
      exact terminal_match42 pivot g base words rep ext layout tower pre index variant terminal queryPoint foldPoint hpre
        s store sigma publish0 dflt t G r member _ hout (Or.inr (Or.inr (Or.inr (Or.inr ⟨i, rfl⟩))))
    | terminal =>
      exact reach_match43 pivot g base words rep ext layout tower pre index variant terminal queryPoint foldPoint hpre
        s store sigma publish0 dflt t G r member (Or.inl hout)
    | weightsAllocation =>
      exact reach_match43 pivot g base words rep ext layout tower pre index variant terminal queryPoint foldPoint hpre
        s store sigma publish0 dflt t G r member (Or.inr (Or.inl hout))
    | evaluationAllocation =>
      exact reach_match43 pivot g base words rep ext layout tower pre index variant terminal queryPoint foldPoint hpre
        s store sigma publish0 dflt t G r member (Or.inr (Or.inr hout))
  | published pub => exact post_case (by rw [hout]; trivial)

end StagedMatch43


/-! ### (6) reachability: every executed attempt is a receipt of the global role run -/
section CallExists43
variable {C D : Type} {s : CallInputs21 C D} {store : Store} {sigma : ↥(sourceShared35 s store) → State}
  {ρ : Occurrence33 → State}

local notation "DR" ρ => (fun (_ : Nat) (ra : Occurrence33) => ρ ra)

/-- (reachability) In the call run, if the attempts k .. j-1 of the independent-attempt model all refuse, then the
attempt j has a receipt in the output of the call. -/
theorem call_exists43 (G : Glob38 s store sigma ρ) :
    ∀ (n k : Nat) (st : Store) (c : Cache (AdS38 s store) State) (i fuel : Nat)
      (g' : Res38 (AdS38 s store) CallResult21),
    k + n = 8 → fuel ≤ 28427056 →
    run38 (sourceShared35 s store) (enc38 s store) (DR ρ) sigma fuel i (call33 s n k st) c = some g' →
    SharedCache25 (sourceShared35 s store) sigma c → st = stAt38 s store (dig38 s store sigma) k →
    NonceInv38 s k st → InvC38 G c k → (∀ e ∈ g'.evs, e ∈ G.g.evs) →
    ∀ j, k ≤ j → j < k + n →
      (∀ i', k ≤ i' → i' < j → ∃ why,
        (iaOut38 s store sigma ρ i' (stAt38 s store (dig38 s store sigma) i')).outcome = .refused why) →
      ∃ r ∈ g'.out.attempts, r.index = j := by
  intro n
  induction n with
  | zero =>
    intro k st c i fuel g' hk hf h hc hst hn hinv hsub j hjk hjn hprev
    omega
  | succ n ih =>
    intro k st c i fuel g' hk hf h hc hst hn hinv hsub j hjk hjn hprev
    obtain ⟨A,hA,hrest⟩ := call_step38 s _ _ _ sigma n k fuel i st c g' h
    have hsubA : ∀ e ∈ A.evs, e ∈ G.g.evs := by
      intro e he
      apply hsub
      cases hout : A.out.outcome with
      | refused why =>
        rw [hout] at hrest
        obtain ⟨T,_,_,hev⟩ := hrest
        rw [hev]; exact List.mem_append_left _ he
      | terminal why => rw [hout] at hrest; rw [hrest.2]; exact he
      | published p => rw [hout] at hrest; rw [hrest.2]; exact he
    obtain ⟨r0,hr0,hro⟩ := attempt_agree38 G fuel i k hf st c A hc hn hinv hsubA hA
    have hia : iaOut38 s store sigma ρ k st = A.out := by
      unfold iaOut38; rw [hr0]; exact hro
    have hAo := attempt_out38 s store sigma (DR ρ) _ _ k st c A hc hA
    have hsh : SharedCache25 (sourceShared35 s store) sigma A.cache :=
      run_shared38 _ _ _ sigma _ _ _ _ _ hc hA
    have hokk (e : Ev38 (AdS38 s store)) (he : e ∈ A.evs) : AskOK38 s k e.ra :=
      run_asks38 _ _ _ sigma (AskOK38 s k) fuel i _ c A hA (attempt_asks38 s k st) e he
    cases hout : A.out.outcome with
    | refused why =>
      rw [hout] at hrest
      obtain ⟨T,hT,hgo,hge⟩ := hrest
      have hnext : A.out.store = stAt38 s store (dig38 s store sigma) (k+1) := by
        rw [hAo.2,hst]; rfl
      have hnon : NonceInv38 s (k+1) A.out.store := by
        rw [hAo.2]; exact nonce_next38 s _ k st hn
      have hinv' : InvC38 G A.cache (k+1) := by
        intro a v hv
        rcases cache_support38 _ _ _ sigma _ _ _ _ A hA a v hv with h1 | ⟨e,he,hea⟩
        · obtain ⟨e0,he0,h0a,hlt,hok⟩ := hinv a v h1
          exact ⟨e0,he0,h0a,by omega,hok⟩
        · have hk' := hokk e he
          exact ⟨e,hsubA e he,hea,by have := hk'.1; omega,by rw [hk'.1]; exact hk'⟩
      rw [hgo]
      simp only [prependAttempt21]
      by_cases hj : j = k
      · exact ⟨⟨k,_,A.out⟩, List.mem_cons_self, hj.symm⟩
      · have ihT := ih (k+1) A.out.store A.cache (i + A.evs.length) (fuel - A.evs.length) T
          (by omega) (by omega) hT hsh hnext hnon hinv'
          (fun e he => hsub e (by rw [hge]; exact List.mem_append_right _ he)) j (by omega) (by omega)
          (fun i' h1 h2 => hprev i' (by omega) h2)
        obtain ⟨r',hr',hri⟩ := ihT
        exact ⟨r', List.mem_cons_of_mem _ hr', hri⟩
    | terminal why =>
      rw [hout] at hrest
      rw [hrest.1]
      simp only [terminalCall21]
      by_cases hj : j = k
      · exact ⟨⟨k,_,A.out⟩, List.mem_singleton_self _, hj.symm⟩
      · exfalso
        obtain ⟨why',hw⟩ := hprev k le_rfl (by omega)
        rw [← hst, hia, hout] at hw
        cases hw
    | published p =>
      rw [hout] at hrest
      rw [hrest.1]
      simp only [terminalCall21]
      by_cases hj : j = k
      · exact ⟨⟨k,_,A.out⟩, List.mem_singleton_self _, hj.symm⟩
      · exfalso
        obtain ⟨why',hw⟩ := hprev k le_rfl (by omega)
        rw [← hst, hia, hout] at hw
        cases hw

theorem exists_receipt43 (G : Glob38 s store sigma ρ) (j : Nat) (hj : j < 8)
    (hprev : ∀ i', i' < j → ∃ why,
      (iaOut38 s store sigma ρ i' (stAt38 s store (dig38 s store sigma) i')).outcome = .refused why) :
    ∃ r ∈ G.g.out.attempts, r.index = j := by
  have call : guarded33 s store = call33 s 8 0 store := by
    unfold guarded33; rw [if_pos G.precheck]
  have hg : run38 (sourceShared35 s store) (enc38 s store) (DR ρ) sigma 28427056 0 (call33 s 8 0 store)
      (fun _ => none) = some G.g := by rw [← call]; exact G.hg
  exact call_exists43 G 8 0 store (fun _ => none) 0 28427056 G.g (by omega) le_rfl hg
    (by intro a ha b hb; cases hb) rfl (by intro j hj; omega) (by intro a v hv; cases hv) (fun e he => he)
    j (by omega) (by omega) (fun i' _ h2 => hprev i' h2)

end CallExists43

section CallMatch43

theorem call_congr_reach43 {X O : Type} (f g : Nat → X → O) (r : O → Prop) :
    ∀ (n k : Nat) (t : Fin n → X),
    (∀ (i : Nat) (hi : i < n), (∀ (i' : Nat) (hi' : i' < i), r (f (k+i') (t ⟨i',by omega⟩))) →
        f (k+i) (t ⟨i,hi⟩) = g (k+i) (t ⟨i,hi⟩)) →
    call31 f r n k t = call31 g r n k t := by
  intro n
  induction n with
  | zero => intro k t _; rfl
  | succ n ih =>
    intro k t h
    have h0 : f k (t 0) = g k (t 0) := by
      have := h 0 (by omega) (fun i' hi' => absurd hi' (by omega))
      simpa using this
    simp only [call31, h0]
    split_ifs with hr
    · congr 1
      apply ih (k+1) (Fin.tail t)
      intro i hi hpre
      have e : k + 1 + i = k + (i+1) := by omega
      have := h (i+1) (by omega) (by
        intro i' hi'
        rcases i' with _ | i''
        · simpa [h0] using hr
        · have := hpre i'' (by omega)
          have e2 : k + 1 + i'' = k + (i''+1) := by omega
          rw [e2] at this
          exact this)
      rw [e]
      exact this
    · rfl

theorem retry_att31_43 {Pi : Type} (publish0 : PVSim.Causal.Publication → Pi) (res : AttemptResult21)
    (h : retry31 (att31 publish0 res)) : ∃ why, res.outcome = .refused why := by
  cases ho : res.outcome with
  | refused why => exact ⟨why, rfl⟩
  | terminal why => simp [att31, ho, retry31] at h
  | published p => simp [att31, ho, retry31] at h

end CallMatch43


/-! ### (6) the call-level match -/
section CallMatchFinal43
open ComposeArithmetic24P ComposeArithmetic25P ComposeArithmetic27P

local notation "DR" ρ => (fun (_ : Nat) (ra : Occurrence33) => ρ ra)

set_option maxRecDepth 16384 in
/-- (6, call level) On every tape t whose role run G exists (collision-free, public guard, precheck, c2 width), the
call of the independent-attempt model attemptF38 equals the call of the INSTANCE of stagedAttempt32 pivot, on every exit
of every executed attempt.  Premises: those of staged_match43 pivot (including the retained ADDED PubDet42), with
geometry / chart quantified over the receipts of G. -/
theorem call_match43 {F E : Type} [Field F] [Field E] [Fintype F]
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
    (terminalShape : TraceReadsP.TerminalShape pivot g) (w26 : ∀ x, g.w 26 x = 0)
    (addLaw : ∀ a b : Q4, rep (Semantic.add a b) = rep a + rep b)
    (hpre : pre ∈ typedColumns base)
    (geometry : ∀ r ∈ G.g.out.attempts, ∀ pub, r.result.outcome = .published pub →
      ∀ (usedStore : Store) (q : Stage27 (sourceHash35 s store (cut38 store) (replay38 s store G.g) sigma)
        (attemptInput27 (sourceHash35 s store (cut38 store) (replay38 s store G.g) sigma) s r.index usedStore)
        (attemptData7 (backbone21 s).data r.index usedStore) pub),
      geoBase base (challengeOf22 g rep ext queryPoint foldPoint q.received))
    (chart : ∀ r ∈ G.g.out.attempts, ∀ pub, r.result.outcome = .published pub →
      ∀ (usedStore : Store) (q : Stage27 (sourceHash35 s store (cut38 store) (replay38 s store G.g) sigma)
        (attemptInput27 (sourceHash35 s store (cut38 store) (replay38 s store G.g) sigma) s r.index usedStore)
        (attemptData7 (backbone21 s).data r.index usedStore) pub), ∀ i : Fin 22, ∀ k : Fin 4,
      domain (4*q.received.queries.getD i.val 0+k.val) = fibrePoint24
        ((challengeOf22 g rep ext queryPoint foldPoint q.received).cx i)
        ((challengeOf22 g rep ext queryPoint foldPoint q.received).cy i) k)
    (baseLimb : ∀ x : F, x ∈ base → (words.decode ((rep.symm x) 0) : F) = x) :
    call31 (attemptF38 s store sigma publish0 ()) retry31 8 0 t =
    call31 (fun j => stagedInst42 pivot g base words rep ext layout tower pre index variant terminal queryPoint foldPoint
      hpre s store sigma publish0 dflt j) retry31 8 0 t := by
  apply call_congr_reach43 _ _ retry31 8 0 t
  intro i hi hpre'
  have hprev : ∀ i', i' < i → ∃ why,
      (iaOut38 s store sigma (rhoT38 s store t) i' (stAt38 s store (dig38 s store sigma) i')).outcome =
        .refused why := by
    intro i' hi'
    have h1 := hpre' i' hi'
    have e : attemptF38 s store sigma publish0 () (0+i') (t ⟨i', by omega⟩) =
        att31 publish0 (iaOut38 s store sigma (rhoT38 s store t) i' (stAt38 s store (dig38 s store sigma) i')) := by
      rw [Nat.zero_add]
      exact (ia_slice38 s store sigma publish0 t ⟨i', by change i' < 8; omega⟩).symm
    rw [e] at h1
    exact retry_att31_43 publish0 _ h1
  obtain ⟨r, member, hri⟩ := exists_receipt43 G i hi hprev
  obtain ⟨hk, heq⟩ := staged_match43 pivot s store sigma g base words rep ext layout tower pre index variant terminal
    allocateWeights allocateEvaluation data publicInput history domain queryPoint foldPoint earlyGuard traceGuard
    guard4 installed publish0 dflt det t G r member terminalShape w26 addLaw hpre
    (fun pub h => geometry r member pub h) (fun pub h => chart r member pub h) baseLimb
  have key : ∀ (m : Nat) (hm : m < 8), m = i →
      attemptF38 s store sigma publish0 () m (t ⟨m,hm⟩) =
        stagedInst42 pivot g base words rep ext layout tower pre index variant terminal queryPoint foldPoint hpre
          s store sigma publish0 dflt m (t ⟨m,hm⟩) →
      attemptF38 s store sigma publish0 () i (t ⟨i,hi⟩) =
        stagedInst42 pivot g base words rep ext layout tower pre index variant terminal queryPoint foldPoint hpre
          s store sigma publish0 dflt i (t ⟨i,hi⟩) := by
    intro m hm e h; subst e; exact h
  have hfin := key r.index hk hri heq
  show attemptF38 s store sigma publish0 () (0+i) (t ⟨i,hi⟩) =
    stagedInst42 pivot g base words rep ext layout tower pre index variant terminal queryPoint foldPoint hpre
      s store sigma publish0 dflt (0+i) (t ⟨i,hi⟩)
  rw [Nat.zero_add]
  exact hfin

/-- Off BadT38 (no collision event), the global role run exists and the call-level match holds. -/
theorem call_match_offBad43 {F E : Type} [Field F] [Field E] [Fintype F]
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
    (guard : sourcePublicCheck s.publicInput = true) (precheck : publicPrecheck21 s = true)
    (c2width : ∀ (r : Ready) (hs : List Semantic.Q) (i : Nat), ((backbone21 s).encodeC2 r hs i).length = 128)
    (terminalShape : TraceReadsP.TerminalShape pivot g) (w26 : ∀ x, g.w 26 x = 0)
    (addLaw : ∀ a b : Q4, rep (Semantic.add a b) = rep a + rep b)
    (hpre : pre ∈ typedColumns base)
    (geometry : ∀ (t : Fin 8 → Slice38 s store) (G : Glob38 s store sigma (rhoT38 s store t)),
      ∀ r ∈ G.g.out.attempts, ∀ pub, r.result.outcome = .published pub →
      ∀ (usedStore : Store) (q : Stage27 (sourceHash35 s store (cut38 store) (replay38 s store G.g) sigma)
        (attemptInput27 (sourceHash35 s store (cut38 store) (replay38 s store G.g) sigma) s r.index usedStore)
        (attemptData7 (backbone21 s).data r.index usedStore) pub),
      geoBase base (challengeOf22 g rep ext queryPoint foldPoint q.received))
    (chart : ∀ (t : Fin 8 → Slice38 s store) (G : Glob38 s store sigma (rhoT38 s store t)),
      ∀ r ∈ G.g.out.attempts, ∀ pub, r.result.outcome = .published pub →
      ∀ (usedStore : Store) (q : Stage27 (sourceHash35 s store (cut38 store) (replay38 s store G.g) sigma)
        (attemptInput27 (sourceHash35 s store (cut38 store) (replay38 s store G.g) sigma) s r.index usedStore)
        (attemptData7 (backbone21 s).data r.index usedStore) pub), ∀ i : Fin 22, ∀ k : Fin 4,
      domain (4*q.received.queries.getD i.val 0+k.val) = fibrePoint24
        ((challengeOf22 g rep ext queryPoint foldPoint q.received).cx i)
        ((challengeOf22 g rep ext queryPoint foldPoint q.received).cy i) k)
    (baseLimb : ∀ x : F, x ∈ base → (words.decode ((rep.symm x) 0) : F) = x)
    (t : Fin 8 → Slice38 s store) (nb : ¬ BadT38 s store sigma t) :
    call31 (attemptF38 s store sigma publish0 ()) retry31 8 0 t =
    call31 (fun j => stagedInst42 pivot g base words rep ext layout tower pre index variant terminal queryPoint foldPoint
      hpre s store sigma publish0 dflt j) retry31 8 0 t := by
  obtain ⟨g0,hg0⟩ := guarded_total38 s store (DR (rhoT38 s store t)) sigma
  have hc : ¬ CollEv38 (kfn38 s store) g0.evs := fun hc => nb ⟨g0,hg0,hc⟩
  let G : Glob38 s store sigma (rhoT38 s store t) := ⟨g0,hg0,guard,precheck,c2width,hc⟩
  exact call_match43 pivot s store sigma g base words rep ext layout tower pre index variant terminal allocateWeights
    allocateEvaluation data publicInput history domain queryPoint foldPoint earlyGuard traceGuard guard4 installed
    publish0 dflt det t G terminalShape w26 addLaw hpre (geometry t G) (chart t G) baseLimb

end CallMatchFinal43

section Approx43
open ComposeArithmetic24P ComposeArithmetic25P ComposeArithmetic27P

theorem near_trans43 {X : Type} [Fintype X] {w v u : X → ℚ} {a b : ℚ} (h1 : Near w v a) (h2 : Near v u b) :
    Near w u (a+b) := by
  intro e
  calc |mass w e - mass u e| ≤ |mass w e - mass v e| + |mass v e - mass u e| := abs_sub_le _ _ _
    _ ≤ a + b := add_le_add (h1 e) (h2 e)


/-- The `approx` field of compose_factor_mixture39 at the instance: the collision-free call-level match
(call_match_offBad43 pivot, supplied as `hmatch`) plus call_near_inst43.  The error is fuel*eps (the stop bound) PLUS the
mass of BadT38 (the match holds only off the collision event); the consumer's own Coll30 term is a separate summand,
so the BadT38 mass would be counted twice unless the consumer's event bookkeeping is adjusted. -/
theorem approx_model43 {F E : Type} [Field F] [Field E] [Fintype F] [Fintype E]
    (g : Public F E (SemanticChallenges22 F) 10 64 22) (base : Subfield F)
    (words : CanonicalWords18 base) (rep : Q4 ≃ₑ F) (ext : E5 ≃ₑ E)
    (layout : TraceLayoutObligation23 pivot g (TraceModelP.elig pivot g) (TraceModelP.depR pivot g))
    (tower : TowerBasis base) (pre : Columns F 10) (index : Nat) (variant : R0P.Variant)
    (terminal : (Fin 3 → Fin 17 → F) → List F → SemanticChallenges22 F → F)
    (queryPoint : Nat → F × F) (foldPoint : Nat → E × E) (hpre : pre ∈ typedColumns base)
    {C D : Type} (s : CallInputs21 C D) (store : Store)
    (sigma : ↥(sourceShared35 s store) → State) {Pi : Type} [Fintype Pi]
    (publish0 : PVSim.Causal.Publication → Pi) (dflt : Pi)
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
    (bound : StopBound43 s store sigma eps 0 8)
    (hmatch : ∀ t : Fin 8 → Slice38 s store, ¬ BadT38 s store sigma t →
      call31 (attemptF38 s store sigma publish0 ()) retry31 8 0 t =
      call31 (fun j => stagedInst42 pivot g base words rep ext layout tower pre index variant terminal queryPoint
        foldPoint hpre s store sigma publish0 dflt j) retry31 8 0 t) :
    Near (push uniform (fun t : Fin 8 → Slice38 s store =>
        call31 (attemptF38 s store sigma publish0 ()) retry31 8 0 t))
      (callLaw31 (fun j => attemptLaw32 pivot base (ConcreteSources.aSource base 10)
        (ConcreteSources2Pivot.bSource2 pivot g base (TraceModelP.elig pivot g) (TraceModelP.depR pivot g)) terminal
        (ConcreteSources2Pivot.bTyped pivot g base (TraceModelP.elig pivot g) (TraceModelP.depR pivot g))
        (issued42 g rep ext queryPoint foldPoint s store) id (joint42 pivot g base words layout tower s store)
        (publish42 g base words rep ext s store sigma publish0 dflt) (env42 s store sigma j) (gates42 s store) ())
        retry31 8 0)
      (mass (uniform : (Fin 8 → Slice38 s store) → ℚ) (BadT38 s store sigma) + 8*eps) := by
  have h1 := near_coupling (uniform : (Fin 8 → Slice38 s store) → ℚ) uniform_nonneg
    (fun t : Fin 8 → Slice38 s store => call31 (attemptF38 s store sigma publish0 ()) retry31 8 0 t)
    (fun t : Fin 8 → Slice38 s store => call31 (fun j => stagedInst42 pivot g base words rep ext layout tower pre index
      variant terminal queryPoint foldPoint hpre s store sigma publish0 dflt j) retry31 8 0 t)
    (BadT38 s store sigma) (fun t nb => hmatch t nb) _ le_rfl
  have h2 := call_near_inst43 pivot g base words rep ext layout tower pre index variant terminal queryPoint foldPoint
    hpre s store sigma publish0 dflt aTyped degree balanced eps valid 8 0 bound
  exact near_trans43 h1 h2

end Approx43


/-! ### (7) balancedness of joint42 pivot on the J slice: transfer from jointBalanced23 under two NAMED cover facts -/
section Cover43
variable {C D : Type} (s : CallInputs21 C D) (store : Store)

/-- NAMED OBLIGATION (not proved): every one of the 42750 mask positions and 8192 D positions is an index of the
call (the answer path of the stream program that consumes 16 candidates per sample reads all of them). -/
def CoverLower43 : Prop :=
  (∀ i : Fin 42750, (Block33.maskStream, i.val) ∈ indexCover33 (guarded33 s store)) ∧
  (∀ j : Fin 8192, (Block33.dStream, j.val) ∈ indexCover33 (guarded33 s store))

/-- NAMED OBLIGATION (not proved): no J coordinate of the call lies outside those positions (the stream programs read at
most 42750 / 8192 blocks on any answer path). -/
def CoverUpper43 : Prop :=
  ∀ r : JIndex33 (guarded33 s store),
    (r.val.val.1 = Block33.maskStream ∧ r.val.val.2 < 42750) ∨ (r.val.val.1 = Block33.dStream ∧ r.val.val.2 < 8192)

theorem jReader_at43 (x : JIndex33 (guarded33 s store) → State) (r : JIndex33 (guarded33 s store)) :
    jReader42 s store x r.val.val.1 r.val.val.2 = x r := by
  unfold jReader42
  have ex : ∃ r' : JIndex33 (guarded33 s store), r'.val.val = (r.val.val.1, r.val.val.2) := ⟨r, rfl⟩
  rw [dif_pos ex]
  have e : ex.choose = r := Subtype.ext (Subtype.ext ex.choose_spec)
  rw [e]

theorem jTape_bijective43 (hL : CoverLower43 s store) (hU : CoverUpper43 s store) :
    Function.Bijective (jTape42 s store) := by
  constructor
  · intro x x' h
    funext r
    have h1 := congrArg Prod.fst h
    have h2 := congrArg Prod.snd h
    rcases hU r with ⟨hb, hi⟩ | ⟨hb, hi⟩
    · have := congrFun h1 ⟨r.val.val.2, hi⟩
      simp only [jTape42] at this
      have a1 := jReader_at43 s store x r
      have a2 := jReader_at43 s store x' r
      rw [hb] at a1 a2
      rw [← a1, ← a2]
      exact this
    · have := congrFun h2 ⟨r.val.val.2, hi⟩
      simp only [jTape42] at this
      have a1 := jReader_at43 s store x r
      have a2 := jReader_at43 s store x' r
      rw [hb] at a1 a2
      rw [← a1, ← a2]
      exact this
  · intro u
    let x : JIndex33 (guarded33 s store) → State := fun r =>
      match r.val.val.1 with
      | .maskStream => u.1 ⟨r.val.val.2 % 42750, Nat.mod_lt _ (by norm_num)⟩
      | .dStream => u.2 ⟨r.val.val.2 % 8192, Nat.mod_lt _ (by norm_num)⟩
      | _ => 0
    refine ⟨x, ?_⟩
    apply Prod.ext
    · funext i
      have hr := hL.1 i
      have ht : ¬ tcIndex33 (Block33.maskStream, i.val) := by simp [tcIndex33, site33]
      have hj : jIndex33 (Block33.maskStream, i.val) := by simp [jIndex33, site33]
      have := jReader_at43 s store x ⟨⟨(Block33.maskStream, i.val), hr⟩, ht, hj⟩
      simp only [jTape42]
      rw [show jReader42 s store x Block33.maskStream i.val =
        jReader42 s store x (⟨⟨(Block33.maskStream, i.val), hr⟩, ht, hj⟩ : JIndex33 (guarded33 s store)).val.val.1
          (⟨⟨(Block33.maskStream, i.val), hr⟩, ht, hj⟩ : JIndex33 (guarded33 s store)).val.val.2 from rfl, this]
      show u.1 ⟨i.val % 42750, Nat.mod_lt _ (by norm_num)⟩ = u.1 i
      exact congrArg u.1 (Fin.ext (Nat.mod_eq_of_lt i.isLt))
    · funext j
      have hr := hL.2 j
      have ht : ¬ tcIndex33 (Block33.dStream, j.val) := by simp [tcIndex33, site33]
      have hj : jIndex33 (Block33.dStream, j.val) := by simp [jIndex33, site33]
      have := jReader_at43 s store x ⟨⟨(Block33.dStream, j.val), hr⟩, ht, hj⟩
      simp only [jTape42]
      rw [show jReader42 s store x Block33.dStream j.val =
        jReader42 s store x (⟨⟨(Block33.dStream, j.val), hr⟩, ht, hj⟩ : JIndex33 (guarded33 s store)).val.val.1
          (⟨⟨(Block33.dStream, j.val), hr⟩, ht, hj⟩ : JIndex33 (guarded33 s store)).val.val.2 from rfl, this]
      show u.2 ⟨j.val % 8192, Nat.mod_lt _ (by norm_num)⟩ = u.2 j
      exact congrArg u.2 (Fin.ext (Nat.mod_eq_of_lt j.isLt))

/-- joint42 is balanced on the J slice carrier as soon as the two cover facts hold. -/
theorem joint42_balanced43 {F E : Type} [Field F] [Field E] [Fintype F]
    (g : Public F E (SemanticChallenges22 F) 10 64 22) (base : Subfield F)
    (words : CanonicalWords18 base)
    (layout : TraceLayoutObligation23 pivot g (TraceModelP.elig pivot g) (TraceModelP.depR pivot g))
    (tower : TowerBasis base)
    (hL : CoverLower43 s store) (hU : CoverUpper43 s store) :
    ∀ p q, Nat.card {x // joint42 pivot g base words layout tower s store x = some p} =
      Nat.card {x // joint42 pivot g base words layout tower s store x = some q} := by
  have e : ∀ p, Nat.card {x // joint42 pivot g base words layout tower s store x = some p} =
      Nat.card {u // jointOf23 pivot g base (TraceModelP.elig pivot g) (TraceModelP.depR pivot g) layout words tower 0 0 42750 8192 u = some p} := by
    intro p
    exact Nat.card_congr ((Equiv.ofBijective (jTape42 s store) (jTape_bijective43 s store hL hU)).subtypeEquiv
      (fun x => Iff.rfl))
  intro p q
  rw [e p, e q]
  exact jointBalanced23 pivot g base (TraceModelP.elig pivot g) (TraceModelP.depR pivot g) layout words tower 0 0 42750 8192
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) p q

end Cover43

#print axioms issued_reads_tc43
#print axioms coverage43
#print axioms off_stop43
#print axioms call_coupling43
#print axioms call_near_public43
#print axioms staged_off_stop43
#print axioms call_near_inst43

#print axioms material_joint_none43
#print axioms joint_none_iff43
#print axioms prelude_rejected43
#print axioms attempt_rejected43
#print axioms accepted_not_prelude43
#print axioms exhausted_joint43
#print axioms exhausted_match43
#print axioms env_exit43
#print axioms env_exit_match43
#print axioms terminal_gate43
#print axioms alloc_gate43
#print axioms reach_match43
#print axioms staged_match43
#print axioms call_exists43
#print axioms exists_receipt43
#print axioms call_congr_reach43
#print axioms call_match43
#print axioms call_match_offBad43
#print axioms approx_model43
#print axioms jTape_bijective43
#print axioms joint42_balanced43

end PTOP.ComposeInstance43P
end
