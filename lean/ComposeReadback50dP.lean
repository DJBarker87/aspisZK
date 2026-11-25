import ComposeReadback50cP
/- Pass 36 pivot port of lean/ComposeReadback50d.lean (sha256 5d472b89a958facf): module/namespace suffix P, specification pivot twins, explicit pivot parameter. Edits against the old file are listed in COMPOSE-RESULT, thirty-sixth pass. -/

/-! Thirty-fourth pass (ComposeReadback50dP).  NEW file; imports ComposeReadback50cP only; no existing file edited.
(5) stagedInst50 pivot: the staged instance with publish50 in place of publish42; the exit matches (no PubDet premise).
-/
noncomputable section
open Classical
open scoped BigOperators
namespace PTOP.ComposeReadback50P
variable (pivot : Fin 10 → Bool)
open PTOP.ComposeSeparation36sP PTOP.ComposeFactor37P PTOP.ComposeFactor38P PTOP.ComposeFactor39P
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
attribute [local irreducible] PVSim.Causal.preludeCode PVSim.Causal.treeCode PVSim.Causal.semanticCode
local infix:25 " ≃ₑ " => _root_.Equiv



section Congr50

theorem afterSample_dich50 {PC C Pi : Type} (e : Environment32 PC) (g : Gates32 C) (pc : PC) (c : C)
    (a : ArithmeticSite32 → Option ArithmeticCut32) (f f' : Outcome31 Pi) :
    afterSample32 e g pc c a f = f ∨ afterSample32 e g pc c a f = afterSample32 e g pc c a f' := by
  unfold afterSample32 atCut32
  generalize a .semantic = o1
  generalize a .boundaries = o2
  generalize a .terminal = o3
  generalize a .weights = o4
  generalize a .evaluation = o5
  cases o1 <;> cases o2 <;> cases o3 <;> cases o4 <;> cases o5 <;> simp only [Option.elim] <;> (try split_ifs) <;>
    first | exact Or.inl rfl | exact Or.inr rfl | exact Or.inr trivial | simp

end Congr50

#print axioms afterSample_dich50

section StagedCongr50
variable {F E A B Ch C TC J TR Pi PC : Type}
  [Field F] [Field E] [AddCommGroup A] [AddCommGroup B]
  [Fintype F] [Fintype A] [Fintype B] [Fintype C]
  [Fintype TC] [Fintype J] [Fintype TR] [Fintype Pi]
  [Nonempty TC] [Nonempty J] [Nonempty TR] {n m nq : Nat} (pivot : Fin n → Bool)
  (base : Subfield F) (aSource : A →+ Columns F n) (bSource : B →+ Columns F n)
  (terminal : (Fin 3 → Fin 17 → F) → List F → Ch → F)
  (bTyped : ∀ b, bSource b ∈ typedColumns base)
  (issued : C → Public F E Ch n m nq) (cOf : TC → C)
  (joint : J → Option (A × B))
  (publish publish' : C × (URecord F nq × V F E n m nq) → TR → Pi)

/-- The staged attempt does not consult the publication map unless it ends in a publication: if the outcome with
`publish` is not of the form `.inr (some _)`, it is unchanged under any other publication map. -/
theorem staged_congr50 (e : Environment32 PC) (g : Gates32 C) (pc : PC)
    (arith : Columns F n → C → (J × TR) → ArithmeticSite32 → Option ArithmeticCut32)
    (W : C → Columns F n) (hW : ∀ c, W c ∈ typedColumns base) (t : JointTape22 TC J TR)
    (h : ∀ z, stagedAttempt32 pivot base aSource bSource terminal bTyped issued cOf joint publish e g pc arith W hW t ≠
      .inr (some z)) :
    stagedAttempt32 pivot base aSource bSource terminal bTyped issued cOf joint publish e g pc arith W hW t =
      stagedAttempt32 pivot base aSource bSource terminal bTyped issued cOf joint publish' e g pc arith W hW t := by
  unfold stagedAttempt32 at h ⊢
  cases he : e.prelude pc with
  | some tag => simp only [he, Option.elim_some]
  | none =>
    simp only [he, Option.elim_none] at h ⊢
    cases hj : joint t.2.1 with
    | none => simp only [hj, Option.elim_none]
    | some p =>
      simp only [hj, Option.elim_some] at h ⊢
      cases ho : obs20 pivot base aSource bSource terminal bTyped issued W hW (cOf t.1) p.1 p.2 with
      | none => simp only [ho, Option.elim_none]
      | some y =>
        simp only [ho, Option.elim_some] at h ⊢
        rcases afterSample_dich50 e g pc (cOf t.1) (arith (W (cOf t.1)) (cOf t.1) t.2)
          (.inr (some (publish y t.2.2))) (.inr (some (publish' y t.2.2))) with hid | hconst
        · exact absurd hid (h _)
        · exact hconst

end StagedCongr50

#print axioms staged_congr50

section Staged50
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

/-- THE INSTANCE with publish50 (no determinacy premise): stagedAttempt32 for honestCallGuarded21, attempt k. -/
def stagedInst50 (k : Nat) :
    JointTape22 (TCs42 s store) (JIndex33 (guarded33 s store) → State) (TRIndex33 (guarded33 s store) → State) →
      Outcome31 Pi :=
  stagedAttempt32 pivot base (ConcreteSources.aSource base 10)
    (ConcreteSources2Pivot.bSource2 pivot g base (TraceModelP.elig pivot g) (TraceModelP.depR pivot g)) terminal
    (ConcreteSources2Pivot.bTyped pivot g base (TraceModelP.elig pivot g) (TraceModelP.depR pivot g))
    (issued42 g rep ext queryPoint foldPoint s store) id
    (joint42 pivot g base words layout tower s store)
    (publish50 g rep ext s store publish0)
    (env42 s store sigma k) (gates42 s store) ()
    (arith42 s store sigma k) (W42 pivot g rep ext pre index variant queryPoint foldPoint s store)
    (hW42 pivot g base rep ext pre index variant queryPoint foldPoint s store hpre)


/-- Off a publishing exit the two instances agree. -/
theorem inst_congr50 (k : Nat) (x : JointTape22 (TCs42 s store) (JIndex33 (guarded33 s store) → State)
      (TRIndex33 (guarded33 s store) → State))
    (h : ∀ z, stagedInst42 pivot g base words rep ext layout tower pre index variant terminal queryPoint foldPoint hpre
      s store sigma publish0 dflt k x ≠ .inr (some z)) :
    stagedInst42 pivot g base words rep ext layout tower pre index variant terminal queryPoint foldPoint hpre
      s store sigma publish0 dflt k x =
    stagedInst50 pivot g base words rep ext layout tower pre index variant terminal queryPoint foldPoint hpre
      s store sigma publish0 k x := by
  unfold stagedInst42 at h ⊢
  exact staged_congr50 pivot base (ConcreteSources.aSource base 10)
    (ConcreteSources2Pivot.bSource2 pivot g base (TraceModelP.elig pivot g) (TraceModelP.depR pivot g)) terminal
    (ConcreteSources2Pivot.bTyped pivot g base (TraceModelP.elig pivot g) (TraceModelP.depR pivot g))
    (issued42 g rep ext queryPoint foldPoint s store) id (joint42 pivot g base words layout tower s store)
    (publish42 g base words rep ext s store sigma publish0 dflt) (publish50 g rep ext s store publish0)
    (env42 s store sigma k) (gates42 s store) ()
    (arith42 s store sigma k) (W42 pivot g rep ext pre index variant queryPoint foldPoint s store)
    (hW42 pivot g base rep ext pre index variant queryPoint foldPoint s store hpre) x h

end Staged50

set_option maxRecDepth 16384 in
/-- (2, post-scanner exits) On every receipt of the global role run that exits after the query scanner
(publication, or a traceGuard / guard4 / publicCheck refusal), the independent-attempt model equals the INSTANCE
of stagedAttempt32 pivot on that attempt's slice.  Added premises: none (PubDet42 is not used: the publication is read back, publish50_eq pivot); the retained native_instance27 pivot premises. -/
theorem post_match50 {F E : Type} [Field F] [Field E] [Fintype F]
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
    {Pi : Type} [Fintype Pi] (publish0 : PVSim.Causal.Publication → Pi)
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
      stagedInst50 pivot g base words rep ext layout tower pre index variant terminal queryPoint foldPoint hpre
        s store sigma publish0 r.index (t ⟨r.index,hk⟩) := by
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
  unfold stagedInst50 stagedAttempt32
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
    have hpe := publish50_eq pivot s store sigma g base words rep ext layout tower pre index variant terminal
      allocateWeights allocateEvaluation data publicInput history domain queryPoint foldPoint earlyGuard traceGuard
      guard4 installed publish0 t G r pub member hout terminalShape w26 addLaw hpre (geometry pub hout)
      (chart pub hout) baseLimb
    rw [hm, heq] at hpe
    exact congrArg (fun z => Sum.inr (some z)) hpe.symm


set_option maxRecDepth 16384 in
/-- (6, exits other than the post-scanner exits) attemptF38 = stagedInst42 on the attempt slice of every receipt whose
exit is not a publication or a trace guard / guard4 / publicCheck refusal: the body of staged_match43 pivot with the post
cases excluded. -/
theorem nonpost_match50 {F E : Type} [Field F] [Field E] [Fintype F]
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
    (t : Fin 8 → Slice38 s store) (G : Glob38 s store sigma (rhoT38 s store t))
    (r : AttemptReceipt21) (member : r ∈ G.g.out.attempts) (hp : ¬ PostOut41 r.result.outcome)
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
    | traceGuard => exact absurd (by rw [hout]; trivial) hp
    | guard4 => exact absurd (by rw [hout]; trivial) hp
    | publicCheck => exact absurd (by rw [hout]; trivial) hp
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
  | published pub => exact absurd (by rw [hout]; trivial) hp


#print axioms inst_congr50
#print axioms post_match50
#print axioms nonpost_match50

section StagedMatch50
open ComposeArithmetic24P ComposeArithmetic25P ComposeArithmetic27P

set_option maxRecDepth 16384 in
/-- (5) attemptF38 = stagedInst50 on the attempt slice of EVERY receipt of the collision-free global role run, whatever
its exit.  Premises: those of staged_match43 pivot MINUS PubDet42 (the publication exit is closed by publish50_eq pivot). -/
theorem staged_match50 {F E : Type} [Field F] [Field E] [Fintype F]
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
    {Pi : Type} [Fintype Pi] (publish0 : PVSim.Causal.Publication → Pi)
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
      stagedInst50 pivot g base words rep ext layout tower pre index variant terminal queryPoint foldPoint hpre
        s store sigma publish0 r.index (t ⟨r.index,hk⟩) := by
  by_cases hp : PostOut41 r.result.outcome
  · exact post_match50 pivot s store sigma g base words rep ext layout tower pre index variant terminal allocateWeights
      allocateEvaluation data publicInput history domain queryPoint foldPoint earlyGuard traceGuard guard4 installed
      publish0 t G r member hp terminalShape w26 addLaw hpre geometry chart baseLimb
  · let dflt : Pi := publish0 (⟨(zero, zero, zero), [], [], []⟩ : PVSim.Causal.Publication)
    obtain ⟨hk, h42⟩ := nonpost_match50 pivot s store sigma g base words rep ext layout tower pre index variant terminal
      allocateWeights allocateEvaluation data publicInput history domain queryPoint foldPoint earlyGuard traceGuard
      guard4 installed publish0 dflt t G r member hp terminalShape w26 addLaw hpre geometry chart baseLimb
    refine ⟨hk, ?_⟩
    obtain ⟨hk', hatt, _⟩ := setup43 g rep ext pre index variant queryPoint foldPoint publish0 t G r member
    have hnp : ∀ z, stagedInst42 pivot g base words rep ext layout tower pre index variant terminal queryPoint foldPoint
        hpre s store sigma publish0 dflt r.index (t ⟨r.index,hk⟩) ≠ .inr (some z) := by
      intro z hz
      rw [← h42, hatt] at hz
      unfold att31 at hz
      cases ho : r.result.outcome with
      | refused why => rw [ho] at hz; simp at hz
      | terminal why => rw [ho] at hz; simp at hz
      | published pub => exact hp (by rw [ho]; trivial)
    rw [h42]
    exact inst_congr50 pivot g base words rep ext layout tower pre index variant terminal queryPoint foldPoint hpre
      s store sigma publish0 dflt r.index _ hnp

end StagedMatch50

#print axioms staged_match50

end PTOP.ComposeReadback50P
end
