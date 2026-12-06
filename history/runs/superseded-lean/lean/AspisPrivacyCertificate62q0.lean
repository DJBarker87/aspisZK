import AspisPrivacyCertificate62n1

noncomputable section
open Classical
namespace PTOP.AspisPrivacyCertificate62
open PTOP.ComposeFactor33P PTOP.ComposeFactor38P PTOP.ComposeMemo29P
open PTOP.AspisPrivacyCertificate50P PTOP.AspisPrivacyCertificate57cP
open PVSim PVSim.Causal PVSim.Prelude
open PrivacyGame PrivacyGame.Chain
open AspisV8R19.DuplexFrames AspisV8R19.SourceDuplexStep
open AspisV8R19.MemoizedProgramLaw AspisV8R19.OracleProgramOps
attribute [local instance] Classical.propDecidable Classical.decEq
set_option autoImplicit false
set_option maxRecDepth 4096

/-- Pure monad associativity on the labelled code carrier. -/
theorem bind_assoc62 {O P R : Type} (p : Code33 O) (f : O → Code33 P) (g : P → Code33 R) :
    bind (bind p f) g = bind p (fun x => bind (f x) g) := by
  induction p with
  | done o => rfl
  | ask ra k ih =>
    simp only [AspisV8R19.OracleProgramOps.bind]
    congr 1
    funext v
    exact ih v

theorem bind_id62 {O : Type} (p : Code33 O) : bind p (fun o => .done o) = p := by
  induction p with
  | done o => rfl
  | ask ra k ih =>
    simp only [AspisV8R19.OracleProgramOps.bind]
    congr 1
    funext v
    exact ih v

theorem outputProgram_done62 {O P : Type} (o : O) (emit : Trace62 × O → P) :
    outputProgram62 (.done o) emit = .done (emit ([],o)) := rfl

theorem outputProgram_ask62 {O P : Type} (ra : Occurrence33 × Bytes) (k : State → Code33 O)
    (emit : Trace62 × O → P) :
    outputProgram62 (.ask ra k) emit = .ask ra (fun v =>
      outputProgram62 (k v) (fun r => emit ((ra,v)::r.1,r.2))) := by
  unfold outputProgram62
  rw [recordRoles62]
  simp only [AspisV8R19.OracleProgramOps.bind]
  congr 1
  funext v
  rw [bind_assoc62]
  rfl

theorem outputProgram_id62 {O : Type} (p : Code33 O) : outputProgram62 p id = recordRoles62 p :=
  bind_id62 _

/-- Exact all-branch address support, even on inconsistent-oracle branches.
No emitted replay pair causes a new ask. -/
theorem addresses_outputProgram62 {O P : Type} : ∀ (n : Nat) (p : Code33 O) (emit : Trace62 × O → P),
    ComposeP.addresses n (erase33 (outputProgram62 p emit)) = ComposeP.addresses n (erase33 p) := by
  intro n p
  induction p generalizing n with
  | done o => intro emit; cases n <;> rfl
  | ask ra k ih =>
    intro emit
    cases n with
    | zero => rfl
    | succ n =>
      rw [outputProgram_ask62]
      simp only [erase33,ComposeP.addresses]
      apply congrArg (insert ra.2)
      apply Finset.biUnion_congr rfl
      intro v _
      exact ih v n _

theorem addresses_recordRoles62 {O : Type} (n : Nat) (p : Code33 O) :
    ComposeP.addresses n (erase33 (recordRoles62 p)) = ComposeP.addresses n (erase33 p) := by
  rw [← outputProgram_id62 p]
  exact addresses_outputProgram62 n p id

/-- Equivalent tree construction with the internal record retained only until
the output selection. This theorem is symbolic in the slot bound. -/
theorem tree_bind_pure62 {A O P Z : Type} (encode : Bytes → A) (observe : P → Z) (cut : Z)
    (emit : O → P) : ∀ (n : Nat) (p : Program Bytes State O),
    observationTree29 encode observe cut n (bind p (fun o => .done (emit o))) =
      observationTree29 encode (fun o => observe (emit o)) cut n p := by
  intro n
  induction n with
  | zero => intro p; cases p <;> rfl
  | succ n ih =>
    intro p
    cases p with
    | done o =>
      change Tree.skip _ = Tree.skip _
      exact congrArg Tree.skip (ih (.done o))
    | ask a k =>
      change Tree.ask _ _ _ = Tree.ask _ _ _
      congr 1
      funext v
      exact ih (k v)

/-- The extended game can be read as an observation of the same recorded call. -/
theorem gameTree_record62 {C D Pi : Type} (s0 : CallInputs21 C D) (store : Store)
    (publish0 : Publication → Pi) (c : PC50) :
    gameTree62 s0 store publish0 c = observationTree29 (enc57 s0 store)
      (emit62 (withCoins50 s0 c) publish0) (.inr none) 28427056
      (erase33 (recordRoles62 (guarded33 (withCoins50 s0 c) store))) := by
  unfold gameTree62 extendedCode62 outputProgram62
  rw [erase_bind33]
  exact tree_bind_pure62 _ id _ (emit62 (withCoins50 s0 c) publish0) _ _

/-- ADDED named premise `run_added` is the original position execution. -/
theorem pos_recordRoles62 {Addr O : Type} [Fintype Addr] (S : Finset Addr) (ad : Bytes → Addr)
    (sigma : ↥S → State) (n : Nat) (p : Code33 O) (c : Cache Addr State)
    (u : Fin n → State) (r : Res38 Addr O) (run_added : posRun38 S ad sigma n p c u = some r) :
    posRun38 S ad sigma n (recordRoles62 p) c u =
      some ⟨(r.evs.map (fun e => (e.ra,e.val)),r.out),r.cache,r.evs⟩ := by
  have h := pos_outputProgram62 S ad sigma n p c u r id run_added
  rw [outputProgram_id62] at h
  exact h

#print axioms addresses_outputProgram62
#print axioms addresses_recordRoles62
#print axioms gameTree_record62
#print axioms pos_recordRoles62
end PTOP.AspisPrivacyCertificate62
