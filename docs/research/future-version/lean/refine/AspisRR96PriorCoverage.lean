import AspisRR96Selector
import AspisRR96CandidatePositions

/-! Prior-cut coverage for the exact input-selected instance. The root-bearing
cut antecedent is explicit; existence of such a paid cut is a separate join. -/
set_option autoImplicit false
noncomputable section
namespace AspisRR.Round96
open FS FS2 AspisV8PairedCommitment AspisR1
open AspisV8R19.DuplexFrames AspisV8R19.SourceDuplexStep
open AspisV8R19.MemoizedProgramLaw AspisV8R19.OracleProgramOps
open AspisRR.Repaired AspisRR.Operational
open PVSim.Round23 PVSim.Round23.Provenance
open AspisRR.VisitTrace
open OraclePortStoredExperimentC4 OraclePortCompactDraft OraclePortSelectedDraft
open OraclePortAllSelectedRecoveryC6 OraclePortBatchDraft
attribute [local instance] Classical.propDecidable

theorem ownerAt_calls (before : List (Invocation SRun)) (root : State) (s : Selection)
    (owner : OwnerAt (before.map Round57.invocationData) root s) :
    ∃ v, before[s.1]? = some v ∧
      root ∈ (Round47.drawn v.publicInput v.history v.call).roots ∧
      Round56.Instance v s.2.1 s.2.2 root := by
  obtain ⟨x,h,call,hit,drawn,inst⟩ := owner
  rw [List.getElem?_map] at hit
  cases hv : before[s.1]? with
  | none => simp [hv] at hit
  | some v =>
    have eq : Round57.invocationData v = (x,h,call) := by simpa [hv] using hit
    have ex : v.publicInput = x := congrArg Prod.fst eq
    have eh : v.history = h := congrArg (fun w : Public × History × JointCall SRun => w.2.1) eq
    have ec : v.call = call := congrArg (fun w : Public × History × JointCall SRun => w.2.2) eq
    exact ⟨v,rfl,by simpa [ex,eh,ec] using drawn,by simpa [Round56.Instance,ec] using inst⟩

/-- The wallet clause gives uniqueness of the selected call OCCURRENCE,
including repeated identical invocation records. It does not infer instance
uniqueness from equality of roots. -/
theorem selected_call_unique (before after : List (Invocation SRun))
    (fresh : Round95.InstancePerCall (before ++ after)) (root : State) (s : Selection)
    (owner : OwnerAt (before.map Round57.invocationData) root s) :
    ∀ j w, (before ++ after)[j]? = some w →
      Round95.Carries w.call.privateRun s.2.1 → j = s.1 := by
  obtain ⟨v,hit,drawn,inst⟩ := ownerAt_calls before root s owner
  have bound := (List.getElem?_eq_some_iff.mp hit).1
  have whole : (before ++ after)[s.1]? = some v := by
    simpa [List.getElem?_append,bound] using hit
  intro j w read carries
  by_contra ne
  exact Round95.same_instance_vacuous _ fresh s.1 j v w _ _ whole read
    (instance_carries v _ _ root inst) carries (Ne.symm ne) rfl

/-- Exact selected-instance inventory equality, all 22 Available' clauses,
and the raw kernel-facing statement. No prior coverage is a hypothesis. -/
theorem selected_prior (H : Bytes → State) (iv : State) (n c Q : Nat)
    (sample : Nat → Fin n → Program Bytes State Public)
    (runs : Public → History → Law SRun)
    (code : Fin n → Public → History → Program Bytes State (JointCall SRun))
    (provider : ChronologicalProviderFixed n c code)
    (law : ConditionalTableLawFixed (Round47.simulator runs) n code)
    (nc pc : Nat → Fin n) (adv : Adversary) (D : LiteralByteProtocol.Decoder)
    (coins : HonestIdeal.Coins) :
    let G := VisitTrace.game sample code nc pc adv 0 [] [] 0 ⟨emptyTable,[],[]⟩
    let T := VisitTrace.experiment D AspisR33.dV_aspisR33 G
    let z := VisitTrace.run H T
    Round95.HonestRunsClassified code z.2.2.2 →
    (∀ K, firstReads emptyTable (eval K (VisitTrace.erase T)).1 ≤ Q) →
    RootSplit.ReusedAccept (Round47.own T) (eval H (VisitTrace.erase T)) coins →
    ¬ Round64.MissingLabelSHA2 D z → ¬ Round56.Collision iv Q z →
    ¬ Round67.DuplicateHonestLeaf z →
    ∀ (p : Parsed) (q : Fin 22 → Fin 262144) (kind k : Nat) (v : Invocation SRun),
      Round56.Candidate D z p q kind k v →
    ∀ f ∈ Round72.cuts H T [] [], ∀ s : Selection,
      selectOwner (f.beforeCalls.map Round57.invocationData) (committedRoot p kind) = some s →
      Round69.openedPositions f.beforeCalls f.beforeCalls.length s.2.1 =
        Round69.openedPositions z.2.2.2 z.2.2.2.length s.2.1 ∧
      (∀ pos : Fin 22, Round69.Available' f.beforeCalls f.beforeCalls.length s.2.1
        (index q kind pos.val)) ∧
      Round70.choice q ∈ AspisRR.RootCoverage.choices 22 ∧
        Round70.choice q ⊆ Round73.opened f (s.2.1,kind) := by
  intro G T z honest budget accepted noMissing noCollision noDuplicate
    p q kind k v candidate f cut s selected
  have owner := selectOwner_spec _ _ s selected
  obtain ⟨w,hit,drawn,inst⟩ := ownerAt_calls _ _ s owner
  obtain ⟨after,split⟩ := (Round72.cut_prefix H T [] [] f cut).2
  have whole : z.2.2.2 = f.beforeCalls ++ after := by simpa using split
  have bound := (List.getElem?_eq_some_iff.mp hit).1
  have atWhole : z.2.2.2[s.1]? = some w := by
    rw [whole]; simpa [List.getElem?_append,bound] using hit
  have chosenCandidate : Round56.Candidate D z p q kind s.1 w :=
    ⟨candidate.1,candidate.2.1,candidate.2.2.1,atWhole,drawn⟩
  have terminal := candidate_positions H iv n c Q sample runs code honest.1 provider law nc pc adv D coins
    budget accepted noMissing noCollision noDuplicate p q kind s.1 w chosenCandidate s.2.1 s.2.2 inst
  have structuredVisits : Round69.StructuredVisits H T := by
    apply Round69.structured_seq H _ _ (Round69.structured_game H sample code honest.1.1.1.2
      nc pc adv 0 [] [] 0 ⟨emptyTable,[],[]⟩ (by intro a w h; cases h))
    apply Round69.structured_lift; trivial
  have structured : ∀ a ∈ z.2.2.2, Round68.RunSavesStructured a.call.privateRun :=
    fun a mem => Round69.structured_member H T structuredVisits a mem
  have equal := inventory_eq f.beforeCalls after (by rw [← whole]; exact honest.2)
    (by rw [← whole]; exact structured) s.1 w s.2.1 hit (instance_carries w _ _ _ inst)
  rw [← whole] at equal
  have prior : ∀ pos : Fin 22, Round69.Available' f.beforeCalls f.beforeCalls.length s.2.1
      (index q kind pos.val) := by
    intro pos
    rw [Round69.available_exact,equal]
    exact (Round69.available_exact _ _ _ _).mp (terminal pos)
  refine ⟨equal,prior,(Round70.candidate_transport D z p q kind k v s.2.1 candidate).1,?_⟩
  change Round70.choice q ⊆ Round70.pullback kind _
  rw [Round70.subset_exact]
  intro pos
  exact (Round69.available_exact _ _ _ _).mp (prior pos)

#print axioms ownerAt_calls
#print axioms selected_call_unique
#print axioms selected_prior
end AspisRR.Round96
end
