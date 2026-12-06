import AspisRR96PriorCoverage

/-! Matched branch and paid indexing. This module does not assert existence
of a root-bearing paid cut for every accepted producing chain. -/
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

abbrev rawChoice (q : Fin 22 → Fin 262144) := Round70.choice q

/-- Complete matched branch: literal input parsing plus prior publication
produces the selector, without assuming an instance/completion/coverage.
Publication is a branch condition here, not an obligation-8 assumption. -/
theorem matched_selection (H : Bytes → State) (x0 : Public) (iv : State) (n c Q : Nat)
    (sample : Nat → Fin n → Program Bytes State Public)
    (runs : Public → History → Law SRun)
    (code : Fin n → Public → History → Program Bytes State (JointCall SRun))
    (honest : Round89.HonestRunsClassified code)
    (provider : ChronologicalProviderFixed n c code)
    (law : ConditionalTableLawFixed (Round47.simulator runs) n code)
    (nc pc : Nat → Fin n) (adv : Adversary) (D : LiteralByteProtocol.Decoder)
    (coins : HonestIdeal.Coins) :
    let G := VisitTrace.game sample code nc pc adv 0 [] [] 0 ⟨emptyTable,[],[]⟩
    let T := VisitTrace.experiment D AspisR33.dV_aspisR33 G
    let z := VisitTrace.run H T
    (∀ K, firstReads emptyTable (eval K (VisitTrace.erase T)).1 ≤ Q) →
    RootSplit.ReusedAccept (Round47.own T) (eval H (VisitTrace.erase T)) coins →
    ¬ Round56.Collision iv Q z →
    ∀ (p : Parsed) (q : Fin 22 → Fin 262144) (kind k : Nat) (v : Invocation SRun),
      Round56.Candidate D z p q kind k v →
    ∀ f ∈ Round72.cuts H T [] [],
      inputRoot f.address = some (committedRoot p kind,kind) →
      (∃ w ∈ f.beforeCalls, committedRoot p kind ∈ (Round47.drawn w.publicInput w.history w.call).roots) →
      ∃ s, selectOwner (f.beforeCalls.map Round57.invocationData) (committedRoot p kind) = some s ∧
        selector (f.beforeCalls.map Round57.invocationData) f.address = some (s,kind) ∧
        OwnerAt (f.beforeCalls.map Round57.invocationData) (committedRoot p kind) s := by
  intro G T z budget accepted noCollision p q kind k v candidate f cut parsed matched
  obtain ⟨w,mem,drawn⟩ := matched
  obtain ⟨i,hit⟩ := List.mem_iff_getElem?.mp mem
  obtain ⟨after,split⟩ := (Round72.cut_prefix H T [] [] f cut).2
  have whole : z.2.2.2 = f.beforeCalls ++ after := by simpa using split
  have bound := (List.getElem?_eq_some_iff.mp hit).1
  have read : z.2.2.2[i]? = some w := by
    rw [whole]; simpa [List.getElem?_append,bound] using hit
  have chosen : Round56.Candidate D z p q kind i w :=
    ⟨candidate.1,candidate.2.1,candidate.2.2.1,read,drawn⟩
  obtain ⟨id,t,done,rootEvent,b,marker,rest⟩ :=
    (Round95.candidate_witness_composition H x0 iv n c Q sample runs code honest provider law nc pc adv D coins
      budget accepted p q kind i w chosen).resolve_left noCollision
  have owner : OwnerAt (f.beforeCalls.map Round57.invocationData) (committedRoot p kind) (i,id,t) := by
    refine ⟨w.publicInput,w.history,w.call,?_,drawn,?_⟩
    · simp only [List.getElem?_map,hit,Option.map_some,Round57.invocationData]
    · exact ⟨done,18,rootEvent,marker⟩
  obtain ⟨s,selected,owned⟩ := selectOwner_exists _ _ ⟨(i,id,t),owner⟩
  exact ⟨s,selected,by simp [selector,parsed,selected],owned⟩

/-- Paid occurrence indexing preserves repeated inputs. The extra slot is
retained, and Q_S is the exact sampler read total, as in round75. -/
theorem indexed_selected_coverage (H : Bytes → State) (iv : State) (n c Q Q_H Q_S : Nat)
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
    (eval H (VisitTrace.erase T)).2.1.hashCalls ≤ Q_H → Round75.samplerReads H T = Q_S →
    ∀ (p : Parsed) (q : Fin 22 → Fin 262144) (kind k : Nat) (v : Invocation SRun),
      Round56.Candidate D z p q kind k v →
    ∀ i f, (Round75.paid H T)[i]? = some f → ∀ s : Selection,
      selectOwner (f.beforeCalls.map Round57.invocationData) (committedRoot p kind) = some s →
      i ∈ Round75.family H T ∧ (Round75.family H T).card ≤ Q_H + Q_S + 1 ∧
      (∀ pos : Fin 22, Round69.Available' f.beforeCalls f.beforeCalls.length s.2.1
        (index q kind pos.val)) ∧
      rawChoice q ∈ AspisRR.RootCoverage.choices 22 ∧
        rawChoice q ⊆ Round73.opened f (s.2.1,kind) := by
  intro G T z honest budget accepted noMissing noCollision noDuplicate hashBudget samplerTotal
    p q kind k v candidate i f paid s selected
  have mem := List.mem_of_getElem? paid
  have cut := (List.mem_filter.mp mem).1
  have prior := selected_prior H iv n c Q sample runs code provider law nc pc adv D coins
    honest budget accepted noMissing noCollision noDuplicate p q kind k v candidate f cut s selected
  have bound := (List.getElem?_eq_some_iff.mp paid).1
  exact ⟨Finset.mem_range.mpr (by omega),
    Round75.experiment_count H sample code nc pc adv Q_H Q_S D AspisR33.dV_aspisR33 hashBudget samplerTotal,
    prior.2⟩

#print axioms matched_selection
#print axioms indexed_selected_coverage
end AspisRR.Round96
end
