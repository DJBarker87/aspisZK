import AspisRR97InventoryTransport

/-! Matched/unmatched composition on its exact root-bearing domain.
Existence of a root-bearing cut is not a premise of honest conformance. -/
set_option autoImplicit false
noncomputable section
namespace AspisRR.Round97
open FS FS2 AspisV8PairedCommitment AspisR1
open AspisV8R19.DuplexFrames AspisV8R19.SourceDuplexStep
open AspisV8R19.MemoizedProgramLaw AspisV8R19.OracleProgramOps
open AspisRR.Repaired AspisRR.Operational
open PVSim.Round23 PVSim.Round23.Provenance
open AspisRR.VisitTrace
open OraclePortStoredExperimentC4 OraclePortCompactDraft OraclePortSelectedDraft
open OraclePortAllSelectedRecoveryC6 OraclePortBatchDraft
attribute [local instance] Classical.propDecidable

/-- No successful-selection or prior-publication antecedent: every actual
root-bearing paid game cut is selected off the SAME charged events. The
experiment cut preserves the indexed game prefix up to extended after fields. -/
theorem root_cut_attachment (H : Bytes → State) (x0 : Public) (iv : State)
    (n c Q Q_H Q_S : Nat)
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
    ¬ Round67.DuplicateHonestLeaf z → ¬ Round80.Outside2 D z → ¬ Round56.Reuse D z →
    (eval H (VisitTrace.erase T)).2.1.hashCalls ≤ Q_H → Round75.samplerReads H T = Q_S →
    ∀ (p : Parsed) (q : Fin 22 → Fin 262144) (kind k : Nat) (v : Invocation SRun),
      Round56.Candidate D z p q kind k v →
    ∀ f ∈ Round72.cuts H G [] [], Round80.NonHonest f.origin →
      Round96.inputRoot f.address = some (committedRoot p kind,kind) →
      ∃ (i : Nat) (g : Round72.QueryCut) (s : Round96.Selection),
        (Round75.paid H T)[i]? = some g ∧ i ∈ Round75.family H T ∧
        (Round75.family H T).card ≤ Q_H + Q_S + 1 ∧
        g.address = f.address ∧ g.beforeLog = f.beforeLog ∧
        g.beforeCalls.map Round57.invocationData = f.beforeCalls.map Round57.invocationData ∧
        Round96.selector (g.beforeCalls.map Round57.invocationData) g.address = some (s,kind) ∧
        (∀ pos : Fin 22, Round69.Available' g.beforeCalls g.beforeCalls.length s.2.1
          (index q kind pos.val)) ∧
        Round96.rawChoice q ∈ AspisRR.RootCoverage.choices 22 ∧
        Round96.rawChoice q ⊆ Round73.opened g (s.2.1,kind) ∧
        Round96.rawChoice q ⊆ Round73.opened f (s.2.1,kind) := by
  intro G T z honest budget accepted noMissing noCollision noDuplicate noOutside noReuse
    hashBudget samplerTotal p q kind k v candidate f cut origin parsed
  have matched : ∃ w ∈ f.beforeCalls,
      committedRoot p kind ∈ (Round47.drawn w.publicInput w.history w.call).roots := by
    by_contra absent
    have unmatched : ∀ w ∈ f.beforeCalls,
        committedRoot p kind ∉ (Round47.drawn w.publicInput w.history w.call).roots := by
      intro w mem drawn
      exact absent ⟨w,mem,drawn⟩
    rcases Round95.unmatched_root_events H x0 iv n c Q sample runs code provider law nc pc adv D coins
      honest budget accepted p q kind k v candidate f cut origin
      (Round96.inputRoot_target _ _ _ parsed) unmatched with outside | reuse | duplicate | collision
    · exact noOutside outside
    · exact noReuse reuse
    · exact noDuplicate duplicate
    · exact noCollision collision
  let cont : Outcome → Trace SRun (Outcome × Bool) := fun o => VisitTrace.seq
    (VisitTrace.lift .verifier (AspisR33.HitMass.verifier D AspisR33.dV_aspisR33 o.forgery))
    (fun ok => .done (o,ok))
  let tail := (run H (cont (run H G).2.1)).1
  let g := extendCut tail f
  obtain ⟨j,atCut⟩ := List.mem_iff_getElem?.mp cut
  have atG : (Round72.cuts H T [] [])[j]? = some g := prefix_cut H G cont j f atCut
  have gCut := List.mem_of_getElem? atG
  have gMatched := (publication_extend f tail _).mpr matched
  have gParsed : Round96.inputRoot g.address = some (committedRoot p kind,kind) := parsed
  obtain ⟨s,selected,selector,owner⟩ := Round96.matched_selection H x0 iv n c Q sample runs code
    honest.1 provider law nc pc adv D coins budget accepted noCollision p q kind k v candidate
    g gCut gParsed gMatched
  have paidMem : g ∈ Round75.paid H T := by
    apply List.mem_filter.mpr
    exact ⟨gCut,by simpa only [g,extendCut,decide_eq_true_eq,Round80.NonHonest] using origin⟩
  obtain ⟨i,paid⟩ := List.mem_iff_getElem?.mp paidMem
  obtain ⟨family,count,prior,legal,subset⟩ := Round96.indexed_selected_coverage H iv n c Q Q_H Q_S
    sample runs code provider law nc pc adv D coins honest budget accepted noMissing noCollision noDuplicate
    hashBudget samplerTotal p q kind k v candidate i g paid s selected
  refine ⟨i,g,s,paid,family,count,rfl,rfl,(prefix_data tail f).1,selector,prior,legal,subset,?_⟩
  rw [← opened_extend f tail s.2.1 kind]
  exact subset

#print axioms root_cut_attachment
end AspisRR.Round97
end
