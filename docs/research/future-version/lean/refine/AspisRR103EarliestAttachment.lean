import AspisRR103CandidateDecoder
import AspisRR103SimulatorExclusion
import AspisRR100EarliestAudit

/-! Obligation 8 at the conditional authored operational-model boundary.
The paid family includes adversary and sampler occurrences and one final slot.
The final branch uses the actual first-definition verifier cut's prior log;
its completed-call inventory is exactly the final-submission inventory. -/
set_option autoImplicit false
noncomputable section
namespace AspisRR.Round103
open Round98
open FS FS2 AspisV8PairedCommitment AspisR1
open AspisV8R19.DuplexFrames AspisV8R19.SourceDuplexStep
open AspisV8R19.MemoizedProgramLaw AspisV8R19.OracleProgramOps
open AspisRR.Repaired AspisRR.Operational AspisRR.VisitTrace
open PVSim.Round23 PVSim.Round23.Provenance
open OraclePortStoredExperimentC4 OraclePortCompactDraft OraclePortSelectedDraft OraclePortBatchDraft
attribute [local instance] Classical.propDecidable

/-- EVERY accepted reused candidate, SAME p/q/kind/owner and actual first
Q22 definition. Selection and prior coverage are outputs, including the fresh
verifier/final-submission branch. The earliest of all eight first definitions is used. No probability law is asserted. -/
theorem earliest_attachment (H : Bytes → State) (x0 : Public) (iv : State)
    (n c Q Q_H Q_S : Nat)
    (sample : Nat → Fin n → Program Bytes State Public)
    (runs : Public → History → Law SRun)
    (code : Fin n → Public → History → Program Bytes State (JointCall SRun))
    (provider : ChronologicalProviderFixed n c code)
    (law : ConditionalTableLawFixed (Round47.simulator runs) n code)
    (sourceBudget : Round71.SourceOpeningBudget code)
    (nc pc : Nat → Fin n) (adv : Adversary) (D : LiteralByteProtocol.Decoder)
    (coins : HonestIdeal.Coins) :
    let G := VisitTrace.game sample code nc pc adv 0 [] [] 0 ⟨emptyTable,[],[]⟩
    let T := VisitTrace.experiment D AspisR33.dV_aspisR33 G
    let z := run H T
    Round95.HonestRunsClassified code z.2.2.2 →
    (∀ K, firstReads emptyTable (eval K (erase T)).1 ≤ Q) →
    RootSplit.ReusedAccept (Round47.own T) (eval H (erase T)) coins →
    ¬ Round64.MissingLabelSHA2 D z → ¬ Round56.Collision iv Q z →
    ¬ Round67.DuplicateHonestLeaf z → ¬ Round80.Outside2 D z → ¬ Round56.Reuse D z →
    (eval H (erase T)).2.1.hashCalls ≤ Q_H → Round75.samplerReads H T = Q_S →
    ∀ (p : Parsed) (q : Fin 22 → Fin 262144) (kind k : Nat) (v : Invocation SRun),
      Round56.Candidate D z p q kind k v →
      ∃ (d : Fin 8) (i j : Nat) (f : Round72.QueryCut) (s : Round96.Selection),
        (Round72.cuts H T [] [])[j]? = some f ∧
        f.address = Round77.actualQueryInput D (Round56.oracle z) z.2.1.1.forgery d.val ∧
        f.beforeLog.length = j ∧
        (∀ block : Fin 8, ∀ b, b < j → ∀ value,
          z.1[b]? ≠ some (Round77.actualQueryInput D (Round56.oracle z) z.2.1.1.forgery block.val,value)) ∧
        decodeRootAt f.beforeLog f.address d.val kind = some (committedRoot p kind) ∧
        i ∈ Round75.family H T ∧ (Round75.family H T).card ≤ Q_H + Q_S + 1 ∧
        ((Round75.paid H T)[i]? = some f ∨
          (i = (Round75.paid H T).length ∧ f.origin = .verifier ∧ f.beforeCalls = z.2.2.2)) ∧
        Round96.selectOwner (f.beforeCalls.map Round57.invocationData) (committedRoot p kind) = some s ∧
        (∃ w, f.beforeCalls[s.1]? = some w ∧
          Round56.Instance w s.2.1 s.2.2 (committedRoot p kind)) ∧
        Round69.openedPositions f.beforeCalls f.beforeCalls.length s.2.1 =
          Round69.openedPositions z.2.2.2 z.2.2.2.length s.2.1 ∧
        (∀ pos : Fin 22, Round69.Available' f.beforeCalls f.beforeCalls.length s.2.1
          (index q kind pos.val)) ∧
        Round96.rawChoice q ∈ AspisRR.RootCoverage.choices 22 ∧
        Round96.rawChoice q ⊆ Round73.opened f (s.2.1,kind) ∧
        (Round73.opened f (s.2.1,kind)).card ≤
          264 * Round71.k f.beforeCalls f.beforeCalls.length s.2.1 := by
  intro G T z honest budget accepted noMissing noCollision noDuplicate noOutside noReuse
    hashBudget samplerTotal p q kind k v candidate
  obtain ⟨d,minimal⟩ := Round100.earliest_index (fun block : Fin 8 =>
    FS2.Duplex.firstIdx (Round77.actualQueryInput D (Round56.oracle z) z.2.1.1.forgery block.val) z.1)
  obtain ⟨j,f,atCut,address,len,firstEq,fresh,decoded,frame,frameRead,frameParsed,frameBefore⟩ :=
    candidate_first_decoder_at H G D iv Q d.val d.isLt p q kind k v accepted.1 candidate
      (by rw [congrArg Prod.fst (run_projection H T)]; exact budget H) noCollision
  have cut := List.mem_of_getElem? atCut
  have noSim := simulator_exclusion_at H iv n c Q sample code provider honest.1.1 nc pc adv D coins
    budget accepted noCollision d.val d.isLt f cut address
  let cont : Outcome → Trace SRun (Outcome × Bool) := fun o => seq
    (VisitTrace.lift .verifier (AspisR33.HitMass.verifier D AspisR33.dV_aspisR33 o.forgery))
    (fun ok => .done (o,ok))
  let tail := (run H (cont (run H G).2.1)).1
  have cutsEq : Round72.cuts H T [] [] =
      (Round72.cuts H G [] []).map (Round97.extendCut tail) ++
      Round72.cuts H (cont (run H G).2.1) (run H G).1
        ((run H G).2.2.2.map (Round97.extendCall tail)) := by
    change Round72.cuts H (seq G cont) [] [] = _
    simpa only [List.map_nil,List.nil_append] using Round97.cuts_seq H G cont [] []
  have attached : ∃ i,
      i ∈ Round75.family H T ∧
      ((Round75.paid H T)[i]? = some f ∨
        (i = (Round75.paid H T).length ∧ f.origin = .verifier ∧ f.beforeCalls = z.2.2.2)) ∧
      ∃ w ∈ f.beforeCalls, committedRoot p kind ∈ (Round47.drawn w.publicInput w.history w.call).roots := by
    rw [cutsEq] at cut
    rcases List.mem_append.mp cut with gameCut | finalCut
    · obtain ⟨g,gCut,eq⟩ := List.mem_map.mp gameCut
      have noVerifier := cut_noVerifier H G (noVerifier_game H sample code nc pc adv 0 [] [] 0
        ⟨emptyTable,[],[]⟩) [] [] g gCut
      have nonHonest : Round80.NonHonest g.origin := by
        cases ho : g.origin with
        | adversary => exact Or.inl rfl
        | sampler => exact Or.inr rfl
        | simulator => exact False.elim (noSim (by rw [← eq]; exact ho))
        | verifier => exact False.elim (noVerifier ho)
      have matched : ∃ w ∈ g.beforeCalls,
          committedRoot p kind ∈ (Round47.drawn w.publicInput w.history w.call).roots := by
        by_contra absent
        have unmatched : ∀ w ∈ g.beforeCalls,
            committedRoot p kind ∉ (Round47.drawn w.publicInput w.history w.call).roots := by
          intro w mem root
          exact absent ⟨w,mem,root⟩
        have target : ∃ a : Bytes, FS2.Duplex.Read z.1 a ∧
            (∃ t : Fin 5, BinRawByteCollisionTargets.pred t a = some (committedRoot p kind)) ∧
            FS2.Duplex.firstIdx a z.1 < FS2.Duplex.firstIdx g.address z.1 :=
          ⟨frame,frameRead,inputRoot_target _ _ _ frameParsed,by simpa only [← eq,Round97.extendCut] using frameBefore⟩
        rcases unmatched_before_query H x0 iv n c Q sample runs code provider law nc pc adv D coins
          honest budget accepted p q kind k v candidate g gCut nonHonest target unmatched with
          ⟨id,t,pos,inst,pb,outside | reuse⟩ | duplicate | collision
        · exact noOutside ⟨p,q,kind,k,v,id,t,candidate,inst,pos,pb,outside⟩
        · exact noReuse ⟨p,q,kind,k,v,id,t,candidate,inst,pos,pb,reuse⟩
        · exact noDuplicate duplicate
        · exact noCollision collision
      have matchedF : ∃ w ∈ f.beforeCalls,
          committedRoot p kind ∈ (Round47.drawn w.publicInput w.history w.call).roots := by
        rw [← eq]
        exact (Round97.publication_extend g tail _).mpr matched
      have paidMem : f ∈ Round75.paid H T := by
        apply List.mem_filter.mpr
        refine ⟨List.mem_of_getElem? atCut,?_⟩
        change decide (f.origin = .adversary ∨ f.origin = .sampler) = true
        rw [decide_eq_true_eq,← eq]
        exact nonHonest
      obtain ⟨i,paid⟩ := List.mem_iff_getElem?.mp paidMem
      have bound := (List.getElem?_eq_some_iff.mp paid).1
      exact ⟨i,Finset.mem_range.mpr (by omega),Or.inl paid,matchedF⟩
    · have final := verifier_cut_calls H _ (fun ok => ((run H G).2.1,ok)) _ _ f finalCut
      have allCalls : f.beforeCalls = z.2.2.2 := by
        rw [final.2]
        have eq := Round97.run_seq H G cont
        have tailEmpty : (run H (cont (run H G).2.1)).2.2.2 = [] := verifier_tail_calls H .verifier _ _
        have callsEq := congrArg (fun r => r.2.2.2) eq
        simp only [tailEmpty,List.append_nil] at callsEq
        exact callsEq.symm
      refine ⟨(Round75.paid H T).length,Finset.mem_range.mpr (by omega),
        Or.inr ⟨rfl,final.1,allCalls⟩,v,?_,candidate.2.2.2.2⟩
      rw [allCalls]
      exact List.mem_of_getElem? candidate.2.2.2.1
  obtain ⟨i,family,slot,matched⟩ := attached
  obtain ⟨s,selected,owner⟩ := published_owner H x0 iv n c Q sample runs code honest.1 provider law nc pc adv D coins
    budget accepted noCollision p q kind k v candidate f (List.mem_of_getElem? atCut) matched
  have prior := Round96.selected_prior H iv n c Q sample runs code provider law nc pc adv D coins
    honest budget accepted noMissing noCollision noDuplicate p q kind k v candidate f
    (List.mem_of_getElem? atCut) s selected
  have allFresh : ∀ block : Fin 8, ∀ b, b < j → ∀ value,
      z.1[b]? ≠ some (Round77.actualQueryInput D (Round56.oracle z) z.2.1.1.forgery block.val,value) := by
    intro block b earlier value hit
    exact Round95.firstIdx_fresh z.1 _ b
      (by rw [firstEq] at earlier; exact lt_of_lt_of_le earlier (minimal block)) _ hit rfl
  obtain ⟨w,whit,_,winst⟩ := Round96.ownerAt_calls _ _ s owner
  refine ⟨d,i,j,f,s,atCut,address,len,allFresh,decoded,family,
    Round75.experiment_count H sample code nc pc adv Q_H Q_S D AspisR33.dV_aspisR33 hashBudget samplerTotal,
    slot,selected,⟨w,whit,winst⟩,prior.1,prior.2.1,prior.2.2.1,prior.2.2.2,
    Round73.opened_cap H T j f atCut
      (Round71.operational_budgets H sample code sourceBudget nc pc adv D) (s.2.1,kind)⟩

#print axioms earliest_attachment
end AspisRR.Round103
end
