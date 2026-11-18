import AspisRR113ChronologicalEvent

/-! Prefix-only selection with unconditional chosen-chain coverage under the
existing accepted operational-model premises. No probability bound is claimed. -/
set_option autoImplicit false
noncomputable section
namespace AspisRR.Round113
open FS FS2 FS2.Duplex AspisV8PairedCommitment AspisR1
open AspisV8R19.DuplexFrames AspisV8R19.SourceDuplexStep
open AspisV8R19.MemoizedProgramLaw AspisV8R19.OracleProgramOps
open AspisRR.Repaired AspisRR.Operational AspisRR.VisitTrace
open PVSim.Round23 PVSim.Round23.Provenance
open OraclePortStoredExperimentC4 OraclePortCompactDraft OraclePortSelectedDraft OraclePortBatchDraft
open Round77 Round51 Round102 Round110 Round111
attribute [local instance] Classical.propDecidable

/-- Canonical full chain in the replay oracle of the same observation. -/
theorem observed_logged_chain (H : Bytes → State) (G : Trace SRun Outcome)
    (D : LiteralByteProtocol.Decoder) :
    let T := VisitTrace.experiment D AspisR33.dV_aspisR33 G
    let z := run H T
    (eval H (erase T)).2.2 = true →
    ∃ (x : Public) (a : Bytes), Round84.Frame x .opening a ∧
      ChainReceipt a (fun i => chainState (Round56.oracle z) a i.val)
        (fun i => Round56.oracle z (Fixed.challengeInput (chainState (Round56.oracle z) a i.val)))
        (z.1,()) ∧
      ∀ i : Fin 8, actualQueryInput D (Round56.oracle z) z.2.1.1.forgery i.val =
        Fixed.challengeInput (chainState (Round56.oracle z) a i.val) := by
  intro T z accepted
  let J := Round56.oracle z
  have sameRun : run J T = z := Round37.replay_run T H
  have proj := run_projection J T
  rw [sameRun] at proj
  let P := erase G
  let F := forgeryProgram P
  have full : AspisR33.Run.run40 D F J = (z.1,(z.2.1.1.forgery,z.2.1.2)) := by
    rw [AspisRR.Round51.accepted_projection]
    rw [← erase_experiment]
    exact congrArg (fun r => (r.1,(r.2.1.forgery,r.2.2))) proj.symm
  have inputEq : AspisR33.Run.input F J = z.2.1.1.forgery := by
    have out : (eval J P).2 = z.2.1.1 := by
      have h := congrArg (fun r => r.2.1) proj.symm
      simpa only [T,erase_experiment,AspisRR.experiment,eval_bind,eval,P] using h
    simpa only [AspisR33.Run.input,F,forgeryProgram,eval_bind,eval,out]
  have acceptJ : (AspisR33.Run.run40 D F J).2.2 = true := by
    rw [full]
    exact (congrArg (fun r => r.2.2) (run_projection H T)).trans accepted
  obtain ⟨x,a,frame,receipt,addresses⟩ := accepted_logged_chain D F J acceptJ
  exact ⟨x,a,frame,by simpa only [full] using receipt,by simpa only [inputEq] using addresses⟩

/-- Recover the existing ONE final slot's chronological index from the
all-eight earliest witness; this asserts no probability law. -/
theorem earliest_finalIndex (D : LiteralByteProtocol.Decoder) (H : Bytes → State)
    (T : Trace SRun (Outcome × Bool)) (j : Nat) (f : Round72.QueryCut)
    (atCut : (Round72.cuts H T [] [])[j]? = some f) (d : Fin 8)
    (address : f.address = actualQueryInput D (Round56.oracle (run H T)) (run H T).2.1.1.forgery d.val)
    (earliest : ∀ block : Fin 8, ∀ b, b < j → ∀ value,
      (run H T).1[b]? ≠ some (actualQueryInput D (Round56.oracle (run H T))
        (run H T).2.1.1.forgery block.val,value)) : finalIndex D (run H T) = j := by
  have logAt : (run H T).1[j]? = some (f.address,f.answer) := by
    rw [← Round72.cuts_log H T [] [],List.getElem?_map,atCut]
    rfl
  obtain ⟨bound,hit⟩ := List.getElem?_eq_some_iff.mp logAt
  unfold finalIndex
  apply (List.findIdx_eq bound).mpr
  constructor
  · simp only [hit,decide_eq_true_eq]
    exact ⟨d,address⟩
  · intro b before
    simp only [decide_eq_false_iff_not]
    rintro ⟨block,eq⟩
    have atB := List.getElem?_eq_getElem (Nat.lt_trans before bound)
    exact earliest block b before ((run H T).1[b]).2 (by
      rw [atB]
      congr 1
      exact Prod.ext eq rfl)

/-- The accepted reused event off the same five charged events is contained
in the chronological union of E'_j. No candidate or new law is a premise. -/
theorem accepted_E_prime_inclusion (H : Bytes → State) (x0 : Public) (iv : State)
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
    ∃ j, E'_j D iv Q H T j := by
  intro G T z honest budget accepted noMissing noCollision noDuplicate noOutside noReuse
    hashBudget samplerTotal
  obtain ⟨p,q,kind,k,v,candidate⟩ := Round56.accepted_candidate D G H coins accepted
  obtain ⟨d,i,j,f,s,atCut,address,len,allFresh,family,count,slot,slotEq,selected,sameBlock,event,cap⟩ :=
    Round111.earliest_E_i_inclusion H x0 iv n c Q Q_H Q_S sample runs code provider law sourceBudget
      nc pc adv D coins honest budget accepted noMissing noCollision noDuplicate noOutside noReuse
      hashBudget samplerTotal p q kind k v candidate
  obtain ⟨ff,ss,slotEq',choice,eligible,inside⟩ := event
  have feq : ff = f := Option.some.inj (slotEq'.symm.trans slotEq)
  subst ff
  have seq : ss = s := Option.some.inj (choice.symm.trans selected)
  subst ss
  let J := Round56.oracle z
  have sameRun : run J T = z := Round37.replay_run T H
  have proj := run_projection J T
  rw [sameRun] at proj
  have consistent : ∀ av ∈ z.1, av.2 = J av.1 := by
    intro av mem
    apply FS.eval_consistent J (erase T) av
    rw [← congrArg Prod.fst proj]
    exact mem
  have total : firstReads emptyTable z.1 ≤ Q := by
    rw [congrArg Prod.fst (run_projection H T)]
    exact budget H
  obtain ⟨tail,split⟩ := (Round72.cut_prefix H T [] [] f (List.mem_of_getElem? atCut)).1
  have whole : z.1 = f.beforeLog ++ (f.address,f.answer)::tail := by simpa using split
  have sub : ∀ av ∈ f.beforeLog, av ∈ z.1 := by
    intro av mem
    rw [whole]
    exact List.mem_append_left _ mem
  obtain ⟨x,a,frame,receipt,addresses⟩ := observed_logged_chain H G D accepted.1
  have eqs := selectedAbsorb_eq J iv Q z.1 f s sub consistent total noCollision eligible x a frame receipt
    (by rw [sameBlock]; exact address.trans (addresses d))
  have paidFinal : PaidOrFinal D H T j f := by
    rcases slot with paid | ⟨last,origin,inventory⟩
    · left
      have mem := (List.mem_filter.mp (List.mem_of_getElem? paid)).2
      simpa only [Round75.paid,decide_eq_true_eq] using mem
    · exact Or.inr ⟨(earliest_finalIndex D H T j f atCut d address allFresh).symm,origin,inventory⟩
  have fresh : ∀ block : Fin 8, prefixTable f.beforeLog
      (Fixed.challengeInput (chainState J a block.val)) = none := by
    intro block
    apply prefixTable_absent
    intro value mem
    obtain ⟨b,hb,hit⟩ := List.mem_iff_getElem.mp mem
    apply allFresh block b (by omega) value
    rw [addresses block]
    rw [whole,List.getElem?_append_left hb]
    exact List.getElem?_eq_some_iff.mpr ⟨hb,hit⟩
  have raw : RawScannerInside (Round73.opened f (s.owner.2.1,s.kind.val))
      (fun block => J (Fixed.challengeInput (chainState J a block.val))) := by
    apply scanner_raw
    rwa [← eqs.2]
  have recombine : f.beforeLog ++ z.1.drop j = z.1 := by
    rw [whole,← len,List.drop_left]
  refine ⟨j,f,s,atCut,len,selected,eligible,paidFinal,?_⟩
  rw [eqs.1]
  refine ⟨(fun block => chainState J a block.val),
    (fun block => J (Fixed.challengeInput (chainState J a block.val))),?_,fresh,?_,?_,raw⟩
  · change ChainReceipt a (fun block => chainState J a block.val)
      (fun block => J (Fixed.challengeInput (chainState J a block.val)))
      (f.beforeLog ++ z.1.drop j,())
    rw [recombine]
    exact receipt
  · change firstReads emptyTable (f.beforeLog ++ z.1.drop j) ≤ Q
    rw [recombine]
    exact total
  · change ¬ BinCombinedMerkleCollision.Coll iv Q (f.beforeLog ++ z.1.drop j,())
    rw [recombine]
    exact noCollision

#print axioms observed_logged_chain
#print axioms earliest_finalIndex
#print axioms accepted_E_prime_inclusion
end AspisRR.Round113
end
