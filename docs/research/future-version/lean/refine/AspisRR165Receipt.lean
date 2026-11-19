import AspisRR113Inclusion
import AspisRR165Scanner

/-! Prefix-only selection with unconditional chosen-chain coverage under the
existing accepted operational-model premises. No probability bound is claimed. -/
set_option autoImplicit false
noncomputable section
namespace AspisRR.Round165.TerminalOnly.Round113
open AspisRR.Round113
open FS FS2 FS2.Duplex AspisV8PairedCommitment AspisR1
open AspisV8R19.DuplexFrames AspisV8R19.SourceDuplexStep
open AspisV8R19.MemoizedProgramLaw AspisV8R19.OracleProgramOps
open AspisRR.Repaired AspisRR.Operational AspisRR.VisitTrace
open PVSim.Round23 PVSim.Round23.Provenance
open OraclePortStoredExperimentC4 OraclePortCompactDraft OraclePortSelectedDraft OraclePortBatchDraft
open Round77 Round51 Round102 Round110 Round111
attribute [local instance] Classical.propDecidable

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
    ¬ Round164.TerminalArm D z → ¬ Round56.Collision iv Q z →
    ¬ Round67.DuplicateHonestLeaf z → ¬ Round80.Outside2 D z → ¬ Round56.Reuse D z →
    (eval H (erase T)).2.1.hashCalls ≤ Q_H → Round75.samplerReads H T = Q_S →
    ∃ j, E'_j D iv Q H T j := by
  intro G T z honest budget accepted noMissing noCollision noDuplicate noOutside noReuse
    hashBudget samplerTotal
  obtain ⟨p,q,kind,k,v,candidate⟩ := Round56.accepted_candidate D G H coins accepted
  obtain ⟨d,i,j,f,s,atCut,address,len,allFresh,family,count,slot,slotEq,selected,sameBlock,event,cap⟩ :=
    AspisRR.Round165.TerminalOnly.Round111.earliest_E_i_inclusion H x0 iv n c Q Q_H Q_S sample runs code provider law sourceBudget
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


#print axioms accepted_E_prime_inclusion
end AspisRR.Round165.TerminalOnly.Round113
end
