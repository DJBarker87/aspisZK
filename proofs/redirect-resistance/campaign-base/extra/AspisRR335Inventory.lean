import AspisRR335Instance

set_option autoImplicit false
noncomputable section
namespace AspisRR.Round335
open FS FS2 FS2.Duplex AspisV8PairedCommitment AspisR1
open AspisV8R19.DuplexFrames AspisV8R19.SourceDuplexStep
open AspisV8R19.MemoizedProgramLaw AspisV8R19.OracleProgramOps
open AspisRR.Repaired AspisRR.Operational AspisRR.VisitTrace
open PVSim.Round23 PVSim.Round23.Provenance
open OraclePortStoredExperimentC4 OraclePortCompactDraft OraclePortSelectedDraft
open OraclePortBatchDraft OraclePortAllSelectedRecoveryC6
open AspisOneTx AspisR33 AspisR33.Run
open AspisRR.Round77
attribute [local instance] Classical.propDecidable

open AspisRR.Round226 AspisRR.Round228 AspisRR.Round318 AspisRR.Round320
open AspisRR.Round322 AspisRR.Round324 AspisRR.Round325 AspisRR.Round326
open AspisRR.Round98

open AspisRR.Round331

open AspisRR.Round334

open AspisRR.Round321 AspisRR.Round323
open Round50 (TreeBuild RecordedInputs)
open AspisR1.BinMerkle32Path

/-- Structured saves are inherited from the actual code, independently of the sampler. -/
theorem campaign_structured (node : NodeAddress)
    (width : ∀ l r, (node l r).length = 66)
    (head : ∀ l r, Round84.octet (node l r) 0 = 18)
    {n k : Nat} (tape : Nat → State)
    (sample : Nat → Fin 1 → Program Bytes State Public) (nc pc : Nat → Fin 1)
    (C : CampNK n k) (D : LiteralByteProtocol.Decoder) (d : Decision) (H : Bytes → State)
    (v : Invocation SRun) (member : v ∈ (run H (campaign sample (callCodeN node tape) nc pc D d C)).2.2.2) :
    Round68.RunSavesStructured v.call.privateRun := by
  obtain ⟨agree,codeEq,_⟩ := campaign_visit_data node tape sample nc pc D d C H v member
  have good := (callN_classified node width head tape).1.1.2 0 v.publicInput v.history H
  rw [complete_agrees H v.history.table agree,← codeEq] at good
  exact good

/-- Replay at the indexed cut is the same terminal verifier, even with later
submissions and calls in the complete execution. -/
theorem campaign_indexed_terminal_replay (node : NodeAddress) {n k : Nat} (tape : Nat → State)
    (sample : Nat → Fin 1 → Program Bytes State Public) (nc pc : Nat → Fin 1)
    (C : CampNK n k) (D : LiteralByteProtocol.Decoder) (d : Decision) (H : Bytes → State)
    (pre post : List KBlk) (L V : List (Bytes × State)) (inp : Input)
    (split : blocksAt sample (callCodeN node tape) nc pc D d H C 0 Round168.Fixed.initial = pre ++ KBlk.sub L inp true V :: post) :
    (Semantics.terminal D d (submissionObservation pre L V inp true)).1 = V ∧
    (Semantics.terminal D d (submissionObservation pre L V inp true)).2.2 = true := by
  let z := submissionObservation pre L V inp true
  have member : KBlk.sub L inp true V ∈ blocksAt sample (callCodeN node tape) nc pc D d H C 0 Round168.Fixed.initial := by
    rw [split]
    exact List.mem_append_right _ List.mem_cons_self
  have actual : eval H (HitMass.verifier D d inp) = (V,true) :=
    Round326.blocksAt_verifiers _ _ _ _ D d H C 0 Round168.Fixed.initial _ member
  have consistent : ∀ av ∈ z.1, av.2 = H av.1 := by
    intro av hav
    apply FS.eval_consistent H (erase (campaign sample (callCodeN node tape) nc pc D d C)) av
    rw [← congrArg Prod.fst (run_projection H (campaign sample (callCodeN node tape) nc pc D d C)),
      (blocksAt_run sample (callCodeN node tape) nc pc D d H C 0 Round168.Fixed.initial [] [] 0 []).1,split]
    change av ∈ pre.flatMap KBlk.log ++ L ++ V at hav
    simpa only [List.flatMap_append,List.flatMap_cons,KBlk.log,List.append_assoc] using
      (List.mem_append_left (post.flatMap KBlk.log) hav)
  have replay : eval (Semantics.oracle z) (HitMass.verifier D d inp) = (V,true) := by
    calc
      _ = eval H (HitMass.verifier D d inp) := by
        apply OracleProgramReplay.eval_eq_of_agrees
        intro a ha
        rw [actual] at ha
        apply OracleProgramReplay.oracleOf_eq H z.1 consistent a
        change a ∈ (pre.flatMap KBlk.log ++ L ++ V).map Prod.fst
        rw [List.map_append]
        exact List.mem_append_right _ ha
      _ = _ := actual
  have inputEq : z.2.1.1.forgery = inp := rfl
  change (Semantics.terminal D d z).1 = V ∧ (Semantics.terminal D d z).2.2 = true
  simp only [Semantics.terminal,AspisRR.experiment,eval_bind,eval,List.nil_append,
    List.append_nil,inputEq,replay]
  exact ⟨trivial,trivial⟩

/-- Equal known labels identify the owning leaf's position, using exactly the
already charged full-log collision and duplicate-save events. The visible
annotation's address is not presumed to be the saving leaf's address. -/
theorem campaign_known_label_position (node : NodeAddress)
    (width : ∀ l r, (node l r).length = 66)
    (head : ∀ l r, Round84.octet (node l r) 0 = 18)
    {n k : Nat} (tape : Nat → State)
    (sample : Nat → Fin 1 → Program Bytes State Public) (nc pc : Nat → Fin 1) (C : CampNK n k)
    (D : LiteralByteProtocol.Decoder) (d : Decision) (H : Bytes → State)
    (pre post : List KBlk) (L V : List (Bytes × State)) (inp : Input) (ok : Bool)
    (split : blocksAt sample (callCodeN node tape) nc pc D d H C 0 Round168.Fixed.initial = pre ++ KBlk.sub L inp ok V :: post)
    (iv : State) (Q : Nat)
    (budget : firstReads emptyTable (eval H (erase (campaign sample (callCodeN node tape) nc pc D d C))).1 ≤ Q)
    (clean : ¬ BinCombinedMerkleCollision.Coll iv Q (eval H (erase (campaign sample (callCodeN node tape) nc pc D d C))))
    (noDuplicate : ¬ Round67.DuplicateHonestLeaf (submissionObservation pre L V inp ok))
    (j : Nat) (v : Invocation SRun) (atCall : (pre.flatMap KBlk.vis)[j]? = some v)
    (event : Nat) (t : Tree) (l : Leaf)
    (read : Semantics.LeafRead node (submissionObservation pre L V inp ok) v event t l)
    (known : Semantics.KnownLabel node (pre.flatMap KBlk.vis) l.instanceId l.label) :
    ∃ a w m, a < (pre.flatMap KBlk.vis).length ∧ (pre.flatMap KBlk.vis)[a]? = some w ∧
      Semantics.Visible node w m ∧ m.instanceId = l.instanceId ∧ m.position = l.position := by
  let z := submissionObservation pre L V inp ok
  let T := campaign sample (callCodeN node tape) nc pc D d C
  obtain ⟨a,w,m,bound,hit,visible,mi,ml⟩ := known
  have wm : w ∈ (run H T).2.2.2 := campaign_submission_call_member node tape sample nc pc C D d H
    pre post L V inp ok split w (List.mem_of_getElem? hit)
  obtain ⟨u,s,saved,si,sp,sl⟩ := Round327.visible_save node w m
    ((campaign_structured node width head tape sample nc pc C D d H w wm)) visible
  obtain ⟨tail,shared⟩ := campaign_visit_shared_log node tape sample nc pc C D d H w wm
  have sLogged : (s.address,s.label) ∈ (eval H (erase T)).1 := by
    rw [← congrArg Prod.fst (run_projection H T)]
    change (s.address,s.label) ∈ (run H T).1
    rw [shared]
    exact List.mem_append_left _ (Round327.saved_logged node w.publicInput w.history w.call.privateRun
      (campaign_visit_wellformed node width head tape sample nc pc C D d H w wm).2 u s saved)
  have lLogged : (l.address,l.label) ∈ (eval H (erase T)).1 := by
    have logged := List.mem_of_getElem? read.choose_spec.choose_spec.choose_spec.choose_spec.2.2
    have prefixLog : (eval H (erase T)).1 = z.1 ++ post.flatMap KBlk.log := by
      rw [← congrArg Prod.fst (run_projection H T),(blocksAt_run sample (callCodeN node tape) nc pc D d H C 0 Round168.Fixed.initial [] [] 0 []).1,split]
      simp only [List.flatMap_append,List.flatMap_cons,KBlk.log,z,
        submissionObservation,List.append_assoc]
    rw [prefixLog]
    exact List.mem_append_left _ logged
  have consistent : ∀ av ∈ (eval H (erase T)).1, av.2 = H av.1 := FS.eval_consistent H _
  have sValue : s.label = H s.address := consistent _ sLogged
  have lValue : l.label = H l.address := consistent _ lLogged
  have equalAddress : s.address = l.address := by
    rcases Round50.recorded_equal_or_collision iv Q H (eval H (erase T)) consistent budget
      s.address l.address (by simpa only [sValue] using sLogged)
      (by simpa only [lValue] using lLogged)
      (sValue.symm.trans ((sl.trans ml).trans lValue)) with eq | collision
    · exact eq
    · exact False.elim (clean collision)
  have coordinates := Round67.saved_coordinates z u t s l noDuplicate
    ⟨w,List.mem_of_getElem? hit,saved⟩
    (leafRead_save node z j v event t l atCall read) equalAddress
  have positions : s.position = l.position := congrArg
    (fun c : CommitmentId × Tree × Nat => c.2.2) coordinates
  exact ⟨a,w,m,bound,hit,visible,mi,sp.symm.trans positions⟩

/-- Recovery at the selected boundary yields the candidate's own bounded
opening inventory. Its availability before the earliest challenge read is not assumed. -/
theorem selected_residual_inventory {n k : Nat} (tape : Nat → State)
    (sample : Nat → Fin 1 → Program Bytes State Public) (nc pc : Nat → Fin 1)
    (D : LiteralByteProtocol.Decoder) (C : CampNK n k) (H : Bytes → State)
    (pre post : List KBlk) (L V : List (Bytes × State)) (inp : Input)
    (split : blocksAt sample (callCodeN item29Node tape) nc pc D
      (RoundKS14.decision RoundKS14.separatedNode) H C 0 Round168.Fixed.initial =
      pre ++ .sub L inp true V :: post)
    (iv : State) (Q : Nat)
    (budget : firstReads emptyTable (eval H (erase (campaign sample (callCodeN item29Node tape)
      nc pc D (RoundKS14.decision RoundKS14.separatedNode) C))).1 ≤ Q)
    (clean : ¬ BinCombinedMerkleCollision.Coll iv Q (eval H (erase (campaign sample
      (callCodeN item29Node tape) nc pc D (RoundKS14.decision RoundKS14.separatedNode) C))))
    (T : Trace SRun (Outcome × Bool)) (coins : HonestIdeal.Coins)
    (residual : acceptedResidual item29Node D (RoundKS14.decision RoundKS14.separatedNode) iv Q T coins
      (submissionObservation pre L V inp true))
    (p : Parsed) (q : Fin 22 → Fin 262144) (kind j : Nat) (v : Invocation SRun)
    (id : CommitmentId) (t : Tree)
    (candidate : Semantics.Candidate item29Node D (submissionObservation pre L V inp true) p q kind j v)
    (built : Semantics.Instance v id t (committedRoot p kind)) :
    Round96.rawChoice q ⊆ Round70.pullback kind (Round328.openingInventory v id) ∧
      (Round70.pullback kind (Round328.openingInventory v id)).card ≤ 264 := by
  let z := submissionObservation pre L V inp true
  have fresh := selected_instance_per_call item29Node tape sample nc pc D _ C H pre post L V inp true split
  have carries := Round96.instance_carries v id t (committedRoot p kind) built
  have included : ∀ pos : Fin 22, index q kind pos.val ∈ Round328.openingInventory v id := by
    intro pos
    obtain ⟨event,l,read,owner,root,position,address⟩ := campaign_candidate_reads item29Node
      item29_node_length Round321.item29_head item29_children_injective tape sample nc pc C D H
      pre post L V inp split iv Q budget clean p q kind j v id t candidate built pos
    have known : Semantics.KnownLabel item29Node (pre.flatMap KBlk.vis) id l.label := by
      rcases information_or_terminal item29Node D z H
        (campaign_submission_consistent item29Node tape sample nc pc C D _ H pre post L V inp true split)
        p q kind j v id t event pos.val l candidate built rfl
        (campaign_indexed_terminal_replay item29Node tape sample nc pc C D _ H pre post L V inp split).2
        pos.isLt read owner root address with good | terminal
      · exact good
      · exact False.elim (residual.2.1 terminal)
    rw [← owner] at known
    obtain ⟨a,w,m,bound,hit,visible,mi,mp⟩ := campaign_known_label_position item29Node
      item29_node_length Round321.item29_head tape sample nc pc C D _ H pre post L V inp true split
      iv Q budget clean residual.2.2.2.1 j v candidate.2.2.2.1 event t l read known
    have wm := campaign_submission_call_member item29Node tape sample nc pc C D _ H pre post L V inp true split
      w (List.mem_of_getElem? hit)
    obtain ⟨u,s,saved,si,_,_⟩ := Round327.visible_save item29Node w m
      (campaign_structured item29Node item29_node_length Round321.item29_head tape sample nc pc C D _ H w wm) visible
    have wc : Round95.Carries w.call.privateRun id := by
      rw [← si.trans (mi.trans owner)]
      exact Round95.saved_carries _ u s saved
    have same : j = a := by
      by_contra different
      exact Round95.same_instance_vacuous (pre.flatMap KBlk.vis) fresh j a v w id id
        candidate.2.2.2.1 hit carries wc different rfl
    have eq : w = v := Option.some.inj (hit.symm.trans (same ▸ candidate.2.2.2.1))
    subst w
    rw [← position,← mp]
    exact Round328.visible_in_inventory item29Node v id m visible (mi.trans owner)
  have member := campaign_submission_call_member item29Node tape sample nc pc C D _ H pre post L V inp true split
    v (List.mem_of_getElem? candidate.2.2.2.1)
  obtain ⟨agree,codeEq,_⟩ := campaign_visit_data item29Node tape sample nc pc D _ C H v member
  have openingBudget := callN_sourceBudget item29Node tape 0 v.publicInput v.history H
  rw [complete_agrees H v.history.table agree,← codeEq] at openingBudget
  have cap : (Round328.openingInventory v id).card ≤ 66 := by
    calc
      _ ≤ (((Round71.openings v.call.privateRun).filter (fun l => l.instanceId = id)).toFinset).card := Finset.card_image_le
      _ ≤ ((Round71.openings v.call.privateRun).filter (fun l => l.instanceId = id)).length := List.toFinset_card_le _
      _ ≤ (Round71.openings v.call.privateRun).length := List.length_filter_le _ _
      _ ≤ 66 := openingBudget
  refine ⟨(Round70.subset_exact q kind _).mpr included,?_⟩
  have pull := Round70.pullback_card kind (Round328.openingInventory v id)
  split_ifs at pull <;> omega

#print axioms campaign_structured
#print axioms campaign_indexed_terminal_replay
#print axioms campaign_known_label_position
#print axioms selected_residual_inventory
end AspisRR.Round335
end
