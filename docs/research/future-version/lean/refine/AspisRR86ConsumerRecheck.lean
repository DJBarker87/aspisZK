import AspisRR86CompletedRoots
import AspisRR77QueriedOrCollision
import AspisRR80DescentAudit
import AspisRR82ReadClassificationAudit
import AspisRR83FrameOverlap

/-! Cheap consumer rechecks only. Accepted-root consumers are not transported
backwards through the weakened honest premise. Joint satisfiability: round 87. -/
set_option autoImplicit false
noncomputable section
namespace AspisRR.Round86
open FS FS2 FS2.Duplex AspisV8PairedCommitment AspisR1 OraclePortStoredExperimentC4
open AspisRR.Round51
open AspisV8R19.DuplexFrames AspisV8R19.SourceDuplexStep
open AspisV8R19.MemoizedProgramLaw AspisV8R19.OracleProgramOps
open AspisRR.Repaired AspisRR.Operational
open PVSim.Round23 PVSim.Round23.Provenance
open AspisRR.VisitTrace Round50 Round77 Round84 Round85
attribute [local instance] Classical.propDecidable

theorem old_h3_to_corrected {Seed : Type}
    (code : Seed → Public → History → Program Bytes State (JointCall SRun))
    (old : Round68.HonestCodeWellFormed3 code) : HonestCodeWellFormed3' code :=
  ⟨old_h2_to_corrected code old.1,old.2⟩

theorem old_h4_to_corrected {Seed : Type}
    (code : Seed → Public → History → Program Bytes State (JointCall SRun))
    (old : Round77.HonestCodeWellFormed4 code) : HonestCodeWellFormed4' code :=
  ⟨old_h3_to_corrected code old.1,old.2⟩

theorem old_classified_to_corrected {Seed : Type}
    (code : Seed → Public → History → Program Bytes State (JointCall SRun))
    (old : Round84.HonestRunsClassified code) : HonestRunsClassified' code :=
  ⟨old_h4_to_corrected code old.1,old.2⟩

theorem observer_code_wellformed_corrected (l : Leaf) :
    HonestCodeWellFormed2' (Round67.observerCode l) :=
  old_h2_to_corrected _ (Round67.observer_code_wellformed l)

theorem empty_h3_corrected : HonestCodeWellFormed3' Round49.emptyCode :=
  old_h3_to_corrected _ Round68.honest_satisfier

theorem old_honest_allows_corrected (s : State) :
    HonestCodeWellFormed3' (Round76.unprefixedCode s) :=
  old_h3_to_corrected _ (Round76.old_honest_allows s)

theorem chained_satisfier_corrected (c1 : State) (payload : Nat → Bytes) :
    HonestCodeWellFormed4' (Round77.chainedCode c1 payload) :=
  old_h4_to_corrected _ (Round77.chained_satisfier c1 payload)

theorem unprefixed_violator_corrected (x : Public) (s : State) :
    ¬ HonestCodeWellFormed4' (Round76.unprefixedCode s) := by
  intro good
  apply Round76.code_violator x s
  intro seed y h H
  exact Round77.chained_implies_row0 y _ (good.2 seed y h H)

theorem independence_diagnostic_corrected :
    HonestCodeWellFormed4' Round49.emptyCode ∧
      ¬ Round80.SamplerProverIndependent (id : Bool → Bool) id :=
  ⟨old_h4_to_corrected _ Round80.honest_predicate_does_not_supply_independence.1,
    Round80.independence_violator⟩

theorem opening_honest_corrected (l : Leaf) :
    HonestCodeWellFormed4' (Round81.openingCode l) :=
  old_h4_to_corrected _ (Round81.opening_honest l)

theorem ghost_not_h4_corrected (x : Public) (l : Leaf) :
    ¬ HonestCodeWellFormed4' (Round82.ghostCode l) := by
  intro good
  have tree := (good.1.1.1 () x Provenance.empty.history (fun _ => l.label)).2
  obtain ⟨b,eventEq,_,valid,_⟩ := tree.2.2 0 l.instanceId .C1 1 0 l.root rfl
  cases b with
  | node j left right value =>
    change j = 0 at eventEq
    subst j
    obtain ⟨_,_,⟨v,p,c,o,hit,_⟩,_,_⟩ := valid
    simp [Round82.ghostCode,eval,Round47.replay,Round82.ghostRun,SRun.eventAt] at hit

theorem classification_alone_insufficient_corrected {K : Type} (x : Public) (l : Leaf)
    (R : Public → History → JointCall SRun → List (Bytes × State) →
      Nat → Bytes → State → K → Prop) :
    ¬ (∀ code : Unit → Public → History → Program Bytes State (JointCall SRun),
      Round82.EveryReadExactlyOne code R → HonestCodeWellFormed4' code) := by
  intro implies
  exact ghost_not_h4_corrected x l
    (implies (Round82.ghostCode l) (Round82.ghost_classified l R))

theorem prefix_h4_corrected (root : State) :
    HonestCodeWellFormed4' (Round83.prefixCode root) :=
  old_h4_to_corrected _ (Round83.prefix_h4 root)

theorem retained_h4_corrected {Seed : Type}
    (code : Seed → Public → History → Program Bytes State (JointCall SRun))
    (good : HonestRunsClassified' code) : HonestCodeWellFormed4' code := good.1

theorem nonempty_satisfier_corrected : HonestRunsClassified' Round84.satisfierCode :=
  old_classified_to_corrected _ Round84.nonempty_satisfier

theorem opening_violator_corrected (x : Public) (t : Tree) (l : Leaf)
    (width : SourceLeaf t l) :
    HonestCodeWellFormed4' (Round81.openingCode l) ∧
      ¬ HonestRunsClassified' (Round81.openingCode l) := by
  refine ⟨opening_honest_corrected l,?_⟩
  intro good
  obtain ⟨u,q,_,_,_,saved⟩ := Round84.leaf_read_saved (Round81.openingCode l)
    good.2 () x Provenance.empty.history (fun _ => l.label) 0 t l l.label width rfl
  simp [Round81.openingCode,eval,Round47.replay,Round81.openingRun,Round49.Saved] at saved

theorem queried_or_collision_corrected (H : Bytes → State) (iv : State) (n c Q : Nat)
    (sample : Nat → Fin n → Program Bytes State Public)
    (code : Fin n → Public → History → Program Bytes State (JointCall SRun))
    (provider : ChronologicalProviderFixed n c code)
    (honest : HonestCodeWellFormed4' code)
    (nc pc : Nat → Fin n) (adv : Adversary) (D : LiteralByteProtocol.Decoder) :
    let G := VisitTrace.game sample code nc pc adv 0 [] [] 0 ⟨(fun _ => none),[],[]⟩
    let T := VisitTrace.experiment D AspisR33.dV_aspisR33 G
    let r := eval H (VisitTrace.erase T)
    (∀ K, FS.firstReads (fun _ => none) (eval K (VisitTrace.erase T)).1 ≤ Q) →
    r.2.2 = true →
    ∀ (v : Invocation SRun), v ∈ (VisitTrace.run H T).2.2.2 →
    ∀ (d : Nat), d < 8 → ∀ (i : Nat) (answer : State),
      v.call.log[i]? = some (actualQueryInput D H r.2.1.forgery d,answer) →
      r.2.1.forgery.statement ∈ r.2.1.queried ∨ BinCombinedMerkleCollision.Coll iv Q r := by
  intro G T r budget accepted v member d hd i answer read
  have projection := VisitTrace.run_projection H T
  have whole : (VisitTrace.run H T).1 = r.1 := congrArg Prod.fst projection
  have output : (VisitTrace.run H T).2.1 = r.2 := congrArg Prod.snd projection
  have initialAgree : TableAgrees H (fun _ : Bytes => (none : Option State)) := by
    intro a w hit; cases hit
  have named := named_experiment H D AspisR33.dV_aspisR33 G []
    (named_game H sample code nc pc adv 0 [] [] 0 ⟨(fun _ => none),[],[]⟩)
  have served := named_member H (fun o : Outcome × Bool => o.1.queried) [] T named v member
  rw [output] at served
  have executed := executed_experiment H code D AspisR33.dV_aspisR33 G
    (executed_game H n c sample code provider nc pc adv 0 [] [] 0 ⟨(fun _ => none),[],[]⟩ initialAgree)
  obtain ⟨seed,agree,callEq,logEq⟩ := executed_member H code T executed v member
  have chained := honest.2 seed v.publicInput v.history H
  rw [complete_agrees H v.history.table agree,logEq] at chained
  let s := queryState D H r.2.1.forgery.statement r.2.1.forgery.proof
    (queryPayload r.2.1.forgery.proof) d
  change v.call.log[i]? = some (Fixed.challengeInput s,answer) at read
  obtain ⟨c2,q,m,k,phase,earlier,rightChain⟩ := chained i s answer read
  have aligned := aligned_experiment H D AspisR33.dV_aspisR33 G []
    (aligned_game H n c sample code provider nc pc adv 0 [] [] 0 ⟨(fun _ => none),[],[]⟩ initialAgree)
  have split := invocation_decomposition H T [] aligned v member
  have rightMem : ∀ av ∈ v.call.log, av ∈ r.1 := by
    intro av mem
    rw [← whole]
    have eq : (VisitTrace.run H T).1 = v.history.log ++ v.call.log ++ v.after := by
      simpa only [List.nil_append] using split
    rw [eq]
    simp only [List.mem_append]
    exact Or.inl (Or.inr mem)
  let P := VisitTrace.erase G
  let F := forgeryProgram P
  have runEq : r = eval H (AspisRR.experiment D AspisR33.dV_aspisR33 P) := by
    change eval H (VisitTrace.erase (VisitTrace.experiment D AspisR33.dV_aspisR33 G)) = _
    rw [VisitTrace.erase_experiment]
  have full : AspisR33.Run.run40 D F H = (r.1,(r.2.1.forgery,r.2.2)) := by
    rw [accepted_projection]
    rw [← runEq]
  have outcome : r.2.1 = (eval H P).2 := by
    rw [runEq]
    simp only [AspisRR.experiment,eval_bind,eval]
  have inputEq : AspisR33.Run.input F H = r.2.1.forgery := by
    simp only [AspisR33.Run.input,F,forgeryProgram,eval_bind,eval]
    rw [← outcome]
  have accept40 : (AspisR33.Run.run40 D F H).2.2 = true := by
    rw [full]; exact accepted
  obtain ⟨c1,p,leftMem,operandEq⟩ := accepted_query_receipts D F H accept40 d (by omega)
  rw [full,inputEq] at leftMem
  rw [inputEq] at operandEq
  have consistent : ∀ av ∈ r.1, av.2 = H av.1 := FS.eval_consistent H _
  have leftChain := build_chain H r.2.1.forgery.statement c1 p (64+d) (by omega)
  have same : Fixed.challengeInput (buildState H r.2.1.forgery.statement c1 p (64+d)) =
      Fixed.challengeInput s := operandEq.symm
  have bound := query_binding iv Q H r consistent (budget H)
    r.2.1.forgery.statement v.publicInput
    (buildLog H r.2.1.forgery.statement c1 p (64+d)) v.call.log
    leftMem rightMem c1 c2 p q d (64+d) k m
    (buildState H r.2.1.forgery.statement c1 p (64+d)) s
    (by omega) leftChain rightChain phase same
  rcases bound with statements | collision
  · left
    rw [statements]
    exact served
  · exact Or.inr collision


/-- Strict correction: a complete source-width tree can satisfy the new
completed-root clause while failing the old all-answer clause. -/
theorem source_width_correction_separates (x : Public) (base : Leaf) :
    ∃ l m root, SourceLeaf .C1 l ∧ SourceLeaf .C1 m ∧
      WellFormedTree x Provenance.empty.history (pairRun .C1 l m root) ∧
      CompletedRootsBody x Provenance.empty.history (pairRun .C1 l m root) ∧
      ¬ RootsBody x Provenance.empty.history (pairRun .C1 l m root) := by
  let root : State := fun _ => 3
  let l : Leaf := {base with root := root,position := 0,tag := treeTag .C1, payload := 0 :: List.replicate 479 0,label := fun _ => 1}
  let m : Leaf := {base with root := root,position := 1,tag := treeTag .C1, payload := 1 :: List.replicate 479 1,label := fun _ => 2}
  have different : m.address ≠ l.address := by
    intro eq
    have octet := congrArg (fun a : Bytes => a[2]?) eq
    change some (1 : Fin 256) = some 0 at octet
    exact (by decide : some (1 : Fin 256) ≠ some 0) octet
  have outputs : l.label ≠ root := by
    intro eq
    have byte := congrFun eq 0
    change (1 : Fin 256) = 3 at byte
    exact (by decide : (1 : Fin 256) ≠ 3) byte
  have tree := pair_tree_wellformed x .C1 l m root rfl rfl rfl rfl rfl different
  refine ⟨l,m,root,?_,?_,tree,wellformed_completed x _ _ tree,?_⟩
  · exact ⟨rfl,by change (0 :: List.replicate 479 (0 : Fin 256)).length = 480; rw [List.length_cons,List.length_replicate]⟩
  · exact ⟨rfl,by change (1 :: List.replicate 479 (1 : Fin 256)).length = 480; rw [List.length_cons,List.length_replicate]⟩
  · exact pair_fails_roots_body x .C1 l m root outputs

#print axioms old_h3_to_corrected
#print axioms old_h4_to_corrected
#print axioms old_classified_to_corrected
#print axioms observer_code_wellformed_corrected
#print axioms empty_h3_corrected
#print axioms old_honest_allows_corrected
#print axioms chained_satisfier_corrected
#print axioms unprefixed_violator_corrected
#print axioms independence_diagnostic_corrected
#print axioms opening_honest_corrected
#print axioms ghost_not_h4_corrected
#print axioms classification_alone_insufficient_corrected
#print axioms prefix_h4_corrected
#print axioms retained_h4_corrected
#print axioms nonempty_satisfier_corrected
#print axioms opening_violator_corrected
#print axioms queried_or_collision_corrected
#print axioms source_width_correction_separates
end AspisRR.Round86
end
