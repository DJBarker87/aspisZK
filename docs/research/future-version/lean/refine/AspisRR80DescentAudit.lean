import AspisRR80Outside
import AspisRR51HistoricalPath
import AspisRR77TranscriptChained

/-! Descent audit. Chronology of first definitions is derivable; their
origin tags are not inherited along tree edges. No extra source premise is
assumed by a security theorem here. -/
set_option autoImplicit false
noncomputable section
namespace AspisRR.Round80
open FS FS2 AspisV8PairedCommitment AspisR1
open AspisV8R19.DuplexFrames AspisV8R19.SourceDuplexStep
open AspisV8R19.MemoizedProgramLaw AspisV8R19.OracleProgramOps
open AspisRR.Repaired PVSim.Round23 PVSim.Round23.Provenance
open Round50

/-- Literal input of a build's owning root read. -/
def buildAddress : {n : Nat} → TreeBuild n → Bytes
  | _, .leaf _ l => l.address
  | _, .node _ a b _ => Fixed.nodeAddress a.root b.root

/-- A valid subtree's root answer occurs in the same containing log. -/
theorem build_recorded (H : Bytes → State) (x : Public) (h : History) (r : SRun)
    (log : List (Bytes × State))
    (consistent : ∀ q ∈ log, q.2 = H q.1)
    (included : (Round49.sharedLog x h r).Sublist log)
    (id : CommitmentId) (t : Tree) (root : State) {n : Nat} (b : TreeBuild n)
    (i : Nat) (valid : b.valid x h r id t root i) :
    (buildAddress b,b.root) ∈ log ∧ H (buildAddress b) = b.root := by
  have logged : (buildAddress b,b.root) ∈ log := by
    cases b with
    | leaf j l =>
      obtain ⟨_,_,_,v,p,c,o,atEvent,received⟩ := valid
      exact included.subset (by simpa only [buildAddress,TreeBuild.root,received] using
        commit_logged x h r j t l v p c o atEvent)
    | @node n j a b value =>
      obtain ⟨v,p,c,o,atEvent,received⟩ := valid.2.2.1
      exact included.subset (by simpa only [buildAddress,TreeBuild.root,received] using
        node_logged x h r j id t n i a.event b.event a.root b.root v p c o atEvent)
  exact ⟨logged,(consistent _ logged).symm⟩

/-- Off the EXISTING Coll, every leaf in a positive-height honest tree was
first read strictly before the root input. This is induction on TreeBuild,
not normalization of a concrete tree. No origin or entropy premise. -/
theorem leaf_before_root {O : Type} (iv : State) (Q : Nat)
    (H : Bytes → State) (v : View Bytes State O)
    (consistent : ∀ q ∈ v.1, q.2 = H q.1)
    (budget : firstReads emptyTable v.1 ≤ Q)
    (noColl : ¬ BinCombinedMerkleCollision.Coll iv Q v)
    (x : Public) (h : History) (r : SRun)
    (included : (Round49.sharedLog x h r).Sublist v.1)
    (id : CommitmentId) (t : Tree) (root : State) {n : Nat}
    (b : TreeBuild n) (i j : Nat) (l : Leaf)
    (valid : b.valid x h r id t root i) (member : (j,l) ∈ b.leaves) :
    l.address = buildAddress b ∨ Before v.1 l.address (buildAddress b) := by
  induction b generalizing i with
  | leaf k q =>
    have eq := List.mem_singleton.mp member
    have same : l = q := congrArg Prod.snd eq
    exact Or.inl (congrArg Leaf.address same)
  | @node n k a b value ia ib =>
    have childBefore (child : TreeBuild n) (pos : Nat)
        (childValid : child.valid x h r id t root pos)
        (slot : Fin 2) (same : child.root = (![a.root,b.root] : BinMerkle32Path.Children) slot) :
        Before v.1 (buildAddress child) (buildAddress (.node k a b value)) := by
      have cr := build_recorded H x h r v.1 consistent included id t root child pos childValid
      have nr := build_recorded H x h r v.1 consistent included id t root
        (.node k a b value) i valid
      have before := BinRawByteCollisionTargets.child_before_node iv H v.1 Q
        consistent budget noColl (![a.root,b.root] : BinMerkle32Path.Children) slot
        (buildAddress child)
        (List.mem_map.mpr ⟨_,cr.1,rfl⟩)
        (by simpa only [Round51.node_address] using
          (List.mem_map.mpr ⟨_,nr.1,rfl⟩ : Read v.1 (buildAddress (.node k a b value))))
        (cr.2.trans same)
      simpa only [Round51.node_address,buildAddress] using before
    rcases List.mem_append.mp member with ma | mb
    · have edge := childBefore a (2*i) valid.2.2.2.1 0 rfl
      rcases ia (2*i) valid.2.2.2.1 ma with eq | before
      · exact Or.inr (eq ▸ edge)
      · exact Or.inr (before_trans v.1 _ _ _ before edge)
    · have edge := childBefore b (2*i+1) valid.2.2.2.2 1 rfl
      rcases ib (2*i+1) valid.2.2.2.2 mb with eq | before
      · exact Or.inr (eq ▸ edge)
      · exact Or.inr (before_trans v.1 _ _ _ before edge)

/-- Exact independence question for finite private tapes. note is the whole
sampler tape projection; prover is the whole prover tape projection. This is
unconditional independence, NOT conditional entropy of salted addresses. -/
def SamplerProverIndependent {Tape Note Prover : Type} [Fintype Tape]
    (note : Tape → Note) (prover : Tape → Prover) : Prop :=
  ∀ a b, AspisV8R19.OracleResampling.mean (fun t =>
    AspisV8R19.UniformStateFirstHit.indicator (note t = a ∧ prover t = b)) =
    AspisV8R19.OracleResampling.mean (fun t =>
      AspisV8R19.UniformStateFirstHit.indicator (note t = a)) *
    AspisV8R19.OracleResampling.mean (fun t =>
      AspisV8R19.UniformStateFirstHit.indicator (prover t = b))

/-- A sampler coin reveals nothing about a separate coordinate. -/
theorem independence_satisfier :
    SamplerProverIndependent (Prod.fst : Bool × Bool → Bool) Prod.snd := by
  intro a b
  cases a <;> cases b <;>
    norm_num [AspisV8R19.OracleResampling.mean,
      AspisV8R19.UniformStateFirstHit.indicator, Fintype.sum_prod_type,
      Fintype.sum_bool]

/-- Merely naming two projections 'note' and 'prover' does not separate them. -/
theorem independence_violator :
    ¬ SamplerProverIndependent (id : Bool → Bool) id := by
  intro good
  have h := good false false
  norm_num [AspisV8R19.OracleResampling.mean,
    AspisV8R19.UniformStateFirstHit.indicator, Fintype.sum_bool] at h

/-- All existing H4 code clauses coexist with the violating coin projection.
This is a premise diagnostic, not a nonempty-root/accepted counterexample. -/
theorem honest_predicate_does_not_supply_independence :
    Round77.HonestCodeWellFormed4 Round49.emptyCode ∧
      ¬ SamplerProverIndependent (id : Bool → Bool) id := by
  refine ⟨⟨Round68.honest_satisfier,?_⟩,independence_violator⟩
  intro seed x h H i s value hit
  simp [Round49.emptyCode,eval,Round47.replay] at hit

#print axioms build_recorded
#print axioms leaf_before_root
#print axioms independence_satisfier
#print axioms independence_violator
#print axioms honest_predicate_does_not_supply_independence
end AspisRR.Round80
end
