import AspisRR80Outside
import AspisRR51HistoricalPath
import AspisRR77TranscriptChained

/-! Descent audit. Chronology of first definitions is derivable; their
origin tags are not inherited along tree edges. No extra source premise is
assumed by a security theorem here. -/
set_option autoImplicit false
noncomputable section
namespace AspisRR.Round80
open FS FS2 FS2.Duplex AspisV8PairedCommitment AspisR1
open AspisV8R19.DuplexFrames AspisV8R19.SourceDuplexStep
open AspisV8R19.MemoizedProgramLaw AspisV8R19.OracleProgramOps
open AspisRR.Repaired PVSim.Round23 PVSim.Round23.Provenance
open Round50
attribute [local instance] Classical.propDecidable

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
      have localRead := commit_logged x h r j t l v p c o atEvent
      rw [received] at localRead
      exact included.subset localRead
    | @node n j a b value =>
      obtain ⟨v,p,c,o,atEvent,received⟩ := valid.2.2.1
      have localRead := node_logged x h r j id t n i a.event b.event a.root b.root v p c o atEvent
      rw [received] at localRead
      exact included.subset localRead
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
        (by
          rw [Round51.node_address]
          exact List.mem_map.mpr ⟨_,nr.1,rfl⟩)
        (cr.2.trans same)
      simpa only [Round51.node_address,buildAddress] using before
    rcases List.mem_append.mp member with ma | mb
    · have edge := childBefore a (2*i) valid.2.2.2.1 0 rfl
      rcases ia (2*i) valid.2.2.2.1 ma with eq | before
      · exact Or.inr (by rw [eq]; exact edge)
      · exact Or.inr (before_trans v.1 before edge)
    · have edge := childBefore b (2*i+1) valid.2.2.2.2 1 rfl
      rcases ib (2*i+1) valid.2.2.2.2 mb with eq | before
      · exact Or.inr (by rw [eq]; exact edge)
      · exact Or.inr (before_trans v.1 before edge)

/-- Exact independence question for finite private tapes. note is the whole
sampler tape projection; prover is the whole prover tape projection. This is
unconditional independence, NOT conditional entropy of salted addresses. -/
def SamplerProverIndependent {Tape Note Prover : Type} [Fintype Tape]
    (note : Tape → Note) (prover : Tape → Prover) : Prop :=
  ∀ a b, AspisV8R19.OracleResampling.mean (fun t =>
    if note t = a ∧ prover t = b then (1 : ℚ) else 0) =
    AspisV8R19.OracleResampling.mean (fun t =>
      if note t = a then (1 : ℚ) else 0) *
    AspisV8R19.OracleResampling.mean (fun t =>
      if prover t = b then (1 : ℚ) else 0)

/-- A sampler coin reveals nothing about a separate coordinate. -/
theorem independence_satisfier :
    SamplerProverIndependent (Prod.fst : Bool × Bool → Bool) Prod.snd := by
  intro a b
  cases a <;> cases b <;>
    norm_num [AspisV8R19.OracleResampling.mean,
      Fintype.sum_prod_type,
      Fintype.sum_bool]

/-- Merely naming two projections 'note' and 'prover' does not separate them. -/
theorem independence_violator :
    ¬ SamplerProverIndependent (id : Bool → Bool) id := by
  intro good
  have h := good false false
  norm_num [AspisV8R19.OracleResampling.mean,
    Fintype.sum_bool] at h

/-- All existing H4 code clauses coexist with the violating coin projection.
This is a premise diagnostic, not a nonempty-root/accepted counterexample. -/
theorem honest_predicate_does_not_supply_independence :
    Round77.HonestCodeWellFormed4 Round49.emptyCode ∧
      ¬ SamplerProverIndependent (id : Bool → Bool) id := by
  refine ⟨⟨Round68.honest_satisfier,?_⟩,independence_violator⟩
  intro seed x h H i s value hit
  simp [Round49.emptyCode,eval,Round47.replay] at hit

/-- Independent draws can coincide. Independence cannot turn a probabilistic
salt statement into pointwise freshness or exclude prior honest leaf reads. -/
theorem independent_coins_can_coincide :
    AspisV8R19.OracleResampling.mean (fun t : Bool × Bool =>
      if t.1 = t.2 then (1 : ℚ) else 0) = 1/2 := by
  simp only [AspisV8R19.OracleResampling.mean, Fintype.sum_prod_type,
    Fintype.sum_bool]
  norm_num

/-- Actual VisitTrace origin diagnostic: a child is first read by honest code,
then its received hash is used twice in a sampler's node input. No prediction
of that child hash occurs. This is NOT an accepted-context counterexample. -/
theorem origin_does_not_descend (H : Bytes → State) (address : Bytes)
    (different : address ≠ Fixed.nodeAddress (H address) (H address)) :
    let T : VisitTrace.Trace SRun Unit := .ask .simulator address fun left =>
      .ask .sampler (Fixed.nodeAddress left left) fun _ => .done ()
    let z := VisitTrace.run H T
    z.1[0]? = some (address,H address) ∧
    z.1[1]? = some (Fixed.nodeAddress (H address) (H address),
      H (Fixed.nodeAddress (H address) (H address))) ∧
    z.2.2.1[0]? = some .simulator ∧ z.2.2.1[1]? = some .sampler ∧
    (∀ k, k < 1 → ∀ answer, z.1[k]? ≠
      some (Fixed.nodeAddress (H address) (H address),answer)) ∧
    ¬ NonHonest VisitTrace.Origin.simulator := by
  intro T z
  refine ⟨rfl,rfl,rfl,rfl,?_,?_⟩
  · intro k bound answer eq
    have zero : k = 0 := by omega
    subst k
    exact different (congrArg Prod.fst (Option.some.inj eq))
  · simp [NonHonest]

#print axioms independent_coins_can_coincide
#print axioms origin_does_not_descend
#print axioms build_recorded
#print axioms leaf_before_root
#print axioms independence_satisfier
#print axioms independence_violator
#print axioms honest_predicate_does_not_supply_independence
end AspisRR.Round80
end
