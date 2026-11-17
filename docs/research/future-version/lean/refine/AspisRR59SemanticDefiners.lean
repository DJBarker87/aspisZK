import AspisRR59DefinerLocation

/-! Semantic interpretation retains exact first-read witnesses and separates
availability from recovery. No generic provenance case receives a probability
charge. In particular, node definitions are not salted-leaf guesses. -/
set_option autoImplicit false
noncomputable section
namespace AspisRR.Round59
open FS AspisV8PairedCommitment
open AspisV8R19.DuplexFrames AspisV8R19.SourceDuplexStep
open AspisV8R19.MemoizedProgramLaw AspisV8R19.OracleProgramOps
open AspisRR.Repaired AspisRR.Operational
open PVSim.Round23 PVSim.Round23.Provenance
open AspisRR.VisitTrace Round57 Round58
attribute [local instance] Classical.propDecidable

/-- An actual owning leaf definition, not merely an origin annotation. -/
def LeafDefinition (es : List Cell) (r : Read) (id : CommitmentId) : Prop :=
  ∃ before after x h c pre post t l v pole commit origin,
    es = before ++ .call x h c :: after ∧
    c.privateRun.events = pre ++ .commit t l v pole commit origin :: post ∧
    l.instanceId = id ∧ r.address = l.address ∧ r.answer = v ∧
    r.origin = .owned before.length pre.length ⟨id,t,l.position⟩

def NodeDefinition (es : List Cell) (r : Read) : Prop :=
  ∃ before after x h c pre post id t level index le re left right v pole commit origin,
    es = before ++ .call x h c :: after ∧
    c.privateRun.events = pre ++ .buildNode id t level index le re left right v pole commit origin :: post ∧
    r.address = Fixed.nodeAddress left right ∧ r.answer = v ∧
    r.origin = .ownedNode before.length pre.length id t level index

def OrdinaryDefinition (es : List Cell) (r : Read) : Prop :=
  ∃ before after x h c pre e post,
    es = before ++ .call x h c :: after ∧
    c.privateRun.events = pre ++ .ordinary e :: post ∧
    r ∈ eventLedger x before.length pre.length (.ordinary e) ∧
    r.origin = .ordinary before.length pre.length

def OutsideDefinition (es : List Cell) (r : Read) : Prop :=
  ∃ before after source, es = before ++ .outside source r.address r.answer :: after ∧
    r.origin = .outside before.length

/-- Exhaustive first-definer data interpretation. Same-instance different
occurrences are in the FIRST arm, never the cross-instance arm. Ordinary,
node and non-adversarial outside work are exposed rather than charged. -/
theorem definer_cases (x0 : Public) (es : List Cell) (id : CommitmentId)
    (a : Bytes) (r : Read) (first : FirstAt (drive x0 0 Provenance.empty es).ledger a r) :
    LeafDefinition es r id ∨
    (∃ other, other ≠ id ∧ LeafDefinition es r other) ∨
    OrdinaryDefinition es r ∨ NodeDefinition es r ∨ OutsideDefinition es r := by
  rcases first_location x0 es a r first with outside | inside
  · obtain ⟨before,after,source,a,v,eq,same⟩ := outside
    subst r
    exact Or.inr (Or.inr (Or.inr (Or.inr ⟨before,after,source,eq,rfl⟩)))
  obtain ⟨before,after,x,h,c,pre,e,post,eq,events,mem,origin⟩ := inside
  cases e with
  | ordinary e =>
    exact Or.inr (Or.inr (Or.inl ⟨before,after,x,h,c,pre,e,post,eq,events,mem,origin⟩))
  | treeBuilt instanceId tree height rootEvent root =>
    simp [eventLedger,SEvent.erase] at mem
  | commit t l v pole commit o =>
    have readEq : r = ⟨l.address,v,.owned before.length pre.length ⟨l.instanceId,t,l.position⟩⟩ := by
      simpa [eventLedger,SEvent.erase,eventReads,eventOrigin,frameAddress,Leaf.address] using mem
    have defined : LeafDefinition es r l.instanceId := by
      refine ⟨before,after,x,h,c,pre,post,t,l,v,pole,commit,o,eq,events,rfl,?_,?_,?_⟩
      · exact congrArg Read.address readEq
      · exact congrArg Read.answer readEq
      · exact congrArg Read.origin readEq
    by_cases same : l.instanceId = id
    · exact Or.inl (same ▸ defined)
    · exact Or.inr (Or.inl ⟨l.instanceId,same,defined⟩)
  | buildNode instanceId tree level index le re left right v pole commit o =>
    have readEq : r = ⟨Fixed.nodeAddress left right,v,
        .ownedNode before.length pre.length instanceId tree level index⟩ := by
      simpa [eventLedger,SEvent.erase,eventReads,eventOrigin,frameAddress] using mem
    exact Or.inr (Or.inr (Or.inr (Or.inl
      ⟨before,after,x,h,c,pre,post,instanceId,tree,level,index,le,re,left,right,v,pole,commit,o,
        eq,events,congrArg Read.address readEq,congrArg Read.answer readEq,congrArg Read.origin readEq⟩)))

/-- The grammars distinguish node INPUTS from salted-leaf INPUTS. This is
byte separation, not output injectivity or a collision hypothesis. -/
theorem leaf_not_node (l : Leaf) (left right : State) :
    l.address ≠ Fixed.nodeAddress left right := by
  intro eq
  have head := congrArg (fun a : Bytes => a[0]?) eq
  norm_num [Leaf.address,Fixed.saltedLeafAddress,Fixed.nodeAddress,AspisR1.BinMerkle32Leaf.leafInput] at head

/-- A first node definer cannot define the leaf address, even if outputs
coincide. This removes a generic provenance case without an outside charge. -/
theorem leaf_definer_cases (x0 : Public) (es : List Cell) (l : Leaf) (r : Read)
    (first : FirstAt (drive x0 0 Provenance.empty es).ledger l.address r) :
    LeafDefinition es r l.instanceId ∨
    (∃ other, other ≠ l.instanceId ∧ LeafDefinition es r other) ∨
    OrdinaryDefinition es r ∨ OutsideDefinition es r := by
  rcases definer_cases x0 es l.instanceId l.address r first with same | cross | ordinary | node | outside
  · exact Or.inl same
  · exact Or.inr (Or.inl cross)
  · exact Or.inr (Or.inr (Or.inl ordinary))
  · obtain ⟨before,after,x,h,c,pre,post,id,t,level,index,le,re,left,right,v,pole,commit,o,
      eq,events,address,answer,origin⟩ := node
    obtain ⟨_,_,_,atAddress,_⟩ := first
    exact False.elim (leaf_not_node l left right (atAddress.symm.trans address))
  · exact Or.inr (Or.inr (Or.inr outside))

/-- Literal same-instance different-call reuse is generic Reuse, with no
cross-instance discrepancy. It cannot be renamed epsilonAlias. -/
theorem same_instance_different_occurrence (k j k' j' : Nat) (id : CommitmentId)
    (t : Tree) (position : Nat) (different : k' ≠ k) :
    Provenance.Reuse (.owned k j ⟨id,t,position⟩) (.owned k' j' ⟨id,t,position⟩) ∧
    ¬ (id ≠ id) := by
  refine ⟨Or.inr (Or.inl ⟨k',j',⟨id,t,position⟩,rfl,?_⟩),by simp⟩
  intro eq
  cases eq
  exact different rfl

/-- Exact historical-label alternative. It retains the observer leaf and cut;
absence alone does not assert recovery in the final stored proof. -/
theorem label_cases (es : List Cell) (cut : Nat) (id : CommitmentId)
    (root label : State) :
    (∃ l ∈ information es cut id root, l.label = label) ∨
      label ∉ labels es cut id root := by
  by_cases known : label ∈ labels es cut id root
  · exact Or.inl (Finset.mem_image.mp known)
  · exact Or.inr known

/-- The missing-label event requires BOTH actual supplied-label recovery and
absence of every same-instance visible label, regardless of historical root.
This is the unchanged Round56 event, not a weakened replacement. -/
theorem missing_exact (z : Round56.Observation) (v : Invocation SRun)
    (id : CommitmentId) (t : Tree) (root : State) :
    Round56.MissingAt z v id t root ↔
      ∃ event l, Round56.LeafRead z v event t l ∧ l.instanceId = id ∧ l.root = root ∧
      Round56.SuppliedLabel z.2.1.1.forgery.stored l.label ∧
      ¬ ∃ k w m, k < z.2.2.2.length ∧ z.2.2.2[k]? = some w ∧ Round56.Visible w m ∧
        m.instanceId = id ∧ m.label = l.label := Iff.rfl

/-- Empty stored bytes supply NO 32-byte label. Hence absence from an
information union cannot by itself discharge the recovery conjunct above. -/
theorem no_empty_recovery (label : State) : ¬ Round56.SuppliedLabel [] label := by
  rintro ⟨offset,bound,_⟩
  simp only [List.length_nil] at bound
  omega

#print axioms definer_cases
#print axioms leaf_not_node
#print axioms leaf_definer_cases
#print axioms same_instance_different_occurrence
#print axioms label_cases
#print axioms missing_exact
#print axioms no_empty_recovery
end AspisRR.Round59
end
