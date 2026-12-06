import AspisRR59SemanticDefiners

/-! Operational interpretation of every authenticated leaf/path receipt.
The original semantic events are not weakened to turn a residual into a charge. -/
set_option autoImplicit false
noncomputable section
namespace AspisRR.Round59
open FS FS2 AspisV8PairedCommitment
open AspisV8R19.DuplexFrames AspisV8R19.SourceDuplexStep
open AspisV8R19.MemoizedProgramLaw AspisV8R19.OracleProgramOps
open AspisRR.Repaired AspisRR.Operational
open PVSim.Round23 PVSim.Round23.Provenance
open AspisRR.VisitTrace Round57 Round58 Round50
open AspisR1 OraclePortStoredExperimentC4
attribute [local instance] Classical.propDecidable

/-- First-read interpretation on exactly the same stream, cut and instance.
The inventory and first-origin alternatives are independent; neither implies
recovery in the final stored proof. This predicate is only a conclusion. -/
def InterpretedOpening (x0 : Public) (es : List Cell) (cut m : Nat) (x : Public)
    (id : CommitmentId) (t : Tree) (root : State) (index : Nat)
    (address : Bytes) (inputs : List Bytes) : Prop :=
  let s := drive x0 0 Provenance.empty es
  (∃ j l r, l.instanceId = id ∧ l.root = root ∧ l.position = index ∧ l.address = address ∧
    (Receipt.mk m j t l).at (es.map Cell.occurrence) ∧ HistoricalSave es cut t l ∧
    (l ∈ historicalInformation es cut id t root ↔ l ∈ information es cut id root) ∧
    Provenance.first s.ledger address = some r ∧ FirstAt s.ledger address r ∧
    s.history.table address = some r.answer ∧ report s address = some r.origin ∧
    (LeafDefinition es r id ∨ (∃ other, other ≠ id ∧ LeafDefinition es r other) ∨
      OrdinaryDefinition es r ∨ OutsideDefinition es r) ∧
    ((∃ known ∈ information es cut id root, known.label = l.label) ∨ l.label ∉ labels es cut id root)) ∧
  ∀ level, level < 18 → ∃ q : NodeReceipt,
    q.call = m ∧ q.instanceId = id ∧ q.tree = t ∧ q.level = level ∧
    q.index = index / 2^(level+1) ∧ inputs[level]? = some (q.address x) ∧
    q.at (es.map Cell.occurrence) ∧
    ∃ r, Provenance.first s.ledger (q.address x) = some r ∧
      FirstAt s.ledger (q.address x) r ∧ s.history.table (q.address x) = some r.answer ∧
      report s (q.address x) = some r.origin ∧
      (LeafDefinition es r id ∨ (∃ other, other ≠ id ∧ LeafDefinition es r other) ∨
        OrdinaryDefinition es r ∨ NodeDefinition es r ∨ OutsideDefinition es r)

/-- No new source contract. The provider/joint-law rows supply actual event
and first-read transport. The opening alignment supplies the original receipt. -/
theorem interpret_alignment (H : Bytes → State) (x0 : Public) (n c : Nat)
    (sample : Nat → Fin n → Program Bytes State Public)
    (runs : Public → History → Law SRun)
    (code : Fin n → Public → History → Program Bytes State (JointCall SRun))
    (provider : ChronologicalProviderFixed n c code)
    (law : ConditionalTableLawFixed (Round47.simulator runs) n code)
    (nc pc : Nat → Fin n) (adv : Adversary) (D : LiteralByteProtocol.Decoder) (d : Decision) :
    let T := VisitTrace.experiment D d (VisitTrace.game sample code nc pc adv 0 [] [] 0 ⟨emptyTable,[],[]⟩)
    let es := scan H T
    ∀ k v, (VisitTrace.run H T).2.2.2[k]? = some v →
    ∀ id t root b index address inputs,
      Round55.OpeningAlignment H v.publicInput v.history v.call.privateRun k id t root b index address inputs →
    ∃ m, coordinate es k = some m ∧ ∀ cut, m < cut →
      InterpretedOpening x0 es cut m v.publicInput id t root index address inputs := by
  intro T es k v atCall id t root b index address inputs aligned
  obtain ⟨m,coord,leaves,nodes⟩ := operational_event_first H x0 n c sample runs code provider law nc pc adv D d k v atCall
  obtain ⟨m',before,after,coord',eq,len,count,embedded,events⟩ := invocation_embedding H T k v atCall
  have same : m' = m := Option.some.inj (coord'.symm.trans coord)
  have beforeLength : before.length = m := len.trans same
  have atCell : es[m]? = some (.call v.publicInput v.history v.call) := by
    simp only [es,eq,← beforeLength]; simp
  refine ⟨m,coord,?_⟩
  intro cut prior
  constructor
  · obtain ⟨j,l,fallback,pole,commit,origin,member,hi,hr,pos,addr,lab,event,received,owner⟩ := aligned.1
    obtain ⟨receipt,r,first,firstAt,table,reported⟩ := leaves j t l fallback pole commit origin event
    have casesFound := leaf_definer_cases x0 es l r (by simpa only [addr] using firstAt)
    refine ⟨j,l,r,hi,hr,pos,addr,receipt,
      ⟨m,v.publicInput,v.history,v.call,j,fallback,pole,commit,origin,prior,atCell,event⟩,
      commit_information es cut m v.publicInput v.history v.call id t root j l fallback pole commit origin prior atCell event,
      ?_,?_,?_,?_,?_,label_cases es cut id root l.label⟩
    · simpa only [addr] using first
    · simpa only [addr] using firstAt
    · simpa only [addr] using table
    · simpa only [addr] using reported
    · simpa only [hi] using casesFound
  · intro level bound
    obtain ⟨q,le,re,fallback,pole,commit,origin,_,_,idEq,treeEq,lev,idx,input,event,_,_⟩ := aligned.2 level bound
    obtain ⟨receipt,r,first,firstAt,table,reported⟩ := nodes q.event id t level
      (index / 2^(level+1)) le re q.left q.right fallback pole commit origin event
    let q' : NodeReceipt := ⟨m,q.event,id,t,level,index / 2^(level+1),q.left,q.right⟩
    refine ⟨q',rfl,rfl,rfl,rfl,rfl,input,receipt,r,first,firstAt,table,reported,?_⟩
    exact definer_cases x0 es id (q'.address v.publicInput) r firstAt

#print axioms interpret_alignment
end AspisRR.Round59
end
