import AspisRR58TypedAssociation

/-! Obligation 3 composed with the unchanged accepted-build theorem. All
historical information predicates below are conclusions on the actual stream,
not additional honest-code or source hypotheses. -/
set_option autoImplicit false
noncomputable section
namespace AspisRR.Round58
open FS FS2 AspisV8PairedCommitment
open AspisV8R19.DuplexFrames AspisV8R19.SourceDuplexStep
open AspisV8R19.MemoizedProgramLaw AspisV8R19.OracleProgramOps
open AspisV8R19.AdaptiveFirstReadLaw AspisV8R19.OracleResampling
open AspisRR.Repaired AspisRR.Operational
open PVSim.Round23 PVSim.Round23.Provenance
open AspisRR.VisitTrace Round57 Round50
open AspisR1 BinMerkle32Path OraclePortStoredExperimentC4
open OraclePortCompactDraft OraclePortSelectedDraft OraclePortBatchDraft OraclePortAllSelectedRecoveryC6
attribute [local instance] Classical.propDecidable

/-- Inspectable conclusion predicate: actual authenticated leaf, typed union
membership iff public information membership, and historical-kind case split.
Node receipts keep their actual occurrence/instance/tree/level/index. -/
def AssociatedOpening (H : Bytes → State) (es : List Cell) (cut m : Nat) (x : Public)
    (id : CommitmentId) (t : Tree) (root : State) (kind index : Nat)
    (address : Bytes) (inputs : List Bytes) : Prop :=
  (∃ j l, l.instanceId = id ∧ l.root = root ∧ l.position = index ∧
    l.address = address ∧ l.label = H address ∧ l.tag = tag kind ∧
    (Receipt.mk m j t l).at (es.map Cell.occurrence) ∧ HistoricalSave es cut t l ∧
    (l ∈ historicalInformation es cut id t root ↔ l ∈ information es cut id root) ∧
    ((t = slotTree kind ∧ l.tag = treeTag t) ∨ KindDifference es cut id t root kind)) ∧
  ∀ level, level < 18 → ∃ q : NodeReceipt,
    q.call = m ∧ q.instanceId = id ∧ q.tree = t ∧ q.level = level ∧
    q.index = index / 2^(level+1) ∧ inputs[level]? = some (q.address x) ∧
    q.at (es.map Cell.occurrence)

/-- Local dependency of the operational composition: no visibility assumed.
The tag is derived from the accepted leaf bytes, never from equal roots. -/
theorem associated_opening (H : Bytes → State) (before after : List Cell)
    (x : Public) (h : History) (c : JointCall SRun) (cut k : Nat)
    (id : CommitmentId) (t : Tree) (root : State) (b : TreeBuild 18)
    (kind index : Nat) (bound : kind < 3) (address : Bytes) (inputs : List Bytes)
    (payload salt : Bytes) (bytesEq : address = BinMerkle32Leaf.leafInput (tag kind) payload salt)
    (prior : before.length < cut)
    (aligned : Round55.OpeningAlignment H x h c.privateRun k id t root b index address inputs) :
    AssociatedOpening H (before ++ .call x h c :: after) cut before.length x
      id t root kind index address inputs := by
  let es := before ++ Cell.call x h c :: after
  have atCall : es[before.length]? = some (.call x h c) := by simp [es]
  obtain ⟨leaf,nodes⟩ := opening_receipts H x h c.privateRun k before.length id t root b
    index address inputs aligned (before.map Cell.occurrence) (after.map Cell.occurrence)
    (by simp)
  constructor
  · obtain ⟨j,l,fallback,pole,commit,origin,member,hi,hr,pos,addr,lab,event,received,owner⟩ := aligned.1
    obtain ⟨le,re,split,len⟩ := eventAt_split c.privateRun j _ event
    have receipt : (Receipt.mk before.length j t l).at (es.map Cell.occurrence) := by
      refine ⟨before.map Cell.occurrence,after.map Cell.occurrence,c.privateRun,le,re,
        fallback,pole,commit,origin,?_,by simp,split,len⟩
      simp [es,Cell.occurrence]
    have tagEq : l.tag = tag kind := address_tag l (tag kind) payload salt (addr.trans bytesEq)
    have saved : HistoricalSave es cut t l :=
      ⟨before.length,x,h,c,j,fallback,pole,commit,origin,prior,atCall,event⟩
    refine ⟨j,l,hi,hr,pos,addr,lab,tagEq,?_,saved,?_,kind_association es cut id t root kind bound l hi hr tagEq saved⟩
    · simpa only [es,List.map_append,List.map_cons,Cell.occurrence] using receipt
    · exact commit_information es cut before.length x h c id t root j l fallback pole commit origin prior atCall event
  · intro level le
    obtain ⟨q,hc,hi,ht,hl,hidx,inp,receipt,received⟩ := nodes level le
    refine ⟨q,hc,hi,ht,hl,hidx,?_,?_⟩
    · exact inp
    · simpa only [es,List.map_append,List.map_cons,Cell.occurrence] using receipt

/-- ONE operational result. Same accepted parse/challenges, all reused kinds,
all 22 positions and all build nodes; union is at ANY completed-call cut after
the selected build. No union-coverage implication or probability is claimed. -/
theorem accepted_historical_information (H : Bytes → State) (iv : State) (n c Q : Nat)
    (sample : Nat → Fin n → Program Bytes State Public)
    (runs : Public → History → Law SRun)
    (code : Fin n → Public → History → Program Bytes State (JointCall SRun))
    (honest : Round54.HonestCodeWellFormed2 code)
    (provider : ChronologicalProviderFixed n c code)
    (law : ConditionalTableLawFixed (Round47.simulator runs) n code)
    (nc pc : Nat → Fin n) (adv : Adversary) (D : LiteralByteProtocol.Decoder)
    (coins : HonestIdeal.Coins) :
    let G := VisitTrace.game sample code nc pc adv 0 [] [] 0 ⟨emptyTable,[],[]⟩
    let T := VisitTrace.experiment D AspisR33.dV_aspisR33 G
    let es := scan H T
    (∀ H', firstReads emptyTable (eval H' (VisitTrace.erase T)).1 ≤ Q) →
    RootSplit.ReusedAccept (Round47.own T) (eval H (VisitTrace.erase T)) coins →
    ∃ (p : Parsed) (q : Fin 22 → Fin 262144),
      AspisOneTx.parseSummed (eval H (VisitTrace.erase G)).2.forgery.stored = some p ∧
      (BinCombinedMerkleCollision.Coll iv Q (eval H (VisitTrace.erase T)) ∨
      ∀ kind, kind < 3 → committedRoot p kind ∈ Round47.own T (eval H (VisitTrace.erase T)) →
        ∃ (v : Invocation SRun) (k m done : Nat) (id : CommitmentId) (t : Tree)
          (rootEvent : Nat) (b : TreeBuild 18),
          (VisitTrace.run H T).2.2.2[k]? = some v ∧ coordinate es k = some m ∧
          es[m]? = some (.call v.publicInput v.history v.call) ∧
          v.call.privateRun.eventAt done = some (.treeBuilt id t 18 rootEvent (committedRoot p kind)) ∧
          b.event = rootEvent ∧ b.root = committedRoot p kind ∧
          b.valid v.publicInput v.history v.call.privateRun id t (committedRoot p kind) 0 ∧
          (∀ cut, m < cut →
            (∀ j l, (j,l) ∈ b.leaves → l.instanceId = id ∧ l.root = committedRoot p kind ∧
              HistoricalSave es cut t l ∧
              (l ∈ historicalInformation es cut id t (committedRoot p kind) ↔
                l ∈ information es cut id (committedRoot p kind))) ∧
            (∀ node ∈ b.nodes m id t 0, node.call = m ∧ node.instanceId = id ∧ node.tree = t) ∧
            ∀ pos, pos < 22 → ∃ ap : Path (BinMultiproof.slots 18 (index q kind pos)),
              Round55.OpeningAlignment H v.publicInput v.history v.call.privateRun k id t
                (committedRoot p kind) b (index q kind pos) (leaf p kind pos)
                (inputTrace H ap (H (leaf p kind pos))) ∧
              AssociatedOpening H es cut m v.publicInput id t (committedRoot p kind) kind
                (index q kind pos) (leaf p kind pos) (inputTrace H ap (H (leaf p kind pos))))) := by
  intro G T es budget accepted
  obtain ⟨p,q,parsed,result⟩ := Round55.accepted_build_alignment H iv n c Q sample runs code
    honest provider law nc pc adv D coins budget accepted
  refine ⟨p,q,parsed,?_⟩
  rcases result with collision | builds
  · exact Or.inl collision
  right
  intro kind bound reused
  obtain ⟨v,k,hit,done,id,t,rootEvent,b,marker,eventEq,rootEq,valid,paths⟩ := builds kind bound reused
  obtain ⟨m,before,after,coord,eq,len,_,embedded,events⟩ := invocation_embedding H T k v hit
  have atCall : es[m]? = some (.call v.publicInput v.history v.call) := by
    simp only [es,eq,← len]; simp
  refine ⟨v,k,m,done,id,t,rootEvent,b,hit,coord,atCall,marker,eventEq,rootEq,valid,?_⟩
  intro cut prior
  obtain ⟨leaves,nodes⟩ := build_information es cut m v.publicInput v.history v.call id t
    (committedRoot p kind) b 0 prior atCall valid
  refine ⟨leaves,nodes,?_⟩
  intro pos posBound
  obtain ⟨ap,_,_,aligned⟩ := paths pos posBound
  refine ⟨ap,aligned,?_⟩
  have byteEq := (AspisOneTx.leaf_fields_summed _ p parsed kind pos bound posBound).1
  have association := associated_opening H before after v.publicInput v.history v.call cut k
    id t (committedRoot p kind) b kind (index q kind pos) bound (leaf p kind pos)
    (inputTrace H ap (H (leaf p kind pos))) _ _ byteEq (by omega) aligned
  simpa only [es,eq,len] using association

#print axioms associated_opening
#print axioms accepted_historical_information
end AspisRR.Round58
end
