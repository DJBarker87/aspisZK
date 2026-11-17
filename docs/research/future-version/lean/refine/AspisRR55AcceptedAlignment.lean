import AspisRR55Positions

/-! Actual accepted openings of every reused root align with its completed
historical build. All witnesses are derived; no caller supplies dimensions. -/
set_option autoImplicit false
noncomputable section
namespace AspisRR.Round55
open FS FS2 AspisV8PairedCommitment
open AspisV8R19.DuplexFrames AspisV8R19.SourceDuplexStep
open AspisV8R19.MemoizedProgramLaw AspisV8R19.OracleProgramOps
open AspisV8R19.AdaptiveFirstReadLaw AspisV8R19.OracleResampling
open AspisV8R19.UniformStateFirstHit
open AspisRR.Repaired PVSim.Round23 PVSim.Round23.Provenance
open AspisR1 BinMerkle32Path OraclePortStoredExperimentC4
open OraclePortCompactDraft OraclePortSelectedDraft OraclePortBatchDraft
open OraclePortAllSelectedRecoveryC6
open AspisRR.Operational VisitTrace Round50 Round51
attribute [local instance] Classical.propDecidable

theorem nodes_metadata {n : Nat} (b : TreeBuild n) (k : Nat)
    (id : CommitmentId) (t : Tree) (i : Nat) (q : NodeReceipt)
    (member : q ∈ b.nodes k id t i) :
    q.call = k ∧ q.instanceId = id ∧ q.tree = t := by
  induction b generalizing i with
  | leaf => cases member
  | node j a b v ia ib =>
    rcases List.mem_cons.mp member with eq | mem
    · subst q; exact ⟨rfl,rfl,rfl⟩
    · rcases List.mem_append.mp mem with mem | mem
      · exact ia (2*i) mem
      · exact ib (2*i+1) mem

/-- Explicit conclusion about the owning reads, not their first definers.
Every path input at level d is the read of an owned node with index i/2^(d+1).
Leaf labels and received node values are genuine H values in the actual log. -/
def OpeningAlignment (H : Bytes → State) (x : Public) (h : History) (r : SRun)
    (k : Nat) (id : CommitmentId) (t : Tree) (root : State) (b : TreeBuild 18)
    (index : Nat) (address : Bytes) (inputs : List Bytes) : Prop :=
  (∃ j l fallback pole commit origin,
    (j,l) ∈ b.leaves ∧ l.instanceId = id ∧ l.root = root ∧ l.position = index ∧
    l.address = address ∧ l.label = H address ∧
    r.eventAt j = some (.commit t l fallback pole commit origin) ∧
    receivedAt x h r j address fallback = H address ∧
    eventOrigin k j (.commit t l fallback pole commit origin) = .owned k j ⟨id,t,index⟩) ∧
  ∀ level, level < 18 → ∃ q : NodeReceipt, ∃ le re fallback pole commit origin,
    q ∈ b.nodes k id t 0 ∧ q.call = k ∧ q.instanceId = id ∧ q.tree = t ∧
    q.level = level ∧ q.index = index / 2^(level+1) ∧
    inputs[level]? = some (q.address x) ∧
    r.eventAt q.event = some (.buildNode id t level (index / 2^(level+1))
      le re q.left q.right fallback pole commit origin) ∧
    receivedAt x h r q.event (q.address x) fallback = H (q.address x) ∧
    q.owner = .ownedNode k q.event id t level (index / 2^(level+1))

theorem opening_alignment (H : Bytes → State) (x : Public) (h : History) (r : SRun)
    (consistent : ∀ q ∈ Round49.sharedLog x h r, q.2 = H q.1)
    (k : Nat) (id : CommitmentId) (t : Tree) (root : State) (b : TreeBuild 18)
    (valid : b.valid x h r id t root 0) (index : Nat) (bound : index < 2^18)
    (address : Bytes) (inputs : List Bytes)
    (route : BuildRoute b (BinMultiproof.slots 18 index) address inputs) :
    OpeningAlignment H x h r k id t root b index address inputs := by
  obtain ⟨_,_,⟨j,l,member,pos,addr⟩,nodes⟩ := route_positions x h r k id t root b 0 route valid
  rw [position_index 18 index bound] at pos
  obtain ⟨instanceEq,rootEq,fallback,pole,commit,origin,event,received⟩ :=
    covered_leaf_receipt x h r id t root b 0 j l valid member
  have logged := commit_logged x h r j t l fallback pole commit origin event
  rw [received] at logged
  have label : l.label = H address := by simpa only [addr] using consistent _ logged
  refine ⟨⟨j,l,fallback,pole,commit,origin,member,instanceEq,rootEq,pos,addr,label,event,?_,?_⟩,?_⟩
  · simpa only [addr,label] using received
  · simp only [eventOrigin,instanceEq,pos]
  · intro level levelBound
    obtain ⟨q,mem,lev,idx,read⟩ := nodes level (by simpa only [BinMultiproof.slots_length] using levelBound)
    rw [position_drop 18 index (level+1) bound] at idx
    obtain ⟨callEq,idEq,treeEq⟩ := nodes_metadata b k id t 0 q mem
    obtain ⟨_,le,re,fallback,pole,commit,origin,event⟩ :=
      covered_node_event x h r k id t root b 0 q valid mem
    have logged := node_logged x h r q.event q.instanceId q.tree q.level q.index
      le re q.left q.right fallback pole commit origin event
    have answer : receivedAt x h r q.event (q.address x) fallback = H (q.address x) :=
      consistent _ logged
    refine ⟨q,le,re,fallback,pole,commit,origin,mem,callEq,idEq,treeEq,lev,idx,read,?_,answer,?_⟩
    · simpa only [idEq,treeEq,lev,idx] using event
    · simp only [NodeReceipt.owner,callEq,idEq,treeEq,lev,idx]

/-- The delivered operational statement. Every reused root has one actual
completed build; outside the existing collision event its height is 18 and
ALL 22 checked leaf/path positions have exact owning build receipts. No
missing-label alternative is needed for this complete recorded-build predicate. -/
theorem accepted_build_alignment (H : Bytes → State) (iv : State) (n c Q : Nat)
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
    (∀ H', firstReads emptyTable (eval H' (VisitTrace.erase T)).1 ≤ Q) →
    RootSplit.ReusedAccept (Round47.own T) (eval H (VisitTrace.erase T)) coins →
    ∃ (p : Parsed) (q : Fin 22 → Fin 262144),
      AspisOneTx.parseSummed (eval H (VisitTrace.erase G)).2.forgery.stored = some p ∧
      (BinCombinedMerkleCollision.Coll iv Q (eval H (VisitTrace.erase T)) ∨
      ∀ kind, kind < 3 → committedRoot p kind ∈ Round47.own T (eval H (VisitTrace.erase T)) →
        ∃ (v : Invocation SRun) (k : Nat), (VisitTrace.run H T).2.2.2[k]? = some v ∧
        ∃ done id t rootEvent, ∃ b : TreeBuild 18,
          v.call.privateRun.eventAt done = some (.treeBuilt id t 18 rootEvent (committedRoot p kind)) ∧
          b.event = rootEvent ∧ b.root = committedRoot p kind ∧
          b.valid v.publicInput v.history v.call.privateRun id t (committedRoot p kind) 0 ∧
          ∀ pos, pos < 22 → ∃ ap : Path (BinMultiproof.slots 18 (index q kind pos)),
            foldPath H ap (H (leaf p kind pos)) = committedRoot p kind ∧
            RecordedInputs H (eval H (VisitTrace.erase T)).1
              (BinMerkle32Leaf.fullTrace H ap (leaf p kind pos)) ∧
            OpeningAlignment H v.publicInput v.history v.call.privateRun k id t
              (committedRoot p kind) b (index q kind pos) (leaf p kind pos)
              (inputTrace H ap (H (leaf p kind pos)))) := by
  intro G T budget accepted
  have projection : VisitTrace.erase T =
      AspisRR.experiment D AspisR33.dV_aspisR33 (VisitTrace.erase G) :=
    VisitTrace.erase_experiment D AspisR33.dV_aspisR33 G
  have accept : (eval H (AspisRR.experiment D AspisR33.dV_aspisR33
      (VisitTrace.erase G))).2.2 = true := by rw [← projection]; exact accepted.1
  obtain ⟨p,q,parsed,paths⟩ := accepted_paths D (VisitTrace.erase G) H accept
  refine ⟨p,q,parsed,?_⟩
  by_cases collision : BinCombinedMerkleCollision.Coll iv Q (eval H (VisitTrace.erase T))
  · exact Or.inl collision
  right
  intro kind kindBound reused
  obtain ⟨v,invoked,reader,_⟩ := Round54.operational_root_reads H n c Q sample runs code
    honest provider law nc pc adv D AspisR33.dV_aspisR33 budget _ reused
  obtain ⟨k,atCall⟩ := List.mem_iff_getElem?.mp invoked
  have good : WellFormedVisits H T := by
    apply wellformed_seq H _ _ (wellformed_game H sample code honest.1 nc pc adv
      0 [] [] 0 ⟨emptyTable,[],[]⟩ (by intro a v hv; cases hv))
    apply wellformed_lift
    trivial
  have wf := (wellformed_member H T good v invoked).2
  obtain ⟨done,id,t,height,rootEvent,marker,_⟩ := reader
  obtain ⟨b,eventEq,rootEq,valid,_⟩ := wf.2.2 done id t height rootEvent _ marker
  have included := operational_shared_log H n c sample runs code provider law nc pc adv
    D AspisR33.dV_aspisR33 v invoked
  have consistent : ∀ z ∈ Round49.sharedLog v.publicInput v.history v.call.privateRun,
      z.2 = H z.1 := fun z mem => FS.eval_consistent H _ z (included.subset mem)
  have align (pos : Nat) (posBound : pos < 22) :
      ∃ ap : Path (BinMultiproof.slots 18 (index q kind pos)),
        foldPath H ap (H (leaf p kind pos)) = committedRoot p kind ∧
        RecordedInputs H (eval H (VisitTrace.erase T)).1
          (BinMerkle32Leaf.fullTrace H ap (leaf p kind pos)) ∧
        BuildRoute b (BinMultiproof.slots 18 (index q kind pos)) (leaf p kind pos)
          (inputTrace H ap (H (leaf p kind pos))) := by
    obtain ⟨ap,root,reads⟩ := paths kind kindBound pos posBound
    rw [← projection] at reads
    have leafEq := (AspisOneTx.leaf_fields_summed _ p parsed kind pos kindBound posBound).1
    have route := build_alignment iv Q H (eval H (VisitTrace.erase T)) (FS.eval_consistent H _)
      (budget H) v.publicInput v.history v.call.privateRun included id t (committedRoot p kind)
      b 0 valid (tag kind) (OraclePortPackedChoiceC4.payload p kind pos) (salt p kind pos) ap
      (by rw [← leafEq]; exact reads) (by rw [← leafEq]; exact root.trans rootEq.symm)
    rw [← leafEq] at route
    rcases route with route | bad
    · exact ⟨ap,root,reads,route⟩
    · exact False.elim (collision bad)
  obtain ⟨ap0,_,_,route0⟩ := align 0 (by omega)
  have heightEq : height = 18 := by
    simpa only [BinMultiproof.slots_length] using
      (route_positions v.publicInput v.history v.call.privateRun k id t _ b 0 route0 valid).1
  subst height
  refine ⟨v,k,atCall,done,id,t,rootEvent,b,marker,eventEq,rootEq,valid,?_⟩
  intro pos posBound
  obtain ⟨ap,root,reads,route⟩ := align pos posBound
  refine ⟨ap,root,reads,opening_alignment H v.publicInput v.history v.call.privateRun
    consistent k id t _ b valid (index q kind pos) ?_ _ _ route⟩
  have bound := (q ⟨pos%22,Nat.mod_lt _ (by omega)⟩).isLt
  change (if kind = 2 then (q ⟨pos%22,Nat.mod_lt _ (by omega)⟩).val / 4
    else (q ⟨pos%22,Nat.mod_lt _ (by omega)⟩).val) < 2^18
  split <;> omega

#print axioms nodes_metadata
#print axioms opening_alignment
#print axioms accepted_build_alignment
end AspisRR.Round55
end
