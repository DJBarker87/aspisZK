import AspisRR87TreeCall

set_option autoImplicit false
noncomputable section
namespace AspisRR.Round87
open FS FS2 AspisV8PairedCommitment AspisR1
open AspisV8R19.DuplexFrames AspisV8R19.SourceDuplexStep
open AspisV8R19.MemoizedProgramLaw AspisV8R19.OracleProgramOps
open AspisRR.Repaired AspisRR.Operational
open PVSim.Round23 PVSim.Round23.Provenance
open AspisRR.VisitTrace Round50 Round84 Round85 Round86
attribute [local instance] Classical.propDecidable

theorem pair_history_valid (x : Public) (h : History) (t : Tree) (l m : Leaf) (root : State)
    (leftRoot : l.root = root) (rightRoot : m.root = root)
    (sameId : m.instanceId = l.instanceId)
    (leftPosition : l.position = 0) (rightPosition : m.position = 1)
    (different : m.address ≠ l.address)
    (lc : (h.table l.address).getD l.label = l.label)
    (mc : (h.table m.address).getD m.label = m.label)
    (rc : (h.table (Fixed.nodeAddress l.label m.label)).getD root = root) :
    (pairBuild l m root).valid x h (pairRun t l m root)
      l.instanceId t root 0 := by
  have leftNode : Fixed.nodeAddress l.label m.label ≠ l.address := by
    intro eq
    have head := congrArg List.head? eq
    simp [Fixed.nodeAddress,Leaf.address,Fixed.saltedLeafAddress,
      BinMerkle32Leaf.leafInput] at head
  have rightNode : Fixed.nodeAddress l.label m.label ≠ m.address := by
    intro eq
    have head := congrArg List.head? eq
    simp [Fixed.nodeAddress,Leaf.address,Fixed.saltedLeafAddress,
      BinMerkle32Leaf.leafInput] at head
  refine ⟨by change 0 < 2; omega,by change 1 < 2; omega,?_,?_,?_⟩
  · refine ⟨root,false,false,(root,[]),rfl,?_⟩
    simp [receivedAt,pairRun,SEvent.erase,PVSim.Round23.step,readOne,eventReads,
      Provenance.empty,Repaired.frameAddress,Repaired.completeEntry,
      TreeBuild.root,Leaf.address] at leftNode rightNode ⊢
    simpa only [leftNode,rightNode,ite_false] using rc
  · exact ⟨rfl,leftRoot,leftPosition,l.label,false,false,(l.label,[]),rfl,lc⟩
  · refine ⟨sameId,rightRoot,rightPosition,m.label,false,false,(m.label,[]),rfl,?_⟩
    simp [receivedAt,pairRun,SEvent.erase,PVSim.Round23.step,readOne,eventReads,
      Provenance.empty,Repaired.frameAddress,Repaired.completeEntry,Leaf.address] at different ⊢
    simpa only [different,ite_false] using (show (h.table (Fixed.saltedLeafAddress m.tag m.payload m.salt)).getD m.label = m.label from mc)

theorem pair_history_wellformed (x : Public) (h : History) (t : Tree) (l m : Leaf) (root : State)
    (lr : l.root = root) (mr : m.root = root)
    (ids : m.instanceId = l.instanceId) (lp : l.position = 0) (mp : m.position = 1)
    (different : m.address ≠ l.address)
    (lc : (h.table l.address).getD l.label = l.label)
    (mc : (h.table m.address).getD m.label = m.label)
    (rc : (h.table (Fixed.nodeAddress l.label m.label)).getD root = root) :
    WellFormedTree x h (pairRun t l m root) := by
  have valid := pair_history_valid x h t l m root lr mr ids lp mp different lc mc rc
  have coverage : ∀ j q,
      (∃ v p c o, (pairRun t l m root).eventAt j = some (.commit t q v p c o) ∧
        q.instanceId = l.instanceId) ↔ (j,q) ∈ (pairBuild l m root).leaves := by
    intro j q
    cases j with
    | zero =>
      simp [SRun.eventAt,pairRun,pairBuild,TreeBuild.leaves,eq_comm]
      intro eq; subst q; rfl
    | succ j => cases j with
      | zero =>
        simp [SRun.eventAt,pairRun,pairBuild,TreeBuild.leaves,eq_comm]
        intro eq; subst q; exact ids.symm
      | succ j => cases j with
        | zero => simp [SRun.eventAt,pairRun,pairBuild,TreeBuild.leaves]
        | succ j => cases j with
          | zero => simp [SRun.eventAt,pairRun,pairBuild,TreeBuild.leaves]
          | succ j => simp [SRun.eventAt,pairRun,pairBuild,TreeBuild.leaves]
  refine ⟨?_,?_,?_⟩
  · intro u q saved
    have eq : u = t ∧ (q = l ∨ q = m) := by
      obtain ⟨v,p,c,o,mem⟩ := saved
      simp only [pairRun,List.mem_cons,List.not_mem_nil,or_false] at mem
      rcases mem with eq | eq | eq | eq <;> cases eq
      · exact ⟨rfl,Or.inl rfl⟩
      · exact ⟨rfl,Or.inr rfl⟩
    obtain ⟨eu,eq⟩ := eq
    subst u
    rcases eq with eq | eq
    · subst q
      refine ⟨1,pairBuild l m root,3,lr.symm,?_,by change 2 < 3; omega,?_,?_⟩
      · simpa only [lr] using valid
      · simpa only [lr,pairBuild,TreeBuild.event] using (show (pairRun t l m root).eventAt 3 =
          some (.treeBuilt l.instanceId t 1 2 root) from rfl)
      · exact coverage
    · subst q
      refine ⟨1,pairBuild l m root,3,mr.symm,?_,by change 2 < 3; omega,?_,?_⟩
      · simpa only [mr,ids] using valid
      · simpa only [mr,ids,pairBuild,TreeBuild.event] using (show (pairRun t l m root).eventAt 3 =
          some (.treeBuilt l.instanceId t 1 2 root) from rfl)
      · simpa only [ids] using coverage
  · intro j id u level index le re a b answer pole commit origin hit
    cases j with
    | zero => simp [pairRun,SRun.eventAt] at hit
    | succ j => cases j with
      | zero => simp [pairRun,SRun.eventAt] at hit
      | succ j => cases j with
        | zero =>
          have eq : l.instanceId = id ∧ t = u ∧ 0 = level ∧ 0 = index ∧
              0 = le ∧ 1 = re ∧ l.label = a ∧ m.label = b ∧ root = answer ∧
              false = pole ∧ false = commit ∧ (root,[]) = origin := by
            simpa [pairRun,SRun.eventAt] using hit
          rcases eq with ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩
          exact ⟨1,pairBuild l m root,3,root,rfl,valid,by change 2 < 3; omega,
            rfl,by simp [pairBuild,TreeBuild.nodes,TreeBuild.root]⟩
        | succ j => cases j with
          | zero => simp [pairRun,SRun.eventAt] at hit
          | succ j => simp [pairRun,SRun.eventAt] at hit
  · intro done id u n e value hit
    cases done with
    | zero => simp [pairRun,SRun.eventAt] at hit
    | succ done => cases done with
      | zero => simp [pairRun,SRun.eventAt] at hit
      | succ done => cases done with
        | zero => simp [pairRun,SRun.eventAt] at hit
        | succ done => cases done with
          | zero =>
            have eq : l.instanceId = id ∧ t = u ∧ 1 = n ∧ 2 = e ∧ root = value := by
              simpa [pairRun,SRun.eventAt] using hit
            rcases eq with ⟨rfl,rfl,rfl,rfl,rfl⟩
            exact ⟨pairBuild l m root,rfl,rfl,valid,by omega⟩
          | succ done => simp [pairRun,SRun.eventAt] at hit


 theorem complete_cached (h : History) (H : Bytes → State) (a : Bytes) :
    (h.table a).getD (complete h.table H a) = complete h.table H a := by
  cases hit : h.table a <;> simp [complete,hit]


def payload (row : Nat) : Bytes :=
  match semanticShape row with
  | some (tag,n) => [tag] ++ RawTranscriptFrameBytes.lengthBytes n ++ List.replicate n 0
  | none => let n := (openingWidth row).getD 0
            RawTranscriptFrameBytes.lengthBytes n ++ List.replicate n 0

theorem source_payloads : SourcePayloads payload := by
  constructor
  · intro row tag n shape
    exact ⟨List.replicate n 0,List.length_replicate,by simp [payload,shape]⟩
  · intro row n shape
    have bound : 27 ≤ row ∧ row ≤ 32 := by
      unfold openingWidth at shape
      split at shape <;> simp_all <;> omega
    have semantic : semanticShape row = none := by
      simp [semanticShape]; omega
    exact ⟨List.replicate n 0,List.length_replicate,by simp [payload,semantic,shape]⟩

def TranscriptKind (k : Kind) : Prop :=
  k = .initial ∨ k = .reseed ∨ k = .semantic ∨ k = .opening ∨ k = .advance ∨ k = .squeeze

theorem producing_source (x : Public) (pub : SourcePublic x) (root s : State)
    (n : Nat) (bound : n ≤ 71) :
    ∃ k, TranscriptKind k ∧ Frame x k (Round77.producingInput x root payload n s) := by
  interval_cases n
  · first
    | exact ⟨.initial,Or.inl rfl,Frame.initial root pub⟩
    | exact ⟨.reseed,Or.inr (Or.inl rfl),Frame.reseed s⟩
    | exact ⟨.advance,Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl)))),Frame.advance s⟩
    | exact ⟨.semantic,Or.inr (Or.inr (Or.inl rfl)),Frame.semantic s -1 0 0 (List.replicate 0 0) (by rfl) List.length_replicate⟩
    | exact ⟨.opening,Or.inr (Or.inr (Or.inr (Or.inl rfl))),Frame.opening s -1 0 (List.replicate 0 0) (by rfl) List.length_replicate⟩
  · first
    | exact ⟨.initial,Or.inl rfl,Frame.initial root pub⟩
    | exact ⟨.reseed,Or.inr (Or.inl rfl),Frame.reseed s⟩
    | exact ⟨.advance,Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl)))),Frame.advance s⟩
    | exact ⟨.semantic,Or.inr (Or.inr (Or.inl rfl)),Frame.semantic s 0 0 0 (List.replicate 0 0) (by rfl) List.length_replicate⟩
    | exact ⟨.opening,Or.inr (Or.inr (Or.inr (Or.inl rfl))),Frame.opening s 0 0 (List.replicate 0 0) (by rfl) List.length_replicate⟩
  · first
    | exact ⟨.initial,Or.inl rfl,Frame.initial root pub⟩
    | exact ⟨.reseed,Or.inr (Or.inl rfl),Frame.reseed s⟩
    | exact ⟨.advance,Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl)))),Frame.advance s⟩
    | exact ⟨.semantic,Or.inr (Or.inr (Or.inl rfl)),Frame.semantic s 0 0 0 (List.replicate 0 0) (by rfl) List.length_replicate⟩
    | exact ⟨.opening,Or.inr (Or.inr (Or.inr (Or.inl rfl))),Frame.opening s 0 0 (List.replicate 0 0) (by rfl) List.length_replicate⟩
  · first
    | exact ⟨.initial,Or.inl rfl,Frame.initial root pub⟩
    | exact ⟨.reseed,Or.inr (Or.inl rfl),Frame.reseed s⟩
    | exact ⟨.advance,Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl)))),Frame.advance s⟩
    | exact ⟨.semantic,Or.inr (Or.inr (Or.inl rfl)),Frame.semantic s 1 0 0 (List.replicate 0 0) (by rfl) List.length_replicate⟩
    | exact ⟨.opening,Or.inr (Or.inr (Or.inr (Or.inl rfl))),Frame.opening s 1 0 (List.replicate 0 0) (by rfl) List.length_replicate⟩
  · first
    | exact ⟨.initial,Or.inl rfl,Frame.initial root pub⟩
    | exact ⟨.reseed,Or.inr (Or.inl rfl),Frame.reseed s⟩
    | exact ⟨.advance,Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl)))),Frame.advance s⟩
    | exact ⟨.semantic,Or.inr (Or.inr (Or.inl rfl)),Frame.semantic s 1 0 0 (List.replicate 0 0) (by rfl) List.length_replicate⟩
    | exact ⟨.opening,Or.inr (Or.inr (Or.inr (Or.inl rfl))),Frame.opening s 1 0 (List.replicate 0 0) (by rfl) List.length_replicate⟩
  · first
    | exact ⟨.initial,Or.inl rfl,Frame.initial root pub⟩
    | exact ⟨.reseed,Or.inr (Or.inl rfl),Frame.reseed s⟩
    | exact ⟨.advance,Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl)))),Frame.advance s⟩
    | exact ⟨.semantic,Or.inr (Or.inr (Or.inl rfl)),Frame.semantic s 2 32 1 (List.replicate 32 0) (by rfl) List.length_replicate⟩
    | exact ⟨.opening,Or.inr (Or.inr (Or.inr (Or.inl rfl))),Frame.opening s 2 32 (List.replicate 32 0) (by rfl) List.length_replicate⟩
  · first
    | exact ⟨.initial,Or.inl rfl,Frame.initial root pub⟩
    | exact ⟨.reseed,Or.inr (Or.inl rfl),Frame.reseed s⟩
    | exact ⟨.advance,Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl)))),Frame.advance s⟩
    | exact ⟨.semantic,Or.inr (Or.inr (Or.inl rfl)),Frame.semantic s 2 0 0 (List.replicate 0 0) (by rfl) List.length_replicate⟩
    | exact ⟨.opening,Or.inr (Or.inr (Or.inr (Or.inl rfl))),Frame.opening s 2 0 (List.replicate 0 0) (by rfl) List.length_replicate⟩
  · first
    | exact ⟨.initial,Or.inl rfl,Frame.initial root pub⟩
    | exact ⟨.reseed,Or.inr (Or.inl rfl),Frame.reseed s⟩
    | exact ⟨.advance,Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl)))),Frame.advance s⟩
    | exact ⟨.semantic,Or.inr (Or.inr (Or.inl rfl)),Frame.semantic s 3 0 0 (List.replicate 0 0) (by rfl) List.length_replicate⟩
    | exact ⟨.opening,Or.inr (Or.inr (Or.inr (Or.inl rfl))),Frame.opening s 3 0 (List.replicate 0 0) (by rfl) List.length_replicate⟩
  · first
    | exact ⟨.initial,Or.inl rfl,Frame.initial root pub⟩
    | exact ⟨.reseed,Or.inr (Or.inl rfl),Frame.reseed s⟩
    | exact ⟨.advance,Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl)))),Frame.advance s⟩
    | exact ⟨.semantic,Or.inr (Or.inr (Or.inl rfl)),Frame.semantic s 3 0 0 (List.replicate 0 0) (by rfl) List.length_replicate⟩
    | exact ⟨.opening,Or.inr (Or.inr (Or.inr (Or.inl rfl))),Frame.opening s 3 0 (List.replicate 0 0) (by rfl) List.length_replicate⟩
  · first
    | exact ⟨.initial,Or.inl rfl,Frame.initial root pub⟩
    | exact ⟨.reseed,Or.inr (Or.inl rfl),Frame.reseed s⟩
    | exact ⟨.advance,Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl)))),Frame.advance s⟩
    | exact ⟨.semantic,Or.inr (Or.inr (Or.inl rfl)),Frame.semantic s 4 0 0 (List.replicate 0 0) (by rfl) List.length_replicate⟩
    | exact ⟨.opening,Or.inr (Or.inr (Or.inr (Or.inl rfl))),Frame.opening s 4 0 (List.replicate 0 0) (by rfl) List.length_replicate⟩
  · first
    | exact ⟨.initial,Or.inl rfl,Frame.initial root pub⟩
    | exact ⟨.reseed,Or.inr (Or.inl rfl),Frame.reseed s⟩
    | exact ⟨.advance,Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl)))),Frame.advance s⟩
    | exact ⟨.semantic,Or.inr (Or.inr (Or.inl rfl)),Frame.semantic s 4 0 0 (List.replicate 0 0) (by rfl) List.length_replicate⟩
    | exact ⟨.opening,Or.inr (Or.inr (Or.inr (Or.inl rfl))),Frame.opening s 4 0 (List.replicate 0 0) (by rfl) List.length_replicate⟩
  · first
    | exact ⟨.initial,Or.inl rfl,Frame.initial root pub⟩
    | exact ⟨.reseed,Or.inr (Or.inl rfl),Frame.reseed s⟩
    | exact ⟨.advance,Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl)))),Frame.advance s⟩
    | exact ⟨.semantic,Or.inr (Or.inr (Or.inl rfl)),Frame.semantic s 5 0 0 (List.replicate 0 0) (by rfl) List.length_replicate⟩
    | exact ⟨.opening,Or.inr (Or.inr (Or.inr (Or.inl rfl))),Frame.opening s 5 0 (List.replicate 0 0) (by rfl) List.length_replicate⟩
  · first
    | exact ⟨.initial,Or.inl rfl,Frame.initial root pub⟩
    | exact ⟨.reseed,Or.inr (Or.inl rfl),Frame.reseed s⟩
    | exact ⟨.advance,Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl)))),Frame.advance s⟩
    | exact ⟨.semantic,Or.inr (Or.inr (Or.inl rfl)),Frame.semantic s 5 0 0 (List.replicate 0 0) (by rfl) List.length_replicate⟩
    | exact ⟨.opening,Or.inr (Or.inr (Or.inr (Or.inl rfl))),Frame.opening s 5 0 (List.replicate 0 0) (by rfl) List.length_replicate⟩
  · first
    | exact ⟨.initial,Or.inl rfl,Frame.initial root pub⟩
    | exact ⟨.reseed,Or.inr (Or.inl rfl),Frame.reseed s⟩
    | exact ⟨.advance,Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl)))),Frame.advance s⟩
    | exact ⟨.semantic,Or.inr (Or.inr (Or.inl rfl)),Frame.semantic s 6 0 0 (List.replicate 0 0) (by rfl) List.length_replicate⟩
    | exact ⟨.opening,Or.inr (Or.inr (Or.inr (Or.inl rfl))),Frame.opening s 6 0 (List.replicate 0 0) (by rfl) List.length_replicate⟩
  · first
    | exact ⟨.initial,Or.inl rfl,Frame.initial root pub⟩
    | exact ⟨.reseed,Or.inr (Or.inl rfl),Frame.reseed s⟩
    | exact ⟨.advance,Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl)))),Frame.advance s⟩
    | exact ⟨.semantic,Or.inr (Or.inr (Or.inl rfl)),Frame.semantic s 6 0 0 (List.replicate 0 0) (by rfl) List.length_replicate⟩
    | exact ⟨.opening,Or.inr (Or.inr (Or.inr (Or.inl rfl))),Frame.opening s 6 0 (List.replicate 0 0) (by rfl) List.length_replicate⟩
  · first
    | exact ⟨.initial,Or.inl rfl,Frame.initial root pub⟩
    | exact ⟨.reseed,Or.inr (Or.inl rfl),Frame.reseed s⟩
    | exact ⟨.advance,Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl)))),Frame.advance s⟩
    | exact ⟨.semantic,Or.inr (Or.inr (Or.inl rfl)),Frame.semantic s 7 0 0 (List.replicate 0 0) (by rfl) List.length_replicate⟩
    | exact ⟨.opening,Or.inr (Or.inr (Or.inr (Or.inl rfl))),Frame.opening s 7 0 (List.replicate 0 0) (by rfl) List.length_replicate⟩
  · first
    | exact ⟨.initial,Or.inl rfl,Frame.initial root pub⟩
    | exact ⟨.reseed,Or.inr (Or.inl rfl),Frame.reseed s⟩
    | exact ⟨.advance,Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl)))),Frame.advance s⟩
    | exact ⟨.semantic,Or.inr (Or.inr (Or.inl rfl)),Frame.semantic s 7 0 0 (List.replicate 0 0) (by rfl) List.length_replicate⟩
    | exact ⟨.opening,Or.inr (Or.inr (Or.inr (Or.inl rfl))),Frame.opening s 7 0 (List.replicate 0 0) (by rfl) List.length_replicate⟩
  · first
    | exact ⟨.initial,Or.inl rfl,Frame.initial root pub⟩
    | exact ⟨.reseed,Or.inr (Or.inl rfl),Frame.reseed s⟩
    | exact ⟨.advance,Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl)))),Frame.advance s⟩
    | exact ⟨.semantic,Or.inr (Or.inr (Or.inl rfl)),Frame.semantic s 8 0 0 (List.replicate 0 0) (by rfl) List.length_replicate⟩
    | exact ⟨.opening,Or.inr (Or.inr (Or.inr (Or.inl rfl))),Frame.opening s 8 0 (List.replicate 0 0) (by rfl) List.length_replicate⟩
  · first
    | exact ⟨.initial,Or.inl rfl,Frame.initial root pub⟩
    | exact ⟨.reseed,Or.inr (Or.inl rfl),Frame.reseed s⟩
    | exact ⟨.advance,Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl)))),Frame.advance s⟩
    | exact ⟨.semantic,Or.inr (Or.inr (Or.inl rfl)),Frame.semantic s 8 0 0 (List.replicate 0 0) (by rfl) List.length_replicate⟩
    | exact ⟨.opening,Or.inr (Or.inr (Or.inr (Or.inl rfl))),Frame.opening s 8 0 (List.replicate 0 0) (by rfl) List.length_replicate⟩
  · first
    | exact ⟨.initial,Or.inl rfl,Frame.initial root pub⟩
    | exact ⟨.reseed,Or.inr (Or.inl rfl),Frame.reseed s⟩
    | exact ⟨.advance,Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl)))),Frame.advance s⟩
    | exact ⟨.semantic,Or.inr (Or.inr (Or.inl rfl)),Frame.semantic s 9 0 0 (List.replicate 0 0) (by rfl) List.length_replicate⟩
    | exact ⟨.opening,Or.inr (Or.inr (Or.inr (Or.inl rfl))),Frame.opening s 9 0 (List.replicate 0 0) (by rfl) List.length_replicate⟩
  · first
    | exact ⟨.initial,Or.inl rfl,Frame.initial root pub⟩
    | exact ⟨.reseed,Or.inr (Or.inl rfl),Frame.reseed s⟩
    | exact ⟨.advance,Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl)))),Frame.advance s⟩
    | exact ⟨.semantic,Or.inr (Or.inr (Or.inl rfl)),Frame.semantic s 9 0 0 (List.replicate 0 0) (by rfl) List.length_replicate⟩
    | exact ⟨.opening,Or.inr (Or.inr (Or.inr (Or.inl rfl))),Frame.opening s 9 0 (List.replicate 0 0) (by rfl) List.length_replicate⟩
  · first
    | exact ⟨.initial,Or.inl rfl,Frame.initial root pub⟩
    | exact ⟨.reseed,Or.inr (Or.inl rfl),Frame.reseed s⟩
    | exact ⟨.advance,Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl)))),Frame.advance s⟩
    | exact ⟨.semantic,Or.inr (Or.inr (Or.inl rfl)),Frame.semantic s 10 0 0 (List.replicate 0 0) (by rfl) List.length_replicate⟩
    | exact ⟨.opening,Or.inr (Or.inr (Or.inr (Or.inl rfl))),Frame.opening s 10 0 (List.replicate 0 0) (by rfl) List.length_replicate⟩
  · first
    | exact ⟨.initial,Or.inl rfl,Frame.initial root pub⟩
    | exact ⟨.reseed,Or.inr (Or.inl rfl),Frame.reseed s⟩
    | exact ⟨.advance,Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl)))),Frame.advance s⟩
    | exact ⟨.semantic,Or.inr (Or.inr (Or.inl rfl)),Frame.semantic s 10 0 0 (List.replicate 0 0) (by rfl) List.length_replicate⟩
    | exact ⟨.opening,Or.inr (Or.inr (Or.inr (Or.inl rfl))),Frame.opening s 10 0 (List.replicate 0 0) (by rfl) List.length_replicate⟩
  · first
    | exact ⟨.initial,Or.inl rfl,Frame.initial root pub⟩
    | exact ⟨.reseed,Or.inr (Or.inl rfl),Frame.reseed s⟩
    | exact ⟨.advance,Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl)))),Frame.advance s⟩
    | exact ⟨.semantic,Or.inr (Or.inr (Or.inl rfl)),Frame.semantic s 11 0 0 (List.replicate 0 0) (by rfl) List.length_replicate⟩
    | exact ⟨.opening,Or.inr (Or.inr (Or.inr (Or.inl rfl))),Frame.opening s 11 0 (List.replicate 0 0) (by rfl) List.length_replicate⟩
  · first
    | exact ⟨.initial,Or.inl rfl,Frame.initial root pub⟩
    | exact ⟨.reseed,Or.inr (Or.inl rfl),Frame.reseed s⟩
    | exact ⟨.advance,Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl)))),Frame.advance s⟩
    | exact ⟨.semantic,Or.inr (Or.inr (Or.inl rfl)),Frame.semantic s 11 0 0 (List.replicate 0 0) (by rfl) List.length_replicate⟩
    | exact ⟨.opening,Or.inr (Or.inr (Or.inr (Or.inl rfl))),Frame.opening s 11 0 (List.replicate 0 0) (by rfl) List.length_replicate⟩
  · first
    | exact ⟨.initial,Or.inl rfl,Frame.initial root pub⟩
    | exact ⟨.reseed,Or.inr (Or.inl rfl),Frame.reseed s⟩
    | exact ⟨.advance,Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl)))),Frame.advance s⟩
    | exact ⟨.semantic,Or.inr (Or.inr (Or.inl rfl)),Frame.semantic s 12 0 0 (List.replicate 0 0) (by rfl) List.length_replicate⟩
    | exact ⟨.opening,Or.inr (Or.inr (Or.inr (Or.inl rfl))),Frame.opening s 12 0 (List.replicate 0 0) (by rfl) List.length_replicate⟩
  · first
    | exact ⟨.initial,Or.inl rfl,Frame.initial root pub⟩
    | exact ⟨.reseed,Or.inr (Or.inl rfl),Frame.reseed s⟩
    | exact ⟨.advance,Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl)))),Frame.advance s⟩
    | exact ⟨.semantic,Or.inr (Or.inr (Or.inl rfl)),Frame.semantic s 12 0 0 (List.replicate 0 0) (by rfl) List.length_replicate⟩
    | exact ⟨.opening,Or.inr (Or.inr (Or.inr (Or.inl rfl))),Frame.opening s 12 0 (List.replicate 0 0) (by rfl) List.length_replicate⟩
  · first
    | exact ⟨.initial,Or.inl rfl,Frame.initial root pub⟩
    | exact ⟨.reseed,Or.inr (Or.inl rfl),Frame.reseed s⟩
    | exact ⟨.advance,Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl)))),Frame.advance s⟩
    | exact ⟨.semantic,Or.inr (Or.inr (Or.inl rfl)),Frame.semantic s 13 0 0 (List.replicate 0 0) (by rfl) List.length_replicate⟩
    | exact ⟨.opening,Or.inr (Or.inr (Or.inr (Or.inl rfl))),Frame.opening s 13 0 (List.replicate 0 0) (by rfl) List.length_replicate⟩
  · first
    | exact ⟨.initial,Or.inl rfl,Frame.initial root pub⟩
    | exact ⟨.reseed,Or.inr (Or.inl rfl),Frame.reseed s⟩
    | exact ⟨.advance,Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl)))),Frame.advance s⟩
    | exact ⟨.semantic,Or.inr (Or.inr (Or.inl rfl)),Frame.semantic s 13 0 0 (List.replicate 0 0) (by rfl) List.length_replicate⟩
    | exact ⟨.opening,Or.inr (Or.inr (Or.inr (Or.inl rfl))),Frame.opening s 13 0 (List.replicate 0 0) (by rfl) List.length_replicate⟩
  · first
    | exact ⟨.initial,Or.inl rfl,Frame.initial root pub⟩
    | exact ⟨.reseed,Or.inr (Or.inl rfl),Frame.reseed s⟩
    | exact ⟨.advance,Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl)))),Frame.advance s⟩
    | exact ⟨.semantic,Or.inr (Or.inr (Or.inl rfl)),Frame.semantic s 14 32 3 (List.replicate 32 0) (by rfl) List.length_replicate⟩
    | exact ⟨.opening,Or.inr (Or.inr (Or.inr (Or.inl rfl))),Frame.opening s 14 32 (List.replicate 32 0) (by rfl) List.length_replicate⟩
  · first
    | exact ⟨.initial,Or.inl rfl,Frame.initial root pub⟩
    | exact ⟨.reseed,Or.inr (Or.inl rfl),Frame.reseed s⟩
    | exact ⟨.advance,Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl)))),Frame.advance s⟩
    | exact ⟨.semantic,Or.inr (Or.inr (Or.inl rfl)),Frame.semantic s 14 0 0 (List.replicate 0 0) (by rfl) List.length_replicate⟩
    | exact ⟨.opening,Or.inr (Or.inr (Or.inr (Or.inl rfl))),Frame.opening s 14 0 (List.replicate 0 0) (by rfl) List.length_replicate⟩
  · first
    | exact ⟨.initial,Or.inl rfl,Frame.initial root pub⟩
    | exact ⟨.reseed,Or.inr (Or.inl rfl),Frame.reseed s⟩
    | exact ⟨.advance,Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl)))),Frame.advance s⟩
    | exact ⟨.semantic,Or.inr (Or.inr (Or.inl rfl)),Frame.semantic s 15 896 2 (List.replicate 896 0) (by rfl) List.length_replicate⟩
    | exact ⟨.opening,Or.inr (Or.inr (Or.inr (Or.inl rfl))),Frame.opening s 15 896 (List.replicate 896 0) (by rfl) List.length_replicate⟩
  · first
    | exact ⟨.initial,Or.inl rfl,Frame.initial root pub⟩
    | exact ⟨.reseed,Or.inr (Or.inl rfl),Frame.reseed s⟩
    | exact ⟨.advance,Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl)))),Frame.advance s⟩
    | exact ⟨.semantic,Or.inr (Or.inr (Or.inl rfl)),Frame.semantic s 15 896 2 (List.replicate 896 0) (by rfl) List.length_replicate⟩
    | exact ⟨.opening,Or.inr (Or.inr (Or.inr (Or.inl rfl))),Frame.opening s 15 896 (List.replicate 896 0) (by rfl) List.length_replicate⟩
  · first
    | exact ⟨.initial,Or.inl rfl,Frame.initial root pub⟩
    | exact ⟨.reseed,Or.inr (Or.inl rfl),Frame.reseed s⟩
    | exact ⟨.advance,Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl)))),Frame.advance s⟩
    | exact ⟨.semantic,Or.inr (Or.inr (Or.inl rfl)),Frame.semantic s 16 896 2 (List.replicate 896 0) (by rfl) List.length_replicate⟩
    | exact ⟨.opening,Or.inr (Or.inr (Or.inr (Or.inl rfl))),Frame.opening s 16 896 (List.replicate 896 0) (by rfl) List.length_replicate⟩
  · first
    | exact ⟨.initial,Or.inl rfl,Frame.initial root pub⟩
    | exact ⟨.reseed,Or.inr (Or.inl rfl),Frame.reseed s⟩
    | exact ⟨.advance,Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl)))),Frame.advance s⟩
    | exact ⟨.semantic,Or.inr (Or.inr (Or.inl rfl)),Frame.semantic s 16 896 2 (List.replicate 896 0) (by rfl) List.length_replicate⟩
    | exact ⟨.opening,Or.inr (Or.inr (Or.inr (Or.inl rfl))),Frame.opening s 16 896 (List.replicate 896 0) (by rfl) List.length_replicate⟩
  · first
    | exact ⟨.initial,Or.inl rfl,Frame.initial root pub⟩
    | exact ⟨.reseed,Or.inr (Or.inl rfl),Frame.reseed s⟩
    | exact ⟨.advance,Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl)))),Frame.advance s⟩
    | exact ⟨.semantic,Or.inr (Or.inr (Or.inl rfl)),Frame.semantic s 17 896 2 (List.replicate 896 0) (by rfl) List.length_replicate⟩
    | exact ⟨.opening,Or.inr (Or.inr (Or.inr (Or.inl rfl))),Frame.opening s 17 896 (List.replicate 896 0) (by rfl) List.length_replicate⟩
  · first
    | exact ⟨.initial,Or.inl rfl,Frame.initial root pub⟩
    | exact ⟨.reseed,Or.inr (Or.inl rfl),Frame.reseed s⟩
    | exact ⟨.advance,Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl)))),Frame.advance s⟩
    | exact ⟨.semantic,Or.inr (Or.inr (Or.inl rfl)),Frame.semantic s 17 896 2 (List.replicate 896 0) (by rfl) List.length_replicate⟩
    | exact ⟨.opening,Or.inr (Or.inr (Or.inr (Or.inl rfl))),Frame.opening s 17 896 (List.replicate 896 0) (by rfl) List.length_replicate⟩
  · first
    | exact ⟨.initial,Or.inl rfl,Frame.initial root pub⟩
    | exact ⟨.reseed,Or.inr (Or.inl rfl),Frame.reseed s⟩
    | exact ⟨.advance,Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl)))),Frame.advance s⟩
    | exact ⟨.semantic,Or.inr (Or.inr (Or.inl rfl)),Frame.semantic s 18 896 2 (List.replicate 896 0) (by rfl) List.length_replicate⟩
    | exact ⟨.opening,Or.inr (Or.inr (Or.inr (Or.inl rfl))),Frame.opening s 18 896 (List.replicate 896 0) (by rfl) List.length_replicate⟩
  · first
    | exact ⟨.initial,Or.inl rfl,Frame.initial root pub⟩
    | exact ⟨.reseed,Or.inr (Or.inl rfl),Frame.reseed s⟩
    | exact ⟨.advance,Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl)))),Frame.advance s⟩
    | exact ⟨.semantic,Or.inr (Or.inr (Or.inl rfl)),Frame.semantic s 18 896 2 (List.replicate 896 0) (by rfl) List.length_replicate⟩
    | exact ⟨.opening,Or.inr (Or.inr (Or.inr (Or.inl rfl))),Frame.opening s 18 896 (List.replicate 896 0) (by rfl) List.length_replicate⟩
  · first
    | exact ⟨.initial,Or.inl rfl,Frame.initial root pub⟩
    | exact ⟨.reseed,Or.inr (Or.inl rfl),Frame.reseed s⟩
    | exact ⟨.advance,Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl)))),Frame.advance s⟩
    | exact ⟨.semantic,Or.inr (Or.inr (Or.inl rfl)),Frame.semantic s 19 896 2 (List.replicate 896 0) (by rfl) List.length_replicate⟩
    | exact ⟨.opening,Or.inr (Or.inr (Or.inr (Or.inl rfl))),Frame.opening s 19 896 (List.replicate 896 0) (by rfl) List.length_replicate⟩
  · first
    | exact ⟨.initial,Or.inl rfl,Frame.initial root pub⟩
    | exact ⟨.reseed,Or.inr (Or.inl rfl),Frame.reseed s⟩
    | exact ⟨.advance,Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl)))),Frame.advance s⟩
    | exact ⟨.semantic,Or.inr (Or.inr (Or.inl rfl)),Frame.semantic s 19 896 2 (List.replicate 896 0) (by rfl) List.length_replicate⟩
    | exact ⟨.opening,Or.inr (Or.inr (Or.inr (Or.inl rfl))),Frame.opening s 19 896 (List.replicate 896 0) (by rfl) List.length_replicate⟩
  · first
    | exact ⟨.initial,Or.inl rfl,Frame.initial root pub⟩
    | exact ⟨.reseed,Or.inr (Or.inl rfl),Frame.reseed s⟩
    | exact ⟨.advance,Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl)))),Frame.advance s⟩
    | exact ⟨.semantic,Or.inr (Or.inr (Or.inl rfl)),Frame.semantic s 20 896 2 (List.replicate 896 0) (by rfl) List.length_replicate⟩
    | exact ⟨.opening,Or.inr (Or.inr (Or.inr (Or.inl rfl))),Frame.opening s 20 896 (List.replicate 896 0) (by rfl) List.length_replicate⟩
  · first
    | exact ⟨.initial,Or.inl rfl,Frame.initial root pub⟩
    | exact ⟨.reseed,Or.inr (Or.inl rfl),Frame.reseed s⟩
    | exact ⟨.advance,Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl)))),Frame.advance s⟩
    | exact ⟨.semantic,Or.inr (Or.inr (Or.inl rfl)),Frame.semantic s 20 896 2 (List.replicate 896 0) (by rfl) List.length_replicate⟩
    | exact ⟨.opening,Or.inr (Or.inr (Or.inr (Or.inl rfl))),Frame.opening s 20 896 (List.replicate 896 0) (by rfl) List.length_replicate⟩
  · first
    | exact ⟨.initial,Or.inl rfl,Frame.initial root pub⟩
    | exact ⟨.reseed,Or.inr (Or.inl rfl),Frame.reseed s⟩
    | exact ⟨.advance,Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl)))),Frame.advance s⟩
    | exact ⟨.semantic,Or.inr (Or.inr (Or.inl rfl)),Frame.semantic s 21 896 2 (List.replicate 896 0) (by rfl) List.length_replicate⟩
    | exact ⟨.opening,Or.inr (Or.inr (Or.inr (Or.inl rfl))),Frame.opening s 21 896 (List.replicate 896 0) (by rfl) List.length_replicate⟩
  · first
    | exact ⟨.initial,Or.inl rfl,Frame.initial root pub⟩
    | exact ⟨.reseed,Or.inr (Or.inl rfl),Frame.reseed s⟩
    | exact ⟨.advance,Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl)))),Frame.advance s⟩
    | exact ⟨.semantic,Or.inr (Or.inr (Or.inl rfl)),Frame.semantic s 21 896 2 (List.replicate 896 0) (by rfl) List.length_replicate⟩
    | exact ⟨.opening,Or.inr (Or.inr (Or.inr (Or.inl rfl))),Frame.opening s 21 896 (List.replicate 896 0) (by rfl) List.length_replicate⟩
  · first
    | exact ⟨.initial,Or.inl rfl,Frame.initial root pub⟩
    | exact ⟨.reseed,Or.inr (Or.inl rfl),Frame.reseed s⟩
    | exact ⟨.advance,Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl)))),Frame.advance s⟩
    | exact ⟨.semantic,Or.inr (Or.inr (Or.inl rfl)),Frame.semantic s 22 896 2 (List.replicate 896 0) (by rfl) List.length_replicate⟩
    | exact ⟨.opening,Or.inr (Or.inr (Or.inr (Or.inl rfl))),Frame.opening s 22 896 (List.replicate 896 0) (by rfl) List.length_replicate⟩
  · first
    | exact ⟨.initial,Or.inl rfl,Frame.initial root pub⟩
    | exact ⟨.reseed,Or.inr (Or.inl rfl),Frame.reseed s⟩
    | exact ⟨.advance,Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl)))),Frame.advance s⟩
    | exact ⟨.semantic,Or.inr (Or.inr (Or.inl rfl)),Frame.semantic s 22 896 2 (List.replicate 896 0) (by rfl) List.length_replicate⟩
    | exact ⟨.opening,Or.inr (Or.inr (Or.inr (Or.inl rfl))),Frame.opening s 22 896 (List.replicate 896 0) (by rfl) List.length_replicate⟩
  · first
    | exact ⟨.initial,Or.inl rfl,Frame.initial root pub⟩
    | exact ⟨.reseed,Or.inr (Or.inl rfl),Frame.reseed s⟩
    | exact ⟨.advance,Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl)))),Frame.advance s⟩
    | exact ⟨.semantic,Or.inr (Or.inr (Or.inl rfl)),Frame.semantic s 23 896 2 (List.replicate 896 0) (by rfl) List.length_replicate⟩
    | exact ⟨.opening,Or.inr (Or.inr (Or.inr (Or.inl rfl))),Frame.opening s 23 896 (List.replicate 896 0) (by rfl) List.length_replicate⟩
  · first
    | exact ⟨.initial,Or.inl rfl,Frame.initial root pub⟩
    | exact ⟨.reseed,Or.inr (Or.inl rfl),Frame.reseed s⟩
    | exact ⟨.advance,Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl)))),Frame.advance s⟩
    | exact ⟨.semantic,Or.inr (Or.inr (Or.inl rfl)),Frame.semantic s 23 896 2 (List.replicate 896 0) (by rfl) List.length_replicate⟩
    | exact ⟨.opening,Or.inr (Or.inr (Or.inr (Or.inl rfl))),Frame.opening s 23 896 (List.replicate 896 0) (by rfl) List.length_replicate⟩
  · first
    | exact ⟨.initial,Or.inl rfl,Frame.initial root pub⟩
    | exact ⟨.reseed,Or.inr (Or.inl rfl),Frame.reseed s⟩
    | exact ⟨.advance,Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl)))),Frame.advance s⟩
    | exact ⟨.semantic,Or.inr (Or.inr (Or.inl rfl)),Frame.semantic s 24 896 2 (List.replicate 896 0) (by rfl) List.length_replicate⟩
    | exact ⟨.opening,Or.inr (Or.inr (Or.inr (Or.inl rfl))),Frame.opening s 24 896 (List.replicate 896 0) (by rfl) List.length_replicate⟩
  · first
    | exact ⟨.initial,Or.inl rfl,Frame.initial root pub⟩
    | exact ⟨.reseed,Or.inr (Or.inl rfl),Frame.reseed s⟩
    | exact ⟨.advance,Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl)))),Frame.advance s⟩
    | exact ⟨.semantic,Or.inr (Or.inr (Or.inl rfl)),Frame.semantic s 24 0 0 (List.replicate 0 0) (by rfl) List.length_replicate⟩
    | exact ⟨.opening,Or.inr (Or.inr (Or.inr (Or.inl rfl))),Frame.opening s 24 0 (List.replicate 0 0) (by rfl) List.length_replicate⟩
  · first
    | exact ⟨.initial,Or.inl rfl,Frame.initial root pub⟩
    | exact ⟨.reseed,Or.inr (Or.inl rfl),Frame.reseed s⟩
    | exact ⟨.advance,Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl)))),Frame.advance s⟩
    | exact ⟨.semantic,Or.inr (Or.inr (Or.inl rfl)),Frame.semantic s 25 3712 4 (List.replicate 3712 0) (by rfl) List.length_replicate⟩
    | exact ⟨.opening,Or.inr (Or.inr (Or.inr (Or.inl rfl))),Frame.opening s 25 3712 (List.replicate 3712 0) (by rfl) List.length_replicate⟩
  · first
    | exact ⟨.initial,Or.inl rfl,Frame.initial root pub⟩
    | exact ⟨.reseed,Or.inr (Or.inl rfl),Frame.reseed s⟩
    | exact ⟨.advance,Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl)))),Frame.advance s⟩
    | exact ⟨.semantic,Or.inr (Or.inr (Or.inl rfl)),Frame.semantic s 25 0 0 (List.replicate 0 0) (by rfl) List.length_replicate⟩
    | exact ⟨.opening,Or.inr (Or.inr (Or.inr (Or.inl rfl))),Frame.opening s 25 0 (List.replicate 0 0) (by rfl) List.length_replicate⟩
  · first
    | exact ⟨.initial,Or.inl rfl,Frame.initial root pub⟩
    | exact ⟨.reseed,Or.inr (Or.inl rfl),Frame.reseed s⟩
    | exact ⟨.advance,Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl)))),Frame.advance s⟩
    | exact ⟨.semantic,Or.inr (Or.inr (Or.inl rfl)),Frame.semantic s 26 928 5 (List.replicate 928 0) (by rfl) List.length_replicate⟩
    | exact ⟨.opening,Or.inr (Or.inr (Or.inr (Or.inl rfl))),Frame.opening s 26 928 (List.replicate 928 0) (by rfl) List.length_replicate⟩
  · first
    | exact ⟨.initial,Or.inl rfl,Frame.initial root pub⟩
    | exact ⟨.reseed,Or.inr (Or.inl rfl),Frame.reseed s⟩
    | exact ⟨.advance,Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl)))),Frame.advance s⟩
    | exact ⟨.semantic,Or.inr (Or.inr (Or.inl rfl)),Frame.semantic s 26 0 0 (List.replicate 0 0) (by rfl) List.length_replicate⟩
    | exact ⟨.opening,Or.inr (Or.inr (Or.inr (Or.inl rfl))),Frame.opening s 26 0 (List.replicate 0 0) (by rfl) List.length_replicate⟩
  · first
    | exact ⟨.initial,Or.inl rfl,Frame.initial root pub⟩
    | exact ⟨.reseed,Or.inr (Or.inl rfl),Frame.reseed s⟩
    | exact ⟨.advance,Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl)))),Frame.advance s⟩
    | exact ⟨.semantic,Or.inr (Or.inr (Or.inl rfl)),Frame.semantic s 26 0 0 (List.replicate 0 0) (by rfl) List.length_replicate⟩
    | exact ⟨.opening,Or.inr (Or.inr (Or.inr (Or.inl rfl))),Frame.opening s 26 0 (List.replicate 0 0) (by rfl) List.length_replicate⟩
  · first
    | exact ⟨.initial,Or.inl rfl,Frame.initial root pub⟩
    | exact ⟨.reseed,Or.inr (Or.inl rfl),Frame.reseed s⟩
    | exact ⟨.advance,Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl)))),Frame.advance s⟩
    | exact ⟨.semantic,Or.inr (Or.inr (Or.inl rfl)),Frame.semantic s 27 928 0 (List.replicate 928 0) (by rfl) List.length_replicate⟩
    | exact ⟨.opening,Or.inr (Or.inr (Or.inr (Or.inl rfl))),Frame.opening s 27 928 (List.replicate 928 0) (by rfl) List.length_replicate⟩
  · first
    | exact ⟨.initial,Or.inl rfl,Frame.initial root pub⟩
    | exact ⟨.reseed,Or.inr (Or.inl rfl),Frame.reseed s⟩
    | exact ⟨.advance,Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl)))),Frame.advance s⟩
    | exact ⟨.semantic,Or.inr (Or.inr (Or.inl rfl)),Frame.semantic s 27 0 0 (List.replicate 0 0) (by rfl) List.length_replicate⟩
    | exact ⟨.opening,Or.inr (Or.inr (Or.inr (Or.inl rfl))),Frame.opening s 27 0 (List.replicate 0 0) (by rfl) List.length_replicate⟩
  · first
    | exact ⟨.initial,Or.inl rfl,Frame.initial root pub⟩
    | exact ⟨.reseed,Or.inr (Or.inl rfl),Frame.reseed s⟩
    | exact ⟨.advance,Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl)))),Frame.advance s⟩
    | exact ⟨.semantic,Or.inr (Or.inr (Or.inl rfl)),Frame.semantic s 28 32 0 (List.replicate 32 0) (by rfl) List.length_replicate⟩
    | exact ⟨.opening,Or.inr (Or.inr (Or.inr (Or.inl rfl))),Frame.opening s 28 32 (List.replicate 32 0) (by rfl) List.length_replicate⟩
  · first
    | exact ⟨.initial,Or.inl rfl,Frame.initial root pub⟩
    | exact ⟨.reseed,Or.inr (Or.inl rfl),Frame.reseed s⟩
    | exact ⟨.advance,Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl)))),Frame.advance s⟩
    | exact ⟨.semantic,Or.inr (Or.inr (Or.inl rfl)),Frame.semantic s 28 0 0 (List.replicate 0 0) (by rfl) List.length_replicate⟩
    | exact ⟨.opening,Or.inr (Or.inr (Or.inr (Or.inl rfl))),Frame.opening s 28 0 (List.replicate 0 0) (by rfl) List.length_replicate⟩
  · first
    | exact ⟨.initial,Or.inl rfl,Frame.initial root pub⟩
    | exact ⟨.reseed,Or.inr (Or.inl rfl),Frame.reseed s⟩
    | exact ⟨.advance,Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl)))),Frame.advance s⟩
    | exact ⟨.semantic,Or.inr (Or.inr (Or.inl rfl)),Frame.semantic s 29 224 0 (List.replicate 224 0) (by rfl) List.length_replicate⟩
    | exact ⟨.opening,Or.inr (Or.inr (Or.inr (Or.inl rfl))),Frame.opening s 29 224 (List.replicate 224 0) (by rfl) List.length_replicate⟩
  · first
    | exact ⟨.initial,Or.inl rfl,Frame.initial root pub⟩
    | exact ⟨.reseed,Or.inr (Or.inl rfl),Frame.reseed s⟩
    | exact ⟨.advance,Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl)))),Frame.advance s⟩
    | exact ⟨.semantic,Or.inr (Or.inr (Or.inl rfl)),Frame.semantic s 29 0 0 (List.replicate 0 0) (by rfl) List.length_replicate⟩
    | exact ⟨.opening,Or.inr (Or.inr (Or.inr (Or.inl rfl))),Frame.opening s 29 0 (List.replicate 0 0) (by rfl) List.length_replicate⟩
  · first
    | exact ⟨.initial,Or.inl rfl,Frame.initial root pub⟩
    | exact ⟨.reseed,Or.inr (Or.inl rfl),Frame.reseed s⟩
    | exact ⟨.advance,Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl)))),Frame.advance s⟩
    | exact ⟨.semantic,Or.inr (Or.inr (Or.inl rfl)),Frame.semantic s 30 256 0 (List.replicate 256 0) (by rfl) List.length_replicate⟩
    | exact ⟨.opening,Or.inr (Or.inr (Or.inr (Or.inl rfl))),Frame.opening s 30 256 (List.replicate 256 0) (by rfl) List.length_replicate⟩
  · first
    | exact ⟨.initial,Or.inl rfl,Frame.initial root pub⟩
    | exact ⟨.reseed,Or.inr (Or.inl rfl),Frame.reseed s⟩
    | exact ⟨.advance,Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl)))),Frame.advance s⟩
    | exact ⟨.semantic,Or.inr (Or.inr (Or.inl rfl)),Frame.semantic s 30 0 0 (List.replicate 0 0) (by rfl) List.length_replicate⟩
    | exact ⟨.opening,Or.inr (Or.inr (Or.inr (Or.inl rfl))),Frame.opening s 30 0 (List.replicate 0 0) (by rfl) List.length_replicate⟩
  · first
    | exact ⟨.initial,Or.inl rfl,Frame.initial root pub⟩
    | exact ⟨.reseed,Or.inr (Or.inl rfl),Frame.reseed s⟩
    | exact ⟨.advance,Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl)))),Frame.advance s⟩
    | exact ⟨.semantic,Or.inr (Or.inr (Or.inl rfl)),Frame.semantic s 31 2048 0 (List.replicate 2048 0) (by rfl) List.length_replicate⟩
    | exact ⟨.opening,Or.inr (Or.inr (Or.inr (Or.inl rfl))),Frame.opening s 31 2048 (List.replicate 2048 0) (by rfl) List.length_replicate⟩
  · first
    | exact ⟨.initial,Or.inl rfl,Frame.initial root pub⟩
    | exact ⟨.reseed,Or.inr (Or.inl rfl),Frame.reseed s⟩
    | exact ⟨.advance,Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl)))),Frame.advance s⟩
    | exact ⟨.semantic,Or.inr (Or.inr (Or.inl rfl)),Frame.semantic s 31 0 0 (List.replicate 0 0) (by rfl) List.length_replicate⟩
    | exact ⟨.opening,Or.inr (Or.inr (Or.inr (Or.inl rfl))),Frame.opening s 31 0 (List.replicate 0 0) (by rfl) List.length_replicate⟩
  · first
    | exact ⟨.initial,Or.inl rfl,Frame.initial root pub⟩
    | exact ⟨.reseed,Or.inr (Or.inl rfl),Frame.reseed s⟩
    | exact ⟨.advance,Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl)))),Frame.advance s⟩
    | exact ⟨.semantic,Or.inr (Or.inr (Or.inl rfl)),Frame.semantic s 32 0 0 (List.replicate 0 0) (by rfl) List.length_replicate⟩
    | exact ⟨.opening,Or.inr (Or.inr (Or.inr (Or.inl rfl))),Frame.opening s 32 0 (List.replicate 0 0) (by rfl) List.length_replicate⟩
  · first
    | exact ⟨.initial,Or.inl rfl,Frame.initial root pub⟩
    | exact ⟨.reseed,Or.inr (Or.inl rfl),Frame.reseed s⟩
    | exact ⟨.advance,Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl)))),Frame.advance s⟩
    | exact ⟨.semantic,Or.inr (Or.inr (Or.inl rfl)),Frame.semantic s 32 0 0 (List.replicate 0 0) (by rfl) List.length_replicate⟩
    | exact ⟨.opening,Or.inr (Or.inr (Or.inr (Or.inl rfl))),Frame.opening s 32 0 (List.replicate 0 0) (by rfl) List.length_replicate⟩
  · first
    | exact ⟨.initial,Or.inl rfl,Frame.initial root pub⟩
    | exact ⟨.reseed,Or.inr (Or.inl rfl),Frame.reseed s⟩
    | exact ⟨.advance,Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl)))),Frame.advance s⟩
    | exact ⟨.semantic,Or.inr (Or.inr (Or.inl rfl)),Frame.semantic s 33 0 0 (List.replicate 0 0) (by rfl) List.length_replicate⟩
    | exact ⟨.opening,Or.inr (Or.inr (Or.inr (Or.inl rfl))),Frame.opening s 33 0 (List.replicate 0 0) (by rfl) List.length_replicate⟩
  · first
    | exact ⟨.initial,Or.inl rfl,Frame.initial root pub⟩
    | exact ⟨.reseed,Or.inr (Or.inl rfl),Frame.reseed s⟩
    | exact ⟨.advance,Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl)))),Frame.advance s⟩
    | exact ⟨.semantic,Or.inr (Or.inr (Or.inl rfl)),Frame.semantic s 33 0 0 (List.replicate 0 0) (by rfl) List.length_replicate⟩
    | exact ⟨.opening,Or.inr (Or.inr (Or.inr (Or.inl rfl))),Frame.opening s 33 0 (List.replicate 0 0) (by rfl) List.length_replicate⟩
  · first
    | exact ⟨.initial,Or.inl rfl,Frame.initial root pub⟩
    | exact ⟨.reseed,Or.inr (Or.inl rfl),Frame.reseed s⟩
    | exact ⟨.advance,Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl)))),Frame.advance s⟩
    | exact ⟨.semantic,Or.inr (Or.inr (Or.inl rfl)),Frame.semantic s 34 0 0 (List.replicate 0 0) (by rfl) List.length_replicate⟩
    | exact ⟨.opening,Or.inr (Or.inr (Or.inr (Or.inl rfl))),Frame.opening s 34 0 (List.replicate 0 0) (by rfl) List.length_replicate⟩
  · first
    | exact ⟨.initial,Or.inl rfl,Frame.initial root pub⟩
    | exact ⟨.reseed,Or.inr (Or.inl rfl),Frame.reseed s⟩
    | exact ⟨.advance,Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl)))),Frame.advance s⟩
    | exact ⟨.semantic,Or.inr (Or.inr (Or.inl rfl)),Frame.semantic s 34 0 0 (List.replicate 0 0) (by rfl) List.length_replicate⟩
    | exact ⟨.opening,Or.inr (Or.inr (Or.inr (Or.inl rfl))),Frame.opening s 34 0 (List.replicate 0 0) (by rfl) List.length_replicate⟩

theorem chain_prepend (x : Public) (before log : List (Bytes × State))
    (root : State) (p : Nat → Bytes) (n j : Nat) (s : State)
    (chain : Round77.ChainAt x log root p n j s) :
    Round77.ChainAt x (before ++ log) root p n (before.length+j) s := by
  induction chain with
  | start j s read =>
    exact .start _ s (by simpa using (show (before ++ log)[before.length+j]? = _ from by simp [List.getElem?_append,read]))
  | step n j k s t prior earlier bound read ih =>
    exact .step n _ _ s t ih (by omega) bound (by simp [List.getElem?_append,read])
  | resume32 n j k s t prior selected earlier read ih =>
    exact .resume32 n _ _ s t ih selected (by omega) (by simp [List.getElem?_append,read])

theorem build_chain_prefix (K : Bytes → State) (x : Public) (root : State)
    (p : Nat → Bytes) (n N : Nat) (le : n ≤ N) (bound : N ≤ 88) :
    Round77.ChainAt x (Round77.buildLog K x root p N) root p n n
      (Round77.buildState K x root p n) := by
  induction N with
  | zero => have eq : n = 0 := by omega; subst n; exact Round77.build_chain K x root p 0 (by omega)
  | succ N ih =>
    by_cases eq : n = N+1
    · subst n; exact Round77.build_chain K x root p (N+1) bound
    · exact Round77.chain_append x _ _ root p n n _ (ih (by omega) (by omega))

theorem build_read (K : Bytes → State) (x : Public) (root : State)
    (p : Nat → Bytes) (N i : Nat) (a : Bytes) (v : State)
    (hit : (Round77.buildLog K x root p N)[i]? = some (a,v)) :
    i ≤ N ∧ v = Round77.buildState K x root p i ∧
      (i = 0 ∧ a = Fixed.semanticStartAddress x root ∨
       ∃ j, i = j+1 ∧ a = Round77.producingInput x root p i
          (Round77.buildState K x root p j)) := by
  induction N with
  | zero =>
    cases i with
    | zero => have eq := Option.some.inj hit; exact ⟨by omega,(congrArg Prod.snd eq).symm,Or.inl ⟨rfl,(congrArg Prod.fst eq).symm⟩⟩
    | succ i => simp [Round77.buildLog] at hit
  | succ N ih =>
    by_cases before : i < (Round77.buildLog K x root p N).length
    · rw [Round77.buildLog,List.getElem?_append_left before] at hit
      obtain ⟨le,eq,addr⟩ := ih hit
      exact ⟨by omega,eq,addr⟩
    · have len := Round77.build_length K x root p N
      have endbound := (List.getElem?_eq_some_iff.mp hit).1
      simp only [Round77.buildLog,List.length_append,List.length_singleton,len] at endbound
      have eqi : i = N+1 := by omega
      subst i
      rw [Round77.buildLog] at hit
      have eq : (Round77.producingInput x root p (N+1) (Round77.buildState K x root p N),
          Round77.buildState K x root p (N+1)) = (a,v) := by
        simpa [List.getElem?_append,len] using hit
      exact ⟨by omega,(congrArg Prod.snd eq).symm,Or.inr ⟨N,rfl,(congrArg Prod.fst eq).symm⟩⟩

#print axioms source_payloads
#print axioms producing_source
#print axioms chain_prepend
#print axioms build_chain_prefix
#print axioms build_read
end AspisRR.Round87
end
