import AspisRR57ReplayTransport

/-! Obligation 2 on the actual shared experiment. No semantic interpretation
of ordinary, cross-instance, outside or missing-label cases is performed. -/
set_option autoImplicit false
noncomputable section
namespace AspisRR.Round57
open FS AspisV8PairedCommitment
open AspisV8R19.DuplexFrames AspisV8R19.SourceDuplexStep
open AspisV8R19.MemoizedProgramLaw AspisV8R19.OracleProgramOps
open AspisRR.Repaired AspisRR.Operational
open PVSim.Round23 PVSim.Round23.Provenance
open AspisRR.VisitTrace AspisR1 OraclePortStoredExperimentC4
attribute [local instance] Classical.propDecidable

/-- Exact whole shared replay, including prior queries and cache hits. -/
theorem operational_replay (H : Bytes → State) (x0 : Public) (n c : Nat)
    (sample : Nat → Fin n → Program Bytes State Public)
    (runs : Public → History → Law SRun)
    (code : Fin n → Public → History → Program Bytes State (JointCall SRun))
    (provider : ChronologicalProviderFixed n c code)
    (law : ConditionalTableLawFixed (Round47.simulator runs) n code)
    (nc pc : Nat → Fin n) (adv : Adversary) (D : LiteralByteProtocol.Decoder) (d : Decision) :
    let T := VisitTrace.experiment D d (VisitTrace.game sample code nc pc adv 0 [] [] 0 ⟨emptyTable,[],[]⟩)
    let s := drive x0 0 Provenance.empty (scan H T)
    s.history.table = finish emptyTable (eval H (VisitTrace.erase T)).1 ∧
    s.history.log = (eval H (VisitTrace.erase T)).1 ∧
    s.ledger.map (received H) = (eval H (VisitTrace.erase T)).1 ∧
    ∀ a r, Provenance.first s.ledger a = some r ↔
      FirstAt s.ledger a r ∧ (finish emptyTable (eval H (VisitTrace.erase T)).1) a = some r.answer ∧
      report s a = some r.origin := by
  intro T s
  obtain ⟨linear,logged⟩ := operational_linear H n c sample runs code provider law nc pc adv D d
  have actual : raw (scan H T) = (eval H (VisitTrace.erase T)).1 :=
    logged.trans (congrArg Prod.fst (VisitTrace.run_projection H T))
  have consistent : ∀ av ∈ raw (scan H T), av.2 = H av.1 := by
    rw [actual]; exact FS.eval_consistent H _
  have projected := drive_projection H x0 0 Provenance.empty (scan H T) linear
    (by intro a v hv; cases hv) consistent
  have tab : s.history.table = finish emptyTable (eval H (VisitTrace.erase T)).1 := by
    change (drive x0 0 Provenance.empty (scan H T)).history.table = finish (fun _ => none) (eval H (VisitTrace.erase T)).1
    simpa only [Provenance.empty,actual] using projected.1
  have log : s.history.log = (eval H (VisitTrace.erase T)).1 := by
    simpa only [s,Provenance.empty,actual,List.nil_append] using projected.2
  refine ⟨tab,log,?_,?_⟩
  · rw [← log]
    apply received_log
    rw [log]; exact FS.eval_consistent H _
  · intro a r
    simpa only [s,← tab] using first_definer x0 (scan H T) a r

/-- Transport EVERY invocation-list index, preserving the entire private run
and its absolute event indices, with its actual prior read table and log. -/
theorem operational_invocation (H : Bytes → State) (x0 : Public) (n c : Nat)
    (sample : Nat → Fin n → Program Bytes State Public)
    (runs : Public → History → Law SRun)
    (code : Fin n → Public → History → Program Bytes State (JointCall SRun))
    (provider : ChronologicalProviderFixed n c code)
    (law : ConditionalTableLawFixed (Round47.simulator runs) n code)
    (nc pc : Nat → Fin n) (adv : Adversary) (D : LiteralByteProtocol.Decoder) (d : Decision) :
    let T := VisitTrace.experiment D d (VisitTrace.game sample code nc pc adv 0 [] [] 0 ⟨emptyTable,[],[]⟩)
    ∀ k v, (VisitTrace.run H T).2.2.2[k]? = some v →
    ∃ m before after, coordinate (scan H T) k = some m ∧ before.length = m ∧ (calls before).length = k ∧
      scan H T = before ++ Cell.call v.publicInput v.history v.call :: after ∧
      stream H T = before.map Cell.occurrence ++ .call v.call.privateRun :: after.map Cell.occurrence ∧
      (drive x0 0 Provenance.empty before).history.table = v.history.table ∧
      (drive x0 0 Provenance.empty before).history.log = v.history.log ∧
      v.call = Round47.replay v.publicInput v.history v.call.privateRun ∧
      ∀ j, v.call.privateRun.eventAt j =
        (match (stream H T)[m]? with | some (.call r) => r.eventAt j | _ => none) := by
  intro T k v atCall
  obtain ⟨m,before,after,coord,eq,len,count,embedded,events⟩ := invocation_embedding H T k v atCall
  obtain ⟨linear,logged⟩ := operational_linear H n c sample runs code provider law nc pc adv D d
  have consistent : ∀ av ∈ raw (scan H T), av.2 = H av.1 := by
    rw [logged,congrArg Prod.fst (VisitTrace.run_projection H T)]
    exact FS.eval_consistent H _
  obtain ⟨tab,log,rep⟩ := invocation_prefix H x0 _ before after _ _ _ linear consistent eq
  exact ⟨m,before,after,coord,len,count,eq,embedded,tab,log,rep,events⟩

/-- The SAME original leaf/node events from OpeningAlignment, re-keyed from
local call k to chronological occurrence m. Ghost markers retain width zero;
there is no change to the structured event list or to receivedAt. -/
theorem opening_receipts (H : Bytes → State) (x : Public) (h : History) (r : SRun)
    (k m : Nat) (id : CommitmentId) (t : Tree) (root : State) (b : Round50.TreeBuild 18)
    (index : Nat) (address : Bytes) (inputs : List Bytes)
    (aligned : Round55.OpeningAlignment H x h r k id t root b index address inputs)
    (before after : List Occurrence) (atCall : before.length = m) :
    (∃ j l fallback pole commit origin,
      r.eventAt j = some (.commit t l fallback pole commit origin) ∧
      l.instanceId = id ∧ l.position = index ∧ l.address = address ∧ l.label = H address ∧
      Round50.receivedAt x h r j address fallback = H address ∧
      (Receipt.mk m j t l).at (before ++ .call r :: after) ∧
      (Receipt.mk m j t l).owner = .owned m j ⟨id,t,index⟩) ∧
    ∀ level, level < 18 → ∃ q : NodeReceipt,
      q.call = m ∧ q.instanceId = id ∧ q.tree = t ∧ q.level = level ∧ q.index = index / 2^(level+1) ∧
      inputs[level]? = some (q.address x) ∧ q.at (before ++ .call r :: after) ∧
      ∃ fallback, Round50.receivedAt x h r q.event (q.address x) fallback = H (q.address x) := by
  constructor
  · obtain ⟨j,l,fallback,pole,commit,origin,_,instanceEq,_,pos,addr,label,event,received,_⟩ := aligned.1
    obtain ⟨es,fs,events,len⟩ := Round50.eventAt_split r j _ event
    refine ⟨j,l,fallback,pole,commit,origin,event,instanceEq,pos,addr,label,received,?_,?_⟩
    · exact ⟨before,after,r,es,fs,fallback,pole,commit,origin,rfl,atCall,events,len⟩
    · simp [Receipt.owner,instanceEq,pos]
  · intro level bound
    obtain ⟨q,le,re,fallback,pole,commit,origin,_,_,idEq,treeEq,lev,idx,input,event,received,_⟩ := aligned.2 level bound
    obtain ⟨es,fs,events,len⟩ := Round50.eventAt_split r q.event _ event
    let q' : NodeReceipt := { q with call := m }
    refine ⟨q',rfl,idEq,treeEq,lev,idx,input,?_,fallback,received⟩
    refine ⟨before,after,r,es,fs,le,re,fallback,pole,commit,origin,rfl,atCall,?_,len⟩
    simpa only [q',idEq,treeEq,lev,idx] using events

#print axioms operational_replay
#print axioms operational_invocation
#print axioms opening_receipts
end AspisRR.Round57
end
