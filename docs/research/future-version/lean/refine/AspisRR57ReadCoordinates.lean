import AspisRR57OpeningLedger

/-! Exact read coordinates for the Round56 LeafRead event, with all prior
outside reads and all structured erasure widths accounted for. -/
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

theorem callLedger_append (x : Public) (k j : Nat) (a b : List SEvent) :
    callLedger x k j (a ++ b) = callLedger x k j a ++ callLedger x k (j+a.length) b := by
  induction a generalizing j with
  | nil => simp [callLedger]
  | cons e es ih => simp [callLedger,ih,List.append_assoc,Nat.add_assoc,Nat.add_comm,Nat.add_left_comm]

/-- Within-call event j is absolute STRUCTURED j, not a read offset. -/
theorem embedded_event_coordinate (x0 : Public) (before after : List Cell)
    (x : Public) (h : History) (c : JointCall SRun) (es fs : List SEvent) (e : SEvent)
    (events : c.privateRun.events = es ++ e :: fs) (i : Nat) (q : Read)
    (read : (eventLedger x before.length es.length e)[i]? = some q) :
    let pre := drive x0 0 Provenance.empty before
    let s := drive x0 0 Provenance.empty (before ++ Cell.call x h c :: after)
    s.ledger[pre.ledger.length + (callLedger x before.length 0 es).length + i]? = some q := by
  intro pre s
  obtain ⟨more,eq⟩ := drive_extends x0 (before.length+1)
    (Provenance.advance x before.length pre (.call c.privateRun)) after
  have ledger : s.ledger = pre.ledger ++ callLedger x before.length 0 c.privateRun.events ++ more := by
    simpa only [s,drive_append,Nat.zero_add,drive,Cell.publicInput,Cell.occurrence,
      Provenance.advance,occurrenceLedger,pre] using eq
  rw [ledger,events,callLedger_append]
  simp only [Nat.zero_add,callLedger]
  have inside : i < (eventLedger x before.length es.length e).length :=
by
      by_contra bound
      rw [List.getElem?_eq_none (by omega)] at read
      contradiction
  simpa [List.getElem?_append,inside,List.append_assoc,Nat.add_assoc] using read

/-- Both the raw provenance read (including its actual owner origin) and
its RECEIVED actual-log value occupy precisely Round56.readOffset. -/
theorem operational_leaf_coordinate (H : Bytes → State) (x0 : Public) (n c : Nat)
    (sample : Nat → Fin n → Program Bytes State Public)
    (runs : Public → History → Law SRun)
    (code : Fin n → Public → History → Program Bytes State (JointCall SRun))
    (provider : ChronologicalProviderFixed n c code)
    (law : ConditionalTableLawFixed (Round47.simulator runs) n code)
    (nc pc : Nat → Fin n) (adv : Adversary) (D : LiteralByteProtocol.Decoder) (d : Decision) :
    let T := VisitTrace.experiment D d (VisitTrace.game sample code nc pc adv 0 [] [] 0 ⟨emptyTable,[],[]⟩)
    let s := drive x0 0 Provenance.empty (scan H T)
    ∀ k v, (VisitTrace.run H T).2.2.2[k]? = some v →
    ∃ m, coordinate (scan H T) k = some m ∧
      ∀ j t l fallback pole commit origin,
        v.call.privateRun.eventAt j = some (.commit t l fallback pole commit origin) →
        s.ledger[Round56.readOffset v j]? =
          some ⟨l.address,fallback,.owned m j ⟨l.instanceId,t,l.position⟩⟩ ∧
        (VisitTrace.run H T).1[Round56.readOffset v j]? = some (l.address,H l.address) := by
  intro T s k v atCall
  obtain ⟨m,before,after,coord,len,_,eq,_,_,priorLog,_,_⟩ :=
    operational_invocation H x0 n c sample runs code provider law nc pc adv D d k v atCall
  have same : scan H T = before ++ Cell.call v.publicInput v.history v.call :: after := eq
  have logEq : (drive x0 0 Provenance.empty before).history.log = v.history.log := priorLog
  have preLen : (drive x0 0 Provenance.empty before).ledger.length = v.history.log.length := by
    have addresses := drive_addresses x0 0 Provenance.empty before rfl
    have lengths := congrArg List.length addresses
    simpa only [List.length_map,logEq] using lengths
  refine ⟨m,coord,?_⟩
  intro j t l fallback pole commit origin event
  obtain ⟨es,fs,events,eventLen⟩ := Round50.eventAt_split v.call.privateRun j _ event
  have widths : (callLedger v.publicInput before.length 0 es).length =
      (allReads v.publicInput (es.flatMap SEvent.erase)).length := by
    have widths := congrArg List.length (call_addresses v.publicInput before.length 0 es)
    simpa only [List.length_map,allReads] using widths
  have read : (eventLedger v.publicInput before.length es.length (.commit t l fallback pole commit origin))[0]? =
      some ⟨l.address,fallback,.owned m j ⟨l.instanceId,t,l.position⟩⟩ := by
    simp [eventLedger,SEvent.erase,eventReads,eventOrigin,frameAddress,Leaf.address,len,eventLen]
  have rawRead := embedded_event_coordinate x0 before after v.publicInput v.history v.call es fs
    (.commit t l fallback pole commit origin) events 0 _ read
  have offset : Round56.readOffset v j =
      (drive x0 0 Provenance.empty before).ledger.length + (callLedger v.publicInput before.length 0 es).length + 0 := by
    simp [Round56.readOffset,preLen,widths,events,← eventLen,allReads]
  have atRead : s.ledger[Round56.readOffset v j]? =
      some ⟨l.address,fallback,.owned m j ⟨l.instanceId,t,l.position⟩⟩ := by
    simpa only [s,same,offset] using rawRead
  refine ⟨atRead,?_⟩
  have receivedEq : s.ledger.map (received H) = (eval H (VisitTrace.erase T)).1 :=
    (operational_replay H x0 n c sample runs code provider law nc pc adv D d).2.2.1
  have receivedAt := congrArg (fun log : List (Bytes × State) => log[Round56.readOffset v j]?) receivedEq
  rw [List.getElem?_map,atRead] at receivedAt
  have logProjection := congrArg Prod.fst (VisitTrace.run_projection H T)
  rw [← logProjection] at receivedAt
  exact receivedAt.symm

#print axioms callLedger_append
#print axioms embedded_event_coordinate
#print axioms operational_leaf_coordinate
end AspisRR.Round57
end
