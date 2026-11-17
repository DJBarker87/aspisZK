import AspisRR57ActualTransport

/-! The Round55 owning receipts now use actual occurrence coordinates and
actual first-definer reports. This does not interpret or charge those reports. -/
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

/-- Replay only appends reads, including rejected/cached work. -/
theorem drive_extends (x0 : Public) (k : Nat) (s : PrefixState) (es : List Cell) :
    ∃ more, (drive x0 k s es).ledger = s.ledger ++ more := by
  induction es generalizing k s with
  | nil => exact ⟨[],by simp [drive]⟩
  | cons e es ih =>
    obtain ⟨more,eq⟩ := ih (k+1) (Provenance.advance (e.publicInput x0) k s e.occurrence)
    refine ⟨occurrenceLedger (e.publicInput x0) k e.occurrence ++ more,?_⟩
    change (drive x0 (k+1) (Provenance.advance (e.publicInput x0) k s e.occurrence) es).ledger = _
    rw [eq]
    simp only [Provenance.advance,List.append_assoc]

/-- A read in an embedded call has one actual FIRST definer. This theorem
retains the whole origin, which can be ordinary or prior outside. -/
theorem embedded_first (x0 : Public) (before after : List Cell) (x : Public)
    (h : History) (c : JointCall SRun) (a : Bytes)
    (read : Provenance.first (callLedger x before.length 0 c.privateRun.events) a ≠ none) :
    let s := drive x0 0 Provenance.empty (before ++ Cell.call x h c :: after)
    ∃ r, Provenance.first s.ledger a = some r ∧ FirstAt s.ledger a r ∧
      s.history.table a = some r.answer ∧ report s a = some r.origin := by
  intro s
  let pre := drive x0 0 Provenance.empty before
  obtain ⟨more,eq⟩ := drive_extends x0 (before.length+1)
    (Provenance.advance x before.length pre (.call c.privateRun)) after
  have ledger : s.ledger = pre.ledger ++ callLedger x before.length 0 c.privateRun.events ++ more := by
    simpa only [s,drive_append,Nat.zero_add,drive,Cell.publicInput,Cell.occurrence,
      Provenance.advance,occurrenceLedger,pre] using eq
  have hn : Provenance.first s.ledger a ≠ none := by
    rw [ledger,Provenance.first_append,Provenance.first_append]
    intro absent
    exact read (Option.or_eq_none_iff.mp (Option.or_eq_none_iff.mp absent).1).2
  cases hit : Provenance.first s.ledger a with
  | none => exact False.elim (hn hit)
  | some r => exact ⟨r,rfl,(first_definer x0 _ a r).mp hit⟩

/-- The actual first-definer output for any original leaf or node event of
an actual invocation. The prior table and log are not supplied as premises. -/
theorem operational_event_first (H : Bytes → State) (x0 : Public) (n c : Nat)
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
      (∀ j t l fallback pole commit origin,
        v.call.privateRun.eventAt j = some (.commit t l fallback pole commit origin) →
        (Receipt.mk m j t l).at (stream H T) ∧
        ∃ r, Provenance.first s.ledger l.address = some r ∧
          FirstAt s.ledger l.address r ∧ s.history.table l.address = some r.answer ∧ report s l.address = some r.origin) ∧
      (∀ j id t level index le re left right fallback pole commit origin,
        v.call.privateRun.eventAt j = some (.buildNode id t level index le re left right fallback pole commit origin) →
        (NodeReceipt.mk m j id t level index left right).at (stream H T) ∧
        ∃ r, Provenance.first s.ledger (Fixed.nodeAddress left right) = some r ∧
          FirstAt s.ledger (Fixed.nodeAddress left right) r ∧
          s.history.table (Fixed.nodeAddress left right) = some r.answer ∧
          report s (Fixed.nodeAddress left right) = some r.origin) := by
  intro T s k v atCall
  obtain ⟨m,before,after,coord,len,_,eq,embedded,_,_,_,_⟩ :=
    operational_invocation H x0 n c sample runs code provider law nc pc adv D d k v atCall
  have same : scan H T = before ++ Cell.call v.publicInput v.history v.call :: after := eq
  refine ⟨m,coord,?_,?_⟩
  · intro j t l fallback pole commit origin event
    obtain ⟨es,fs,events,eventLen⟩ := Round50.eventAt_split v.call.privateRun j _ event
    constructor
    · rw [embedded]
      exact ⟨before.map Cell.occurrence,after.map Cell.occurrence,v.call.privateRun,
        es,fs,fallback,pole,commit,origin,rfl,by simpa using len,events,eventLen⟩
    · have nonempty := Provenance.commit_nonempty v.publicInput before.length 0 es fs t l fallback pole commit origin
      rw [← events] at nonempty
      simpa only [s,same] using embedded_first x0 before after v.publicInput v.history v.call l.address nonempty
  · intro j id t level index le re left right fallback pole commit origin event
    obtain ⟨es,fs,events,eventLen⟩ := Round50.eventAt_split v.call.privateRun j _ event
    constructor
    · rw [embedded]
      exact ⟨before.map Cell.occurrence,after.map Cell.occurrence,v.call.privateRun,
        es,fs,le,re,fallback,pole,commit,origin,rfl,by simpa using len,events,eventLen⟩
    · have nonempty := Provenance.node_nonempty v.publicInput before.length 0 es fs id t level index le re left right fallback pole commit origin
      rw [← events] at nonempty
      simpa only [s,same,frameAddress] using embedded_first x0 before after v.publicInput v.history v.call (Fixed.nodeAddress left right) nonempty

/-- All of Round55's owning opening receipts, simultaneously, have actual
first definers after coordinate transport. No first origin is equated to owner. -/
theorem alignment_first (H : Bytes → State) (x0 : Public) (n c : Nat)
    (sample : Nat → Fin n → Program Bytes State Public)
    (runs : Public → History → Law SRun)
    (code : Fin n → Public → History → Program Bytes State (JointCall SRun))
    (provider : ChronologicalProviderFixed n c code)
    (law : ConditionalTableLawFixed (Round47.simulator runs) n code)
    (nc pc : Nat → Fin n) (adv : Adversary) (D : LiteralByteProtocol.Decoder) (d : Decision) :
    let T := VisitTrace.experiment D d (VisitTrace.game sample code nc pc adv 0 [] [] 0 ⟨emptyTable,[],[]⟩)
    let s := drive x0 0 Provenance.empty (scan H T)
    ∀ k v, (VisitTrace.run H T).2.2.2[k]? = some v →
    ∀ id t root b index address inputs,
      Round55.OpeningAlignment H v.publicInput v.history v.call.privateRun k id t root b index address inputs →
    ∃ m, coordinate (scan H T) k = some m ∧
      (∃ j l, l.instanceId = id ∧ l.position = index ∧ l.address = address ∧
        (Receipt.mk m j t l).at (stream H T) ∧
        ∃ r, Provenance.first s.ledger address = some r ∧ FirstAt s.ledger address r ∧
          s.history.table address = some r.answer ∧ report s address = some r.origin) ∧
      ∀ level, level < 18 → ∃ q : NodeReceipt,
        q.call = m ∧ q.instanceId = id ∧ q.tree = t ∧ q.level = level ∧ q.index = index / 2^(level+1) ∧
        inputs[level]? = some (q.address v.publicInput) ∧ q.at (stream H T) ∧
        ∃ r, Provenance.first s.ledger (q.address v.publicInput) = some r ∧
          FirstAt s.ledger (q.address v.publicInput) r ∧
          s.history.table (q.address v.publicInput) = some r.answer ∧ report s (q.address v.publicInput) = some r.origin := by
  intro T s k v atCall id t root b index address inputs aligned
  obtain ⟨m,coord,leaves,nodes⟩ := operational_event_first H x0 n c sample runs code provider law nc pc adv D d k v atCall
  refine ⟨m,coord,?_,?_⟩
  · obtain ⟨j,l,fallback,pole,commit,origin,_,instanceEq,_,pos,addr,_,event,_,_⟩ := aligned.1
    obtain ⟨receipt,first⟩ := leaves j t l fallback pole commit origin event
    exact ⟨j,l,instanceEq,pos,addr,receipt,by simpa only [addr] using first⟩
  · intro level bound
    obtain ⟨q,le,re,fallback,pole,commit,origin,_,_,idEq,treeEq,lev,idx,input,event,_,_⟩ := aligned.2 level bound
    obtain ⟨receipt,first⟩ := nodes q.event id t level (index / 2^(level+1)) le re q.left q.right fallback pole commit origin event
    let q' : NodeReceipt := ⟨m,q.event,id,t,level,index / 2^(level+1),q.left,q.right⟩
    exact ⟨q',rfl,rfl,rfl,rfl,rfl,input,receipt,by simpa only [q',NodeReceipt.address,frameAddress] using first⟩

/-- Round53's owning-cache equation and Provenance's persistent first report
on the SAME prior prefix. Neither fallback nor ownership replaces the definer. -/
theorem owner_cache_transport (x0 x : Public) (before after : List Cell)
    (id : CommitmentId) (t : Tree) (level index le re : Nat)
    (left right fallback : State) (pole commit : Bool) (origin : State × List Bytes)
    (r : Read)
    (hit : Provenance.first (drive x0 0 Provenance.empty before).ledger
      (Fixed.nodeAddress left right) = some r) :
    let pre := drive x0 0 Provenance.empty before
    (sstep x ⟨pre.history.table,[],[],[],false⟩
      (.buildNode id t level index le re left right fallback pole commit origin)).log =
        [(Fixed.nodeAddress left right,r.answer)] ∧
    report (drive x0 before.length pre after) (Fixed.nodeAddress left right) = some r.origin := by
  intro pre
  have values := drive_values x0 0 Provenance.empty before (by intro a; rfl)
  have cached : pre.history.table (Fixed.nodeAddress left right) = some r.answer := by
    rw [values,hit]; rfl
  exact ⟨(Round53.owning_cache_read x _ id t level index le re left right fallback r.answer
    pole commit origin cached).1,drive_cache_report x0 before.length pre after _ r hit⟩

/-- Two outside reads shift the second invocation to occurrence 3. -/
theorem coordinate_diagnostic (x : Public) (h : History) (c : JointCall SRun)
    (a : Bytes) (v : State) :
    coordinate [.outside .adversary a v,.call x h c,.outside .sampler a v,.call x h c] 0 = some 1 ∧
    coordinate [.outside .adversary a v,.call x h c,.outside .sampler a v,.call x h c] 1 = some 3 := by
  exact ⟨rfl,rfl⟩

#print axioms owner_cache_transport
#print axioms coordinate_diagnostic
#print axioms drive_extends
#print axioms embedded_first
#print axioms operational_event_first
#print axioms alignment_first
end AspisRR.Round57
end
