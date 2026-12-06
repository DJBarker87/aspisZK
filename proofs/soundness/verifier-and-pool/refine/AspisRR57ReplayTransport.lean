import AspisRR57OperationalLedger

/-! Shared-table/log and first-definer transport. The raw Provenance ledger
retains fallback operands; received values are read from the actual shared H.
An owner at a later coordinate is deliberately not identified with its definer. -/
set_option autoImplicit false
noncomputable section
namespace AspisRR.Round57
open FS AspisV8PairedCommitment
open AspisV8R19.DuplexFrames AspisV8R19.SourceDuplexStep
open AspisV8R19.MemoizedProgramLaw AspisV8R19.OracleProgramOps
open AspisRR.Repaired AspisRR.Operational
open PVSim.Round23 PVSim.Round23.Provenance
open AspisRR.VisitTrace
attribute [local instance] Classical.propDecidable

/-- Cache reads agree with H; this includes an earlier ordinary/outside definer. -/
theorem outside_step (H : Bytes → State) (x0 : Public) (k : Nat) (s : PrefixState)
    (a : Bytes) (agree : TableAgrees H s.history.table) :
    (Provenance.advance x0 k s (.outside a (H a))).history.table = put s.history.table a (H a) ∧
    (Provenance.advance x0 k s (.outside a (H a))).history.log = s.history.log ++ [(a,H a)] := by
  have value : (s.history.table a).getD (H a) = H a := by
    cases hit : s.history.table a with
    | none => rfl
    | some v => exact agree a v hit
  constructor
  · funext b
    by_cases eq : b = a
    · subst b; simp [Provenance.advance,readOne,Repaired.completeEntry,put,value]
    · simp [Provenance.advance,readOne,Repaired.completeEntry,put,eq]
  · simp [Provenance.advance,readOne,value]

theorem finish_agrees (H : Bytes → State) (tab : Bytes → Option State)
    (agree : TableAgrees H tab) (log : List (Bytes × State))
    (consistent : ∀ av ∈ log, av.2 = H av.1) : TableAgrees H (finish tab log) := by
  induction log generalizing tab with
  | nil => exact agree
  | cons av log ih =>
    change TableAgrees H (finish (put tab av.1 av.2) log)
    have value := consistent av (by simp)
    rw [value]
    exact ih _ (agrees_put H tab agree av.1) (fun q hq => consistent q (by simp [hq]))

/-- Exact read-table and ordered-log equality, from an arbitrary prior prefix. -/
theorem drive_projection (H : Bytes → State) (x0 : Public) (k : Nat)
    (s : PrefixState) (es : List Cell) (linear : Linear H s.history.table s.history.log es)
    (agree : TableAgrees H s.history.table)
    (consistent : ∀ av ∈ raw es, av.2 = H av.1) :
    (drive x0 k s es).history.table = finish s.history.table (raw es) ∧
    (drive x0 k s es).history.log = s.history.log ++ raw es := by
  induction es generalizing k s with
  | nil => exact ⟨rfl,by simp [drive,raw]⟩
  | cons e es ih =>
    cases e with
    | outside source a v =>
      obtain ⟨value,tail⟩ := linear
      subst v
      have nextStep := outside_step H x0 k s a agree
      have rest := ih (k+1) (Provenance.advance x0 k s (.outside a (H a)))
        (by simpa only [nextStep.1,nextStep.2] using tail)
        (by rw [nextStep.1]; exact agrees_put H _ agree a)
        (fun q hq => consistent q (by
          change q ∈ _ ++ raw es
          exact List.mem_append_right _ hq))
      simpa [drive,Cell.publicInput,Cell.occurrence,raw,nextStep.1,nextStep.2,finish_append,
        AspisRR.LazyContext.finalTable,List.append_assoc] using rest
    | call x h c =>
      obtain ⟨tab,log,rep,ft,tail⟩ := linear
      have nextStep : (Provenance.advance x k s (.call c.privateRun)).history.table = c.table ∧
          (Provenance.advance x k s (.call c.privateRun)).history.log = s.history.log ++ c.log := by
        have tableEq : (execute x s.history c.privateRun.erase).table = c.table := by
          conv_rhs => rw [rep]
          simpa only [Round47.replay,PVSim.Round23.replay,execute,tab] using (rfl :
            (execute x s.history c.privateRun.erase).table = (execute x s.history c.privateRun.erase).table)
        have logEq : (execute x s.history c.privateRun.erase).log = c.log := by
          conv_rhs => rw [rep]
          simp only [Round47.replay,PVSim.Round23.replay,execute,tab]
        exact ⟨tableEq,congrArg (List.append s.history.log) logEq⟩
      have nextAgree : TableAgrees H c.table := by
        rw [ft]; exact finish_agrees H _ agree _ (fun q hq => consistent q (by
          change q ∈ _ ++ raw es
          exact List.mem_append_left _ hq))
      have rest := ih (k+1) (Provenance.advance x k s (.call c.privateRun))
        (by simpa only [nextStep.1,nextStep.2] using tail)
        (by simpa only [nextStep.1] using nextAgree)
        (fun q hq => consistent q (by
          change q ∈ _ ++ raw es
          exact List.mem_append_right _ hq))
      simpa only [drive,Cell.publicInput,Cell.occurrence,raw,List.flatMap_cons,
        nextStep.1,nextStep.2,finish_append,← ft,List.append_assoc] using rest

/-- At every embedded invocation the replay has its actual prior table/log,
including ALL earlier outside occurrences. No assertion about History.replies:
failed relation gates append replies without an invocation. -/
theorem invocation_prefix (H : Bytes → State) (x0 : Public) (es before after : List Cell)
    (x : Public) (h : History) (c : JointCall SRun)
    (linear : Linear H emptyTable [] es)
    (consistent : ∀ av ∈ raw es, av.2 = H av.1)
    (atCall : es = before ++ Cell.call x h c :: after) :
    (drive x0 0 Provenance.empty before).history.table = h.table ∧
    (drive x0 0 Provenance.empty before).history.log = h.log ∧
    c = Round47.replay x h c.privateRun := by
  subst es
  obtain ⟨head,tail⟩ := (linear_append H emptyTable [] before _).mp linear
  have projected := drive_projection H x0 0 Provenance.empty before head
    (by intro a v hv; cases hv) (fun q hq => consistent q (by simp [raw_append,hq]))
  exact ⟨projected.1.trans tail.1,by simpa only [Provenance.empty,List.nil_append] using projected.2.trans tail.2.1,tail.2.2.1⟩

/-- The table reads only the address/answer operands; opening bookkeeping
and save/ghost events do not change this shared-table equation. -/
theorem readOne_table (s : Acc) (av : Bytes × State) (a : Bytes) :
    (readOne s av).table a =
      (s.table a).or (if av.1 = a then some av.2 else none) := by
  by_cases eq : av.1 = a
  · subst a; cases hit : s.table av.1 <;> simp [readOne,Repaired.completeEntry,hit]
  · simp [readOne,Repaired.completeEntry,Ne.symm eq,eq,Option.or_none]

theorem reads_table (s : Acc) (rs : List (Bytes × State)) (a : Bytes) :
    (rs.foldl readOne s).table a =
      (s.table a).or ((rs.find? (fun av => av.1 = a)).map Prod.snd) := by
  induction rs generalizing s with
  | nil => simp
  | cons av rs ih =>
    rw [List.foldl_cons,ih,readOne_table]
    by_cases eq : av.1 = a <;> simp [List.find?,eq,Option.or_assoc]

theorem step_table_reads (x : Public) (s : Acc) (e : Event) :
    (PVSim.Round23.step x s e).table = ((eventReads x e).foldl readOne s).table := by
  cases e with
  | save l => rfl
  | «prefix» a d b => rfl
  | query f v p c o => rfl
  | opening l =>
    funext a
    cases hit : s.table l.address with
    | none =>
      by_cases eq : a = l.address <;> simp [PVSim.Round23.step,eventReads,readOne,Repaired.completeEntry,hit,eq]
    | some v => simp [PVSim.Round23.step,eventReads,readOne,Repaired.completeEntry,hit]

/-- First raw ledger answer is exactly the table value, even when LATER
annotations disagree with cache answers. -/
def ValueAligned (s : PrefixState) : Prop :=
  ∀ a, s.history.table a = (Provenance.first s.ledger a).map Read.answer

theorem first_map_answer (rs : List (Bytes × State)) (origin : Provenance.Origin) (a : Bytes) :
    (Provenance.first (rs.map (fun av => Read.mk av.1 av.2 origin)) a).map Read.answer =
      (rs.find? (fun av => av.1 = a)).map Prod.snd := by
  induction rs with
  | nil => rfl
  | cons av rs ih =>
    by_cases eq : av.1 = a <;> simp [Provenance.first,List.find?,eq,ih]

theorem event_table_ledger (x : Public) (k j : Nat) (e : SEvent) (s : Acc) (a : Bytes) :
    (sstep x s e).table a =
      (s.table a).or ((Provenance.first (eventLedger x k j e) a).map Read.answer) := by
  cases e with
  | ordinary e =>
    rw [sstep,SEvent.erase,List.foldl_cons,List.foldl_nil,step_table_reads,reads_table]
    simp only [eventLedger,SEvent.erase,List.flatMap_cons,List.flatMap_nil,List.append_nil,first_map_answer]
  | commit t l v p c o =>
    simp [sstep,SEvent.erase,PVSim.Round23.step,eventReads,eventLedger,Provenance.first,readOne_table]
  | buildNode id t level index le re l r v p c o =>
    simp [sstep,SEvent.erase,PVSim.Round23.step,eventReads,eventLedger,Provenance.first,readOne_table]
  | treeBuilt id t height rootEvent root => simp [sstep,SEvent.erase,eventLedger,Provenance.first]

theorem call_table_ledger (x : Public) (k j : Nat) (es : List SEvent) (s : Acc) (a : Bytes) :
    ((es.flatMap SEvent.erase).foldl (PVSim.Round23.step x) s).table a =
      (s.table a).or ((Provenance.first (callLedger x k j es) a).map Read.answer) := by
  induction es generalizing j s with
  | nil => simp [callLedger,Provenance.first]
  | cons e es ih =>
    rw [List.flatMap_cons,List.foldl_append,ih (j+1),callLedger,Provenance.first_append]
    change ((sstep x s e).table a).or _ = _
    rw [event_table_ledger]
    cases Provenance.first (eventLedger x k j e) a <;> simp [Option.or_assoc]

theorem advance_values (x : Public) (k : Nat) (s : PrefixState) (o : Occurrence)
    (aligned : ValueAligned s) : ValueAligned (Provenance.advance x k s o) := by
  intro a
  cases o with
  | outside b v =>
    change (readOne ⟨s.history.table,[],[],[],false⟩ (b,v)).table a = _
    rw [readOne_table]
    simp only [Provenance.advance,Provenance.first_append]
    have ht := aligned a
    by_cases eq : b = a <;> simp [occurrenceLedger,Provenance.first,eq,Option.map_or,ht]
    cases hf : Provenance.first s.ledger a <;> simp [hf] at ht ⊢
  | call r =>
    change ((r.events.flatMap SEvent.erase).foldl (PVSim.Round23.step x) ⟨s.history.table,[],[],[],false⟩).table a = _
    rw [call_table_ledger x k 0]
    simp [Provenance.advance,occurrenceLedger,Provenance.first_append,aligned a,Option.map_or]

theorem drive_values (x0 : Public) (k : Nat) (s : PrefixState) (es : List Cell)
    (aligned : ValueAligned s) : ValueAligned (drive x0 k s es) := by
  induction es generalizing k s with
  | nil => exact aligned
  | cons e es ih => exact ih (k+1) _ (advance_values _ _ s e.occurrence aligned)

/-- Report and full first-definer output are the unchanged Provenance functions;
the found answer equals the shared replay table, not a later owning fallback. -/
theorem first_definer (x0 : Public) (es : List Cell) (a : Bytes) (r : Read) :
    let s := drive x0 0 Provenance.empty es
    Provenance.first s.ledger a = some r ↔
      FirstAt s.ledger a r ∧ s.history.table a = some r.answer ∧
      report s a = some r.origin := by
  intro s
  constructor
  · intro hit
    have values := drive_values x0 0 Provenance.empty es (by intro b; rfl)
    exact ⟨(Provenance.first_spec _ _ _).mp hit,by rw [values,hit]; rfl,by simp [report,origins,hit]⟩
  · intro h; exact (Provenance.first_spec _ _ _).mpr h.1

/-- Erased reads and the call ledger have the same length/order of addresses.
Absolute structured indices are independent of erased widths. -/
theorem call_addresses (x : Public) (k j : Nat) (es : List SEvent) :
    (callLedger x k j es).map Read.address =
      ((es.flatMap SEvent.erase).flatMap (eventReads x)).map Prod.fst := by
  induction es generalizing j with
  | nil => rfl
  | cons e es ih =>
    simp [callLedger,eventLedger,ih,List.flatMap_append,List.map_append,List.map_map]

theorem reads_addresses (s : Acc) (rs : List (Bytes × State)) :
    (rs.foldl readOne s).log.map Prod.fst = s.log.map Prod.fst ++ rs.map Prod.fst := by
  induction rs generalizing s with
  | nil => simp
  | cons av rs ih => simp [List.foldl_cons,ih,readOne,List.map_append,List.append_assoc]

theorem step_addresses (x : Public) (s : Acc) (e : Event) :
    (PVSim.Round23.step x s e).log.map Prod.fst = s.log.map Prod.fst ++ (eventReads x e).map Prod.fst := by
  cases e with
  | save l => simp [PVSim.Round23.step,eventReads]
  | «prefix» a d b => exact reads_addresses _ _
  | query f v p c o => exact reads_addresses _ _
  | opening l =>
    cases hit : s.table l.address <;> simp [PVSim.Round23.step,eventReads,hit,readOne,List.map_append]

theorem events_addresses (x : Public) (s : Acc) (es : List Event) :
    (es.foldl (PVSim.Round23.step x) s).log.map Prod.fst =
      s.log.map Prod.fst ++ (es.flatMap (eventReads x)).map Prod.fst := by
  induction es generalizing s with
  | nil => simp
  | cons e es ih => simp [List.foldl_cons,ih,step_addresses,List.map_append,List.append_assoc]

theorem drive_addresses (x0 : Public) (k : Nat) (s : PrefixState) (es : List Cell)
    (aligned : s.ledger.map Read.address = s.history.log.map Prod.fst) :
    (drive x0 k s es).ledger.map Read.address = (drive x0 k s es).history.log.map Prod.fst := by
  induction es generalizing k s with
  | nil => exact aligned
  | cons e es ih =>
    apply ih
    cases e with
    | outside source a v => simp [Provenance.advance,Cell.occurrence,Cell.publicInput,occurrenceLedger,readOne,List.map_append,aligned]
    | call x h c =>
      simp only [Provenance.advance,Cell.occurrence,Cell.publicInput,List.map_append,occurrenceLedger]
      rw [call_addresses,execute,events_addresses]
      simp only [SRun.erase,List.map_nil,List.nil_append,aligned]

def received (H : Bytes → State) (r : Read) : Bytes × State := (r.address,H r.address)

theorem received_log (H : Bytes → State) (x0 : Public) (es : List Cell)
    (consistent : ∀ av ∈ (drive x0 0 Provenance.empty es).history.log, av.2 = H av.1) :
    (drive x0 0 Provenance.empty es).ledger.map (received H) =
      (drive x0 0 Provenance.empty es).history.log := by
  have addresses := drive_addresses x0 0 Provenance.empty es rfl
  have eq : ((drive x0 0 Provenance.empty es).history.log.map Prod.fst).map
      (fun a => (a,H a)) = (drive x0 0 Provenance.empty es).history.log := by
    rw [List.map_map]
    conv_rhs => rw [← List.map_id (drive x0 0 Provenance.empty es).history.log]
    apply List.map_congr_left
    intro av mem
    exact Prod.ext rfl (consistent av mem).symm
  rw [← eq,← addresses,List.map_map]
  rfl

/-- All prior first definers survive the complete continuation, including
cached calls. Uses the same cache law as Round53; no freshness premise. -/
theorem drive_cache_report (x0 : Public) (k : Nat) (s : PrefixState)
    (es : List Cell) (a : Bytes) (r : Read) (hit : Provenance.first s.ledger a = some r) :
    report (drive x0 k s es) a = some r.origin := by
  induction es generalizing k s with
  | nil => simp [drive,report,origins,hit]
  | cons e es ih =>
    apply ih
    exact Provenance.cache_hit _ _ a r hit

#print axioms call_addresses
#print axioms reads_addresses
#print axioms step_addresses
#print axioms events_addresses
#print axioms drive_addresses
#print axioms received_log
#print axioms drive_cache_report
#print axioms first_map_answer
#print axioms outside_step
#print axioms finish_agrees
#print axioms drive_projection
#print axioms invocation_prefix
#print axioms readOne_table
#print axioms reads_table
#print axioms step_table_reads
#print axioms event_table_ledger
#print axioms call_table_ledger
#print axioms advance_values
#print axioms drive_values
#print axioms first_definer
end AspisRR.Round57
end
