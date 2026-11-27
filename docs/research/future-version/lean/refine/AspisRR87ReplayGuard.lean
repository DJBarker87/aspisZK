import AspisRR87JointSatisfier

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


theorem readOne_agrees (K : Bytes → State) (s : Acc) (a : Bytes)
    (agree : TableAgrees K s.table) :
    TableAgrees K (readOne s (a,K a)).table ∧
    (readOne s (a,K a)).log = s.log ++ [(a,K a)] := by
  have value : (s.table a).getD (K a) = K a := by
    cases hit : s.table a with
    | none => rfl
    | some v => exact agree a v hit
  refine ⟨?_,by simp only [readOne,value]⟩
  intro b v hit
  by_cases eq : b = a
  · subst b
    cases old : s.table a with
    | none => simpa [readOne,Repaired.completeEntry,old] using hit.symm
    | some w =>
      have veq : w = v := by simpa [readOne,Repaired.completeEntry,old] using hit
      rw [← veq]
      exact agree a w old
  · exact agree b v (by simpa only [readOne,Repaired.completeEntry,if_neg eq] using hit)

theorem reads_exact (K : Bytes → State) (s : Acc) (rs : List (Bytes × State))
    (agree : TableAgrees K s.table) (consistent : ∀ q ∈ rs, q.2 = K q.1) :
    TableAgrees K (rs.foldl readOne s).table ∧
    (rs.foldl readOne s).log = s.log ++ rs := by
  induction rs generalizing s with
  | nil => exact ⟨agree,by simp⟩
  | cons q rs ih =>
    have value := consistent q (by simp)
    have first := readOne_agrees K s q.1 agree
    have first' : TableAgrees K (readOne s q).table ∧ (readOne s q).log = s.log ++ [q] := by
      simpa only [← value] using first
    obtain ⟨ag,lg⟩ := ih (readOne s q) first'.1 (fun r hr => consistent r (by simp [hr]))
    exact ⟨ag,by simpa only [List.foldl_cons,first'.2,List.append_assoc,List.singleton_append] using lg⟩

theorem step_log_reads (x : Public) (s : Acc) (e : Event) :
    (PVSim.Round23.step x s e).log = ((eventReads x e).foldl readOne s).log := by
  cases e with
  | save l => rfl
  | «prefix» a d b => rfl
  | query f v p c o => rfl
  | opening l =>
    cases hit : s.table l.address <;> simp [PVSim.Round23.step,eventReads,readOne,Repaired.completeEntry,hit]

theorem events_exact (K : Bytes → State) (x : Public) (s : Acc) (es : List Event)
    (agree : TableAgrees K s.table)
    (consistent : ∀ q ∈ allReads x es, q.2 = K q.1) :
    TableAgrees K (es.foldl (PVSim.Round23.step x) s).table ∧
    (es.foldl (PVSim.Round23.step x) s).log = s.log ++ allReads x es := by
  induction es generalizing s with
  | nil => exact ⟨agree,by simp [allReads]⟩
  | cons e es ih =>
    have first := reads_exact K s (eventReads x e) agree (fun q hq => consistent q (by
      simp only [allReads,List.flatMap_cons,List.mem_append]; exact Or.inl hq))
    have ag : TableAgrees K (PVSim.Round23.step x s e).table := by
      rw [Round57.step_table_reads]; exact first.1
    have lg : (PVSim.Round23.step x s e).log = s.log ++ eventReads x e := by
      rw [step_log_reads]; exact first.2
    have rest := ih (PVSim.Round23.step x s e) ag (fun q hq => consistent q (by
      simp only [allReads,List.flatMap_cons,List.mem_append]; exact Or.inr hq))
    exact ⟨rest.1,by simpa only [List.foldl_cons,lg,allReads,List.flatMap_cons,List.append_assoc] using rest.2⟩

theorem chain_frameable (base : Leaf) (K : Bytes → State) (x : Public) (pub : SourcePublic x)
    (a : Bytes) (v : State) (mem : (a,v) ∈ chainLog base K x) :
    ∃ f : OwnFrame, frameAddress x f = a := by
  obtain ⟨i,hit⟩ := List.mem_iff_getElem?.mp mem
  obtain ⟨le,value,addr⟩ := build_read K x (rootValue base K) payload 71 i a v hit
  rcases addr with ⟨zero,addr⟩ | ⟨j,eq,addr⟩
  · exact ⟨.start _,addr.symm⟩
  · obtain ⟨k,kind,fr⟩ := producing_source x pub (rootValue base K) (Round77.buildState K x (rootValue base K) payload j) i le
    rw [← addr] at fr
    exact frameable x a k kind fr

theorem chain_event_reads (base : Leaf) (K : Bytes → State) (x : Public) (pub : SourcePublic x) :
    allReads x ((chainLog base K x).map (queryEvent x)) = chainLog base K x := by
  have aux : ∀ log : List (Bytes × State),
      (∀ q ∈ log, ∃ f : OwnFrame, frameAddress x f = q.1) →
      allReads x (log.map (queryEvent x)) = log := by
    intro log
    induction log with
    | nil => intro good; rfl
    | cons q qs ih =>
      intro good
      have addr := frameFor_address x q.1 (good q (by simp))
      have rest := ih (fun r hr => good r (by simp [hr]))
      simpa only [List.map_cons,allReads,List.flatMap_cons,queryEvent,eventReads,addr,
        List.singleton_append] using congrArg (List.cons q) rest
  exact aux _ (fun q hq => chain_frameable base K x pub q.1 q.2 hq)

theorem ordinary_erasure (es : List Event) :
    (es.map SEvent.ordinary).flatMap SEvent.erase = es := by
  induction es with
  | nil => rfl
  | cons e es ih => simp only [List.map_cons,List.flatMap_cons,SEvent.erase,ih,List.singleton_append]

theorem run_raw_log (base : Leaf) (K : Bytes → State) (x : Public) (pub : SourcePublic x) :
    allReads x (callRun base K x).erase.events = fullLog base K x := by
  have challenge : frameAddress x (frameFor x (Fixed.challengeInput (challengeState base K x))) =
      Fixed.challengeInput (challengeState base K x) :=
    frameFor_address x _ ⟨.challenge _,rfl⟩
  have node (a b : State) : frameAddress x (.node a b) = Fixed.nodeAddress a b := rfl
  have leaf (tag : Fin 256) (raw : Bytes) (salt : State) :
      frameAddress x (.leaf tag raw salt) = Fixed.saltedLeafAddress tag raw salt := rfl
  have chain := chain_event_reads base K x pub
  simp only [allReads] at chain
  simp only [callRun,extend,SRun.erase,List.flatMap_append,ordinary_erasure,allReads,
    List.flatMap_append,chain,pairRun,List.flatMap_cons,List.flatMap_nil,SEvent.erase,
    List.flatMap_cons,List.flatMap_nil,eventReads,node,leaf,queryEvent,suffixLog,
    List.head!_cons,challenge,fullLog,prefixLog,List.singleton_append,List.nil_append,
    List.cons_append,List.append_assoc]
  rfl

theorem real_replay_log (base : Leaf) (x : Public) (pub : SourcePublic x)
    (h : History) (H : Bytes → State) :
    let out := eval (complete h.table H) (code base () x h)
    out.2.log = out.1 := by
  let K := complete h.table H
  have agree : TableAgrees K h.table := by
    intro a v hit
    simp only [K,complete,hit,Option.getD_some]
  have consistent : ∀ q ∈ fullLog base K x, q.2 = K q.1 := by
    intro q mem
    have raw := FS.eval_consistent K (realProgram base x h)
    rw [real_eval] at raw
    exact raw q mem
  have raw := run_raw_log base K x pub
  have exactRun := events_exact K x ⟨h.table,[],[],[],false⟩ (callRun base K x).erase.events agree
    (by rw [raw]; exact consistent)
  simp only [code,if_pos pub,real_eval,Round47.replay,PVSim.Round23.replay,execute]
  simpa only [List.nil_append,raw] using exactRun.2

#print axioms ordinary_erasure
#print axioms readOne_agrees
#print axioms reads_exact
#print axioms step_log_reads
#print axioms events_exact
#print axioms chain_frameable
#print axioms chain_event_reads
#print axioms run_raw_log
#print axioms real_replay_log
end AspisRR.Round87
end
