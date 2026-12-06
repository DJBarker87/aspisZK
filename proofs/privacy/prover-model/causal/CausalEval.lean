import CausalFinite
import CausalPrelude

set_option autoImplicit false
noncomputable section
namespace PVSim.Causal
open AspisV8R19.DuplexFrames AspisV8R19.SourceDuplexStep
open AspisV8R19.MemoizedProgramLaw AspisV8R19.OracleProgramOps
open AspisRR (Public History)
open AspisRR.Repaired
open PVSim.Round23 PVSim.Round23.Provenance
open PVSim.Prelude PVSim.PreludeJoin PVSim.ConsumerBridge
attribute [local instance] Classical.propDecidable

theorem find_answer (H : Hash) (rs : List (Bytes × State)) (a : Bytes)
    (sound : ∀ q ∈ rs, q.2 = H q.1) (present : ∃ v, (a,v) ∈ rs) :
    ((rs.find? (fun q => q.1 = a)).map Prod.snd).getD zero = H a := by
  induction rs with
  | nil => simp at present
  | cons q qs ih =>
    by_cases he : q.1 = a
    · simp [List.find?,he,sound q (by simp)]
    · have hp : ∃ v, (a,v) ∈ qs := by
        obtain ⟨v,hv⟩ := present
        rcases List.mem_cons.mp hv with hv | hv
        · have hh := congrArg Prod.fst hv
          exact False.elim (he hh.symm)
        · exact ⟨v,hv⟩
      simpa [List.find?,he] using ih (fun r hr => sound r (by simp [hr])) hp

#print axioms find_answer

theorem received_reads (H : Hash) (fs : Trace) (f : ExtraFrame) (hf : f ∈ fs) :
    received (reads H fs) f.address = H f.address := by
  apply find_answer H
  · intro q hq
    exact reads_hash H fs q (List.mem_reverse.mp hq)
  · exact ⟨H f.address,List.mem_reverse.mpr (List.mem_map.mpr ⟨f,hf,rfl⟩)⟩

#print axioms received_reads

theorem raw_reads_congr (x : Public) (H K : Hash) (fs : Trace)
    (agree : ∀ f ∈ fs, K f.address = H f.address) :
    (fs.map EEvent.read).flatMap (PreludeJoin.eventReads x K) =
      (fs.map EEvent.read).flatMap (PreludeJoin.eventReads x H) := by
  induction fs with
  | nil => rfl
  | cons f fs ih =>
    simp only [List.map_cons,List.flatMap_cons,PreludeJoin.eventReads,answer]
    rw [agree f (by simp),ih (fun g hg => agree g (by simp [hg]))]

#print axioms raw_reads_congr

theorem toCall_forget_outcome (x : Public) (h : History) (H : Hash) (n : Nat)
    (coins : Coins) (store : Store) (es : List EEvent) (out : Outcome) :
    toCall x h H n ⟨coins,store,es,out⟩ = toCall x h H n ⟨coins,store,es,.Rejected .entropyZero⟩ := rfl

theorem call_oracle (x : Public) (h : History) (H : Hash) (fs : Trace)
    (es : List SEvent) (coins : Coins) (store : Store) (out : Outcome) (n : Nat) :
    toCall x h (received (reads H fs)) n ⟨coins,store,fs.map EEvent.read ++ es.map EEvent.structured,out⟩ =
      toCall x h H n ⟨coins,store,fs.map EEvent.read ++ es.map EEvent.structured,out⟩ := by
  have he : joinedReads x (received (reads H fs))
      ⟨coins,store,fs.map EEvent.read ++ es.map EEvent.structured,out⟩ =
      joinedReads x H ⟨coins,store,fs.map EEvent.read ++ es.map EEvent.structured,out⟩ := by
    simp only [joinedReads,List.flatMap_append]
    rw [raw_reads_congr x H _ fs (received_reads H fs)]
    simp only [List.flatMap_map,PreludeJoin.eventReads]
  simp only [toCall,he]

#print axioms call_oracle

theorem joined_read_list (x : Public) (H : Hash) (coins : Coins) (p : Prelude.Result)
    (a : Nat) :
    joinedReads x H (join x H a coins p 18) = reads H p.trace ++
      match p.outcome with
      | .Rejected _ => []
      | .Accepted r => sreads x (PModel.run x H (input a r) 18).events := by
  simp only [joinedReads,join,List.flatMap_append]
  have hr : (p.trace.map EEvent.read).flatMap (PreludeJoin.eventReads x H) = reads H p.trace := by
    simp [List.flatMap_map,PreludeJoin.eventReads,reads,flatMap_one]
  rw [hr]
  cases hp : p.outcome with
  | Rejected e => rfl
  | Accepted r => simp [sreads,List.flatMap_map,PreludeJoin.eventReads,relocate_erases]

/- Every branch uses the same reached prelude trace, including all failures. -/
#print axioms joined_read_list

theorem read_reconstruct {Seed : Type} (data : Seed → AttemptData) (seed : Seed)
    (x : Public) (h : History) (H : Hash) :
    (eval H (honestCode data seed x h)).1 =
      let d := data seed
      let p := prelude ⟨x,d.variant⟩ d.witness d.coins H (eraseEncoder d.encoder) d.available d.store
      joinedReads x H (join x H (nonceId d.coins.1) d.coins p 18) := by
  simp only [honestCode,eval_bind,record_eval,preludeCode_eval]
  dsimp only [finiteResult]
  rw [joined_read_list]
  cases hp : (prelude ⟨x,(data seed).variant⟩ (data seed).witness (data seed).coins H
      (eraseEncoder (data seed).encoder) (data seed).available (data seed).store).outcome with
  | Rejected e => simp [hp,finiteOutcome,eval]
  | Accepted r =>
    simp only [finiteOutcome,eval_bind]
    rw [tree_finite,treeCode_eval]
    simp [eval]

/- One unrestricted theorem, with no acceptance/path hypothesis. -/
#print axioms read_reconstruct

theorem causal_eval {Seed : Type} (data : Seed → AttemptData) (seed : Seed)
    (x : Public) (h : History) (H : Hash) :
    eval H (honestCode data seed x h) =
      let d := data seed
      let p := prelude ⟨x,d.variant⟩ d.witness d.coins H (eraseEncoder d.encoder) d.available d.store
      (joinedReads x H (join x H (nonceId d.coins.1) d.coins p 18),
       toCall x h H p.trace.length (join x H (nonceId d.coins.1) d.coins p 18)) := by
  let p := prelude ⟨x,(data seed).variant⟩ (data seed).witness (data seed).coins H
    (eraseEncoder (data seed).encoder) (data seed).available (data seed).store
  apply Prod.ext (read_reconstruct data seed x h H)
  simp only [honestCode,eval_bind,record_eval,preludeCode_eval]
  dsimp only [finiteResult]
  cases hp : (prelude ⟨x,(data seed).variant⟩ (data seed).witness (data seed).coins H
      (eraseEncoder (data seed).encoder) (data seed).available (data seed).store).outcome with
  | Rejected e =>
    simp only [hp,finiteOutcome,eval]
    have hc := call_oracle x h H
      (prelude ⟨x,(data seed).variant⟩ (data seed).witness (data seed).coins H
        (eraseEncoder (data seed).encoder) (data seed).available (data seed).store).trace
      [] (data seed).coins p.store (.Rejected e) p.trace.length
    simpa [join,hp] using hc
  | Accepted r =>
    simp only [finiteOutcome,eval_bind]
    rw [tree_finite,treeCode_eval]
    simp only [eval]
    have hc := call_oracle x h H
      (prelude ⟨x,(data seed).variant⟩ (data seed).witness (data seed).coins H
        (eraseEncoder (data seed).encoder) (data seed).available (data seed).store).trace
      ((PModel.run x H (input (nonceId (data seed).coins.1) r) 18).events.map
        (relocate (prelude ⟨x,(data seed).variant⟩ (data seed).witness (data seed).coins H
          (eraseEncoder (data seed).encoder) (data seed).available (data seed).store).trace.length))
      (data seed).coins p.store (.Accepted (finiteReady r)) p.trace.length
    simpa only [join,hp,List.map_map,Function.comp_def,List.length_map,toCall_forget_outcome] using hc

#print axioms received_reads
#print axioms read_reconstruct
#print axioms causal_eval
end PVSim.Causal
end
