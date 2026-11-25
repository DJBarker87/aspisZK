import CausalHonestCode3

set_option autoImplicit false
set_option maxRecDepth 2048
noncomputable section
namespace PVSim.Causal
open AspisV8R19.DuplexFrames AspisV8R19.SourceDuplexStep
open AspisV8R19.MemoizedProgramLaw AspisV8R19.OracleProgramOps
open AspisRR (Public History)
open AspisRR.Repaired
open PVSim.Round23 PVSim.Round23.Provenance
open PVSim.Prelude PVSim.PreludeJoin PVSim.ConsumerBridge
attribute [local instance] Classical.propDecidable

theorem semanticFrom3_direct (x : Public) (H : Hash) (a : Nat) (c : Coins) (p : Prelude.Result)
    (r : Ready) (hp : p.outcome = .Accepted r) (helper : Semantic.Helper) (pad : Semantic.Pad)
    (enc : Semantic.EncodeC2) (mask : Semantic.MaskSum) :
    semanticFrom3 x H a c p.store r (Semantic.initialState x H a r 18)
      (join x H a c p 18).events helper pad enc mask =
    Semantic.run x H a c p helper pad (fun r => enc (restrictReady r))
      (fun r => mask (restrictReady r)) 18 := by
  simp only [semanticFrom3,Semantic.run,hp,Semantic.first,Semantic.second,
    Semantic.beforeHelper,Semantic.finish,Semantic.c2Input,List.append_assoc]
  rfl

/-- Every continuation event is structured, so raw prelude reads stay exactly
at the front. This is also used to reconstruct the returned call's table. -/
theorem step_no_raw3 (x : Public) (H : Hash) (s : State) (row : Nat) (tag : Fin 256)
    (payload : Bytes) (f : ExtraFrame) :
    EEvent.read f ∉ (Semantic.step x H s row tag payload).events := by
  simp [Semantic.step,Semantic.query]

theorem rows_no_raw3 (x : Public) (H : Hash) (payload : Nat → Fin 256 × Bytes)
    (row n : Nat) (s : State) (f : ExtraFrame) :
    EEvent.read f ∉ (Semantic.rows x H payload row n s).events := by
  induction n generalizing row s with
  | zero => simp [Semantic.rows]
  | succ n ih => simp [Semantic.rows,Semantic.step,Semantic.query,ih]

theorem semanticFrom3_raw (x : Public) (H : Hash) (a : Nat) (c : Coins) (store : Store)
    (r : Ready) (s : State) (prior : List EEvent) (helper : Semantic.Helper) (pad : Semantic.Pad)
    (enc : Semantic.EncodeC2) (mask : Semantic.MaskSum) (f : ExtraFrame) :
    EEvent.read f ∈ (semanticFrom3 x H a c store r s prior helper pad enc mask).events ↔
      EEvent.read f ∈ prior := by
  unfold semanticFrom3
  dsimp only
  split <;> (try split) <;> (try split) <;> (try split) <;>
    simp_all [step_no_raw3,rows_no_raw3]

theorem semanticFrom3_prefix (x : Public) (H : Hash) (a : Nat) (c : Coins) (store : Store)
    (r : Ready) (s : State) (prior : List EEvent) (helper : Semantic.Helper) (pad : Semantic.Pad)
    (enc : Semantic.EncodeC2) (mask : Semantic.MaskSum) :
    prior ++ (semanticFrom3 x H a c store r s prior helper pad enc mask).events.drop prior.length =
      (semanticFrom3 x H a c store r s prior helper pad enc mask).events := by
  unfold semanticFrom3
  dsimp only
  split <;> (try split) <;> (try split) <;> (try split) <;>
    simp_all [List.append_assoc]

theorem call3_oracle (x : Public) (h : History) (H : Hash) (fs : Trace) (v : Semantic.Run)
    (raw : ∀ f, EEvent.read f ∈ v.events → f ∈ fs) (n : Nat) :
    call3 x h (received (reads H fs)) n v = call3 x h H n v := by
  have he : ∀ e ∈ v.events,
      PreludeJoin.eventReads x (received (reads H fs)) e = PreludeJoin.eventReads x H e := by
    intro e he
    cases e with
    | read f => simp only [PreludeJoin.eventReads,answer,received_reads H fs f (raw f he)]
    | structured e => rfl
  have aux (es : List EEvent) (hh : ∀ e ∈ es,
      PreludeJoin.eventReads x (received (reads H fs)) e = PreludeJoin.eventReads x H e) :
      es.flatMap (PreludeJoin.eventReads x (received (reads H fs))) =
        es.flatMap (PreludeJoin.eventReads x H) := by
    induction es with
    | nil => rfl
    | cons e es ih =>
      simp only [List.flatMap_cons,hh e (by simp)]
      rw [ih (fun q hq => hh q (by simp [hq]))]
  simp only [call3,toCall,joinedReads,aux v.events he]

/-- Unrestricted oracle/history theorem, including every early cut. -/
theorem causal_eval3 {Seed : Type} (data : Seed → AttemptData) (seed : Seed)
    (x : Public) (h : History) (H : Hash) (helper : Semantic.Helper) (padding : Semantic.Padding)
    (enc : Semantic.EncodeC2) (mask : Semantic.MaskSum) :
    eval H (honestCode3 data seed x h helper padding enc mask) =
      let d := data seed
      let p := prelude ⟨x,d.variant⟩ d.witness d.coins H (eraseEncoder d.encoder) d.available d.store
      let v := runAttempt3R ⟨x,d.variant⟩ d.witness d.coins H (eraseEncoder d.encoder)
        d.available d.store (nonceId d.coins.1) helper padding enc mask
      (ereads3 x H v.events,call3 x h H p.trace.length v) := by
  let d := data seed
  let p := prelude ⟨x,d.variant⟩ d.witness d.coins H (eraseEncoder d.encoder) d.available d.store
  change eval H (honestCode3 data seed x h helper padding enc mask) =
    (ereads3 x H (runAttempt3R ⟨x,d.variant⟩ d.witness d.coins H (eraseEncoder d.encoder)
      d.available d.store (nonceId d.coins.1) helper padding enc mask).events,
    call3 x h H p.trace.length (runAttempt3R ⟨x,d.variant⟩ d.witness d.coins H (eraseEncoder d.encoder)
      d.available d.store (nonceId d.coins.1) helper padding enc mask))
  simp only [honestCode3,eval_bind,record_eval,preludeCode_eval]
  change (reads H p.trace ++ _,_) = _
  dsimp only [finiteResult]
  cases hp : p.outcome with
  | Rejected why =>
    simp only [hp,finiteOutcome,eval]
    have hc := call3_oracle x h H p.trace
      (Semantic.Run.mk d.coins p.store (p.trace.map EEvent.read) (.stopped (.prelude why)))
      (by intro f hf; simpa using hf) p.trace.length
    simpa [runAttempt3R,Semantic.runAttempt,Semantic.run,hp,join,ereads3,
      List.flatMap_map,PreludeJoin.eventReads,reads,flatMap_one,List.append_nil,d,p] using
      congrArg (fun call => (reads H p.trace,call)) hc
  | Accepted r =>
    simp only [hp,finiteOutcome,eval_bind]
    rw [tree_finite,treeCode_eval]
    simp only [semanticCode_finite,lastState3_run,semanticCode_eval,eval]
    let j := join x H (nonceId d.coins.1) d.coins p 18
    let v := semanticFrom3 x H (nonceId d.coins.1) d.coins p.store r
      (Semantic.initialState x H (nonceId d.coins.1) r 18) j.events
      helper (Semantic.applyPadding padding) enc mask
    have hv : runAttempt3R ⟨x,d.variant⟩ d.witness d.coins H (eraseEncoder d.encoder)
        d.available d.store (nonceId d.coins.1) helper padding enc mask = v :=
      (semanticFrom3_direct x H _ d.coins p r hp helper (Semantic.applyPadding padding) enc mask).symm
    rw [hv]
    have hj : ereads3 x H j.events = reads H p.trace ++
        sreads x (PModel.run x H (input (nonceId d.coins.1) r) 18).events := by
      calc
        ereads3 x H j.events = (eval H (honestCode data seed x h)).1 :=
          (congrArg Prod.fst (causal_eval data seed x h H)).symm
        _ = _ := by
          simp only [honestCode,eval_bind,record_eval,preludeCode_eval]
          change reads H p.trace ++ _ = _
          dsimp only [finiteResult]
          have hp' : (prelude ⟨x,(data seed).variant⟩ (data seed).witness (data seed).coins H
              (eraseEncoder (data seed).encoder) (data seed).available (data seed).store).outcome = .Accepted r := hp
          simp only [hp',finiteOutcome,eval_bind]
          rw [tree_finite,treeCode_eval]
          simp only [eval,List.append_nil]
          rfl
    have ht : ereads3 x H j.events ++ ereads3 x H (v.events.drop j.events.length) =
        ereads3 x H v.events := by
      unfold ereads3
      rw [← List.flatMap_append]
      exact congrArg (ereads3 x H) (semanticFrom3_prefix x H _ d.coins p.store r _ j.events
        helper (Semantic.applyPadding padding) enc mask)
    have hc := call3_oracle x h H p.trace v (by
      intro f hf
      have hf' := (semanticFrom3_raw x H _ d.coins p.store r _ j.events helper
        (Semantic.applyPadding padding) enc mask f).mp hf
      simpa [j,join,hp] using hf') p.trace.length
    have hje : j.events = p.trace.map EEvent.read ++
        (PModel.run x H (input (nonceId d.coins.1) r) 18).events.map
          (fun e => .structured (relocate p.trace.length e)) := by
      simp only [j,join,hp,List.length_map]
    rw [← hje]
    simp only [List.append_nil]
    change (reads H p.trace ++ (sreads x (PModel.run x H (input (nonceId d.coins.1) r) 18).events ++
      ereads3 x H (v.events.drop j.events.length)),call3 x h (received (reads H p.trace)) p.trace.length v) = _
    rw [← List.append_assoc,← hj,ht,hc]

theorem causal_eval3_local {Seed : Type} (data : Seed → AttemptData) (seed : Seed)
    (x : Public) (h : History) (H : Hash) (helper : Semantic.Helper) (padding : Semantic.Padding)
    (enc : Semantic.EncodeC2) (mask : Semantic.MaskSum) (he : ReadyLocal enc) (hm : ReadyLocal mask) :
    eval H (honestCode3 data seed x h helper padding enc mask) =
      let d := data seed
      let p := prelude ⟨x,d.variant⟩ d.witness d.coins H (eraseEncoder d.encoder) d.available d.store
      let v := Semantic.runAttempt ⟨x,d.variant⟩ d.witness d.coins H (eraseEncoder d.encoder)
        d.available d.store (nonceId d.coins.1) helper padding enc mask
      (ereads3 x H v.events,call3 x h H p.trace.length v) := by
  rw [causal_eval3]
  dsimp only
  rw [restrict_local _ _ _ _ _ _ _ _ _ _ _ _ he hm]

#print axioms causal_eval3
#print axioms causal_eval3_local
#print axioms semanticFrom3_direct
#print axioms semanticFrom3_raw
#print axioms semanticFrom3_prefix
#print axioms call3_oracle
end PVSim.Causal
end
