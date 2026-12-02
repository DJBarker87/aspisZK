import CausalEval3

set_option autoImplicit false
noncomputable section
namespace PVSim.Causal
open AspisV8R19.DuplexFrames AspisV8R19.SourceDuplexStep
open AspisV8R19.MemoizedProgramLaw AspisV8R19.OracleProgramOps
open AspisRR (Public History)
open AspisRR.Repaired
open PVSim.Round23 PVSim.Round23.Provenance
open PVSim.Prelude PVSim.PreludeJoin
attribute [local instance] Classical.propDecidable

/-- Fixed game-tree capacity. The retry budget is charged one slot per
candidate, even though an expansion supplies eight candidates. Thus this is
an exact stated upper bound, not a claim of the least possible capacity. -/
def N3 : Nat := 8 * 2^18 + 16*(21345+4096) + 50

theorem N3_value : N3 = 2504258 := by norm_num [N3]

theorem next_trace_le3 (H : Hash) (source : Bool) (seed : State) (s : Cursor) :
    (next H source seed s).2.2.length ≤ 1 := by
  unfold next
  split <;> simp

theorem sample_trace_le3 (H : Hash) (source : Bool) (seed : State) (k : Nat) (s : Cursor) :
    (Prelude.sample H source seed k s).trace.length ≤ k := by
  induction k generalizing s with
  | zero => simp [Prelude.sample]
  | succ k ih =>
    have hn := next_trace_le3 H source seed s
    have ht := ih (next H source seed s).2.1
    simp only [Prelude.sample]
    generalize he : next H source seed s = z at *
    rcases z with ⟨v,cur,es⟩
    dsimp only at hn ht ⊢
    split <;> simp only [List.length_append] <;> omega

theorem stream_trace_le3 (H : Hash) (source : Bool) (seed : State) (n : Nat) (s : Cursor) :
    (stream H source seed n s).trace.length ≤ 16*n := by
  induction n generalizing s with
  | zero => simp [stream]
  | succ n ih =>
    have ha := sample_trace_le3 H source seed 16 s
    have ht := ih (Prelude.sample H source seed 16 s).cursor
    simp only [stream]
    split <;> simp only [List.length_append] <;> omega

theorem saltTrace_length3 (H : Hash) (c : Context) (s : State) (tag : Fin 256) :
    (saltTrace H c s tag).length = 2 * 2^18 := by
  have aux (is : List Nat) :
      (is.flatMap (fun i => [bindingFrame c,saltFrame H c s tag i])).length = 2*is.length := by
    induction is with
    | nil => simp
    | cons i is ih => simp [ih]; omega
  exact (aux (List.range (2^18))).trans (by rw [List.length_range])

theorem material_trace_le3 (H : Hash) (enc : Encoder) (w : Witness) (c : Context)
    (s : Secrets) (store : Store) :
    (material H enc w c s store).trace.length ≤ 4 + 16*(21345+4096) + 4*2^18 := by
  -- Exact-count ruling: the stream and counting carrier both use21345 words.
  have hm := stream_trace_le3 H false (answer H (maskFrame c s.root)) 21345 initial
  have hd := stream_trace_le3 H true
    (answer H (.dSeed (answer H (bindingFrame c)) (answer H (sourceFrame c s.root)))) 4096 initial
  unfold material
  dsimp only
  split
  · simp only [List.length_cons]; omega
  · split <;> simp only [List.length_append,List.length_cons,List.length_nil,saltTrace_length3] <;> omega

theorem prelude_trace_le3 (st : Statement) (w : Witness) (c : Coins) (H : Hash)
    (enc : Encoder) (available : Fin 16 → Bool) (store : Store) :
    (prelude st w c H enc available store).trace.length ≤ 6+16*(21345+4096)+4*2^18 := by
  unfold prelude
  split
  · split <;> simp
  · rename_i s hs
    dsimp only
    split
    · simp
    · rename_i ns hns
      let pf := ExtraFrame.statement st.pub.pubBytes
      let bf := ExtraFrame.precommit st.pub.pubBytes st.variant (answer H pf) s.nonce
      have hm := material_trace_le3 H enc w ⟨answer H pf,answer H bf,s.nonce⟩ s ns
      dsimp only [pf,bf] at hm
      simp only [List.length_append,List.length_cons,List.length_nil]
      omega

theorem c1_closed_count3 (x : Public) (H : Hash) (d : PModel.Input) (height shift : Nat) :
    Semantic.readCount x H ((PModel.closed x H d height (PModel.foldRow x H d height 0) height).map
      (fun e => .structured (relocate shift e))) = PModel.offset height (height+1) := by
  rw [Semantic.count_ones]
  · simp [PModel.closed_length]
  · intro e he
    simp only [List.mem_map,PModel.closed,List.mem_append,List.mem_map,List.mem_flatMap] at he
    rcases he with ⟨q,(⟨i,_,rfl⟩ | ⟨l,_,i,_,rfl⟩),rfl⟩
    · simp [PreludeJoin.eventReads,relocate,PModel.leafEvent,PModel.leaf,SEvent.erase,PVSim.Round23.eventReads]
    · simp [PreludeJoin.eventReads,relocate,PModel.nodeEvent,SEvent.erase,PVSim.Round23.eventReads]

theorem join_count_le3 (x : Public) (H : Hash) (a : Nat) (c : Coins) (p : Prelude.Result) (height : Nat) :
    Semantic.readCount x H (join x H a c p height).events ≤
      p.trace.length + PModel.offset height (height+1) + 1 := by
  cases hp : p.outcome with
  | Rejected why => simp [join,hp,Semantic.readCount,List.flatMap_map,PreludeJoin.eventReads,flatMap_one]; omega
  | Accepted r =>
    simp only [join,hp,Semantic.readCount_append,PModel.events_exact,List.map_append,List.map_cons,List.map_nil]
    rw [c1_closed_count3]
    simp [Semantic.readCount,List.flatMap_map,PreludeJoin.eventReads,relocate,SEvent.erase,
      PVSim.Round23.eventReads,flatMap_one]
    omega

theorem run_count_le3 (x : Public) (H : Hash) (a : Nat) (c : Coins) (p : Prelude.Result)
    (helper : Semantic.Helper) (pad : Semantic.Pad) (enc : Semantic.EncodeC2) (mask : Semantic.MaskSum) :
    Semantic.readCount x H (Semantic.run x H a c p helper pad enc mask 18).events ≤
      p.trace.length + 2*524287 + 46 := by
  have hj := join_count_le3 x H a c p 18
  rw [Semantic.height18_reads] at hj
  cases hp : p.outcome with
  | Rejected why => simp only [Semantic.run,hp]; omega
  | Accepted r =>
    have hb := Semantic.before_count x H a c p r 18
    cases hh : helper (Semantic.first x H a r 18).value (Semantic.second x H a r 18).value with
    | error why => simp only [Semantic.run,hp,hh]; omega
    | ok raw =>
      cases hd : pad raw with
      | error u => simp only [Semantic.run,hp,hh,hd]; omega
      | ok hs =>
        by_cases hl : hs.length = 1024
        · by_cases hz : Semantic.sum hs = Semantic.zero
          · simp only [Semantic.run,hp,hh,hd,hl,hz,ne_eq,not_true_eq_false,ite_false]
            rw [Semantic.finish_count,Semantic.height18_reads]
            omega
          · simp [Semantic.run,hp,hh,hd,hl,hz]; omega
        · simp [Semantic.run,hp,hh,hd,hl]; omega

theorem honestCode3_slots {Seed : Type} (data : Seed → AttemptData) (seed : Seed)
    (x : Public) (h : History) (H : Hash) (helper : Semantic.Helper) (padding : Semantic.Padding)
    (enc : Semantic.EncodeC2) (mask : Semantic.MaskSum) :
    (eval H (honestCode3 data seed x h helper padding enc mask)).1.length ≤ N3 := by
  rw [causal_eval3]
  dsimp only
  have hp := prelude_trace_le3 ⟨x,(data seed).variant⟩ (data seed).witness (data seed).coins H
    (eraseEncoder (data seed).encoder) (data seed).available (data seed).store
  have hr := run_count_le3 x H (nonceId (data seed).coins.1) (data seed).coins
    (prelude ⟨x,(data seed).variant⟩ (data seed).witness (data seed).coins H
      (eraseEncoder (data seed).encoder) (data seed).available (data seed).store)
    helper (Semantic.applyPadding padding) (fun r => enc (restrictReady r)) (fun r => mask (restrictReady r))
  change _ ≤ N3
  change Semantic.readCount x H _ ≤ N3
  unfold runAttempt3R Semantic.runAttempt
  unfold N3
  dsimp only at hr ⊢
  omega

/-- Half-open ranges in actual acceptance-trace indices. P is the reached
prelude length (sampler rejection counts vary); L is the leaf count. -/
def slotClasses3 (P : Nat) : List (String × Nat × Nat) :=
  let L := 2^18
  [("prelude tagged reads",0,P),("C1 leaves",P,P+L),
   ("C1 nodes",P+L,P+2*L-1),("start",P+2*L-1,P+2*L),
   ("rows 0-1",P+2*L,P+2*L+6),
   ("C2 leaves",P+2*L+6,P+3*L+6),("C2 nodes",P+3*L+6,P+4*L+5),
   ("rows 2-14",P+4*L+5,P+4*L+44)]

#print axioms honestCode3_slots
#print axioms N3_value
end PVSim.Causal
end
