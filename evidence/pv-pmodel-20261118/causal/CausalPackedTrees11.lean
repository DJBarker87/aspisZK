import CausalTreeAttach11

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

/-- The semantic start follows, rather than belongs to, the C1 body. -/
theorem tree_body_prefix11 (x : Public) (H : Hash) (d : PModel.Input) (h : Nat) :
    (eval H (treeCode x d h)).1 = (eval H (treeBodyCode3 x d h)).1 ++
      [(frameAddress x (.start (PModel.foldRow x H d h 0)),
        H (frameAddress x (.start (PModel.foldRow x H d h 0))))] := by
  rw [treeCode_eval,treeCode_eval3]
  simp [PModel.events_exact,bodyEvents3,sreads_append,sreads,SEvent.erase,PVSim.Round23.eventReads]

theorem tree_length11 (x : Public) (H : Hash) (d : PModel.Input) (h : Nat) :
    (eval H (treeCode x d h)).1.length = 2^(h+1) := by
  rw [tree_body_prefix11,List.length_append]
  simp only [treeCode_eval3,body_reads_length6,List.length_cons,List.length_nil]
  have hi := offset_closed10 h (h+1) (by omega)
  have hp : 0 < 2^(h+1) := by positivity
  simp only [Nat.sub_self,Nat.pow_zero] at hi
  omega

/-- An accepted prelude places the C1 body at the actual prelude read count.
The suffix remains arbitrary, including every refusal and private cut. -/
theorem c1_block_prefix11 (d : AttemptData) (x : Public) (hist : History) (H : Hash)
    (helper : Semantic.Helper) (padding : Semantic.Padding) (enc : Semantic.EncodeC2)
    (mask : Semantic.MaskSum) (r : Ready)
    (accepted : (eval H (preludeCode ⟨x,d.variant⟩ d.witness d.coins d.encoder d.available d.store)).2.outcome = .Accepted r) :
    ∃ after,
      (eval H (honestCode3 (fun _ : Unit => d) () x hist helper padding enc mask)).1 =
      (eval H (preludeCode ⟨x,d.variant⟩ d.witness d.coins d.encoder d.available d.store)).1 ++
      (eval H (treeBodyCode3 x (input (nonceId d.coins.1) r) 18)).1 ++ after := by
  simp only [honestCode3,eval_bind,record_eval,accepted]
  rw [tree_body_prefix11]
  simp only [eval,List.append_nil,List.append_assoc]
  exact ⟨_,rfl⟩

/-- The two semantic rows before C2 contribute exactly six actual reads. -/
theorem semantic_c2_block11 (x : Public) (H : Hash) (attempt : Nat) (coins : Coins)
    (store : Store) (r : Ready) (state : State) (prior : List EEvent)
    (helper : Semantic.Helper) (pad : Semantic.Pad) (enc : Semantic.EncodeC2)
    (mask : Semantic.MaskSum) (sem : Semantic.Success)
    (success : (eval H (semanticCode x attempt coins store r state prior helper pad enc mask)).2.outcome = .success sem) :
    ∃ d2 before after,
      before.length = 6 ∧
      (eval H (semanticCode x attempt coins store r state prior helper pad enc mask)).1 =
        before ++ (eval H (c2Code3 x d2 18)).1 ++ after := by
  simp only [semanticCode,eval_bind,stepCode3_eval] at success ⊢
  split at success
  · simp [eval] at success
  · split at success
    · simp [eval] at success
    · split at success
      · simp [eval] at success
      · split at success
        · simp [eval] at success
        · rename_i hs hpad hlen hsum
          simp only [if_neg hlen,if_neg hsum,eval_bind,eval,List.append_nil]
          refine ⟨Semantic.c2Input attempt r hs (fun _ => enc (restrictReady r)),
            ereads3 x H (Semantic.step x H state 0 0 []).events ++
              ereads3 x H (Semantic.step x H (Semantic.step x H state 0 0 []).state 1 0 []).events,
            (eval H (rowsCode3 x
              (Semantic.payloads (eval H (c2Code3 x (Semantic.c2Input attempt r hs
                (fun _ => enc (restrictReady r))) 18)).2.1 (mask (restrictReady r) hs))
              2 13 (Semantic.step x H (Semantic.step x H state 0 0 []).state 1 0 []).state)).1,?_,?_⟩
          · simp [ereads3,Semantic.step,Semantic.query,PreludeJoin.eventReads,SEvent.erase,
              PVSim.Round23.eventReads]
          · simp only [eval_bind,eval,List.append_nil,List.append_assoc]

/-- Every slice-4 result retains the original prefix call verbatim. -/
theorem afterPrefix4_prior11 {C : Type} (a : Arith4 C) (d : AttemptData) (x : Public)
    (H : Hash) (helper : Semantic.Helper) (padding : Semantic.Padding)
    (enc : Semantic.EncodeC2) (mask : Semantic.MaskSum)
    (p : List (Bytes × State) × JointCall SRun) :
    (eval H (afterPrefix4 a d x helper padding enc mask p)).2.priorCall = p.2 := by
  unfold afterPrefix4
  split
  · rfl
  · obtain ⟨o,_,he⟩ := suffixCode4_eval a _ _ x H p.2
    rw [he]
    cases hc : o.cut with
    | some why => simp [hc,finishSum4]
    | none => simp [hc,finishCircle4]

theorem afterPrefix6_prior11 {C : Type} (a : Arith5 C) (d : AttemptData) (x : Public)
    (H : Hash) (helper : Semantic.Helper) (padding : Semantic.Padding)
    (enc : Semantic.EncodeC2) (mask : Semantic.MaskSum) (p : List (Bytes × State) × Result4) :
    (eval H (afterPrefix6 a d x helper padding enc mask p)).2.priorResult = p.2 := by
  unfold afterPrefix6
  split
  · rfl
  · simp [eval_bind,eval]

/-- Later slices and final assembly append reads; none displaces a C1 slot. -/
theorem attempt_c1_slots11 {C D : Type} (s : CallInputs7 C D) (H : Hash)
    (k : Nat) (store : Store) (r : Ready)
    (accepted : (eval H (preludeCode ⟨s.publicInput,(attemptData7 s.data k store).variant⟩
      (attemptData7 s.data k store).witness (attemptData7 s.data k store).coins
      (attemptData7 s.data k store).encoder (attemptData7 s.data k store).available store)).2.outcome = .Accepted r) :
    let d := attemptData7 s.data k store
    let P := (eval H (preludeCode ⟨s.publicInput,d.variant⟩ d.witness d.coins d.encoder d.available d.store)).1.length
    let input := input (nonceId d.coins.1) r
    (∀ i, i < PModel.width 18 0 →
      (eval H (attemptCode s.data k store s.publicInput s.history s.helper s.padding
        s.encodeC2 s.maskSum s.arith4 s.arith5 s.pass)).1[P+i]? =
      some (frameAddress s.publicInput (.leaf 0x71 (input.payload i) (input.salt i)),
        PModel.leafWord s.publicInput H input i)) ∧
    (∀ l i, l < 18 → i < PModel.width 18 (l+1) →
      (eval H (attemptCode s.data k store s.publicInput s.history s.helper s.padding
        s.encodeC2 s.maskSum s.arith4 s.arith5 s.pass)).1[P+PModel.offset 18 (l+1)+i]? =
      some (frameAddress s.publicInput (.node (PModel.foldRow s.publicInput H input l (2*i))
        (PModel.foldRow s.publicInput H input l (2*i+1))),PModel.foldRow s.publicInput H input (l+1) i)) := by
  dsimp only
  obtain ⟨after,he⟩ := c1_block_prefix11 (attemptData7 s.data k store) s.publicInput s.history H
    s.helper s.padding s.encodeC2 s.maskSum r accepted
  simp only [attemptCode_eval,honestCode6,eval_bind,record_eval,honestCode4,he]
  constructor
  · intro i hi
    simpa only [List.append_assoc] using
      packed_slot11 _ _ _ i _ (body_leaf_slot10 s.publicInput H _ 18 i hi)
  · intro l i hl hi
    simpa only [List.append_assoc,Nat.add_assoc] using
      packed_slot11 _ _ _ (PModel.offset 18 (l+1)+i) _
        (body_node_slot10 s.publicInput H _ 18 l i hl hi)

#print axioms tree_body_prefix11
#print axioms tree_length11
#print axioms c1_block_prefix11
#print axioms semantic_c2_block11
#print axioms afterPrefix4_prior11
#print axioms afterPrefix6_prior11
#print axioms attempt_c1_slots11
end PVSim.Causal
end
