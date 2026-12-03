import CoverSelectedPrefix
import CoverSemanticRows

/-! The selected material now supplies an actual native row14 address.
Identifying its field operand with the public supported claim is a separate
algebraic bridge; this file does not assume that equality. -/
noncomputable section
open Classical
namespace ManySpend.Cover
open V1Close PTOP PTOP.ComposeFactor33P PTOP.ComposeInstance44P PTOP.ComposeSeparation36sP
open PTOP.ComposeArithmetic18P PTOP.ComposeArithmetic22P PTOP.ComposeArithmetic23P PTOP.LinkModelPivot
open PTOP.AspisPrivacyCertificate50P PTOP.AspisPrivacyCertificate57cP
open PVSim PVSim.Causal PVSim.Prelude PVSim.PreludeJoin AspisRR.Repaired
open AspisV8R19.DuplexFrames AspisV8R19.SourceDuplexStep
open AspisV8R19.MemoizedProgramLaw AspisV8R19.OracleProgramOps
set_option autoImplicit false
set_option maxHeartbeats 500000
set_option maxRecDepth 2048
attribute [local irreducible] readSet ComposeP.addresses guarded33 treeCode preludeCode semanticCode c2Code3 PModel.offset

/-- Preserve the actual prelude outcome and source words in the recorded path,
rather than choosing the previous zero-stream existential prelude. -/
theorem prelude_record_path {C D : Type} (s : CallInputs21 C D) (store : Store) (H : Hash) :
    let d := attemptData7 (backbone21 s).data 0 store
    ∃ (L : Nat) (r : List (Bytes × State) × Prelude.Result),
      PPath (record33 (labelledPrelude36s s 0 store)) L r ∧
      r = eval H (preludeProgram14m d s.publicInput) ∧
      L ≤ 6+16*(21345+4096)+4*2^18 := by
  intro d
  let lp := record33 (labelledPrelude36s s 0 store)
  let L := (eval (nativeLabelHash36s H) lp).1.length
  have path := ppath_eval44 (nativeLabelHash36s H) lp
  have output : (eval (nativeLabelHash36s H) lp).2 =
      eval H (preludeProgram14m d s.publicInput) := labelled_prelude_record_native36s H s 0 store
  rw [output] at path
  have length : L = (eval H (preludeProgram14m d s.publicInput)).1.length := by
    dsimp only [L,lp]
    rw [eval_record33_36s]
    have e := congrArg (fun r => r.1.length) (erase_eval36s H (labelledPrelude36s s 0 store))
    simpa only [labelledPrelude36s,erase_prelude33,preludeProgram14m,List.length_map] using e.symm
  have bound : L ≤ 6+16*(21345+4096)+4*2^18 := by
    rw [length]
    unfold preludeProgram14m
    rw [preludeCode_eval]
    simpa only [reads,List.length_map] using prelude_trace_le3 ⟨s.publicInput,d.variant⟩ d.witness
      d.coins H (eraseEncoder d.encoder) d.available d.store
  exact ⟨L,_,path,rfl,bound⟩

/-- The row14 mask absorb precedes all sumcheck/boundary/terminal gates. -/
theorem semantic_mask_mem (x : AspisRR.Public) (a : Nat) (c : Coins) (store : Store)
    (ready : Prelude.Ready) (v : State) (prior : List EEvent) (helper : Semantic.Helper)
    (pad : Semantic.Pad) (enc : Semantic.EncodeC2) (mask : Semantic.MaskSum)
    (lambda chi : State) (raw hs : List Q4)
    (hh : helper (Semantic.sample lambda) (Semantic.sample chi) = .ok raw)
    (hp : pad raw = .ok hs) (hlen : hs.length = 1024) (hsum : Semantic.sum hs = Semantic.zero) :
    frameAddress x (.semantic v 14 3 (Semantic.wide (mask (restrictReady ready) hs))) ∈
      ComposeP.addresses (3+(3+(PModel.offset 18 19+(3*12+1))))
        (semanticCode x a c store ready v prior helper pad enc mask) := by
  obtain ⟨z0,p0,e0,s0⟩ := step_value_state_path x v lambda v 0 0 []
  obtain ⟨z1,p1,e1,s1⟩ := step_value_state_path x z0.state chi v 1 0 []
  unfold semanticCode
  apply byte_bind_cont p0 _ (3+(PModel.offset 18 19+(3*12+1)))
  apply byte_bind_cont p1 _ (PModel.offset 18 19+(3*12+1))
  simp only [e0,e1,hh,hp,hlen,hsum,ne_eq,not_true_eq_false,ite_false]
  obtain ⟨tree,pt,_⟩ := c2_root_path x _ 18 0
  apply byte_bind_cont pt _ (3*12+1)
  apply byte_bind_left
  rw [s1]
  have hm := rows_absorb_mem x (Semantic.payloads tree.1 (mask (restrictReady ready) hs))
    v 12 13 2 (by omega)
  simpa only [Nat.reduceAdd,Semantic.payloads,if_neg (by omega : (14:Nat) ≠ 2),ite_true] using hm

variable {F E : Type} [Field F] [Field E] [Fintype F] [Fintype E]

/-- Native row14 for ANY chosen decoded field-mask pair. No successful
sumcheck, guard4, publication, or degree/validity premise is needed. -/
theorem selected_mask_row14_native {C D : Type} (pivot : Fin 10 → Bool)
    (g : SpecAttempt.Public F E (SemanticChallenges22 F) 10 64 22)
    (base : Subfield F) (words : CanonicalWords18 base)
    (layout : TraceLayoutObligation23 pivot g (TraceModelP.elig pivot g) (TraceModelP.depR pivot g))
    (tower : LinkModel.TowerBasis base) (s : CallInputs21 C D) (store : Store)
    (hpre : publicPrecheck21 s = true) (pc : PC50) (entry : publicEntry (pubView s store) pc)
    (u : ReceivedTape18 42690 8192)
    (success : publicJoint pivot g base words layout tower u ≠ none)
    (masks : ConcreteSources.A base 10 × BIndependent pivot g base (TraceModelP.elig pivot g))
    (lambda chi : State)
    (helper : FixedHelperReachable (withCoins50 s pc) (Semantic.sample lambda) (Semantic.sample chi)) :
    ∃ (ready : Prelude.Ready) (hs : List Q4),
      readySources23 pivot g base layout words tower (restrictReady21 ready) = some masks ∧
      ∀ v, frameAddress s.publicInput (.semantic v 14 3
        (Semantic.wide ((backbone21 (withCoins50 s pc)).maskSum (restrictReady ready) hs))) ∈ AD57 s store := by
  let s' := withCoins50 s pc
  have ent : EntersMaterial44 s' store := (entry_public s store pc).mpr entry
  obtain ⟨H,ready,ha,hm⟩ := selected_masks_prelude pivot g base words layout tower s' store hpre ent u success masks
  obtain ⟨L,r,path,heq,bound⟩ := prelude_record_path s' store H
  have accepted : r.2.outcome = .Accepted ready := by rw [heq]; exact ha
  obtain ⟨raw,hs,hh,hpad,hlen,hsum⟩ := helper (restrictReady21 (restrictReady ready))
  have hp : Semantic.applyPadding (selectPadding14m s'.fallbackPadding (padding21 s') r.2) raw = .ok hs := by
    simpa only [selectPadding14m,accepted,padding21] using hpad
  refine ⟨ready,hs,hm,?_⟩
  intro v
  apply prefix_mem_AD s store pc _
    (L+((PModel.offset 18 19+1)+(3+(3+(PModel.offset 18 19+(3*12+1))))))
  · have ht := height18_count36s
    omega
  · apply after_prelude_subset s' store hpre L _ r path
    unfold afterPrelude314m
    dsimp only
    rw [accepted]
    obtain ⟨tree,pt,hstate⟩ := tree_lastState_path s.publicInput _ 18 v
    apply byte_bind_cont pt
    apply byte_bind_left
    rw [hstate]
    exact semantic_mask_mem s.publicInput _ _ _ ready v _ _ _ _ _ lambda chi raw hs hh hp hlen hsum

end ManySpend.Cover
end
#print axioms ManySpend.Cover.prelude_record_path
#print axioms ManySpend.Cover.semantic_mask_mem
#print axioms ManySpend.Cover.selected_mask_row14_native
