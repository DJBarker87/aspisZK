import CoverOpeningPrefix
import CoverStatementOpening
import V1OpeningPath

/-! The empty rho absorb payload needs no field-record realization. Choose
an accepted scanner branch ending at the requested prior state. -/
noncomputable section
open Classical
namespace ManySpend.Cover
open AspisRR.Repaired
open V1Close PTOP PTOP.ComposeFactor33P PTOP.ComposeInstance44P PTOP.ComposeChallenge40P
open PTOP.ComposeSeparation36sP PTOP.AspisPrivacyCertificate50P PTOP.AspisPrivacyCertificate57cP
open PTOP.AspisPrivacyCertificate62
open PVSim PVSim.Causal PVSim.Prelude PVSim.PreludeJoin
open PVSim.Round23 PVSim.Round23.Provenance
open AspisV8R19.DuplexFrames AspisV8R19.SourceDuplexStep
open AspisV8R19.MemoizedProgramLaw AspisV8R19.OracleProgramOps
set_option autoImplicit false
set_option maxHeartbeats 600000
set_option maxRecDepth 2048
attribute [local irreducible] readSet ComposeP.addresses saltsCode foldedTreeCode6 PModel.offset wideIndex68

/-- An arbitrary received answer can lead to a chosen continuation. -/
theorem byte_tail_mem {O : Type} (n : Nat) (q : Bytes) (k : State → Program Bytes State O)
    (v : State) : ComposeP.addresses n (k v) ⊆ ComposeP.addresses (n+1) (.ask q k) := by
  have h := readSet_tail n ((0,.statement,0),q) (fun v => mark33 0 .statement (k v) 0) v
  simpa only [readSet,erase33,erase_mark33] using h

/-- Scanner acceptance can retain any prescribed state. All eight pairs are
still read, including the tail after the first accepted three-pair prefix. -/
theorem query_state_path (s : State) (payload : Bytes) (next : State) :
    ∃ q, PPath (queryCode5 s payload) 17 q ∧
      ∃ qs, q.outcome = .accepted qs next := by
  let H : Hash := fun _ => 0
  let ps := pairsAnswers5 H 5 next
  have tail : PPath (pairsCode5 5 next) 10 ps := by
    have h := ppath_eval44 H (pairsCode5 5 next)
    simpa only [pairsCode5_eval,pairsReads5_length,pairsAnswers5_length] using h
  let p0 : Pair5 := ⟨0,wideIndex68 0,0⟩
  let p1 : Pair5 := ⟨0,wideIndex68 2,0⟩
  let p2 : Pair5 := ⟨0,wideIndex68 4,next⟩
  have hp := pairs_cons_path 7 14 0 0 (wideIndex68 0) (p1::p2::ps)
    (pairs_cons_path 6 12 0 0 (wideIndex68 2) (p2::ps)
      (pairs_cons_path 5 10 0 next (wideIndex68 4) ps tail))
  let q : QueryReceipt5 := ⟨s,payload,0,p0::p1::p2::ps⟩
  refine ⟨q,?_,?_⟩
  · unfold queryCode5
    apply PPath.ask
    simpa only [Nat.add_zero] using PPath_bind44
      (f := fun ps => .done (⟨s,payload,0,ps⟩ : QueryReceipt5)) hp (PPath.done q)
  · exact scanPairs_wide_success68 0 (by norm_num) p0 p1 p2 ps 0 rfl rfl rfl

/-- The received scanner state is unconstrained by its fixed payload. -/
theorem after_tree_rho_mem {Z : Type} (a : Arith5 Z) (m : Material5)
    (q1 w1 : Vector5 256) (x : AspisRR.Public) (b0 : Block5) (o : OpeningResult6)
    (t : State × List PVSim.Round23.Provenance.SEvent) (state : State) :
    (OpeningFrame5.absorb state 32 []).address ∈
      ComposeP.addresses 21 (afterTree6 a m q1 w1 x b0 o t) := by
  let b1 : Block5 := ⟨b0.advanced,30,bytes t.1 ++ (a.encode (a.round q1 w1)).1,0,0,0⟩
  let finalMessage := a.fold (n := 64) q1 (ordinarySample5 b1.squeezed) false
  obtain ⟨qr,hq,qs,accepted⟩ := query_state_path b1.advanced (a.encode finalMessage).1 state
  unfold afterTree6
  apply byte_bind_cont (block_path _ _ _) _ 18
  apply byte_bind_cont hq _ 1
  unfold finishQuery6
  rw [accepted]
  apply byte_bind_left
  unfold blockCode5
  exact byte_head_mem 0 _ _

/-- The folded tree and its salts remain symbolic whole paths. -/
theorem after_alpha_rho_mem {Z : Type} (a : Arith5 Z) (m : Material5)
    (x : AspisRR.Public) (attempt : Nat) (ctx : Context) (seed : State)
    (q w : Vector5 1024) (o : OpeningResult6) (b0 : Block5)
    (total : ∀ v, ∃ word, a.evaluate v = some word) (state : State) :
    (OpeningFrame5.absorb state 32 []).address ∈
      ComposeP.addresses (2*2^18+(PModel.offset 18 19+21))
        (afterAlpha06 a m x attempt ctx seed q w o b0) := by
  let q1 := a.fold (n := 256) q (ordinarySample5 b0.squeezed) false
  let w1 := a.fold (n := 256) w (ordinarySample5 b0.squeezed) true
  let newer := {o with first := o.first ++ [b0],q1 := some q1}
  obtain ⟨word,hw⟩ := total q1
  obtain ⟨sv,ps⟩ := salts_record_path ctx seed 0x72 (2^18)
  let d : PModel.Input := ⟨attempt,fun i => (foldedPayload5 a word i).1,answerAt sv.2.1⟩
  obtain ⟨tv,pt⟩ := folded_tree_path x d 18
  unfold afterAlpha06
  dsimp only
  dsimp only [q1] at hw
  rw [hw]
  apply byte_bind_cont ps _ (PModel.offset 18 19+21)
  apply byte_bind_cont pt _ 21
  exact after_tree_rho_mem a m q1 w1 x b0 {newer with saltReads := sv.1} tv state

/-- Every empty rho absorb is in the opening's all-answer address set. -/
theorem opening_rho_mem {Z : Type} (a : Arith5 Z) (m : Material5)
    (x : AspisRR.Public) (semanticState : State) (attempt : Nat) (ctx : Context) (seed : State)
    (weights : ∀ m k, ∃ w, a.weights m k = some w)
    (evaluation : ∀ v, ∃ word, a.evaluate v = some word) (state : State) :
    (OpeningFrame5.absorb state 32 []).address ∈
      ComposeP.addresses (B40+30) (openingCode a m x 2 semanticState attempt ctx seed) := by
  let material := restrictMaterial5 m
  let columns := a.columns material
  let g : Block5 := ⟨0,27,(a.encode (a.y1 columns material.z1)).1,0,0,0⟩
  let q := a.batch columns (gammaSample5 g.squeezed)
  let k : Block5 := ⟨g.advanced,28,(a.encode (fun _ : Fin 1 => a.inactive q material)).1,0,0,0⟩
  let o : OpeningResult6 := {emptyOpening6 .success with
    start := [((OpeningFrame5.start 2 semanticState).address,0)],first := [g,k]}
  obtain ⟨w,hw⟩ := weights material (ordinarySample5 k.squeezed)
  let b0 : Block5 := ⟨k.advanced,29,(a.encode (a.round q w)).1,0,0,0⟩
  have count : B40+30 = (3+(3+(3+(2*2^18+(PModel.offset 18 19+21)))))+1 := by
    have ht := height18_count36s
    have hb := B40_eq
    omega
  rw [count]
  unfold openingCode
  rw [if_neg (by simp)]
  apply byte_tail_mem _ _ _ 0
  apply byte_bind_cont (block_path _ _ _) _ (3+(3+(2*2^18+(PModel.offset 18 19+21))))
  apply byte_bind_cont (block_path _ _ _) _ (3+(2*2^18+(PModel.offset 18 19+21)))
  rw [hw]
  apply byte_bind_cont (block_path _ _ _) _ (2*2^18+(PModel.offset 18 19+21))
  exact after_alpha_rho_mem a material x attempt ctx seed q w o b0 evaluation state


/-- An opening address uniform over recovered material lifts through any
successful actual arithmetic prefix. This does not assert arbitrary material
is reachable: rho will discharge this sufficient condition without using it. -/
theorem opening_all_material_mem_AD {C D : Type} (s : CallInputs21 C D) (store : Store)
    (pc : PC50) (H : Hash) (hpre : publicPrecheck21 s = true)
    (entry : publicEntry (pubView s store) pc) (n : Nat) (cap : N4+n ≤ 28423216) (q : Bytes) :
    let s' := withCoins50 s pc
    let d := attemptData7 (backbone21 s').data 0 store
    let fixed := {backbone21 s' with padding := paddingAt14m H (backbone21 s') (padding21 s') d}
    let p4 := eval H (honestCode4 (fun _ : Unit => d) () s'.publicInput s'.history
      s'.helper fixed.padding fixed.encodeC2 fixed.maskSum fixed.arith4)
    p4.2.cut = .success →
    (∀ m ctx seed state, q ∈ ComposeP.addresses n
      (openingCode fixed.arith5 m s'.publicInput 2 state (nonceId d.coins.1) ctx seed)) →
      q ∈ AD57 s store := by
  intro s' d fixed p4 success all
  have ent : EntersMaterial44 s' store := (entry_public s store pc).mpr entry
  obtain ⟨sec,hsec,_⟩ := env_none44 _ _ _ ent
  obtain ⟨⟨m,ctx,seed,state⟩,hm⟩ := arithmetic_success_opening_material H fixed d sec hsec success
  change openingMaterial6 d s'.publicInput p4.1 s'.helper fixed.padding
    fixed.encodeC2 fixed.maskSum p4.2 = some (m,ctx,seed,state) at hm
  have variant : d.variant = 2 := by
    have hv := hpre
    simp only [publicPrecheck21,Bool.and_eq_true,decide_eq_true_eq] at hv
    exact hv.1
  apply opening_byte_AD s store pc H hpre n cap
  change q ∈ ComposeP.addresses n
    (afterPrefix6 fixed.arith5 d s'.publicInput s'.helper fixed.padding fixed.encodeC2 fixed.maskSum p4)
  rw [afterPrefix6,hm,variant]
  apply byte_bind_left
  exact all m ctx seed state

/-- Empty rho absorbs do not need the simulator's field values or challenges
realized. They use any successful native arithmetic prefix. -/
theorem rho_addresses_of_entry {C D : Type} (s : CallInputs21 C D) (store : Store)
    (hpre : publicPrecheck21 s = true) (guard : sourcePublicCheck s.publicInput = true)
    (pc : PC50) (entry : publicEntry (pubView s store) pc)
    (helper : HelperReachable (withCoins50 s pc))
    (boundaries : ClearBoundaries (withCoins50 s pc)) (terminal : ClearTerminal (withCoins50 s pc))
    (width : ∀ r hs i, ((backbone21 (withCoins50 s pc)).encodeC2 r hs i).length = 128)
    (alpha : List Q4) (length : alpha.length = 10)
    (pass : (withCoins50 s pc).arith4.extraMaskOk alpha = true)
    (weights : ∀ m k, ∃ w, (backbone21 (withCoins50 s pc)).arith5.weights m k = some w)
    (evaluation : ∀ v, ∃ word, (backbone21 (withCoins50 s pc)).arith5.evaluate v = some word)
    (state : State) : (OpeningFrame5.absorb state 32 []).address ∈ AD57 s store := by
  let s' := withCoins50 s pc
  have ent : EntersMaterial44 s' store := (entry_public s store pc).mpr entry
  obtain ⟨H,success⟩ := entered_arithmetic_success s' store guard ent helper boundaries terminal
    width alpha length pass
  apply opening_all_material_mem_AD s store pc H hpre entry (B40+30)
    (by rw [N4_value,B40_eq]; omega) _ success
  intro m ctx seed before
  exact opening_rho_mem _ m _ before _ ctx seed weights evaluation state


open PTOP.AspisPrivacyCertificate62.AdaptiveAspis PTOP.ComposeReplayX

/-- The original allocation and clear-material hypotheses suffice for rho. -/
theorem statement_rho {F E : Type} [Field F] [Field E] [Fintype F] [Fintype E]
    {pivot : Fin 10 → Bool} (a : AspisData pivot F E) (epsChk : ℚ)
    (h : StatementHypotheses a epsChk) (pc : PC50) (entry : publicEntry (pubView a.s a.store) pc)
    (alpha : List Q4) (length : alpha.length = 10) (pass : a.earlyGuard alpha = true)
    (state : State) : (OpeningFrame5.absorb state 32 []).address ∈ AD57 a.s a.store := by
  obtain ⟨boundaries,terminal⟩ := statement_clear_arithmetic a epsChk h pc
  apply rho_addresses_of_entry a.s a.store h.precheck_added h.guard_added pc entry
    (statement_helper_reachable a epsChk h pc) boundaries terminal (h.c2width pc) alpha length _ _ _ state
  · rw [h.instance_added]
    exact pass
  · rw [h.instance_added]
    intro m k
    change ∃ w, (if a.allocateWeights (restrictOpening21 m) k then some _ else none) = some w
    rw [h.weights_total]
    exact ⟨_,rfl⟩
  · rw [h.instance_added]
    intro v
    change ∃ word, (if a.allocateEvaluation v then some _ else none) = some word
    rw [h.evaluation_total]
    exact ⟨_,rfl⟩

/-- Final transcript reduction after all non-field payload obligations are
removed. The surviving hypotheses are the exact undisclosed payload work. -/
theorem statement_transcript_of_remaining_payloads
    {F E : Type} [Field F] [Field E] [Fintype F] [Fintype E]
    {pivot : Fin 10 → Bool} (a : AspisData pivot F E) (epsChk : ℚ)
    (h : StatementHypotheses a epsChk) (pc : PC50) (entry : publicEntry (pubView a.s a.store) pc)
    (alpha : List Q4) (length : alpha.length = 10) (pass : a.earlyGuard alpha = true)
    (g : GamePublication)
    (sem : ∀ r, 14 ≤ r → r < 27 →
      frameAddress a.s.publicInput (.semantic (g.answer10 (3*r)) r
        (semanticPayload10 g r).1 (semanticPayload10 g r).2) ∈ AD57 a.s a.store)
    (opening : ∀ r, 27 ≤ r → r < 31 →
      (OpeningFrame5.absorb (openingRow10 g r).before r (g.payload10 r)).address ∈ AD57 a.s a.store)
    (scanner : (OpeningFrame5.absorb (scanner10 g).before 31 (scanner10 g).payload).address ∈ AD57 a.s a.store) :
    ∀ z ∈ transcriptReads10 a.s.publicInput g, z.1 ∈ AD57 a.s a.store := by
  exact statement_transcript_of_field_opening a epsChk h pc entry alpha length pass g sem opening scanner
    (statement_rho a epsChk h pc entry alpha length pass _)

end ManySpend.Cover
end
#print axioms ManySpend.Cover.byte_tail_mem
#print axioms ManySpend.Cover.query_state_path
#print axioms ManySpend.Cover.after_tree_rho_mem
#print axioms ManySpend.Cover.after_alpha_rho_mem
#print axioms ManySpend.Cover.opening_rho_mem

#print axioms ManySpend.Cover.opening_all_material_mem_AD
#print axioms ManySpend.Cover.rho_addresses_of_entry

#print axioms ManySpend.Cover.statement_rho
#print axioms ManySpend.Cover.statement_transcript_of_remaining_payloads
