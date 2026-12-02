import AspisRR180Product

set_option autoImplicit false
noncomputable section
namespace AspisRR.Round180
open FS FS2 AspisV8PairedCommitment AspisR1
open AspisV8R19.DuplexFrames AspisV8R19.SourceDuplexStep
open AspisV8R19.MemoizedProgramLaw AspisV8R19.OracleProgramOps
open AspisV8R19.OracleResampling AspisRR.Repaired AspisRR.VisitTrace
open PVSim.Round23 PVSim.Round23.Provenance OraclePortStoredExperimentC4
open Round178 Round179
attribute [local instance] Classical.propDecidable
attribute [local irreducible] Round168.campaign Round168.Fixed.campaign
  Round104.materialize Round174.twoCallProgram Round174.stagedTable
  Round168.Fixed.terminal Round168.Fixed.firstTrack Round168.Fixed.secondTrack
  AspisR33.HitMass.verifier

/-- The existing campaign's public suffix: the probe and all verifier reads. -/
def endSuffix (f : Input) (D : LiteralByteProtocol.Decoder) (_left right : Reply) :
    Program Bytes State Bool :=
  .ask Round168.Fixed.probe fun v =>
    AspisR33.HitMass.verifier D AspisR33.dV_aspisR33
      (if v = 0 then f else right.getD (Round155.fallback Round155.fixedPublic))

attribute [local irreducible] endSuffix

theorem coll_log {O P : Type} (iv : State) (Q : Nat) (v : View Bytes State O)
    (w : View Bytes State P) (same : v.1 = w.1) :
    BinCombinedMerkleCollision.Coll iv Q v ↔ BinCombinedMerkleCollision.Coll iv Q w := by
  unfold BinCombinedMerkleCollision.Coll BinRawByteCollisionTargets.event
  rw [same]

theorem captured_post_eval {O : Type} (tape : Nat → State)
    (post : Reply → Reply → Program Bytes State O) (H : Bytes → State) :
    (eval H (Round174.twoCallProgram tape (fun l r => Round87.capture (post l r)))).2 =
      eval H (post (Round168.Fixed.firstTrack tape H).2.1.reply
        (Round168.Fixed.secondTrack tape H).2.1.reply) := by
  simp only [Round174.two_call_eval,Round87.capture_eval]

theorem captured_post_log {O : Type} (tape : Nat → State)
    (post : Reply → Reply → Program Bytes State O) (H : Bytes → State) :
    (eval H (Round174.twoCallProgram tape (fun l r => Round87.capture (post l r)))).2.1 =
      (eval H (post (Round168.Fixed.firstTrack tape H).2.1.reply
        (Round168.Fixed.secondTrack tape H).2.1.reply)).1 :=
  congrArg Prod.fst (captured_post_eval tape post H)

theorem clean_score_one {O P : Type} (labels : Fin Round174.B → State) (iv : State) (Q : Nat)
    (v : View Bytes State (View Bytes State O)) (w : View Bytes State P)
    (clean : ¬ BinCombinedMerkleCollision.Coll iv Q w) (logs : v.1 = w.1)
    (window : suffixWindow labels v.2.1) :
    (1:ℚ) ≤ cleanSuffixScore labels iv Q v := by
  have good : ¬ BinCombinedMerkleCollision.Coll iv Q v := fun bad => clean ((coll_log iv Q v w logs).mp bad)
  rw [cleanSuffixScore,if_pos ⟨good,window⟩]

theorem terminal_log_replay (D : LiteralByteProtocol.Decoder) (H : Bytes → State)
    (log : List (Bytes × State)) (o : Outcome) (row : Program Bytes State Bool)
    (same : row = AspisR33.HitMass.verifier D AspisR33.dV_aspisR33 o.forgery)
    (consistent : ∀ e ∈ log, e.2 = H e.1)
    (sub : ∀ input ∈ (eval H row).1.map Prod.fst, input ∈ log.map Prod.fst) :
    (eval (OracleProgramReplay.oracleOf log)
      (AspisRR.experiment D AspisR33.dV_aspisR33 (.done o))).1 = (eval H row).1 := by
  have replay := OracleProgramReplay.eval_oracleOf H row log consistent sub
  simpa only [same,AspisRR.experiment,eval_bind,eval,List.nil_append,List.append_nil] using congrArg Prod.fst replay

theorem end_suffix_log (tape : Nat → State) (f : Input)
    (D : LiteralByteProtocol.Decoder) (H : Bytes → State) :
    (eval H (endSuffix f D (Round168.Fixed.firstTrack tape H).2.1.reply
      (Round168.Fixed.secondTrack tape H).2.1.reply)).1 =
      (Round168.Fixed.probe,H Round168.Fixed.probe) ::
        (eval H (Round168.Fixed.terminal tape f D H)).1 := by
  simp only [endSuffix,eval,Round168.Fixed.terminal,Round168.Fixed.outcome]

theorem end_program_log (tape : Nat → State) (f : Input)
    (D : LiteralByteProtocol.Decoder) (H : Bytes → State) :
    (eval H (Round174.twoCallProgram tape (endSuffix f D))).1 =
      (run H (Round168.Fixed.campaign tape f D)).1 := by
  rw [Round174.two_call_eval]
  change Round174.pairLog tape H ++
    (eval H (endSuffix f D (Round168.Fixed.firstTrack tape H).2.1.reply
      (Round168.Fixed.secondTrack tape H).2.1.reply)).1 = _
  rw [end_suffix_log,(Round168.Fixed.actual tape f D H).1]
  rfl

/-- Generic form of the run projection, free of the concrete campaign. -/
theorem run_fst_erase {O : Type} (H : Bytes → State) (T : Trace SRun O) :
    (run H T).1 = (eval H (erase T)).1 := congrArg Prod.fst (run_projection H T)

theorem end_program_budget (tape : Nat → State) (f : Input)
    (D : LiteralByteProtocol.Decoder) (H : Bytes → State) :
    firstReads emptyTable (eval H (Round174.twoCallProgram tape (endSuffix f D))).1 ≤ Round168.Fixed.Q := by
  rw [end_program_log,run_fst_erase H (Round168.Fixed.campaign tape f D)]
  exact Round168.Fixed.budget tape f D H

/-- Replay the terminal verifier on the full original log, retaining its
complete read sequence even on rejection. -/
theorem end_terminal_replay (tape : Nat → State) (f : Input)
    (D : LiteralByteProtocol.Decoder) (H : Bytes → State) :
    (Round64.terminal D (run H (Round168.Fixed.campaign tape f D))).1 =
      (eval H (Round168.Fixed.terminal tape f D H)).1 := by
  let T := Round168.Fixed.campaign tape f D
  have projection : (run H T).1 = (eval H (erase T)).1 := run_fst_erase H T
  apply terminal_log_replay D H (run H T).1 (run H T).2.1.1
    (Round168.Fixed.terminal tape f D H)
  · rw [(Round168.Fixed.actual tape f D H).2.1]
    unfold Round168.Fixed.terminal
    rfl
  · rw [projection]; exact FS.eval_consistent H _
  · intro input mem
    change input ∈ (run H (Round168.Fixed.campaign tape f D)).1.map Prod.fst
    rw [(Round168.Fixed.actual tape f D H).1]
    simp only [List.map_append,List.map_cons,List.mem_append,List.mem_cons]
    exact Or.inr (Or.inr mem)

theorem terminal_suffix_window (coins : Fin Round168.coinCount)
    (salt : Fin Round168.Fixed.N → State) (labels : Fin Round174.B → State)
    (good : Function.Injective salt) (f : Input) (D : LiteralByteProtocol.Decoder)
    (iv : State) (H : Bytes → State)
    (hit : Round170.chargedTerminal D iv Round168.Fixed.Q
      (run (complete (Round174.stagedTable coins salt labels) H) (Round168.campaign coins f D))) :
    let K := complete (Round174.stagedTable coins salt labels) H
    let tape := Round168.expand (Round168.decodeCoins coins)
    suffixWindow labels (eval K (endSuffix f D (Round168.Fixed.firstTrack tape K).2.1.reply
      (Round168.Fixed.secondTrack tape K).2.1.reply)).1 := by
  intro K tape
  have bad := Round174.charged_terminal_first_bad coins f D iv salt labels good H hit
  obtain ⟨input,answer,mem,j,window⟩ := (Round174.terminal_first_bad_iff labels D _).mp bad
  rw [Round168.campaign_eq,end_terminal_replay] at mem
  rw [end_suffix_log]
  exact ⟨j,input,answer,List.mem_cons_of_mem _ mem,window⟩

theorem captured_window {O : Type} (labels : Fin Round174.B → State) (tape : Nat → State)
    (post : Reply → Reply → Program Bytes State O) (H : Bytes → State)
    (hit : suffixWindow labels (eval H (post (Round168.Fixed.firstTrack tape H).2.1.reply
      (Round168.Fixed.secondTrack tape H).2.1.reply)).1) :
    suffixWindow labels
      (eval H (Round174.twoCallProgram tape (fun l r => Round87.capture (post l r)))).2.1 := by
  rw [captured_post_log]
  exact hit

/-- Generic projection of the charged-terminal predicate, free of any concrete run. -/
theorem charged_clean (D : LiteralByteProtocol.Decoder) (iv : State) (Q : Nat)
    (z : Round56.Observation) (h : Round170.chargedTerminal D iv Q z) :
    ¬ BinCombinedMerkleCollision.Coll iv Q (Round56.view z) := h.2

/-- Generic projection of the observation view, free of any concrete run. -/
theorem view_fst (z : Round56.Observation) : (Round56.view z).1 = z.1 := rfl

theorem end_captured_log (coins : Fin Round168.coinCount) (f : Input)
    (D : LiteralByteProtocol.Decoder) (H : Bytes → State) :
    (eval H (Round174.twoCallProgram (Round168.expand (Round168.decodeCoins coins))
      (fun l r => Round87.capture (endSuffix f D l r)))).1 =
    (Round56.view (run H (Round168.campaign coins f D))).1 := by
  have h1 := captured_suffix_log (Round168.expand (Round168.decodeCoins coins)) (endSuffix f D) H
  have h2 := end_program_log (Round168.expand (Round168.decodeCoins coins)) f D H
  have h3 : (run H (Round168.campaign coins f D)).1 =
      (run H (Round168.Fixed.campaign (Round168.expand (Round168.decodeCoins coins)) f D)).1 :=
    congrArg (fun T => (run H T).1) (Round168.campaign_eq coins f D)
  exact (h1.trans h2).trans (h3.symm.trans (view_fst _).symm)

/-- Pointwise consumer inclusion into the exact clean suffix score. -/
theorem terminal_clean_score (coins : Fin Round168.coinCount)
    (salt : Fin Round168.Fixed.N → State) (labels : Fin Round174.B → State)
    (good : Function.Injective salt) (f : Input) (D : LiteralByteProtocol.Decoder)
    (iv : State) (H : Bytes → State) :
    let K := complete (Round174.stagedTable coins salt labels) H
    (if Round170.chargedTerminal D iv Round168.Fixed.Q (run K (Round168.campaign coins f D))
      then (1:ℚ) else 0) ≤
    cleanSuffixScore labels iv Round168.Fixed.Q
      (eval K (Round174.twoCallProgram (Round168.expand (Round168.decodeCoins coins))
        (fun l r => Round87.capture (endSuffix f D l r)))) := by
  intro K
  by_cases hit : Round170.chargedTerminal D iv Round168.Fixed.Q (run K (Round168.campaign coins f D))
  · rw [if_pos hit]
    have window := captured_window labels (Round168.expand (Round168.decodeCoins coins))
      (endSuffix f D) K (terminal_suffix_window coins salt labels good f D iv H hit)
    exact clean_score_one (v := eval K (Round174.twoCallProgram
        (Round168.expand (Round168.decodeCoins coins))
        (fun l r => Round87.capture (endSuffix f D l r))))
      (w := Round56.view (run K (Round168.campaign coins f D)))
      labels iv Round168.Fixed.Q (charged_clean D iv Round168.Fixed.Q _ hit) (end_captured_log coins f D K) window
  · rw [if_neg hit]
    exact clean_suffix_score_nonnegative labels iv _ _

theorem cached_eval_domination {O P : Type} (p : Program Bytes State O) (q : Program Bytes State P)
    (t : Table Bytes State) (score : View Bytes State O → ℚ) (test : View Bytes State P → ℚ)
    (dom : ∀ H, score (eval (complete t H) p) ≤ test (eval (complete t H) q)) :
    lazyMean p t score ≤ lazyMean q t test := by
  rw [cached_program_law p t score,cached_program_law q t test]
  apply OracleProgramLawExt.lazyMean_le_of_eval
  intro H
  simpa only [cached_program_eval] using dom H

/-- The actual terminal arm is dominated by the clean in-place product,
with Collision and both partial-fresh markers retained. This is not a
numerical estimate for that product. -/
theorem terminal_product_domination (coins : Fin Round168.coinCount)
    (f : Input) (D : LiteralByteProtocol.Decoder) (iv : State) :
    Round154.mass (Round168.campaign coins f D) (Round170.chargedTerminal D iv Round168.Fixed.Q) ≤
      mean (fun salt : Fin Round168.Fixed.N → State =>
        if Function.Injective salt then mean (fun labels : Fin Round174.B → State =>
          productMean coins salt labels (fun l r => Round87.capture (endSuffix f D l r))
            (fun p l m r z => cleanSuffixScore labels iv Round168.Fixed.Q (joinedSuffixView p l m r z)))
        else 0) := by
  rw [Round174.charged_terminal_law]
  apply mean_mono
  intro salt
  by_cases good : Function.Injective salt
  · simp only [if_pos good]
    apply mean_mono
    intro labels
    rw [← clean_original_product coins salt labels good iv Round168.Fixed.Q (endSuffix f D)
      (end_program_budget _ f D)]
    apply cached_eval_domination
    intro H
    rw [Round104.materialize_eval]
    exact terminal_clean_score coins salt labels good f D iv H
  · simp only [if_neg good,le_refl]

theorem average_terminal_product_domination (f : Input) (D : LiteralByteProtocol.Decoder) (iv : State) :
    Round154.averageMass (fun coins : Fin Round168.coinCount => Round168.campaign coins f D)
      (fun _ => Round170.chargedTerminal D iv Round168.Fixed.Q) ≤
    mean (fun coins : Fin Round168.coinCount =>
      mean (fun salt : Fin Round168.Fixed.N → State =>
        if Function.Injective salt then mean (fun labels : Fin Round174.B → State =>
          productMean coins salt labels (fun l r => Round87.capture (endSuffix f D l r))
            (fun p l m r z => cleanSuffixScore labels iv Round168.Fixed.Q (joinedSuffixView p l m r z)))
        else 0)) :=
  mean_mono (fun coins => terminal_product_domination coins f D iv)

#print axioms coll_log
#print axioms captured_post_eval
#print axioms captured_post_log
#print axioms clean_score_one
#print axioms terminal_log_replay
#print axioms end_suffix_log
#print axioms end_program_log
#print axioms end_program_budget
#print axioms end_terminal_replay
#print axioms terminal_suffix_window
#print axioms captured_window
#print axioms end_captured_log
#print axioms terminal_clean_score
#print axioms cached_eval_domination
#print axioms terminal_product_domination
#print axioms average_terminal_product_domination
end AspisRR.Round180
end
