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
  Round168.Fixed.terminal

/-- The existing campaign's public suffix: the probe and all verifier reads. -/
def endSuffix (f : Input) (D : LiteralByteProtocol.Decoder) (_left right : Reply) :
    Program Bytes State Bool :=
  .ask Round168.Fixed.probe fun v =>
    AspisR33.HitMass.verifier D AspisR33.dV_aspisR33
      (if v = 0 then f else right.getD (Round155.fallback Round155.fixedPublic))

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
  rw [Round174.two_call_eval,end_suffix_log,(Round168.Fixed.actual tape f D H).1]
  rfl

theorem end_program_budget (tape : Nat → State) (f : Input)
    (D : LiteralByteProtocol.Decoder) (H : Bytes → State) :
    firstReads emptyTable (eval H (Round174.twoCallProgram tape (endSuffix f D))).1 ≤ Round168.Fixed.Q := by
  rw [end_program_log,show (run H (Round168.Fixed.campaign tape f D)).1 =
    (eval H (erase (Round168.Fixed.campaign tape f D))).1 from congrArg Prod.fst (run_projection H _)]
  exact Round168.Fixed.budget tape f D H

/-- Replay the terminal verifier on the full original log, retaining its
complete read sequence even on rejection. -/
theorem end_terminal_replay (tape : Nat → State) (f : Input)
    (D : LiteralByteProtocol.Decoder) (H : Bytes → State) :
    (Round64.terminal D (run H (Round168.Fixed.campaign tape f D))).1 =
      (eval H (Round168.Fixed.terminal tape f D H)).1 := by
  let T := Round168.Fixed.campaign tape f D
  let z := run H T
  let row := Round168.Fixed.terminal tape f D H
  have projection : z.1 = (eval H (erase T)).1 := congrArg Prod.fst (run_projection H T)
  have sub : ∀ input ∈ (eval H row).1.map Prod.fst, input ∈ z.1.map Prod.fst := by
    intro input mem
    change input ∈ (run H T).1.map Prod.fst
    rw [show T = Round168.Fixed.campaign tape f D from rfl,(Round168.Fixed.actual tape f D H).1]
    simp only [List.map_append,List.map_cons,List.mem_append,List.mem_cons] at *
    exact Or.inr (Or.inr mem)
  have replay := OracleProgramReplay.eval_oracleOf H row z.1
    (by rw [projection]; exact FS.eval_consistent H _) sub
  have outcome : z.2.1.1 = Round168.Fixed.outcome f (Round168.Fixed.secondTrack tape H).2.1
      (H Round168.Fixed.probe) := (Round168.Fixed.actual tape f D H).2.1
  change (eval (Round56.oracle z)
    (AspisRR.experiment D AspisR33.dV_aspisR33 (.done z.2.1.1))).1 = (eval H row).1
  rw [outcome]
  simpa only [AspisRR.experiment,eval_bind,eval,Round168.Fixed.terminal,Round56.oracle,
    List.nil_append,row] using congrArg Prod.fst replay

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
  let tape := Round168.expand (Round168.decodeCoins coins)
  let v := eval K (Round174.twoCallProgram tape (fun l r => Round87.capture (endSuffix f D l r)))
  by_cases hit : Round170.chargedTerminal D iv Round168.Fixed.Q (run K (Round168.campaign coins f D))
  · rw [if_pos hit]
    have bad := Round174.charged_terminal_first_bad coins f D iv salt labels good H hit
    obtain ⟨input,answer,mem,j,window⟩ := (Round174.terminal_first_bad_iff labels D _).mp bad
    have suffixLog : v.2.1 = (Round168.Fixed.probe,K Round168.Fixed.probe) ::
        (eval K (Round168.Fixed.terminal tape f D K)).1 := by
      simp only [v,Round174.two_call_eval,Round87.capture_eval]
      exact end_suffix_log tape f D K
    have hitWindow : suffixWindow labels v.2.1 := by
      rw [suffixLog]
      refine ⟨j,input,answer,List.mem_cons_of_mem _ ?_,window⟩
      rw [Round168.campaign_eq,end_terminal_replay] at mem
      exact mem
    have logs : v.1 = (run K (Round168.campaign coins f D)).1 := by
      rw [Round168.campaign_eq]
      exact (captured_suffix_log tape (endSuffix f D) K).trans (end_program_log tape f D K)
    have clean : ¬ BinCombinedMerkleCollision.Coll iv Round168.Fixed.Q v := by
      intro collision
      apply hit.2
      change BinCombinedMerkleCollision.Coll iv Round168.Fixed.Q (Round56.view _)
      simpa only [BinCombinedMerkleCollision.Coll,BinRawByteCollisionTargets.event,Round56.view,logs] using collision
    exact le_of_eq (by symm; exact if_pos (And.intro clean hitWindow))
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

#print axioms end_suffix_log
#print axioms end_program_log
#print axioms end_program_budget
#print axioms end_terminal_replay
#print axioms terminal_clean_score
#print axioms cached_eval_domination
#print axioms terminal_product_domination
end AspisRR.Round180
end
