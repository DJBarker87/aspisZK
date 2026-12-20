import E2EPortHG1MorningLabelledCoupling

set_option autoImplicit false
noncomputable section

namespace AspisE2E.PortH.G1.Labelled

open AspisBlitzRustCampW2 AspisBlitzRustFinal AspisBlitzRustConvW5 AspisR1 OraclePortStoredExperimentC4
open AspisV8R19.DuplexFrames AspisV8R19.SourceDuplexStep
open AspisV8R19.MemoizedProgramLaw AspisV8R19.OracleProgramOps

section Replay

variable {I A C F : Type} [DecidableEq I]

def historyProgram (V : C → Program I A Bool) (label : Decorate I A C F)
    (adv : Driver I A C F) : Nat → History I A C F → Program I A (History I A C F)
  | 0, h => .done h
  | n+1, h => bind (modelStep V label adv h) fun r => historyProgram V label adv n r.2

private theorem eval_historyProgram_succ (V : C → Program I A Bool) (label : Decorate I A C F)
    (adv : Driver I A C F) (H : I → A) (n : Nat) (h : History I A C F) :
    let first := eval H (modelStep V label adv h)
    let tail := eval H (historyProgram V label adv n first.2.2)
    eval H (historyProgram V label adv (n+1) h) = (first.1 ++ tail.1, tail.2) := by
  simp only [historyProgram, eval_bind]

theorem eval_prefix_snoc (V : C → Program I A Bool) (label : Decorate I A C F)
    (adv : Driver I A C F) (H : I → A) (n : Nat) (h : History I A C F) :
    let previous := eval H (historyProgram V label adv n h)
    let next := eval H (modelStep V label adv previous.2)
    eval H (historyProgram V label adv (n+1) h) = (previous.1 ++ next.1, next.2.2) := by
  induction n generalizing h with
  | zero => simp only [historyProgram, eval_bind, eval, List.append_nil, List.nil_append, Prod.mk.eta]
  | succ n ih =>
    rw [eval_historyProgram_succ V label adv H (n+1) h, ih (eval H (modelStep V label adv h)).2.2]
    rw [eval_historyProgram_succ V label adv H n h]
    simp only [List.append_assoc]

/-- Recover arbitrary labelled history from the old charged complete
model log. The replay consumes no new oracle reads. -/
def stateFromLog (V : C → Program I A Bool) (label : Decorate I A C F)
    (adv : Driver I A C F) (n : Nat) (log : Log I A) : History I A C F :=
  match AspisBlitzRustEmb.replay (historyProgram V label adv n History.empty) log with
  | some (h, _) => h
  | none => History.empty

theorem stateFromLog_eval (V : C → Program I A Bool) (label : Decorate I A C F)
    (adv : Driver I A C F) (H : I → A) (n : Nat) :
    let run := eval H (historyProgram V label adv n History.empty)
    stateFromLog V label adv n run.1 = run.2 := by
  have replay := AspisBlitzRustEmb.replay_eval H (historyProgram V label adv n History.empty) []
  simp only [List.append_nil] at replay
  simp only [stateFromLog, replay]

def ownReads (V : C → Program I A Bool) (label : Decorate I A C F)
    (adv : Driver I A C F) (H : I → A) : Nat → History I A C F → Nat
  | 0, _ => 0
  | n+1, h =>
    (eval H (adv h.own h.feedback)).1.length +
      ownReads V label adv H n (eval H (modelStep V label adv h)).2.2

end Replay

variable {C F : Type}

/-- The existing cryptographic Boolean campaign accepts this adversary
because the auxiliary model labels are reconstructed from the prefix
of its own verifier log. The local driver never receives the log. -/
def embed (V : C → Program Bytes State Bool) (label : Decorate Bytes State C F)
    (adv : Driver Bytes State C F) (image : C → Input) : AspisRR.RoundKS2.Adv := fun log history =>
  let prior := stateFromLog V label adv history.length log
  bind (adv prior.own prior.feedback) fun c => .done (image c)

def toRun (D : LiteralByteProtocol.Decoder) (d : Decision) (image : C → Input)
    (H : Bytes → State) (r : Record Bytes State C F) :=
  AspisBlitzRustEmb.toRun D d image H r.verdict

/-- Generic zero-added-read embedding of verdict-labelled submissions.
The only local trace condition identifies the original model verifier's
query list. It is the same condition as the Boolean embedding. -/
theorem camp_embed (D : LiteralByteProtocol.Decoder) (d : Decision)
    (V : C → Program Bytes State Bool) (label : Decorate Bytes State C F)
    (adv : Driver Bytes State C F) (image : C → Input) (H : Bytes → State)
    (sameReads : ∀ c, (eval H (V c)).1 =
      (eval H (AspisR33.HitMass.verifier D d (image c))).1) :
    ∀ (n m : Nat) (log : Log Bytes State) (h : List (Input × Bool)) (state : History Bytes State C F),
      eval H (historyProgram V label adv m History.empty) = (log, state) →
      h.length = m →
      (eval H (AspisRR.RoundKS2.camp D d (embed V label adv image) n log h)).2 =
          (eval H (simulate V label adv n state)).2.map (toRun D d image H) ∧
        AspisRR.RoundKS4.advReads D d (embed V label adv image) H n log h =
          ownReads V label adv H n state := by
  intro n
  induction n with
  | zero =>
    intro _ _ _ _ _ _
    simp only [AspisRR.RoundKS2.camp, simulate, AspisRR.RoundKS4.advReads, ownReads, eval, List.map_nil, and_self]
  | succ n ih =>
    intro m log h state prefixEq countEq
    have hs : stateFromLog V label adv h.length log = state := by
      rw [countEq]
      have replay := stateFromLog_eval V label adv H m
      simpa only [prefixEq] using replay
    let a := eval H (adv state.own state.feedback)
    let r := eval H (modelStep V label adv state)
    have first : eval H (embed V label adv image log h) = (a.1, image a.2) := by
      simp only [embed, hs, eval_bind, eval, List.append_nil, a]
    have original : eval H (AspisR33.HitMass.original D d (embed V label adv image log h)) =
        (r.1, (image a.2, (eval H (AspisR33.HitMass.verifier D d (image a.2))).2)) := by
      rw [AspisR33.HitMass.original_eval, first, ← sameReads]
      simp only [r, eval_modelStep, a]
    have prefixNext : eval H (historyProgram V label adv (m+1) History.empty) =
        (log ++ r.1, r.2.2) := by
      rw [eval_prefix_snoc, prefixEq]
    have countNext :
        (h ++ [(image a.2, (eval H (AspisR33.HitMass.verifier D d (image a.2))).2)]).length = m+1 := by
      simp [countEq]
    have logged : state.full = log := by
      have fromPrefix : ∀ i (s : History Bytes State C F),
          (eval H (historyProgram V label adv i s)).2.full =
            s.full ++ (eval H (historyProgram V label adv i s)).1 := by
        intro i
        induction i with
        | zero => intro s; simp only [historyProgram, eval, List.append_nil]
        | succ i rec =>
          intro s
          simp only [historyProgram, eval_bind, rec, eval_modelStep]
          simp only [History.append, List.append_assoc]
      have exactFull := fromPrefix m History.empty
      rw [prefixEq] at exactFull
      simpa only [History.empty, List.nil_append] using exactFull
    have runView : toRun D d image H r.2.1 =
        (log ++ r.1, (image a.2, (eval H (AspisR33.HitMass.verifier D d (image a.2))).2)) := by
      simp only [toRun, AspisBlitzRustEmb.toRun, Record.verdict, logged, r,
        eval_modelStep, a, List.append_assoc]
    obtain ⟨nextView, nextCost⟩ := ih (m+1) _ _ _ prefixNext countNext
    simp only [AspisRR.RoundKS2.camp, AspisRR.RoundKS4.advReads, original, first,
      eval_bind, simulate, ownReads, eval, List.append_nil, List.map_cons,
      OracleProgramRecording.eval_record]
    rw [nextView, nextCost, runView]
    exact ⟨rfl, rfl⟩

theorem camp_embed_zero (D : LiteralByteProtocol.Decoder) (d : Decision)
    (V : C → Program Bytes State Bool) (label : Decorate Bytes State C F)
    (adv : Driver Bytes State C F) (image : C → Input) (H : Bytes → State)
    (sameReads : ∀ c, (eval H (V c)).1 =
      (eval H (AspisR33.HitMass.verifier D d (image c))).1) (n : Nat) :
    (eval H (AspisRR.RoundKS2.camp D d (embed V label adv image) n [] [])).2 =
        (eval H (simulate V label adv n History.empty)).2.map (toRun D d image H) ∧
      AspisRR.RoundKS4.advReads D d (embed V label adv image) H n [] [] =
        ownReads V label adv H n History.empty :=
  camp_embed D d V label adv image H sameReads n 0 [] [] History.empty rfl rfl

/-- Apply the existing cryptographic model-campaign bound at the
unchanged F1 own-read budget. The richer model labels were computed
from its already charged log. Source coupling is a separate premise. -/
theorem labelled_model_campaign_bound (D : LiteralByteProtocol.Decoder) (d : Input)
    (S : AspisRefine.Stage2.EntryContext → Bool) (label : Decorate Bytes State AspisRefine.Stage2.EntryContext F)
    (adv : Driver Bytes State AspisRefine.Stage2.EntryContext F)
    (Q B : Nat) (qSmall : Q + 11*B ≤ 2^100) (bSmall : B ≤ 2^100)
    (budget : ∀ H : Bytes → State,
      ownReads (paddedModelF S D d) label adv H B History.empty ≤ Q + 11*B) :
    AspisRR.RoundKSC2.nodeCampaignWin D
      (embed (paddedModelF S D d) label adv (callerImage d)) B ≤
      ((3/100:ℚ)*(Q + 11*B : Nat) + (152/1000:ℚ)*B + 1/10)/(2:ℚ)^100 := by
  apply AspisRR.RoundKSC5.campaign_bound_final D _ B (Q + 11*B) qSmall bSmall
  intro H
  rw [AspisBlitzRustCamp.separatedDecision_eq_transportDecision,
    (camp_embed_zero D AspisR33.dV_aspisR33 (paddedModelF S D d) label adv
      (callerImage d) H (paddedModelF_log S D d H) B).2]
  exact budget H

#print axioms stateFromLog_eval
#print axioms camp_embed_zero
#print axioms labelled_model_campaign_bound
end AspisE2E.PortH.G1.Labelled
