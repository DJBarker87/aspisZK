import AspisBlitzRustCampW2Simulator
import AspisRRKS4Origin

/-! Filtered embedding, generic part.  A pure replay of a program against a
recorded log (no oracle access), the model-feedback prefix state of a context
adversary as a program, and the model-campaign adversary `embed` that
reconstructs the context adversary's own log and verdict history from the
model campaign log by replay, then runs the context adversary's next segment
and submits the image of its context.  `camp_embed_zero`: the model campaign
of `embed` has exactly the runs of the model-feedback context simulation
(mapped to model run views) and exactly the same adversary read count. -/
set_option autoImplicit false
noncomputable section
namespace AspisBlitzRustEmb
open FS FS2 AspisR1 OraclePortStoredExperimentC4
open AspisV8R19.DuplexFrames AspisV8R19.SourceDuplexStep
open AspisV8R19.MemoizedProgramLaw AspisV8R19.OracleProgramOps
open AspisBlitzRustCampW2

section Generic
variable {I A O C : Type} [DecidableEq I]

/-- Pure replay of a program against a recorded log; no oracle access. -/
def replay : Program I A O → List (I × A) → Option (O × List (I × A))
  | .done o, l => some (o, l)
  | .ask _ _, [] => none
  | .ask _ next, (_, a) :: l => replay (next a) l

theorem replay_eval (H : I → A) (p : Program I A O) (rest : List (I × A)) :
    replay p ((eval H p).1 ++ rest) = some ((eval H p).2, rest) := by
  induction p with
  | done o => rfl
  | ask i next ih =>
    simp only [eval, List.cons_append, replay]
    exact ih (H i)

/-- One submission of the model-feedback simulation from state `s`. -/
def stepE (V : C → Program I A Bool) (adv : Adversary I A C) (H : I → A)
    (s : Log I A × List (C × Bool)) : Log I A × (Log I A × List (C × Bool)) :=
  ((eval H (adv s.1 s.2)).1 ++ (eval H (V (eval H (adv s.1 s.2)).2)).1,
   (s.1 ++ (eval H (adv s.1 s.2)).1,
    s.2 ++ [((eval H (adv s.1 s.2)).2, (eval H (V (eval H (adv s.1 s.2)).2)).2)]))

/-- The adversary state after `n` submissions of the model-feedback simulation. -/
def prefixState (V : C → Program I A Bool) (adv : Adversary I A C) :
    Nat → Log I A → List (C × Bool) → Program I A (Log I A × List (C × Bool))
  | 0, own, hist => .done (own, hist)
  | n+1, own, hist =>
    bind (OracleProgramRecording.record (adv own hist)) fun a =>
    bind (V a.2) fun b => prefixState V adv n (own ++ a.1) (hist ++ [(a.2, b)])

theorem eval_prefixState_succ (V : C → Program I A Bool) (adv : Adversary I A C) (H : I → A)
    (n : Nat) (own : Log I A) (hist : List (C × Bool)) :
    eval H (prefixState V adv (n+1) own hist) =
      ((stepE V adv H (own, hist)).1 ++
          (eval H (prefixState V adv n (stepE V adv H (own, hist)).2.1
            (stepE V adv H (own, hist)).2.2)).1,
        (eval H (prefixState V adv n (stepE V adv H (own, hist)).2.1
            (stepE V adv H (own, hist)).2.2)).2) := by
  simp only [prefixState, stepE, eval_bind, OracleProgramRecording.eval_record, List.append_assoc]

theorem eval_prefixState_snoc (V : C → Program I A Bool) (adv : Adversary I A C) (H : I → A) :
    ∀ (n : Nat) (own : Log I A) (hist : List (C × Bool)),
    eval H (prefixState V adv (n+1) own hist) =
      ((eval H (prefixState V adv n own hist)).1 ++
          (stepE V adv H (eval H (prefixState V adv n own hist)).2).1,
        (stepE V adv H (eval H (prefixState V adv n own hist)).2).2) := by
  intro n
  induction n with
  | zero =>
    intro own hist
    rw [eval_prefixState_succ]
    simp only [prefixState, eval, List.append_nil, List.nil_append, Prod.mk.eta]
  | succ n ih =>
    intro own hist
    rw [eval_prefixState_succ V adv H (n+1) own hist,
      ih (stepE V adv H (own, hist)).2.1 (stepE V adv H (own, hist)).2.2,
      eval_prefixState_succ V adv H n own hist]
    simp only [List.append_assoc]

/-- State reconstruction by pure replay of the prefix program on a log. -/
def embedState (V : C → Program I A Bool) (adv : Adversary I A C) (n : Nat) (L : Log I A) :
    Log I A × List (C × Bool) :=
  match replay (prefixState V adv n [] []) L with
  | some r => r.1
  | none => ([], [])

theorem embedState_eval (V : C → Program I A Bool) (adv : Adversary I A C) (H : I → A)
    (n : Nat) :
    embedState V adv n (eval H (prefixState V adv n [] [])).1 =
      (eval H (prefixState V adv n [] [])).2 := by
  have h := replay_eval H (prefixState V adv n [] []) []
  rw [List.append_nil] at h
  simp only [embedState, h]

end Generic

variable {C : Type}

/-- The model-side campaign adversary over model inputs.  It makes no oracle
read of its own beyond the context adversary's segment. -/
def embed (V : C → Program Bytes State Bool) (adv : Adversary Bytes State C)
    (img : C → Input) : AspisRR.RoundKS2.Adv := fun L h =>
  bind (adv (embedState V adv h.length L).1 (embedState V adv h.length L).2)
    fun c => .done (img c)

/-- A context-simulation record as a model run view. -/
def toRun (D : LiteralByteProtocol.Decoder) (d : Decision) (img : C → Input)
    (H : Bytes → State) (r : Submission Bytes State C Bool) : RunView :=
  (r.log, (img r.context, (eval H (AspisR33.HitMass.verifier D d (img r.context))).2))

theorem camp_embed (D : LiteralByteProtocol.Decoder) (d : Decision)
    (V : C → Program Bytes State Bool) (adv : Adversary Bytes State C) (img : C → Input)
    (H : Bytes → State)
    (hV : ∀ c, (eval H (V c)).1 = (eval H (AspisR33.HitMass.verifier D d (img c))).1) :
    ∀ (n m : Nat) (L : Log Bytes State) (h : List (Input × Bool))
      (own : Log Bytes State) (hist : List (C × Bool)),
      L = (eval H (prefixState V adv m [] [])).1 → h.length = m →
      (eval H (prefixState V adv m [] [])).2 = (own, hist) →
      (eval H (AspisRR.RoundKS2.camp D d (embed V adv img) n L h)).2 =
          (eval H (simulate V id adv n own L hist)).2.map (toRun D d img H) ∧
        AspisRR.RoundKS4.advReads D d (embed V adv img) H n L h =
          ownReads V id adv H n own hist := by
  intro n
  induction n with
  | zero =>
    intro m L h own hist _ _ _
    simp [AspisRR.RoundKS2.camp, simulate, AspisRR.RoundKS4.advReads, ownReads, eval]
  | succ n ih =>
    intro m L h own hist hL hh hS
    have hs : embedState V adv h.length L = (own, hist) := by
      rw [hh, hL, embedState_eval]
      exact hS
    have he : eval H (embed V adv img L h) =
        ((eval H (adv own hist)).1, img (eval H (adv own hist)).2) := by
      simp only [embed, hs, eval_bind, eval, List.append_nil]
    have hr : eval H (AspisR33.HitMass.original D d (embed V adv img L h)) =
        ((eval H (adv own hist)).1 ++ (eval H (V (eval H (adv own hist)).2)).1,
          (img (eval H (adv own hist)).2,
            (eval H (AspisR33.HitMass.verifier D d (img (eval H (adv own hist)).2))).2)) := by
      rw [AspisR33.HitMass.original_eval, he, hV]
    have hsn := eval_prefixState_snoc V adv H m [] []
    have hL' : L ++ ((eval H (adv own hist)).1 ++ (eval H (V (eval H (adv own hist)).2)).1) =
        (eval H (prefixState V adv (m+1) [] [])).1 := by
      rw [hsn, hS, hL]
      rfl
    have hS' : (eval H (prefixState V adv (m+1) [] [])).2 =
        (own ++ (eval H (adv own hist)).1,
          hist ++ [((eval H (adv own hist)).2, id (eval H (V (eval H (adv own hist)).2)).2)]) := by
      rw [hsn, hS]
      rfl
    have hh' : (h ++ [(img (eval H (adv own hist)).2,
        (eval H (AspisR33.HitMass.verifier D d (img (eval H (adv own hist)).2))).2)]).length =
          m+1 := by
      simp [hh]
    obtain ⟨ihr, ihq⟩ := ih (m+1) _ _ _ _ hL' hh' hS'
    simp only [List.append_assoc, id] at ihr ihq
    simp only [AspisRR.RoundKS2.camp, simulate, AspisRR.RoundKS4.advReads, ownReads, eval_bind,
      OracleProgramRecording.eval_record, eval, List.append_nil, List.map_cons, hr, he, toRun,
      List.append_assoc, id, ihr, ihq, and_self]

theorem camp_embed_zero (D : LiteralByteProtocol.Decoder) (d : Decision)
    (V : C → Program Bytes State Bool) (adv : Adversary Bytes State C) (img : C → Input)
    (H : Bytes → State)
    (hV : ∀ c, (eval H (V c)).1 = (eval H (AspisR33.HitMass.verifier D d (img c))).1)
    (k : Nat) :
    (eval H (AspisRR.RoundKS2.camp D d (embed V adv img) k [] [])).2 =
        (eval H (simulate V id adv k [] [] [])).2.map (toRun D d img H) ∧
      AspisRR.RoundKS4.advReads D d (embed V adv img) H k [] [] =
        ownReads V id adv H k [] [] :=
  camp_embed D d V adv img H hV k 0 [] [] [] [] rfl rfl rfl

#check @replay_eval
#print axioms replay_eval
#check @eval_prefixState_snoc
#print axioms eval_prefixState_snoc
#check @embedState_eval
#print axioms embedState_eval
#check @camp_embed
#print axioms camp_embed
#check @camp_embed_zero
#print axioms camp_embed_zero

end AspisBlitzRustEmb
end
