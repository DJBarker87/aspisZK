import AspisRR26VisitTrace

/-! Actual operational call-completion instrumentation. An invalid explicit
witness produces no simulator visit; honest sampling retains every query. -/
set_option autoImplicit false
noncomputable section
namespace AspisRR.VisitTrace
open FS AspisV8PairedCommitment
open AspisV8R19.DuplexFrames AspisV8R19.SourceDuplexStep
open AspisV8R19.MemoizedProgramLaw AspisV8R19.OracleProgramOps
open AspisRR.Repaired AspisRR.Operational
open AspisR1 OraclePortStoredExperimentC4
variable {Tape Seed O : Type}
attribute [local instance] Classical.propDecidable

/-- The same history tracker applied to the reply projection of the code. -/
theorem track_reply (P : Program Bytes State (JointCall Tape)) (h : History)
    (k : Reply → History → Program Bytes State O) :
    bind (track P h) (fun rh => k rh.1.reply rh.2) =
      bind (track (bind P (fun r => .done r.reply)) h) (fun rh => k rh.1 rh.2) := by
  induction P generalizing h with
  | done r => rfl
  | ask a next ih =>
      simp only [track, AspisV8R19.OracleProgramOps.bind]
      congr 1; funext v; exact ih v _

/-- A visit event occurs only after the SAME code has returned. No record is
reconstructed from a fibre of the public projection. -/
def invoke (code : Public → History → Program Bytes State (JointCall Tape))
    (x : Public) (h : History) (k : Reply → History → Trace Tape O) : Trace Tape O :=
  seq (lift .simulator (track (code x h) h)) fun rh =>
    .visit x h rh.1 (k rh.1.reply rh.2)

theorem erase_invoke (code : Public → History → Program Bytes State (JointCall Tape))
    (x : Public) (h : History) (k : Reply → History → Trace Tape O) :
    erase (invoke code x h k) =
      bind (track (bind (code x h) (fun r => .done r.reply)) h)
        (fun rh => erase (k rh.1 rh.2)) := by
  rw [invoke, erase_seq, erase_lift]
  simpa only [erase] using track_reply (code x h) h (fun reply hh => erase (k reply hh))

def game
    (sample : Nat → Seed → Program Bytes State Public)
    (code : Seed → Public → History → Program Bytes State (JointCall Tape))
    (nc pc : Nat → Seed) :
    Adversary → Nat → List Public → List Public → Nat → History → Trace Tape Outcome
  | .output f, j, xs, hs, q, _ => .done ⟨f,xs,hs,q,j⟩
  | .hash a k, j, xs, hs, q, h => .ask .adversary a fun v =>
      game sample code nc pc (k v) j xs hs (q+1)
        ⟨put h.table a v,h.log ++ [(a,v)],h.replies⟩
  | .prove x w k, j, xs, hs, q, h =>
      if LiteralProtocol.relation x w then
        invoke (code (pc j)) x h fun reply hh =>
          game sample code nc pc (k reply) (j+1) (x::xs) hs q
            ⟨hh.table,hh.log,hh.replies ++ [reply]⟩
      else game sample code nc pc (k none) (j+1) (x::xs) hs q
        ⟨h.table,h.log,h.replies ++ [none]⟩
  | .prove_h i k, j, xs, hs, q, h =>
      seq (lift .sampler (track (sample i (nc j)) h)) fun xh =>
        invoke (code (pc j)) xh.1 xh.2 fun reply hh =>
          game sample code nc pc (k reply) (j+1) (xh.1::xs) (xh.1::hs) q
            ⟨hh.table,hh.log,hh.replies ++ [reply]⟩

theorem erase_game
    (sample : Nat → Seed → Program Bytes State Public)
    (code : Seed → Public → History → Program Bytes State (JointCall Tape))
    (nc pc : Nat → Seed) (adv : Adversary) (j : Nat)
    (xs hs : List Public) (q : Nat) (h : History) :
    erase (game sample code nc pc adv j xs hs q h) =
      witnessFreeGame sample (fun s x h => bind (code s x h) (fun r => .done r.reply))
        nc pc adv j xs hs q h := by
  induction adv generalizing j xs hs q h with
  | output f => rfl
  | hash a k ih =>
      simp only [game, erase, witnessFreeGame]
      congr 1; funext v; exact ih v _ _ _ _ _
  | prove x w k ih =>
      by_cases rel : LiteralProtocol.relation x w
      · simp only [game, if_pos rel, erase_invoke, witnessFreeGame, Prove, if_pos rel]
        congr 1; funext rh; exact ih rh.1 _ _ _ _ _
      · simp only [game, if_neg rel, witnessFreeGame, Prove, if_neg rel, track,
          AspisV8R19.OracleProgramOps.bind]
        exact ih none _ _ _ _ _
  | prove_h i k ih =>
      simp only [game, erase_seq, erase_lift, erase_invoke, witnessFreeGame]
      congr 1; funext xh
      congr 1; funext rh; exact ih rh.1 _ _ _ _ _

/-- The verifier is on the same tree and receives its own causal origin. -/
def experiment (D : LiteralByteProtocol.Decoder) (d : Decision)
    (P : Trace Tape Outcome) : Trace Tape (Outcome × Bool) :=
  seq P (fun o => seq (lift .verifier (AspisR33.HitMass.verifier D d o.forgery))
    (fun ok => .done (o,ok)))

theorem erase_experiment (D : LiteralByteProtocol.Decoder) (d : Decision)
    (P : Trace Tape Outcome) :
    erase (experiment D d P) = AspisRR.experiment D d (erase P) := by
  simp only [experiment, erase_seq, erase_lift, erase, AspisRR.experiment]

/-- Operational attachment uses the existing guarded realization, not a new
conformance assumption about a visit list. -/
theorem operational_endpoint (n : Nat)
    (sample : Nat → Fin n → Program Bytes State (Public × Witness))
    (valid : ∀ i s, ValidSample (sample i s))
    (code : Fin n → Public → History → Program Bytes State (JointCall Tape))
    (sim : Fin n → Public → History → Program Bytes State Reply)
    (realization : OperationalRealizationFixed n code sim)
    (nc pc : Nat → Fin n) (adv : Adversary)
    (D : LiteralByteProtocol.Decoder) (d : Decision) :
    erase (experiment D d (game (fun i s => publicOnly (sample i s)) code nc pc
      adv 0 [] [] 0 ⟨emptyTable,[],[]⟩)) =
      AspisRR.experiment D d (allSimGame sample sim nc pc adv 0 [] [] 0
        ⟨emptyTable,[],[]⟩) := by
  rw [erase_experiment, erase_game, allSim_witness_free sample valid]
  have eq : (fun s x h => bind (code s x h) (fun r => .done r.reply)) = sim := by
    funext s x h; exact (realization.2 s x h).symm
  rw [eq]

#check @track_reply
#print axioms track_reply
#check @erase_invoke
#print axioms erase_invoke
#check @erase_game
#print axioms erase_game
#check @erase_experiment
#print axioms erase_experiment
#check @operational_endpoint
#print axioms operational_endpoint
end AspisRR.VisitTrace
end
