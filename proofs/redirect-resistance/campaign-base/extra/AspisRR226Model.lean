import AspisRR196_191Fixture

/-! Round 226, item 1: the interleaved campaign model `genNK`. One adversary makes
its own oracle reads, `n` honest payments and `k` submissions in ANY order. A
submission is a hash program (its reads are adversary-origin reads, each entered in
the history); its output is verified at once on the SAME lazily sampled oracle, the
verifier's reads carry the verifier origin and enter the history, and the verdict
bit is returned to the adversary's continuation. Later payments therefore see an
oracle table that already contains every earlier verifier read.

Nothing here constrains what is submitted or queried. At one submission placed
after all payments, `genNK_ofCampN` shows the run is round 196's `genN` run, with
the outcome record reshaped (`conv`), as an equation of traces. This is a MODEL
definition and a model equation; it says nothing about bounds. -/
set_option autoImplicit false
noncomputable section
namespace AspisRR.Round226
open FS FS2 AspisV8PairedCommitment AspisR1
open AspisV8R19.DuplexFrames AspisV8R19.SourceDuplexStep
open AspisV8R19.MemoizedProgramLaw AspisV8R19.OracleProgramOps
open AspisV8R19.OracleResampling AspisRR.Repaired AspisRR.Operational AspisRR.VisitTrace
open PVSim.Round23 PVSim.Round23.Provenance
open OraclePortStoredExperimentC4
attribute [local instance] Classical.propDecidable

/-- `n` payments and `k` submissions still to be made. A submission returns the
verifier's bit. The campaign ends only when both counts are spent. -/
inductive CampNK : Nat → Nat → Type
  | stop : CampNK 0 0
  | ask {n k : Nat} : Bytes → (State → CampNK n k) → CampNK n k
  | call {n k : Nat} : (Reply → CampNK n k) → CampNK (n+1) k
  | submit {n k : Nat} : Program Bytes State Input → (Bool → CampNK n k) → CampNK n (k+1)

/-- Outcome: every submitted input with its verdict, in order, and the counters of
round 196's outcome. -/
structure OutcomeK where
  subs : List (Input × Bool)
  queried : List Public
  honest : List Public
  hashCalls : Nat
  proverCalls : Nat

/-- Run a submitted program as adversary reads, entering each read in the history
and counting it. -/
def subRun {Tape : Type} : Program Bytes State Input → History → Nat →
    Trace Tape (Input × History × Nat)
  | .done i, h, q => .done (i, h, q)
  | .ask a next, h, q => .ask .adversary a fun v =>
      subRun (next v) ⟨put h.table a v, h.log ++ [(a,v)], h.replies⟩ (q+1)

/-- The interleaved game; `acc` collects the submissions and verdicts so far. The
honest call `j` is call index `j`, as in `CampN.toAdv`. -/
def gameNK {Seed Tape : Type}
    (sample : Nat → Seed → Program Bytes State Public)
    (code : Seed → Public → History → Program Bytes State (JointCall Tape))
    (nc pc : Nat → Seed) (D : LiteralByteProtocol.Decoder) :
    {n k : Nat} → CampNK n k → Nat → List Public → List Public → Nat → History →
      List (Input × Bool) → Trace Tape OutcomeK
  | _, _, .stop, j, xs, hs, q, _, acc => .done ⟨acc, xs, hs, q, j⟩
  | _, _, .ask a f, j, xs, hs, q, h, acc => .ask .adversary a fun v =>
      gameNK sample code nc pc D (f v) j xs hs (q+1)
        ⟨put h.table a v, h.log ++ [(a,v)], h.replies⟩ acc
  | _, _, .call f, j, xs, hs, q, h, acc =>
      seq (lift .sampler (track (sample j (nc j)) h)) fun xh =>
        invoke (code (pc j)) xh.1 xh.2 fun reply hh =>
          gameNK sample code nc pc D (f reply) (j+1) (xh.1::xs) (xh.1::hs) q
            ⟨hh.table,hh.log,hh.replies ++ [reply]⟩ acc
  | _, _, .submit P f, j, xs, hs, q, h, acc =>
      seq (subRun P h q) fun ihq =>
        seq (lift .verifier (track (AspisR33.HitMass.verifier D AspisR33.dV_aspisR33 ihq.1) ihq.2.1))
          fun okh => gameNK sample code nc pc D (f okh.1) j xs hs ihq.2.2 okh.2
            (acc ++ [(ihq.1, okh.1)])

/-- The campaign experiment on round 196's honest code. -/
def genNK {n k : Nat} (tape : Nat → State) (C : CampNK n k) (D : LiteralByteProtocol.Decoder) :=
  gameNK (Round196.sampleN tape) (Round196.callCodeN tape) Round155.tape Round155.tape D
    C 0 [] [] 0 Round168.Fixed.initial []

/-- A round 196 campaign (all payments, then one submission) as a campaign with one
submission whose verdict is not used. -/
def ofCampN : {n : Nat} → Round196.CampN n → CampNK n 1
  | _, .submit P => .submit P (fun _ => .stop)
  | _, .ask a f => .ask a (fun v => ofCampN (f v))
  | _, .call f => .call (fun r => ofCampN (f r))

/-- Reshape of round 196's outcome and verdict. -/
def conv (acc : List (Input × Bool)) (r : Outcome × Bool) : OutcomeK :=
  ⟨acc ++ [(r.1.forgery, r.2)], r.1.queried, r.1.honest, r.1.hashCalls, r.1.proverCalls⟩

theorem seq_assoc {Tape O R S : Type} (t : Trace Tape O) (f : O → Trace Tape R)
    (g : R → Trace Tape S) : seq (seq t f) g = seq t (fun o => seq (f o) g) := by
  induction t with
  | done o => rfl
  | ask origin a next ih => simp only [seq]; congr 1; funext v; exact ih v
  | visit x h r next ih => simp only [seq]; rw [ih]

theorem seq_done {Tape O : Type} (t : Trace Tape O) : seq t .done = t := by
  induction t with
  | done o => rfl
  | ask origin a next ih => simp only [seq]; congr 1; funext v; exact ih v
  | visit x h r next ih => simp only [seq]; rw [ih]

/-- The tracked verifier, projected to its verdict, is the untracked verifier. -/
theorem seq_lift_track {Tape O R : Type} (origin : VisitTrace.Origin) (P : Program Bytes State O)
    (h : History) (g : O → Trace Tape R) :
    seq (lift origin (track P h)) (fun r => g r.1) = seq (lift origin P) g := by
  induction P generalizing h with
  | done o => rfl
  | ask a next ih => simp only [lift, track, seq]; congr 1; funext v; exact ih v _

theorem game_advOf {Seed Tape : Type}
    (sample : Nat → Seed → Program Bytes State Public)
    (code : Seed → Public → History → Program Bytes State (JointCall Tape))
    (nc pc : Nat → Seed) (P : Program Bytes State Input) (j : Nat)
    (xs hs : List Public) (q : Nat) (h : History) :
    VisitTrace.game sample code nc pc (Round188.advOf P) j xs hs q h =
      seq (subRun P h q) (fun r => .done ⟨r.1, xs, hs, r.2.2, j⟩) := by
  induction P generalizing h q with
  | done i => rfl
  | ask a next ih => simp only [Round188.advOf, VisitTrace.game, subRun, seq]; congr 1; funext v; exact ih v _ _

theorem gameNK_ofCampN {Seed Tape : Type}
    (sample : Nat → Seed → Program Bytes State Public)
    (code : Seed → Public → History → Program Bytes State (JointCall Tape))
    (nc pc : Nat → Seed) (D : LiteralByteProtocol.Decoder)
    {n : Nat} (C : Round196.CampN n) (j : Nat) (xs hs : List Public) (q : Nat)
    (h : History) (acc : List (Input × Bool)) :
    gameNK sample code nc pc D (ofCampN C) j xs hs q h acc =
      seq (VisitTrace.experiment D AspisR33.dV_aspisR33
        (VisitTrace.game sample code nc pc (C.toAdv j) j xs hs q h)) (fun r => .done (conv acc r)) := by
  induction C generalizing j xs hs q h with
  | submit P =>
    simp only [ofCampN, gameNK, Round196.CampN.toAdv, VisitTrace.experiment, game_advOf, seq_assoc]
    congr 1; funext ihq
    have e := seq_lift_track (Tape := Tape) (R := OutcomeK) .verifier
      (AspisR33.HitMass.verifier D AspisR33.dV_aspisR33 ihq.1) ihq.2.1
      (fun ok : Bool => (Trace.done
        { subs := acc ++ [(ihq.1, ok)], queried := xs, honest := hs, hashCalls := ihq.2.2,
          proverCalls := j } : Trace Tape OutcomeK))
    exact e
  | ask a f ih =>
    simp only [ofCampN, gameNK, Round196.CampN.toAdv, VisitTrace.experiment, VisitTrace.game, seq]
    congr 1; funext v; exact ih v _ _ _ _ _
  | call f ih =>
    simp only [ofCampN, gameNK, Round196.CampN.toAdv, VisitTrace.experiment, VisitTrace.game, seq_assoc, invoke, seq]
    congr 1; funext xh; congr 1; funext rh; congr 1
    refine (ih _ _ _ _ _ _).trans ?_
    simp only [VisitTrace.experiment, seq_assoc, seq]

/-- At one submission placed after all payments the interleaved experiment is round
196's `genN`, reshaped: an equation of traces, for every tape, campaign and decoder. -/
theorem genNK_ofCampN {n : Nat} (tape : Nat → State) (C : Round196.CampN n)
    (D : LiteralByteProtocol.Decoder) :
    genNK tape (ofCampN C) D = seq (Round196.genN tape C D) (fun r => .done (conv [] r)) :=
  gameNK_ofCampN _ _ _ _ D C 0 [] [] 0 _ []

/-- Consequently every run, log, origin list and visit list of `genNK` at one
submission is that of `genN`, with the outcome reshaped. -/
theorem run_genNK_ofCampN {n : Nat} (tape : Nat → State) (C : Round196.CampN n)
    (D : LiteralByteProtocol.Decoder) (H : Bytes → State) :
    run H (genNK tape (ofCampN C) D) =
      ((run H (Round196.genN tape C D)).1, conv [] (run H (Round196.genN tape C D)).2.1,
        (run H (Round196.genN tape C D)).2.2.1, (run H (Round196.genN tape C D)).2.2.2) := by
  rw [genNK_ofCampN]
  generalize Round196.genN tape C D = t
  induction t with
  | done o => rfl
  | ask origin a next ih => simp only [seq, run, ih]
  | visit x h r next ih => simp only [seq, run, ih]

#print axioms seq_assoc
#print axioms seq_lift_track
#print axioms game_advOf
#print axioms gameNK_ofCampN
#print axioms genNK_ofCampN
#print axioms run_genNK_ofCampN

end AspisRR.Round226
