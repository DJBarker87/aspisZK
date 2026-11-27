import AspisRR187End

/-! Round 188, item 1a: the honest two-call campaign with an ARBITRARY
adversary continuation. The continuation is any oracle program `post l r`
(it sees both public replies, may issue any hash queries and submits any
input); the terminal verifier then reads the submitted input. -/
set_option autoImplicit false
noncomputable section
namespace AspisRR.Round188
open FS FS2 AspisV8PairedCommitment AspisR1
open AspisV8R19.DuplexFrames AspisV8R19.SourceDuplexStep
open AspisV8R19.MemoizedProgramLaw AspisV8R19.OracleProgramOps
open AspisV8R19.OracleResampling AspisRR.Repaired AspisRR.Operational AspisRR.VisitTrace
open PVSim.Round23 PVSim.Round23.Provenance
open OraclePortStoredExperimentC4
attribute [local instance] Classical.propDecidable
attribute [local irreducible] Round163Core.indexedValue Round163Core.jointRun
  Round163Core.jointLog Round168.Fixed.readAll Round168.Fixed.inputs
  Round168.Fixed.sample Round168.Fixed.callCode

/-- A hash-only adversary continuation as an adversary: the program's oracle
reads are the adversary's hash calls and its result is the submitted input. -/
def advOf : Program Bytes State Input → Adversary
  | .done i => .output i
  | .ask a k => .hash a (fun v => advOf (k v))

/-- Two honest calls, then an arbitrary continuation. The continuation sees
both replies and nothing else is restricted. -/
def genAdv (post : Reply → Reply → Program Bytes State Input) : Adversary :=
  .prove_h 0 fun l => .prove_h 1 fun r => advOf (post l r)

def genFixed (tape : Nat → State) (post : Reply → Reply → Program Bytes State Input)
    (D : LiteralByteProtocol.Decoder) :=
  VisitTrace.experiment D AspisR33.dV_aspisR33
    (VisitTrace.game (Round168.Fixed.sample tape) (Round168.Fixed.callCode tape)
      Round155.tape Round155.tape (genAdv post) 0 [] [] 0 Round168.Fixed.initial)

/-- The operational form used by round 168's consumer (coin-indexed). -/
def gen (coins : Fin Round168.coinCount) (post : Reply → Reply → Program Bytes State Input)
    (D : LiteralByteProtocol.Decoder) :=
  VisitTrace.experiment D AspisR33.dV_aspisR33
    (VisitTrace.game Round168.sample Round168.code (fun _ => coins) (fun _ => coins)
      (genAdv post) 0 [] [] 0 Round168.Fixed.initial)

/-- The adversary part of the game: only queries and output. -/
def advPart (j : Nat) (xs hs : List Public) :
    Nat → Program Bytes State Input → Trace SRun Outcome
  | q, .done i => .done ⟨i,xs,hs,q,j⟩
  | q, .ask a k => .ask .adversary a (fun v => advPart j xs hs (q+1) (k v))

theorem game_advOf {Seed : Type}
    (sample : Nat → Seed → Program Bytes State Public)
    (code : Seed → Public → History → Program Bytes State (JointCall SRun))
    (nc pc : Nat → Seed) (j : Nat) (xs hs : List Public)
    (P : Program Bytes State Input) :
    ∀ (q : Nat) (h : History),
      VisitTrace.game sample code nc pc (advOf P) j xs hs q h = advPart j xs hs q P := by
  induction P with
  | done i => intro q h; rfl
  | ask a k ih =>
    intro q h
    simp only [advOf, VisitTrace.game, advPart]
    congr 1
    funext v
    exact ih v _ _

theorem run_advPart (H : Bytes → State) (j : Nat) (xs hs : List Public)
    (P : Program Bytes State Input) :
    ∀ q : Nat, run H (advPart j xs hs q P) =
      ((eval H P).1,⟨(eval H P).2,xs,hs,q+(eval H P).1.length,j⟩,
        List.replicate (eval H P).1.length VisitTrace.Origin.adversary,[]) := by
  induction P with
  | done i => intro q; rfl
  | ask a k ih =>
    intro q
    simp only [advPart, run, ih, eval, List.length_cons, List.replicate_succ]
    have : q + 1 + (eval H (k (H a))).1.length = q + ((eval H (k (H a))).1.length + 1) := by omega
    rw [this]

theorem run_experiment_advPart (D : LiteralByteProtocol.Decoder) (H : Bytes → State)
    (j : Nat) (xs hs : List Public) (P : Program Bytes State Input) (q : Nat) :
    run H (VisitTrace.experiment D AspisR33.dV_aspisR33 (advPart j xs hs q P)) =
      ((eval H P).1 ++ (eval H (AspisR33.HitMass.verifier D AspisR33.dV_aspisR33 (eval H P).2)).1,
       (⟨(eval H P).2,xs,hs,q+(eval H P).1.length,j⟩,
         (eval H (AspisR33.HitMass.verifier D AspisR33.dV_aspisR33 (eval H P).2)).2),
       List.replicate (eval H P).1.length VisitTrace.Origin.adversary ++
         List.replicate (eval H (AspisR33.HitMass.verifier D AspisR33.dV_aspisR33 (eval H P).2)).1.length
           VisitTrace.Origin.verifier,
       []) := by
  simp only [VisitTrace.experiment, Round97.run_seq, run_advPart, Round155.run_lift, run,
    List.append_nil, List.map_nil]

/-- Both honest calls and their replies, then the arbitrary continuation and
the terminal verifier on whatever it submits. -/
theorem shape (tape : Nat → State) (post : Reply → Reply → Program Bytes State Input)
    (D : LiteralByteProtocol.Decoder) :
    genFixed tape post D =
      seq (lift .sampler (track (Round168.Fixed.sample tape 0 0) Round168.Fixed.initial)) fun xh =>
        seq (lift .simulator (track (Round168.Fixed.callCode tape 0 xh.1 xh.2) xh.2)) fun rh =>
          .visit xh.1 xh.2 rh.1
            (seq (lift .sampler (track (Round168.Fixed.sample tape 1 0)
              ⟨rh.2.table,rh.2.log,rh.2.replies ++ [rh.1.reply]⟩)) fun yh =>
              seq (lift .simulator (track (Round168.Fixed.callCode tape 0 yh.1 yh.2) yh.2)) fun sh =>
                .visit yh.1 yh.2 sh.1
                  (VisitTrace.experiment D AspisR33.dV_aspisR33
                    (advPart 2 [yh.1,xh.1] [yh.1,xh.1] 0 (post rh.1.reply sh.1.reply)))) := by
  simp only [genFixed,VisitTrace.experiment,VisitTrace.game,genAdv,game_advOf,Round155.tape,
    invoke,Round155.seq_assoc,seq]

theorem gen_eq (coins : Fin Round168.coinCount) (post : Reply → Reply → Program Bytes State Input)
    (D : LiteralByteProtocol.Decoder) :
    gen coins post D = genFixed (Round168.expand (Round168.decodeCoins coins)) post D := by
  simp only [gen,genFixed,VisitTrace.experiment,VisitTrace.game,genAdv,game_advOf,
    Round155.tape,invoke,Round155.seq_assoc,seq,Round168.sample,Round168.code]

/-- The continuation-and-verifier log. -/
def sfx (post : Reply → Reply → Program Bytes State Input) (D : LiteralByteProtocol.Decoder)
    (tape : Nat → State) (H : Bytes → State) : List (Bytes × State) :=
  (eval H (Round187.advSuffix post D (Round168.Fixed.firstTrack tape H).2.1.reply
    (Round168.Fixed.secondTrack tape H).2.1.reply)).1

theorem actual (tape : Nat → State) (post : Reply → Reply → Program Bytes State Input)
    (D : LiteralByteProtocol.Decoder) (H : Bytes → State) :
    (run H (genFixed tape post D)).1 = Round174.pairLog tape H ++ sfx post D tape H ∧
    (run H (genFixed tape post D)).2.1.1 =
      ⟨(eval H (post (Round168.Fixed.firstTrack tape H).2.1.reply
          (Round168.Fixed.secondTrack tape H).2.1.reply)).2,
        [Round155.fixedPublic,Round155.fixedPublic],[Round155.fixedPublic,Round155.fixedPublic],
        (eval H (post (Round168.Fixed.firstTrack tape H).2.1.reply
          (Round168.Fixed.secondTrack tape H).2.1.reply)).1.length,2⟩ ∧
    (run H (genFixed tape post D)).2.2.2 =
      [⟨Round155.fixedPublic,(Round168.Fixed.firstHistory tape) H,
          ((Round168.Fixed.firstTrack tape) H).2.1,
          (Round168.Fixed.sampleLog tape) H 1 ++ ((Round168.Fixed.secondTrack tape) H).1 ++
            sfx post D tape H⟩,
       ⟨Round155.fixedPublic,(Round168.Fixed.nextHistory tape) H,
          ((Round168.Fixed.secondTrack tape) H).2.1,sfx post D tape H⟩] := by
  rw [shape tape post D]
  simp only [Round97.run_seq,Round155.run_lift,(Round168.Fixed.sampled_eval tape),run,
    run_experiment_advPart,List.map_nil,List.nil_append]
  simp only [sfx,Round187.advSuffix,eval_bind,Round174.pairLog,Round168.Fixed.firstHistory,
    Round168.Fixed.firstTrack,Round168.Fixed.afterFirst,Round168.Fixed.nextHistory,
    Round168.Fixed.secondTrack,List.append_assoc,and_self,Nat.zero_add]

#print axioms game_advOf
#print axioms run_advPart
#print axioms run_experiment_advPart
#print axioms shape
#print axioms gen_eq
#print axioms actual
end AspisRR.Round188
end
