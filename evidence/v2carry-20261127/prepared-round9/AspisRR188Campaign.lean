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

/-- Generic shape of the two honest calls followed by an arbitrary continuation:
sampler, call program and starting history are variables, so kernel checking never
needs the concrete height-18 call program. -/
theorem shape_gen
    (sample : Nat → Fin 1 → Program Bytes State Public)
    (callCode : Fin 1 → Public → History → Program Bytes State (JointCall SRun))
    (initial : History) (post : Reply → Reply → Program Bytes State Input)
    (D : LiteralByteProtocol.Decoder) :
    VisitTrace.experiment D AspisR33.dV_aspisR33
      (VisitTrace.game sample callCode Round155.tape Round155.tape (genAdv post) 0 [] [] 0 initial) =
      seq (lift .sampler (track (sample 0 0) initial)) fun xh =>
        seq (lift .simulator (track (callCode 0 xh.1 xh.2) xh.2)) fun rh =>
          .visit xh.1 xh.2 rh.1
            (seq (lift .sampler (track (sample 1 0)
              ⟨rh.2.table,rh.2.log,rh.2.replies ++ [rh.1.reply]⟩)) fun yh =>
              seq (lift .simulator (track (callCode 0 yh.1 yh.2) yh.2)) fun sh =>
                .visit yh.1 yh.2 sh.1
                  (VisitTrace.experiment D AspisR33.dV_aspisR33
                    (advPart 2 [yh.1,xh.1] [yh.1,xh.1] 0 (post rh.1.reply sh.1.reply)))) := by
  simp only [VisitTrace.experiment,VisitTrace.game,genAdv,game_advOf,Round155.tape,
    invoke,Round155.seq_assoc,seq]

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
                    (advPart 2 [yh.1,xh.1] [yh.1,xh.1] 0 (post rh.1.reply sh.1.reply)))) :=
  shape_gen (Round168.Fixed.sample tape) (Round168.Fixed.callCode tape) Round168.Fixed.initial post D

/-- Generic coin-indexed to constant-tape identity of the continuation game. -/
theorem gen_eq_gen (n : Nat) (coins : Fin n)
    (sampleN : Nat → Fin n → Program Bytes State Public)
    (codeN : Fin n → Public → History → Program Bytes State (JointCall SRun))
    (sampleOne : Nat → Fin 1 → Program Bytes State Public)
    (codeOne : Fin 1 → Public → History → Program Bytes State (JointCall SRun))
    (hs : ∀ a, sampleN a coins = sampleOne a 0) (hc : codeN coins = codeOne 0)
    (initial : History) (post : Reply → Reply → Program Bytes State Input)
    (D : LiteralByteProtocol.Decoder) :
    VisitTrace.experiment D AspisR33.dV_aspisR33
      (VisitTrace.game sampleN codeN (fun _ => coins) (fun _ => coins) (genAdv post) 0 [] [] 0 initial) =
    VisitTrace.experiment D AspisR33.dV_aspisR33
      (VisitTrace.game sampleOne codeOne Round155.tape Round155.tape (genAdv post) 0 [] [] 0 initial) := by
  simp only [VisitTrace.experiment,VisitTrace.game,genAdv,game_advOf,Round155.tape,
    invoke,Round155.seq_assoc,seq,hs,hc]

theorem gen_eq (coins : Fin Round168.coinCount) (post : Reply → Reply → Program Bytes State Input)
    (D : LiteralByteProtocol.Decoder) :
    gen coins post D = genFixed (Round168.expand (Round168.decodeCoins coins)) post D :=
  gen_eq_gen Round168.coinCount coins Round168.sample Round168.code
    (Round168.Fixed.sample (Round168.expand (Round168.decodeCoins coins)))
    (Round168.Fixed.callCode (Round168.expand (Round168.decodeCoins coins)))
    (fun _ => rfl) rfl Round168.Fixed.initial post D

/-- The continuation-and-verifier log. -/
def sfx (post : Reply → Reply → Program Bytes State Input) (D : LiteralByteProtocol.Decoder)
    (tape : Nat → State) (H : Bytes → State) : List (Bytes × State) :=
  (eval H (Round187.advSuffix post D (Round168.Fixed.firstTrack tape H).2.1.reply
    (Round168.Fixed.secondTrack tape H).2.1.reply)).1

/-- Generic run record of the two honest calls and the arbitrary continuation. -/
theorem actual_gen
    (sample : Nat → Fin 1 → Program Bytes State Public)
    (callCode : Fin 1 → Public → History → Program Bytes State (JointCall SRun))
    (initial : History) (post : Reply → Reply → Program Bytes State Input)
    (D : LiteralByteProtocol.Decoder) (H : Bytes → State) (X : Public)
    (sampleLog : Nat → List (Bytes × State)) (sampled : Nat → History → History)
    (sampled_eval : ∀ a h, eval H (track (sample a 0) h) = (sampleLog a,(X,sampled a h))) :
    let firstHistory := sampled 0 initial
    let firstTrack := eval H (track (callCode 0 X firstHistory) firstHistory)
    let afterFirst : History :=
      ⟨firstTrack.2.2.table,firstTrack.2.2.log,firstTrack.2.2.replies ++ [firstTrack.2.1.reply]⟩
    let nextHistory := sampled 1 afterFirst
    let secondTrack := eval H (track (callCode 0 X nextHistory) nextHistory)
    let suffix := (eval H (Round187.advSuffix post D firstTrack.2.1.reply secondTrack.2.1.reply)).1
    (run H (VisitTrace.experiment D AspisR33.dV_aspisR33
      (VisitTrace.game sample callCode Round155.tape Round155.tape (genAdv post) 0 [] [] 0 initial))).1 =
      sampleLog 0 ++ firstTrack.1 ++ sampleLog 1 ++ secondTrack.1 ++ suffix ∧
    (run H (VisitTrace.experiment D AspisR33.dV_aspisR33
      (VisitTrace.game sample callCode Round155.tape Round155.tape (genAdv post) 0 [] [] 0 initial))).2.1.1 =
      ⟨(eval H (post firstTrack.2.1.reply secondTrack.2.1.reply)).2,[X,X],[X,X],
        (eval H (post firstTrack.2.1.reply secondTrack.2.1.reply)).1.length,2⟩ ∧
    (run H (VisitTrace.experiment D AspisR33.dV_aspisR33
      (VisitTrace.game sample callCode Round155.tape Round155.tape (genAdv post) 0 [] [] 0 initial))).2.2.2 =
      [⟨X,firstHistory,firstTrack.2.1,sampleLog 1 ++ secondTrack.1 ++ suffix⟩,
       ⟨X,nextHistory,secondTrack.2.1,suffix⟩] := by
  dsimp only
  rw [shape_gen]
  simp only [Round97.run_seq,Round155.run_lift,sampled_eval,run,
    run_experiment_advPart,List.map_nil,List.nil_append]
  simp only [Round187.advSuffix,eval_bind,List.append_assoc,and_self,Nat.zero_add]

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
  exact actual_gen (Round168.Fixed.sample tape) (Round168.Fixed.callCode tape) Round168.Fixed.initial
    post D H Round155.fixedPublic (Round168.Fixed.sampleLog tape H) (Round168.Fixed.sampled tape H)
    (Round168.Fixed.sampled_eval tape H)

#print axioms game_advOf
#print axioms run_advPart
#print axioms run_experiment_advPart
#print axioms shape
#print axioms gen_eq
#print axioms actual
end AspisRR.Round188
end
