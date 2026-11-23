import AspisRRSalt11TreeT
import AspisRRSalt4Code
import AspisRR201Run

/-! RR-SALT round 11, item 1: `genR3`, the real run in which the published code of a call reads the
value-level trees of EVERY attempt it runs (up to eight) and of ALL THREE salt families
(tags 0x71, 0xf1, 0x72), with the node tag a parameter.

Relative to `genR2` (round 4):

* The sampler is `sampleR` UNCHANGED (it reads the salt addresses of the attempts up to the
  stopping attempt, then the public-input read), so the sampler segment, the census and the
  tape-coordinate facts of rounds 3 to 6 are those of `genR2`.
* The code is `callCodeR3`. It recomputes the stopping attempt `a = accIdx ..` from the table (as
  `callCodeR` does) and then runs the attempts `0 .. a` in order. Attempt `k` is: the tree of
  family 0, the tree of family 1, the read of the challenge address, the tree of family 2. Every
  tree is the honest perfect height-18 tree `TT` over the leaf addresses `famAddr f pay salt`
  (`0x10 || tag || payload || salt`, round 8), its internal nodes are read at `nodeAddrT τ left
  right`, and its salts are the table answers at the attempt's own derivation addresses (the
  words the sampler read). A call whose eight attempts are all rejected (`exhaustedR`) reads the
  trees of all eight and publishes `none`; any other call publishes `pubF`.
* The payload words of a family may depend on the call's own chain: `payW m k f earlier u` gets
  the attempt and family, the roots (and the challenge answer) obtained earlier IN THIS ATTEMPT,
  and the leaf; the challenge address `chal m k r0 r1` gets the two roots of the attempt. Both
  are ARBITRARY functions (no hypothesis). The published reply `pubF m seeds a log` is an
  arbitrary function of the call index, the call's seeds, the stopping attempt and the whole log
  of the call's code reads. So the payload of a family depends on the oracle only through the
  call's own reads: there is no `WOK`-style premise.
* The call is a chain of `3 * (a + 1)` stages (`stageProg`); `chainProg` is the generic program
  of such a chain, and `lazy_chainProg` the lazy law of it as round 201's `lazyG` with the tag.

Modelling choices, stated: the acceptance of an attempt is the model's `acc` (a function of the
answers the sampler read, as in `genR2`), not a function of the tree answers; the reply is an
arbitrary function of the call's reads and seeds, not the verifier's reply of the real wallet;
the real program, and the Round 163 published code of `genR2` (whose own family-0 tree at tag
0x12 is NOT in `genR3`), are out of scope. Nothing restricts what the adversary submits or
queries. -/
set_option autoImplicit false
noncomputable section
namespace AspisRR.RoundSalt11
open FS FS2 AspisV8PairedCommitment AspisR1
open AspisV8R19.DuplexFrames AspisV8R19.SourceDuplexStep
open AspisV8R19.MemoizedProgramLaw AspisV8R19.OracleProgramOps
open AspisV8R19.OracleResampling AspisRR.Repaired AspisRR.Operational AspisRR.VisitTrace
open PVSim.Round23 PVSim.Round23.Provenance
open OraclePortStoredExperimentC4
open AspisRR.Round196 AspisRR.RoundSalt3 AspisRR.RoundSalt4 AspisRR.RoundSalt8
open AspisRR.RoundSalt9 AspisRR.Round201
attribute [local instance] Classical.propDecidable

/-! ### The generic stage program and its lazy law -/

section Chain
variable {Y Z O : Type}

/-- A chain of `k` (program, tree) stages; the views of both parts of a stage are visible to the
update, as in round 201. -/
def chainProg (τ : Fin 256) (T : Round176.HashTree)
    (mid : Y → Program Bytes State Z) (addr : Y → Z → Nat → Bytes)
    (upd : Y → View Bytes State Z → View Bytes State State → Y)
    (fin : Y → Program Bytes State O) : Nat → Y → Program Bytes State O
  | 0, y => fin y
  | k + 1, y => bind (Round87.capture (mid y)) fun m =>
      bind (Round87.capture (programT τ (addr y m.2) T)) fun l =>
        chainProg τ T mid addr upd fin k (upd y m l)

/-- Round 201's `lazyG` with the node tag `τ`, ending in an arbitrary lazy score of the final
state and cache. -/
def lazyGT (τ : Fin 256) (T : Round176.HashTree)
    (mid : Y → Program Bytes State Z) (addr : Y → Z → Nat → Bytes)
    (upd : Y → View Bytes State Z → View Bytes State State → Y) :
    Nat → Y → Table Bytes State → (Y → Table Bytes State → ℚ) → ℚ
  | 0, y, cur, fin => fin y cur
  | k + 1, y, cur, fin =>
    lazyMean (mid y) cur (fun m =>
      let u := Round167.cacheWrites m.1 cur
      lazyMean (programT τ (addr y m.2) T) u (fun l =>
        lazyGT τ T mid addr upd k (upd y m l) (Round167.cacheWrites l.1 u) fin))

/-- The lazy law of `chainProg`: the chain without freshness indicator, ending in the lazy law of
the final program from the final cache, scored on the whole log (`lg y` is the log of the stages
before the state `y`, which the update extends by the two views of the stage). -/
theorem lazy_chainProg (τ : Fin 256) (T : Round176.HashTree)
    (mid : Y → Program Bytes State Z) (addr : Y → Z → Nat → Bytes)
    (upd : Y → View Bytes State Z → View Bytes State State → Y)
    (fin : Y → Program Bytes State O) (lg : Y → List (Bytes × State))
    (hlg : ∀ y m l, lg (upd y m l) = lg y ++ m.1 ++ l.1)
    (F : View Bytes State O → ℚ) (k : Nat) :
    ∀ (y : Y) (cur : Table Bytes State),
      lazyMean (chainProg τ T mid addr upd fin k y) cur (fun v => F (lg y ++ v.1, v.2)) =
        lazyGT τ T mid addr upd k y cur
          (fun y' c => lazyMean (fin y') c (fun s => F (lg y' ++ s.1, s.2))) := by
  induction k with
  | zero => intro y cur; rfl
  | succ k ih =>
    intro y cur
    simp only [chainProg, lazyGT]
    rw [AspisRR.Round180.lazy_bind, lazy_capture]
    congr 1
    funext m
    rw [AspisRR.Round180.lazy_bind, lazy_capture]
    congr 1
    funext l
    have := ih (upd y m l) (Round167.cacheWrites l.1 (Round167.cacheWrites m.1 cur))
    rw [← this]
    congr 1
    funext s
    simp only [hlg, List.append_assoc]

end Chain

/-! ### The data of the real run and the code of one call -/

/-- The honest tree of every family and attempt: the perfect tree of height 18. -/
def TT3 : Round176.HashTree := Round176.HashTree.perfect 18 0

/-- The free data of the real run (all arbitrary functions, no hypothesis): the per-attempt public
data and acceptance of the sampler, the node tag, the challenge address of an attempt (from the
roots of its families 0 and 1), the payload words of a family (from the call, attempt, family and
the values obtained earlier in the same attempt), and the reply of a published call (from the
call index, the call's seeds, the stopping attempt and the log of all the code's reads). -/
structure R3Data where
  P : PubData
  acc : AccFn
  tag : Fin 256
  chal : Nat → Nat → State → State → Bytes
  payW : Nat → Nat → Nat → List State → Nat → Bytes
  pubF : Nat → CallSeeds → Nat → List (Bytes × State) → Reply

/-- The salt of leaf `u` of family `f` of attempt `k` of call `m`: the table answer at the
attempt's own derivation address (0 outside the `2^18` leaves), as `saltsR` reads it. -/
def salt3 (D : R3Data) (tape : RTape) (h : History) (m k f u : Nat) : State :=
  if hu : u < 262144 then
    (h.table (addrR D.P m (tape m) k (fin3 f) ⟨u, hu⟩)).getD 0
  else 0

/-- The state of the stages of one call: the stage index (`3k + f` for family `f` of attempt `k`),
the two roots of the current attempt, and the log of the code so far. -/
structure Yc where
  s : Nat
  r0 : State
  r1 : State
  lg : List (Bytes × State)

/-- The program before the tree of stage `s`: the challenge read before the tree of family 2, and
nothing before the trees of families 0 and 1. -/
def midC (D : R3Data) (m : Nat) (y : Yc) : Program Bytes State State :=
  if y.s % 3 = 2 then .ask (D.chal m (y.s / 3) y.r0 y.r1) (fun c => .done c) else .done 0

/-- The leaf addresses of the tree of stage `s`, from the table's salts and the chain's values. -/
def addrC (D : R3Data) (tape : RTape) (h : History) (m : Nat) (y : Yc) (c : State) :
    Nat → Bytes :=
  if y.s % 3 = 0 then famAddr 0 (D.payW m (y.s / 3) 0 []) (salt3 D tape h m (y.s / 3) 0)
  else if y.s % 3 = 1 then
    famAddr 1 (D.payW m (y.s / 3) 1 [y.r0]) (salt3 D tape h m (y.s / 3) 1)
  else famAddr 2 (D.payW m (y.s / 3) 2 [y.r0, y.r1, c]) (salt3 D tape h m (y.s / 3) 2)

/-- The state after the tree of stage `s`. -/
def updC (y : Yc) (m : View Bytes State State) (l : View Bytes State State) : Yc :=
  { s := y.s + 1
    r0 := if y.s % 3 = 0 then l.2 else y.r0
    r1 := if y.s % 3 = 1 then l.2 else y.r1
    lg := y.lg ++ m.1 ++ l.1 }

/-- The record returned by the call: the reply is `none` for an exhausted call and `pubF`
otherwise. -/
def finC (D : R3Data) (tape : RTape) (x : Public) (h : History) (y : Yc) :
    Program Bytes State (JointCall SRun) :=
  .done (Round47.replay x h ⟨[], [],
    if exhaustedR D.P D.acc tape h then none
    else D.pubF h.replies.length (tape h.replies.length)
      (accIdx D.P D.acc h.replies.length (tape h.replies.length) h) y.lg⟩)

/-- The number of attempts the code runs: up to and including the stopping attempt. -/
def nAttempts (D : R3Data) (tape : RTape) (h : History) : Nat :=
  accIdx D.P D.acc h.replies.length (tape h.replies.length) h + 1

/-- The published code of `genR3`: the trees of attempts `0 .. a`, three families each, in order. -/
def callCodeR3 (D : R3Data) (tape : RTape) :
    Fin 1 → Public → History → Program Bytes State (JointCall SRun) :=
  fun _ x h =>
    chainProg D.tag TT3 (midC D h.replies.length) (addrC D tape h h.replies.length) updC
      (finC D tape x h) (3 * nAttempts D tape h) ⟨0, 0, 0, []⟩

/-- The real run with every attempt and all three families read at value level. -/
def genR3 {n : Nat} (D : R3Data) (tape : RTape) (C : CampN n)
    (dec : LiteralByteProtocol.Decoder) :=
  VisitTrace.experiment dec AspisR33.dV_aspisR33
    (VisitTrace.game (sampleR D.P D.acc tape) (callCodeR3 D tape) Round155.tape Round155.tape
      (C.toAdv 0) 0 [] [] 0 Round168.Fixed.initial)

theorem genR3_ask_first {n : Nat} (D : R3Data) (tape : RTape) (a : Bytes)
    (f : State → CampN n) (dec : LiteralByteProtocol.Decoder) (H : Bytes → State) :
    ((run H (genR3 D tape (.ask a f) dec)).1).head? = some (a, H a) := by
  simp [genR3, CampN.toAdv, VisitTrace.game, VisitTrace.experiment, run, seq]

/-! ### Structure of the code -/

theorem nAttempts_le (D : R3Data) (tape : RTape) (h : History) : nAttempts D tape h ≤ 8 := by
  unfold nAttempts accIdx
  have := idxFrom_le (fun k => D.acc h.replies.length k
    ((attemptInputs D.P h.replies.length (tape h.replies.length) k).map
      (fun a => (h.table a).getD 0))) 7 0
  omega

theorem nAttempts_pos (D : R3Data) (tape : RTape) (h : History) : 0 < nAttempts D tape h := by
  unfold nAttempts; omega

/-- The program of a stage reads the challenge address exactly at the third stage of an attempt. -/
theorem midC_ask (D : R3Data) (m : Nat) (y : Yc) (h : y.s % 3 = 2) :
    midC D m y = .ask (D.chal m (y.s / 3) y.r0 y.r1) (fun c => .done c) := by
  simp only [midC, if_pos h]

theorem midC_done (D : R3Data) (m : Nat) (y : Yc) (h : y.s % 3 ≠ 2) :
    midC D m y = .done 0 := by
  simp only [midC, if_neg h]

/-- The code of call `m` reads the tape only at coordinate `m`. -/
theorem callCodeR3_congr (D : R3Data) (tape tape' : RTape) (h : History)
    (same : tape h.replies.length = tape' h.replies.length) (seed : Fin 1) (x : Public) :
    callCodeR3 D tape seed x h = callCodeR3 D tape' seed x h := by
  have hs : ∀ k f, salt3 D tape h h.replies.length k f = salt3 D tape' h h.replies.length k f := by
    intro k f
    funext u
    simp only [salt3, same]
  have ha : addrC D tape h h.replies.length = addrC D tape' h h.replies.length := by
    funext y c u
    simp only [addrC, hs]
  have hf : finC D tape x h = finC D tape' x h := by
    funext y
    unfold finC exhaustedR acceptedAt accIdx
    rw [same]
  have hn : nAttempts D tape h = nAttempts D tape' h := by
    simp only [nAttempts, accIdx, same]
  simp only [callCodeR3, ha, hf, hn]

/-- The lazy law of the code of one call, as the chain of its `3 * nAttempts` stages. -/
theorem lazy_callCodeR3 (D : R3Data) (tape : RTape) (x : Public) (h : History)
    (F : View Bytes State (JointCall SRun) → ℚ) (cur : Table Bytes State) :
    lazyMean (callCodeR3 D tape 0 x h) cur F =
      lazyGT D.tag TT3 (midC D h.replies.length) (addrC D tape h h.replies.length) updC
        (3 * nAttempts D tape h) ⟨0, 0, 0, []⟩ cur
        (fun y' c => lazyMean (finC D tape x h y') c (fun s => F (y'.lg ++ s.1, s.2))) := by
  have := lazy_chainProg D.tag TT3 (midC D h.replies.length) (addrC D tape h h.replies.length)
    updC (finC D tape x h) Yc.lg (fun y m l => rfl) F (3 * nAttempts D tape h) ⟨0, 0, 0, []⟩ cur
  simpa only [callCodeR3, List.nil_append] using this

/-- The erased run of `genR3` is the witness-free game with the code of `genR3` and the verifier,
as for `genN` and `genR2` (round 201's `erase_genN`). -/
theorem erase_genR3 {n : Nat} (D : R3Data) (tape : RTape) (C : CampN n)
    (dec : LiteralByteProtocol.Decoder) :
    erase (genR3 D tape C dec) =
      AspisRR.experiment dec AspisR33.dV_aspisR33
        (witnessFreeGame (sampleR D.P D.acc tape)
          (fun s x h => bind (callCodeR3 D tape s x h) (fun r => .done r.reply))
          Round155.tape Round155.tape (C.toAdv 0) 0 [] [] 0 Round168.Fixed.initial) := by
  unfold genR3
  rw [erase_experiment, erase_game]

#print axioms lazy_chainProg
#print axioms genR3_ask_first
#print axioms nAttempts_le
#print axioms callCodeR3_congr
#print axioms lazy_callCodeR3
#print axioms erase_genR3

end AspisRR.RoundSalt11
end
