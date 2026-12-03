import AspisRRSalt2Fixture
import AspisRR196_193Blocks

/-! RR-SALT round 3, item 1 (obligation 15): the real run as a model program, `genR`.

The honest client of call `m` draws up to eight attempts. Attempt `k` has its own public
binding and mask nonce (`PubData`) and its own seed (`CallSeeds`, one seed per attempt of the
call). The sampler of the call reads, for attempt `k`, the real salt addresses of all three
families (tags 0x71, 0xf1, 0x72) at all `262144` leaf positions: the 138-byte inputs of
`Round121.saltFrame`, each ending in the attempt's seed. The attempt is rejected or accepted by
a function `acc m k` of the oracle answers it read (`AccFn`); the call stops at the first
accepted attempt, and the eighth attempt is the last whatever its outcome. The published code
then reads its leaf salts from the table at the family-0 addresses of the accepted attempt
(`accIdx`). The adversary is the campaign `Round196.CampN` of rounds 191 to 196: honest calls
and hash queries in any order, then a submission; nothing constrains what it submits or queries.

`genR` is `VisitTrace.experiment` over `VisitTrace.game`, as `Round196.genN` is, with the
sampler `sampleR` and the code `callCodeR` in place of `sampleN` and `callCodeN`.

Stated modelling choices (none of them a restriction on the adversary):
* The model's published code has one tree family; it consumes the salts of family 0. Families
  1 and 2 are read by the sampler (their addresses are in the log and in the table) but the
  published code has no consumer for them: the consumers of families 1 and 2 are NOT modelled.
* The seeds are the coins `tape m k`; the law of the tape (uniform non-zero seeds, round 2) is
  not part of the program. The rejection draw of a zero seed is represented by that law.
* `acc` is an arbitrary function of the answers read; a call whose eight attempts are all
  rejected is continued with attempt 7 (the model has no failing call).

Proved here: the evaluation of the sampler (`sampleR_eval`, closed form by induction over the
attempt loop), its length bounds, that it reads only the call's own coordinate of the tape
(`sampleR_congr`), the structural premises of the published code for `callCodeR` (provider,
law, source budget, classification: instances of the generic round 163 lemmas), that the code
of call `m` reads only coordinate `m` (`callCodeR_congr`), and the sampler-read census of
`genR`: between `n * 786433` and `n * 6291457` sampler-origin entries, for every campaign
(one to eight attempts of `786432` reads and one tail read per call). No probability is bounded
here. -/
set_option autoImplicit false
noncomputable section
namespace AspisRR.RoundSalt3
open FS FS2 AspisV8PairedCommitment AspisR1
open AspisV8R19.DuplexFrames AspisV8R19.SourceDuplexStep
open AspisV8R19.MemoizedProgramLaw AspisV8R19.OracleProgramOps
open AspisV8R19.OracleResampling AspisRR.Repaired AspisRR.Operational AspisRR.VisitTrace
open PVSim.Round23 PVSim.Round23.Provenance
open OraclePortStoredExperimentC4
open AspisRR.Round196
attribute [local instance] Classical.propDecidable

/-! ### Data -/

/-- Public per-attempt data: the attempt binding and the mask nonce of attempt `k` of call `m`. -/
structure PubData where
  binding : Nat → Nat → State
  nonce : Nat → Nat → State

/-- The seeds of the attempts of one call. -/
abbrev CallSeeds : Type := Nat → State

/-- The tape of the real run: the seeds of every attempt of every call. -/
abbrev RTape : Type := Nat → Nat → State

/-- Acceptance of attempt `k` of call `m`, as a function of the oracle answers it read. -/
abbrev AccFn : Type := Nat → Nat → List State → Bool

/-- The real 138-byte salt input of leaf `i` of family `f` of attempt `k` of call `m`. -/
def addrR (P : PubData) (m : Nat) (s : CallSeeds) (k : Nat) (f : Fin 3) (i : Fin 262144) : Bytes :=
  Round121.saltFrame (P.binding m k) (P.nonce m k) (RoundSalt2.famTag f) (RoundSalt2.idx32 i) (s k)

def famInputs (P : PubData) (m : Nat) (s : CallSeeds) (k : Nat) (f : Fin 3) : List Bytes :=
  List.ofFn (fun i : Fin 262144 => addrR P m s k f i)

/-- All addresses an attempt reads: the three families in order. -/
def attemptInputs (P : PubData) (m : Nat) (s : CallSeeds) (k : Nat) : List Bytes :=
  famInputs P m s k 0 ++ famInputs P m s k 1 ++ famInputs P m s k 2

theorem attemptInputs_length (P : PubData) (m : Nat) (s : CallSeeds) (k : Nat) :
    (attemptInputs P m s k).length = 786432 := by
  simp only [attemptInputs, famInputs, List.length_append, List.length_ofFn]

/-- The address-level dependence: only the call's own coordinate of the tape and its attempt. -/
theorem addrR_suffix (P : PubData) (m : Nat) (s : CallSeeds) (k : Nat) (f : Fin 3)
    (i : Fin 262144) :
    AspisRR.Round123.seedSuffix (addrR P m s k f i) = bytes (s k) :=
  AspisRR.Round123.salt_suffix _ _ _ _ _

/-! ### The sampler -/

/-- Read a list of addresses in order and return the answers. -/
def readList : List Bytes → Program Bytes State (List State)
  | [] => .done []
  | a :: r => .ask a fun v => bind (readList r) fun vs => .done (v :: vs)

theorem readList_eval (H : Bytes → State) (l : List Bytes) :
    eval H (readList l) = (l.map (fun a => (a, H a)), l.map H) := by
  induction l with
  | nil => rfl
  | cons a l ih => simp only [readList, eval, eval_bind, ih, List.map_cons, List.append_nil]

/-- Attempts `k, k+1, ...`, at most `r + 1` of them: read an attempt, stop at the first
accepted one; the last allowed attempt stops whatever its outcome. -/
def loopR (P : PubData) (acc : AccFn) (m : Nat) (s : CallSeeds) :
    Nat → Nat → Program Bytes State Unit
  | k, 0 => bind (readList (attemptInputs P m s k)) fun _ => .done ()
  | k, r + 1 => bind (readList (attemptInputs P m s k)) fun v =>
      match acc m k v with
      | true => .done ()
      | false => loopR P acc m s (k + 1) r

def attemptLog (P : PubData) (m : Nat) (s : CallSeeds) (H : Bytes → State) (k : Nat) :
    List (Bytes × State) :=
  (attemptInputs P m s k).map (fun z => (z, H z))

/-- The log of the attempt loop, by the same recursion. -/
def loopLog (P : PubData) (acc : AccFn) (m : Nat) (s : CallSeeds) (H : Bytes → State) :
    Nat → Nat → List (Bytes × State)
  | k, 0 => attemptLog P m s H k
  | k, r + 1 => attemptLog P m s H k ++
      (match acc m k ((attemptInputs P m s k).map H) with
        | true => []
        | false => loopLog P acc m s H (k + 1) r)

theorem loopR_eval (P : PubData) (acc : AccFn) (m : Nat) (s : CallSeeds) (H : Bytes → State) :
    ∀ (r k : Nat), eval H (loopR P acc m s k r) = (loopLog P acc m s H k r, ()) := by
  intro r
  induction r with
  | zero =>
    intro k
    simp only [loopR, loopLog, eval_bind, readList_eval, attemptLog, eval, List.append_nil]
  | succ r ih =>
    intro k
    simp only [loopR, loopLog, eval_bind, readList_eval, attemptLog]
    cases hb : acc m k ((attemptInputs P m s k).map H) with
    | true => simp only [eval, List.append_nil]
    | false => simp only [ih]

/-- The sampler of call `m`: the attempt loop (at most eight attempts), then the model's
sampler tail (the empty-input read of round 155 that returns the public input). -/
def sampleR (P : PubData) (acc : AccFn) (tape : RTape) (m : Nat) (_ : Fin 1) :
    Program Bytes State Public :=
  bind (loopR P acc m (tape m) 0 7) fun _ => Round155.sample Round155.fixedPublic m 0

theorem sampleR_eval (P : PubData) (acc : AccFn) (tape : RTape) (H : Bytes → State) (m : Nat)
    (s : Fin 1) :
    eval H (sampleR P acc tape m s) =
      (loopLog P acc m (tape m) H 0 7 ++ [([], H [])], Round155.fixedPublic) := by
  simp only [sampleR, eval_bind, loopR_eval, Round155.sample, eval]

theorem attemptLog_length (P : PubData) (m : Nat) (s : CallSeeds) (H : Bytes → State) (k : Nat) :
    (attemptLog P m s H k).length = 786432 := by
  simp only [attemptLog, List.length_map, attemptInputs_length]

theorem loopLog_length_le (P : PubData) (acc : AccFn) (m : Nat) (s : CallSeeds)
    (H : Bytes → State) :
    ∀ (r k : Nat), (loopLog P acc m s H k r).length ≤ (r + 1) * 786432 := by
  intro r
  induction r with
  | zero => intro k; simp only [loopLog, attemptLog_length]; omega
  | succ r ih =>
    intro k
    simp only [loopLog, List.length_append, attemptLog_length]
    cases hb : acc m k ((attemptInputs P m s k).map H) with
    | true => simp only [List.length_nil]; omega
    | false =>
      have := ih (k + 1)
      simp only []
      omega

theorem loopLog_length_ge (P : PubData) (acc : AccFn) (m : Nat) (s : CallSeeds)
    (H : Bytes → State) :
    ∀ (r k : Nat), 786432 ≤ (loopLog P acc m s H k r).length := by
  intro r k
  cases r with
  | zero => simp only [loopLog, attemptLog_length]; omega
  | succ r =>
    simp only [loopLog, List.length_append, attemptLog_length]
    omega

/-- The sampler segment of one call: between one and eight attempts of `786432` reads, plus the
tail read. -/
theorem sampleR_length_le (P : PubData) (acc : AccFn) (tape : RTape) (H : Bytes → State)
    (m : Nat) (s : Fin 1) :
    (eval H (sampleR P acc tape m s)).1.length ≤ 8 * 786432 + 1 := by
  rw [sampleR_eval]
  have := loopLog_length_le P acc m (tape m) H 7 0
  simp only [List.length_append, List.length_singleton]
  omega

theorem sampleR_length_ge (P : PubData) (acc : AccFn) (tape : RTape) (H : Bytes → State)
    (m : Nat) (s : Fin 1) :
    786432 + 1 ≤ (eval H (sampleR P acc tape m s)).1.length := by
  rw [sampleR_eval]
  have := loopLog_length_ge P acc m (tape m) H 7 0
  simp only [List.length_append, List.length_singleton]
  omega

theorem sampleR_public (P : PubData) (acc : AccFn) (tape : RTape) (H : Bytes → State) (m : Nat)
    (s : Fin 1) : (eval H (sampleR P acc tape m s)).2 = Round155.fixedPublic := by
  rw [sampleR_eval]

/-- The sampler of call `m` reads only the seeds of call `m`. -/
theorem sampleR_congr (P : PubData) (acc : AccFn) (tape tape' : RTape) (m : Nat)
    (h : tape m = tape' m) (s : Fin 1) :
    sampleR P acc tape m s = sampleR P acc tape' m s := by
  simp only [sampleR, h]

/-! ### The published code -/

/-- The first index `i` with `p i`, searching from `k` with at most `r` further steps; the last
allowed index if there is none (the eighth attempt is the last whatever its outcome). -/
def idxFrom (p : Nat → Bool) : Nat → Nat → Nat
  | k, 0 => k
  | k, r + 1 =>
      match p k with
      | true => k
      | false => idxFrom p (k + 1) r

/-- Index of the accepted attempt, recomputed from the table: the first attempt whose answers
in the table are accepted, and attempt 7 if there is none. -/
def accIdx (P : PubData) (acc : AccFn) (m : Nat) (s : CallSeeds) (h : History) : Nat :=
  idxFrom (fun k => acc m k ((attemptInputs P m s k).map (fun a => (h.table a).getD 0))) 0 7

/-- The leaf salt of position `i` of call `m` is the table answer at the family-0 address of the
accepted attempt. -/
def saltsR (P : PubData) (acc : AccFn) (tape : RTape) (h : History) (b : Leaf) (i : Nat) :
    State :=
  if hi : i < 262144 then
    (h.table (addrR P b.instanceId.attempt (tape b.instanceId.attempt)
      (accIdx P acc b.instanceId.attempt (tape b.instanceId.attempt) h) 0 ⟨i, hi⟩)).getD 0
  else 0

def callCodeR (P : PubData) (acc : AccFn) (tape : RTape) (seed : Fin 1) (x : Public)
    (h : History) :=
  Round163Core.publishedCode (saltsR P acc tape h) (baseN h.replies.length) seed x h

def callRunsR (P : PubData) (acc : AccFn) (tape : RTape) (x : Public) (h : History) :=
  Round163Core.publishedRuns (saltsR P acc tape h) (baseN h.replies.length) x h

theorem callR_provider (P : PubData) (acc : AccFn) (tape : RTape) :
    ChronologicalProviderFixed 1 (Round89.cellCount 18 + 75) (callCodeR P acc tape) :=
  ⟨by omega, fun seed x h H =>
    (Round163Core.published_provider (saltsR P acc tape h) (baseN h.replies.length)).2 seed x h H⟩

theorem callR_law (P : PubData) (acc : AccFn) (tape : RTape) :
    ConditionalTableLawFixed (Round47.simulator (callRunsR P acc tape)) 1
      (callCodeR P acc tape) := by
  refine ⟨by omega, ?_, ?_⟩
  · intro x h
    simpa only [Round47.simulator, callRunsR] using
      (Round163Core.published_law (saltsR P acc tape h) (baseN h.replies.length)).2.1 x h
  · intro x h f
    simpa only [Round47.simulator, callRunsR, callCodeR] using
      (Round163Core.published_law (saltsR P acc tape h) (baseN h.replies.length)).2.2 x h f

theorem callR_sourceBudget (P : PubData) (acc : AccFn) (tape : RTape) :
    Round71.SourceOpeningBudget (callCodeR P acc tape) :=
  fun seed x h H =>
    Round163Core.published_sourceBudget (saltsR P acc tape h) (baseN h.replies.length) seed x h H

theorem callR_classified (P : PubData) (acc : AccFn) (tape : RTape) :
    Round89.HonestRunsClassified (callCodeR P acc tape) := by
  refine ⟨⟨⟨⟨?_, ?_⟩, ?_⟩, ?_⟩, ?_⟩
  · intro seed x h H
    exact (Round163Core.published_classified (saltsR P acc tape h)
      (baseN h.replies.length)).1.1.1.1 seed x h H
  · intro seed x h H
    exact (Round163Core.published_classified (saltsR P acc tape h)
      (baseN h.replies.length)).1.1.1.2 seed x h H
  · intro seed x h H
    exact (Round163Core.published_classified (saltsR P acc tape h)
      (baseN h.replies.length)).1.1.2 seed x h H
  · intro seed x h H
    exact (Round163Core.published_classified (saltsR P acc tape h)
      (baseN h.replies.length)).1.2 seed x h H
  · intro seed x h H i a v
    exact (Round163Core.published_classified (saltsR P acc tape h)
      (baseN h.replies.length)).2 seed x h H i a v

/-- The call record of call `m` from the history `h`. -/
def callRecR (P : PubData) (acc : AccFn) (tape : RTape) (H : Bytes → State) (h : History)
    (m : Nat) : JointCall SRun :=
  Round47.replay Round155.fixedPublic h
    {Round163Core.jointRun (saltsR P acc tape h) (baseN m) 18 H Round155.fixedPublic with
      result := some (Round155.proofInput Round155.fixedPublic
        (Round163Core.indexedValue (saltsR P acc tape h) (baseN m) H 18 0))}

theorem callR_eval (P : PubData) (acc : AccFn) (tape : RTape) (H : Bytes → State)
    (seed : Fin 1) (hx : History) :
    eval H (callCodeR P acc tape seed Round155.fixedPublic hx) =
      (Round163Core.jointLog (saltsR P acc tape hx) (baseN hx.replies.length) 18 H
        Round155.fixedPublic, callRecR P acc tape H hx hx.replies.length) :=
  Round163Core.source_eval (saltsR P acc tape hx) (baseN hx.replies.length) 18 seed H
    Round155.fixedPublic Round155.fixed_public_source hx

theorem base_attemptR (a : Nat) : (baseN a).instanceId.attempt = a := rfl

theorem saltsR_congr (P : PubData) (acc : AccFn) (tape tape' : RTape) (a : Nat)
    (h : tape a = tape' a) (hx : History) (i : Nat) :
    saltsR P acc tape hx (baseN a) i = saltsR P acc tape' hx (baseN a) i := by
  simp only [saltsR, base_attemptR, h]

/-- The published code of call `m`, run on a history with `m` earlier replies, depends on the
tape only through the seeds of call `m`. -/
theorem callCodeR_congr (P : PubData) (acc : AccFn) (tape tape' : RTape) (H : Bytes → State)
    (seed : Fin 1) (hx : History) (h : tape hx.replies.length = tape' hx.replies.length) :
    eval H (callCodeR P acc tape seed Round155.fixedPublic hx) =
      eval H (callCodeR P acc tape' seed Round155.fixedPublic hx) := by
  have hs : ∀ i, saltsR P acc tape hx (baseN hx.replies.length) i =
      saltsR P acc tape' hx (baseN hx.replies.length) i := saltsR_congr P acc tape tape' _ h hx
  rw [callR_eval, callR_eval, jointLog_congr _ _ _ hs]
  simp only [callRecR, jointRun_congr _ _ _ hs, value_congr _ _ _ hs]

/-! ### The experiment -/

/-- The real run: `N` honest calls (each with up to eight attempts of three salt families),
interleaved with the adversary's reads in any order, then the terminal verifier on the
adversary's submission. -/
def genR {n : Nat} (P : PubData) (acc : AccFn) (tape : RTape) (C : CampN n)
    (D : LiteralByteProtocol.Decoder) :=
  VisitTrace.experiment D AspisR33.dV_aspisR33
    (VisitTrace.game (sampleR P acc tape) (callCodeR P acc tape) Round155.tape Round155.tape
      (C.toAdv 0) 0 [] [] 0 Round168.Fixed.initial)

theorem genR_ask_first {n : Nat} (P : PubData) (acc : AccFn) (tape : RTape) (a : Bytes)
    (f : State → CampN n) (D : LiteralByteProtocol.Decoder) (H : Bytes → State) :
    ((run H (genR P acc tape (.ask a f) D)).1).head? = some (a, H a) := by
  simp [genR, CampN.toAdv, VisitTrace.game, VisitTrace.experiment, run, seq]

/-! ### The sampler-read census of the real run -/

theorem sampler_count_R (P : PubData) (acc : AccFn) (tape : RTape) (H : Bytes → State) :
    ∀ {n : Nat} (C : CampN n) (k j : Nat) (xs hs : List Public) (q : Nat) (h : History),
      n * (786432 + 1) ≤ ((run H (VisitTrace.game (sampleR P acc tape) (callCodeR P acc tape)
        Round155.tape Round155.tape (C.toAdv k) j xs hs q h)).2.2.1.filter
          (fun o => o = VisitTrace.Origin.sampler)).length ∧
      ((run H (VisitTrace.game (sampleR P acc tape) (callCodeR P acc tape)
        Round155.tape Round155.tape (C.toAdv k) j xs hs q h)).2.2.1.filter
          (fun o => o = VisitTrace.Origin.sampler)).length ≤ n * (8 * 786432 + 1) := by
  intro n C
  induction C with
  | submit P' =>
    intro k j xs hs q h
    simp only [CampN.toAdv, Round188.game_advOf, Round188.run_advPart]
    rw [count_replicate_other _ _ (by intro h; cases h)]
    simp
  | ask a f ih =>
    intro k j xs hs q h
    simp only [CampN.toAdv]
    rw [origins_hash]
    simp only [List.filter_cons]
    simpa using ih (H a) k j xs hs (q+1) _
  | call f ih =>
    intro k j xs hs q h
    simp only [CampN.toAdv]
    obtain ⟨c, r, xs', hs', h', e, _⟩ :=
      origins_prove_h (sampleR P acc tape) (callCodeR P acc tape) Round155.tape Round155.tape k
        (fun r => (f r).toAdv (k+1)) j xs hs q h H
    rw [e, List.filter_append, List.filter_append, List.length_append, List.length_append]
    have i1 := ih r (k+1) (j+1) xs' hs' q h'
    rw [count_replicate_self, count_replicate_other _ _ (by intro h; cases h)]
    have l1 := sampleR_length_ge P acc tape H k (Round155.tape j)
    have l2 := sampleR_length_le P acc tape H k (Round155.tape j)
    rw [Nat.succ_mul, Nat.succ_mul]
    constructor <;> omega

#print axioms readList_eval
#print axioms loopR_eval
#print axioms sampleR_eval
#print axioms sampleR_length_le
#print axioms sampleR_length_ge
#print axioms sampleR_congr
#print axioms callR_provider
#print axioms callR_law
#print axioms callR_sourceBudget
#print axioms callR_classified
#print axioms callR_eval
#print axioms callCodeR_congr
#print axioms genR_ask_first
#print axioms sampler_count_R
end AspisRR.RoundSalt3
end
