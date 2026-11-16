import AspisDigFinalRows

/-! Explicit byte-request schedule, extracted from the pinned transcript callers.
This is a schedule normalization theorem, not a theorem for verify_hooked's
parser, early exits or message computation. Messages include their framing.
The eager query row has eight paired squeeze/advance operations. -/
set_option autoImplicit false
noncomputable section
namespace AspisRefine.Operations
open FS FS2 FS2.Duplex
open AspisV8PairedCommitment R0C.V3
open AspisV8R19.SourceDuplexStep AspisV8R19.DuplexFrames
open AspisV8R19.MemoizedProgramLaw AspisV8R19.OracleProgramOps
open AspisR1
abbrev p := SelectedTranscriptParams.params
abbrev C := LiteralTranscript.Challenge

def pairs (out : List State → List State → C) :
    Nat → State → List State → List State → Program Bytes State C
  | 0, _, bs, xs => .done (out bs xs)
  | k+1, s, bs, xs => .ask (squeeze (bytes s)) fun b =>
      .ask (AspisV8R19.DuplexFrames.advance (bytes s)) fun x =>
        pairs out k x (bs++[b]) (xs++[x])

/-- Every ordinary row reads squeeze and advance from the SAME absorbed state. -/
def plain (i : Nat) (a : Bytes) : Program Bytes State C :=
  .ask a fun s => .ask (squeeze (bytes s)) fun b =>
    .ask (AspisV8R19.DuplexFrames.advance (bytes s)) fun x =>
      .done (.ordinary (SelectedChallengeMap.sigma i b),x)

/-- The public frame is opaque. Row 0 then absorbs the fixed empty semantic
record. Row 26 reseeds AFTER its challenge and advance; row 33 has no reseed. -/
def row (i : Nat) (P : LiteralTranscript.Prefix) (m : LiteralTranscript.Message) :
    Program Bytes State C :=
  let s := UnifiedSampler.stateOf p (LiteralTranscript.erasePrefix P)
  match i, LiteralTranscript.erase m with
  | 0, .initial root =>
      .ask (RawTranscriptFrameBytes.publicInit P.statement.pubBytes root) fun z =>
        plain 0 (RawTranscriptFrameBytes.rowZero z)
  | 0, .payload _ =>
      .ask (squeeze (bytes p.iv)) fun _ => .done (.queries (.error 0),p.iv)
  | j+1, .payload message =>
      let a := RawTranscriptFrameBytes.absorb s (j+1) message.val
      if j+1 = 26 then
        .ask a fun z => .ask (squeeze (bytes z)) fun b =>
          .ask (AspisV8R19.DuplexFrames.advance (bytes z)) fun x =>
            .ask (RawTranscriptFrameBytes.reseed P.statement.tag x) fun y =>
              .done (.ordinary (SelectedChallengeMap.sigma (j+1) b),y)
      else if j+1 = 31 then
        .ask a fun z => pairs (fun bs xs => UnifiedSampler.liftQuery
          (Q22.scanOut 8 Q22.q0 bs xs z)) 8 z [] []
      else plain (j+1) a
  | _+1, .initial _ =>
      .ask (squeeze (bytes p.iv)) fun _ => .done (.queries (.error 0),p.iv)

private theorem pairs_eq (out : List State → List State → C)
    (k : Nat) (s : State) (bs xs : List State) :
    pairs out k s bs xs = rename Addr.toBytes (QuerySampler.chain p out k s bs xs).toProgram := by
  induction k generalizing s bs xs with
  | zero => rfl
  | succ k ih =>
    simp only [pairs, QuerySampler.chain, Sampler.toProgram, rename,
      squeezeA, advanceA, Addr.toBytes_ofBytes]
    congr 1
    funext b
    congr 1
    funext x
    exact ih x _ _

/-- Program equality against the unchanged R33 sampler, for every prefix and
message constructor. This also records its totalization outside valid rows. -/
theorem row_eq (i : Nat) (P : LiteralTranscript.Prefix) (m : LiteralTranscript.Message) :
    row i P m = (LiteralByteSampler.samp i P m).toProgram := by
  simp only [LiteralByteSampler.samp, ProgramSamplerMap.map,
    ProgramSamplerMap.toProgram_fromProgram, LiteralTranscript.samp]
  have hpub (root : State) :
      (PublicInitFrame.addr (LiteralTranscript.erasePrefix P).statement.pubBytes
        (LiteralTranscript.erasePrefix P).statement.initFits root).toBytes =
        RawTranscriptFrameBytes.publicInit P.statement.pubBytes root :=
    (RawTranscriptFrameBytes.publicInit_eq _ (LiteralTranscript.erasePrefix P).statement.initFits root).symm
  have hzero (hD : 5 ≤ p.D) (z : State) :
      (PublicInitFrame.row0 p hD z).toBytes = RawTranscriptFrameBytes.rowZero z :=
    (RawTranscriptFrameBytes.rowZero_eq p hD z).symm
  cases i with
  | zero =>
    cases hm : LiteralTranscript.erase m <;>
      simp [row, hm, UnifiedSampler.samp, UnifiedSampler.invalid,
        DuplexSamplers.initial, Sampler.toProgram, rename, plain,
        hpub, hzero,
        squeezeA, advanceA, Addr.toBytes_ofBytes, TranscriptView.liftChallenge] <;> try rfl
  | succ j =>
    cases hm : LiteralTranscript.erase m with
    | initial root =>
      simp [row, hm, UnifiedSampler.samp, UnifiedSampler.invalid, Sampler.toProgram,
        rename, squeezeA, Addr.toBytes_ofBytes]
    | payload message =>
      by_cases h26 : j+1 = 26
      · simp [row, hm, UnifiedSampler.samp, h26, DuplexSamplers.reseeded,
          Sampler.toProgram, rename, UnifiedSampler.absorb,
          ← RawTranscriptFrameBytes.absorb_eq, ← RawTranscriptFrameBytes.reseed_eq,
          squeezeA, advanceA, Addr.toBytes_ofBytes, TranscriptView.liftChallenge] <;> try rfl
      · by_cases h31 : j+1 = 31
        · simp only [row, hm, UnifiedSampler.samp, if_neg h26, if_pos h31,
            QuerySamplerBridge.sampler, Sampler.toProgram, rename]
          simp only [UnifiedSampler.absorb, ← RawTranscriptFrameBytes.absorb_eq]
          apply congrArg (fun next : State → Program Bytes State C =>
            Program.ask (RawTranscriptFrameBytes.absorb
              (UnifiedSampler.stateOf p (LiteralTranscript.erasePrefix P)) (j+1) message.val) next)
          funext z
          exact pairs_eq _ 8 z [] []
        · simp [row, hm, UnifiedSampler.samp, h26, h31, plain, DuplexSamplers.plain,
            Sampler.toProgram, rename, UnifiedSampler.absorb,
            ← RawTranscriptFrameBytes.absorb_eq, squeezeA, advanceA,
            Addr.toBytes_ofBytes, TranscriptView.liftChallenge] <;> try rfl

/-- The causal schedule accepts the actual R33 message function as an input.
No H-dependent precomputed proof is introduced. -/
def run (pr : AspisR33.ProtocolR33) (stored : Bytes) (pf : LiteralByteProtocol.Proof) :
    Nat → Nat → LiteralTranscript.Prefix → Program Bytes State LiteralTranscript.Prefix
  | 0, _, P => .done P
  | k+1, i, P =>
    let m := pr.msg stored pf i P
    bind (row i P m) fun c => run pr stored pf k (i+1) (P.ext m c)

/-- All rows 0..39 (indeed any range), with the SAME messages as rowsR33. -/
theorem run_eq (D : LiteralByteProtocol.Decoder) (E : LiteralByteProtocol.Extractor)
    (stored : Bytes) (pf : LiteralByteProtocol.Proof) (k i : Nat) (P : LiteralTranscript.Prefix) :
    run (AspisR33.protocolR33 D E) stored pf k i P =
      AspisR33.rowsR33 (AspisR33.protocolR33 D E) stored pf k i P := by
  induction k generalizing i P with
  | zero => rfl
  | succ k ih =>
    simp only [run, AspisR33.rowsR33, row_eq]
    congr 1
    funext c
    exact ih _ _

/-- The explicit operation schedule has the model's challenge prefix and final
state pointwise for every H; no hash or message-content assumption is used. -/
theorem run40_value (D : LiteralByteProtocol.Decoder) (E : LiteralByteProtocol.Extractor)
    (stored : Bytes) (pf : LiteralByteProtocol.Proof) (H : Oracle)
    (pub : LiteralTranscript.Public) :
    (eval H (run (AspisR33.protocolR33 D E) stored pf 40 0 ⟨pub,[]⟩)).2 =
      AspisR33.transcriptR33 (AspisR33.protocolR33 D E) stored H pub pf 40 := by
  rw [run_eq]
  exact congrArg Prod.snd (AspisR33.rows_eval (AspisR33.protocolR33 D E) stored H pub pf 40 0)

/-- Pointwise row interface against the causal chainR33. -/
theorem chain_value (D : LiteralByteProtocol.Decoder) (E : LiteralByteProtocol.Extractor)
    (stored : Bytes) (pf : LiteralByteProtocol.Proof) (H : Oracle)
    (pub : LiteralTranscript.Public) (i : Nat) :
    let pr := AspisR33.protocolR33 D E
    let P := AspisR33.transcriptR33 pr stored H pub pf i
    (eval H (row i P (pr.msg stored pf i P))).2 =
      (eval H (AspisR33.chainR33 pr stored H pub pf i).toProgram).2 := by
  dsimp only
  rw [row_eq]
  rfl

/-- Explicit challenge-output list and final-state projection for rows 0–39. -/
theorem run40_outputs (D : LiteralByteProtocol.Decoder) (E : LiteralByteProtocol.Extractor)
    (stored : Bytes) (pf : LiteralByteProtocol.Proof) (H : Oracle)
    (pub : LiteralTranscript.Public) :
    let actual := (eval H (run (AspisR33.protocolR33 D E) stored pf 40 0 ⟨pub,[]⟩)).2
    let model := AspisR33.transcriptR33 (AspisR33.protocolR33 D E) stored H pub pf 40
    (actual.rounds.map (fun mc => mc.2.1), UnifiedSampler.stateOf p (LiteralTranscript.erasePrefix actual)) =
      (model.rounds.map (fun mc => mc.2.1), UnifiedSampler.stateOf p (LiteralTranscript.erasePrefix model)) := by
  dsimp only
  rw [run40_value]

#print axioms row_eq
#print axioms run_eq
#print axioms run40_value
#print axioms chain_value
#print axioms run40_outputs
end AspisRefine.Operations
