import CausalInterface14mP
import ConcreteSources2
import ConcreteSources2Pivot
/- Pass 36 pivot port of lean/ComposeArithmetic15.lean (sha256 20287cda1d521294): module/namespace suffix P, specification pivot twins, explicit pivot parameter. Edits against the old file are listed in COMPOSE-RESULT, thirty-sixth pass. -/

/-! Fifth-pass sampler finding, before arithmetic callbacks.

The corrected source carrier removes the fourth-pass trace-count obstruction.
It does not attach the model samplers to the program's received answers.

Actual sampler: materialCode calls streamCode false seed 21375 initial,
then, after success and source/binding/d-seed reads, streamCode true seed
4096 initial. Each stream shares one cursor across all its requested words.
A word tries at most sixteen consecutive candidates, returning immediately
on its first acceptance. The NEXT word starts at that returned cursor;
there is no advance over an unused sixteen-candidate suffix. The first
exhausted word ends the stream. Thus this is neither a fixed candidate
budget keeping its first n acceptances nor a bound on total rejections.

Each received 32-byte expansion answer supplies eight little-endian u32
words, masked modulo 2^31. Only 2147483647 is rejected. The unused top bit
is discarded. Expansion counter increments modulo 2^64 at block refill;
partly consumed blocks are shared between requested output words.
Pinned source aee17fea8c4c1a015fe04de70cef1a283be2519e:
state_only_hiding.rs:641-686 (retry limit at :48),
state_only_entropy.rs:995-1044; HonestPrelude.next/sample/stream and
CausalStreams.nextCode/sampleCode/streamCode give the corresponding model.

MaskSampler.rejection_equal / rejection_failure concern ONE full length-k
candidate tape. product_uniform (and ConcreteSources.product_balanced,
ConcreteSources2Pivot.bBalanced) concern a PRODUCT of full per-coordinate tapes,
including each coordinate's unused suffix. They do not identify those tapes
with the cursor-based serial input above. Applying their joint forms directly
would supply unreceived per-coordinate suffixes or skip candidates that this
program uses for the next coordinate. A serial-stream fibre argument and its
byte-answer attachment are needed first. This is a missing transport argument,
not a counterexample to equal fibres or a claim that the serial sampler is biased.

In particular the sixteen dependent trace draws are sampled and may exhaust
before being overwritten. ConcreteSources2.discard_balanced counts these on
product tapes; it cannot attach them to this serial stream without that argument.
The same issue precedes the a sampler, including its separate D stream.
No aOf/bOf for received stream answers is defined or certified balanced here.

STOP at the requested sampler design finding. No Helper, Padding14m,
EncodeC2, MaskSum, Arith4, Arith5, pass, challengeOf, decodeRecords,
pass_instance or records_value is supplied. All four records groups remain
open. No real-shaped successful/passing witness is asserted and no universal
run-correctness premise is introduced. No terminal impossibility or public-only
terminal predicate follows here. entropyOS/entropyZero and reservation still
require their environment/store treatment; arithmetic terminals and allocations
remain unclassified. The call still treats terminals separately from refusals.

Out of scope, not done: factor's tape split/independence; carriers, leakage,
alias; publication coverage; packing; numeric bounds; Rust; existing-file edits.
The declarations below expose exact program equations at a symbolic n, never
normalize a concrete 21375-word stream, and do not instantiate privacy.
-/
noncomputable section
set_option autoImplicit false
namespace PTOP.ComposeArithmetic15P
variable (pivot : Fin 10 → Bool)
open AspisV8R19.DuplexFrames AspisV8R19.SourceDuplexStep
open AspisV8R19.MemoizedProgramLaw
open PVSim.Prelude PVSim.Causal

/-- Actual causal sampler, with received answers handled by the program asks. -/
def receivedSampler15 (source : Bool) (seed : State) (n : Nat) :=
  streamCode source seed n initial

/-- The existing evaluation theorem, retaining the exact cursor and read trace.
It is not a distribution or balanced-fibre theorem. -/
theorem receivedSampler_eval15 (H : Hash) (source : Bool) (seed : State) (n : Nat) :
    eval H (receivedSampler15 source seed n) =
      (reads H (stream H source seed n initial).trace,
       stream H source seed n initial) :=
  streamCode_eval H source seed n initial

/-- A first acceptance consumes exactly next, independent of remaining tries. -/
theorem first_accept15 (H : Hash) (source : Bool) (seed : State)
    (s : Cursor) (k : Nat) (h : (next H source seed s).1 < modulus) :
    sample H source seed (k+1) s =
      ⟨some (next H source seed s).1,
       (next H source seed s).2.1, (next H source seed s).2.2⟩ := by
  simp only [sample, h, ite_true]

/-- The next requested word begins at the previous word's returned cursor. -/
theorem serial_successor15 (H : Hash) (source : Bool) (seed : State)
    (n : Nat) (s : Cursor) (v : Nat)
    (h : (sample H source seed 16 s).value = some v) :
    stream H source seed (n+1) s =
      let a := sample H source seed 16 s
      let r := stream H source seed n a.cursor
      ⟨r.value.map (v :: ·), r.cursor, a.trace ++ r.trace⟩ := by
  simp only [stream, h]

/-- Sixteen rejections of a reached word end the whole remaining stream. -/
theorem serial_failure15 (H : Hash) (source : Bool) (seed : State)
    (n : Nat) (s : Cursor) (h : AllRejected H source seed 16 s) :
    (stream H source seed (n+1) s).value = none := by
  have hs := (sample_exhausts H source seed 16 s).mpr h
  simp only [stream, hs]

/-- Exhaustion is at a reached word, rather than an unused product-tape slice. -/
theorem serial_exhaustion15 (H : Hash) (source : Bool) (seed : State)
    (n : Nat) (s : Cursor) :
    (stream H source seed n s).value = none ↔
      RequiredExhaustion H source seed n s :=
  stream_exhausts H source seed n s

/-- Successful streams have the requested number of accepted base words. -/
theorem serial_shape15 (H : Hash) (source : Bool) (seed : State)
    (n : Nat) (s : Cursor) (vs : List Nat)
    (h : (stream H source seed n s).value = some vs) :
    vs.length = n ∧ ∀ v ∈ vs, v < modulus :=
  stream_bound H source seed n s vs h

/-- A concrete early-accept cursor diagnostic: no fifteen-word suffix is skipped.
Only one candidate is exposed; this is not a large-stream evaluation. -/
theorem early_cursor15 (H : Hash) (source : Bool) (seed : State) :
    (sample H source seed 16 ⟨0, zero, 0⟩).cursor.word = 1 := by
  have h : (next H source seed ⟨0, zero, 0⟩).1 < modulus := by
    simp [next, candidate, littleWord, byteAt, zero, modulus]
  rw [first_accept15 H source seed ⟨0, zero, 0⟩ 15 h]
  rfl

#print axioms receivedSampler_eval15
#print axioms first_accept15
#print axioms serial_successor15
#print axioms serial_failure15
#print axioms serial_exhaustion15
#print axioms serial_shape15
#print axioms early_cursor15
end PTOP.ComposeArithmetic15P
end
