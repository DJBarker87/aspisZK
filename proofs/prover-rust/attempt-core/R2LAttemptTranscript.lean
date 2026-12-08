import ProverAspis.Funs

noncomputable section
namespace PTOP.R2L
open Aeneas Aeneas.Std Result ProverAspis
set_option autoImplicit false
set_option maxRecDepth 4096

/-- Labels identify syntactic read occurrences, independently of equal inputs. -/
inductive SemanticReadSite where
  | absorb | block | ratchet
  deriving DecidableEq

/-- A read syntax retaining repeated occurrences. Failures come from the exact
Digest32 interpretation when evaluated, rather than being silently excluded. -/
inductive DigestReadProgram (A : Type) where
  | done : A → DigestReadProgram A
  | read : Nat → SemanticReadSite → Slice (Slice U8) →
      (Array U8 32#usize → DigestReadProgram A) → DigestReadProgram A

def DigestReadProgram.run {A H : Type} (dg : aspis_core.digest.Digest32 H) (hash : H) :
    DigestReadProgram A → Result A
  | .done a => ok a
  | .read _ _ frame next => do
    let answer ← dg.digest hash frame
    DigestReadProgram.run dg hash (next answer)

/-- The exact source absorb frame, before any digest invocation. -/
def semanticAbsorbFrame {H : Type} (self : r1_wire.SemanticTranscript H)
    (row : U8) (framed : Slice U8) : Slice (Slice U8) :=
  Array.to_slice (Array.make 3#usize [Array.to_slice self.state,
    Array.to_slice (Array.make 2#usize [0#u8, U8.wrapping_add 160#u8 row]), framed])

def semanticOutputFrame (absorbed : Array U8 32#usize) (tag : U8) : Slice (Slice U8) :=
  Array.to_slice (Array.make 2#usize [Array.to_slice absorbed,
    Array.to_slice (Array.make 1#usize [tag])])

/-- Three labelled reads in source order. Equal frames remain separate reads.
A row-order rejection has no read; failed digest evaluation stops at that read. -/
def semanticSampleProgram {H : Type} (self : r1_wire.SemanticTranscript H)
    (row : U8) (framed : Slice U8) :
    DigestReadProgram ((core.result.Result (Array U8 32#usize) r1_wire.Error) ×
      r1_wire.SemanticTranscript H) :=
  if row != self.next_row then
    .done (.Err (.RowOrder self.next_row row), self)
  else
    .read 0 .absorb (semanticAbsorbFrame self row framed) fun absorbed =>
    .read 1 .block (semanticOutputFrame absorbed 1#u8) fun block =>
    .read 2 .ratchet (semanticOutputFrame absorbed 2#u8) fun state =>
    .done (.Ok block, { self with state, next_row := U8.wrapping_add self.next_row 1#u8 })

/-- Full result equation about the exact emitted declaration, all Digest32
interpretations and all rows. This reifies read sites; no OS/oracle law is assumed. -/
theorem semantic_sample_block_validated_spec {H : Type}
    (dg : aspis_core.digest.Digest32 H) (self : r1_wire.SemanticTranscript H)
    (row : U8) (framed : Slice U8) :
    r1_wire.SemanticTranscript.sample_block_validated dg self row framed =
      (semanticSampleProgram self row framed).run dg self.hash := by
  unfold r1_wire.SemanticTranscript.sample_block_validated semanticSampleProgram
  split <;> simp only [DigestReadProgram.run, semanticAbsorbFrame, semanticOutputFrame,
    lift, bind_ok] <;> rfl

/-- Read occurrence extraction with arbitrary replies. This list never uses a
set or a map keyed by the frame, so duplicate byte frames are retained. -/
def DigestReadProgram.occurrences {A : Type} (answers : Nat → Array U8 32#usize) :
    DigestReadProgram A → List (Nat × SemanticReadSite)
  | .done _ => []
  | .read n site _ next => (n, site) :: (next (answers n)).occurrences answers

theorem semantic_sample_occurrences {H : Type} (self : r1_wire.SemanticTranscript H)
    (row : U8) (framed : Slice U8) (answers : Nat → Array U8 32#usize) :
    (semanticSampleProgram self row framed).occurrences answers =
      if row != self.next_row then [] else [(0, .absorb), (1, .block), (2, .ratchet)] := by
  unfold semanticSampleProgram
  split <;> rfl

/-- The source state accessor has no read and no failure. -/
theorem semantic_state_spec {H : Type} (dg : aspis_core.digest.Digest32 H)
    (self : r1_wire.SemanticTranscript H) :
    r1_wire.SemanticTranscript.impl.state dg self = ok self.state := by
  rfl

/-- The ordinary transcript includes the emitted U32 length cast, byte for byte. -/
def transcriptAbsorbFrame {H : Type} (self : transcript.Transcript H)
    (row : U8) (payload : Slice U8) : Slice (Slice U8) :=
  Array.to_slice (Array.make 4#usize [Array.to_slice self.state,
    Array.to_slice (Array.make 2#usize [0#u8, U8.wrapping_add 160#u8 row]),
    Array.to_slice (core.num.U32.to_le_bytes (UScalar.cast .U32 (Slice.len payload))), payload])

def transcriptAbsorbProgram {H : Type} (self : transcript.Transcript H)
    (row : U8) (payload : Slice U8) : DigestReadProgram (transcript.Transcript H) :=
  .read 0 .absorb (transcriptAbsorbFrame self row payload) fun state =>
  .done { self with state }

theorem transcript_absorb_spec {H : Type} (dg : aspis_core.digest.Digest32 H)
    (self : transcript.Transcript H) (row : U8) (payload : Slice U8) :
    transcript.Transcript.absorb dg self row payload =
      (transcriptAbsorbProgram self row payload).run dg self.hash := by
  simp only [transcript.Transcript.absorb, transcriptAbsorbProgram, transcriptAbsorbFrame,
    DigestReadProgram.run, lift, bind_ok] <;> rfl

def transcriptBlockProgram {H : Type} (self : transcript.Transcript H)
    (row : U8) (payload : Slice U8) :
    DigestReadProgram ((Array U8 32#usize) × transcript.Transcript H) :=
  .read 0 .absorb (transcriptAbsorbFrame self row payload) fun absorbed =>
  .read 1 .block (semanticOutputFrame absorbed 1#u8) fun block =>
  .read 2 .ratchet (semanticOutputFrame absorbed 2#u8) fun state =>
  .done (block, { self with state })

theorem transcript_block_spec {H : Type} (dg : aspis_core.digest.Digest32 H)
    (self : transcript.Transcript H) (row : U8) (payload : Slice U8) :
    transcript.Transcript.block dg self row payload =
      (transcriptBlockProgram self row payload).run dg self.hash := by
  simp only [transcript.Transcript.block, transcript_absorb_spec, transcriptAbsorbProgram,
    transcriptBlockProgram, semanticOutputFrame, DigestReadProgram.run, lift, bind_tc_eq, bind_ok, Std.bind_assoc]

/-- One source block call followed by the exact emitted sampler. All sampler
outcomes remain; this states no uniformity law and removes no candidate reads. -/
theorem transcript_scalar_spec {H : Type} (dg : aspis_core.digest.Digest32 H)
    (self : transcript.Transcript H) (row : U8) (payload : Slice U8) (nonzero : Bool) :
    transcript.Transcript.scalar dg self row payload nonzero = (do
      let (block, self1) ← transcript.Transcript.block dg self row payload
      let out ← if nonzero then sampler.gamma_sample block else sampler.ordinary_sample block
      ok (out, self1)) := by
  simp only [transcript.Transcript.scalar, trace.value, lift, bind_ok]

#print axioms transcript_scalar_spec
#print axioms transcript_block_spec
#print axioms transcript_absorb_spec
#print axioms semantic_sample_occurrences
#print axioms semantic_state_spec
#print axioms semantic_sample_block_validated_spec
end PTOP.R2L
end
