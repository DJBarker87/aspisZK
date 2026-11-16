import AspisDigSchedule
import AspisDigOperations

/-! Digest32 interpretation of the explicit byte-operation schedule. The
interpreter is a reification of transcript digest operations, not an automatic
reifier of the full verifier (its parsers and early returns remain separate). -/
set_option autoImplicit false
noncomputable section
namespace AspisRefine.ScheduleRun
open Aeneas Aeneas.Std AspisX1
open FS FS2 FS2.Duplex
open AspisV8R19.SourceDuplexStep AspisV8R19.DuplexFrames
open AspisV8R19.MemoizedProgramLaw AspisV8R19.OracleProgramOps
open AspisR1

private theorem max_fits : SelectedTranscriptParams.L ≤ Usize.max := by
  rcases Usize.bounds_eq with h|h <;> rw [h] <;>
    norm_num [SelectedTranscriptParams.L, U32.max, U64.max, U32.numBits, U64.numBits]

/-- One request, represented as one slice. Digest32's abstraction flattens
parts; the original request's partition into slices has no value-level effect. -/
def parts (q : Bytes) (h : q.length ≤ Usize.max) : Parts :=
  Aeneas.Std.Array.to_slice (Aeneas.Std.Array.make 1#usize
    [Slice.from (q.map u8Of) (by simpa using h)])

theorem parts_flat (q : Bytes) (h : q.length ≤ Usize.max) : flatten (parts q h) = q := by
  simp [parts, flatten, Aeneas.Std.Array.to_slice, List.map_map,
    Function.comp_def, Transcript.byte_roundtrip]

/-- Oversized requests are outside this auxiliary interpreter's slice domain.
Every request in the selected schedule is proved to fit below. -/
def reify {α : Type} : Program Bytes State α → DigCode α
  | .done a => .done a
  | .ask q next =>
    if h : q.length ≤ Usize.max then
      .call (parts q h) (fun b => reify (next (FinalRows.stateOfBytes b)))
    else .div

private theorem addr_fits (q : Addr SelectedTranscriptParams.L) :
    q.toBytes.length ≤ Usize.max := by
  apply Nat.le_trans _ max_fits
  exact Nat.le_trans (List.length_filterMap_le _ _) (by simp)

/-- Generic digest interpreter lemma, without any contract or word-width
hypothesis. The actual platform alternatives both fit the model's address cap. -/
theorem reify_rename_value {α : Type} (H : Oracle)
    (P : Program (Addr SelectedTranscriptParams.L) State α) :
    (reify (rename Addr.toBytes P)).run (dig H) =
      .ok (eval (fun a => H a.toBytes) P).2 := by
  induction P with
  | done a => rfl
  | ask q next ih =>
    simp only [rename, reify, dif_pos (addr_fits q), DigCode.run, dig,
      parts_flat, bind_tc_eq, bind_ok, FinalRows.state_roundtrip, eval]
    exact ih (H q.toBytes)

/-- Bounded coordinates are used only to prove slice representability. -/
def bounded (pr : AspisR33.ProtocolR33) (stored : Bytes) (pf : LiteralByteProtocol.Proof) :
    Nat → Nat → LiteralTranscript.Prefix → Program (Addr SelectedTranscriptParams.L) State LiteralTranscript.Prefix
  | 0, _, P => .done P
  | k+1, i, P =>
    let m := pr.msg stored pf i P
    bind (LiteralTranscript.samp i P m).toProgram fun c =>
      bounded pr stored pf k (i+1) (P.ext m c)

private theorem rename_bind' {I J A B C : Type} (f : I → J)
    (P : Program I A B) (k : B → Program I A C) :
    rename f (bind P k) = bind (rename f P) (fun b => rename f (k b)) := by
  induction P with
  | done b => rfl
  | ask q next ih =>
    simp only [AspisV8R19.OracleProgramOps.bind, rename]
    congr 1
    funext a
    exact ih a

theorem bounded_eq (pr : AspisR33.ProtocolR33) (stored : Bytes)
    (pf : LiteralByteProtocol.Proof) (k i : Nat) (P : LiteralTranscript.Prefix) :
    rename Addr.toBytes (bounded pr stored pf k i P) = Operations.run pr stored pf k i P := by
  induction k generalizing i P with
  | zero => rfl
  | succ k ih =>
    simp only [bounded, Operations.run, rename_bind', Operations.row_eq,
      LiteralByteSampler.samp, ProgramSamplerMap.map, ProgramSamplerMap.toProgram_fromProgram]
    congr 1
    funext c
    exact ih _ _

/-- The 40-row byte-operation schedule, run with actual Digest32 calls under
dig H, returns exactly the existing rowsR33 value. This does not equate this
extracted schedule with verify_hooked's parser and arithmetic control flow. -/
theorem schedule_dig_value (D : LiteralByteProtocol.Decoder) (E : LiteralByteProtocol.Extractor)
    (stored : Bytes) (pf : LiteralByteProtocol.Proof) (k i : Nat)
    (P : LiteralTranscript.Prefix) (H : Oracle) :
    (reify (Operations.run (AspisR33.protocolR33 D E) stored pf k i P)).run (dig H) =
      .ok (eval H (AspisR33.rowsR33 (AspisR33.protocolR33 D E) stored pf k i P)).2 := by
  rw [← bounded_eq, reify_rename_value]
  have he := eval_rename Addr.toBytes H
    (bounded (AspisR33.protocolR33 D E) stored pf k i P)
  have hv := congrArg Prod.snd he
  simp only [mapView] at hv
  rw [bounded_eq, Operations.run_eq] at hv
  rw [hv]
  rfl

#print axioms parts_flat
#print axioms reify_rename_value
#print axioms bounded_eq
#print axioms schedule_dig_value
end AspisRefine.ScheduleRun
