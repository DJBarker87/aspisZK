import AspisDigFrames
import AspisAbsField

/-! Exact source equations for sampling continuations. The arithmetic samplers
below are the PINNED EMITTED functions, not yet the mathematical rank maps.
These equations include fail/div and do not assume a sampler refinement. -/
set_option autoImplicit false
namespace AspisRefine
open Aeneas Aeneas.Std AspisX1
open AspisV8R19.DuplexFrames AspisV8R19.SourceDuplexStep
open AspisV8R19.MemoizedProgramLaw

namespace DigCode
variable {α : Type}
def ofResult (r : Result α) : DigCode α :=
  match r.match with
  | .ok a => .done a
  | .div => .div
  | .vis (.fail e) _ => .fail e

theorem run_ofResult (D : aspis_core.digest.Digest32 Unit) (r : Result α) :
    run D (ofResult r) = r := by
  cases r with
  | ret a => simp [ofResult, run]
  | div => simp [ofResult, run]
  | vis i k =>
      cases i with
      | fail e =>
          have hk : k = PEmpty.elim := by funext x; exact PEmpty.elim x
          subst k
          simp [ofResult, run, ← Result.fail_eq_vis]

theorem trace_ofResult (H : Oracle) (r : Result α) : trace H (ofResult r) = [] := by
  cases h : r.match with
  | ok a => simp [ofResult, h, trace, program, eval]
  | div => simp [ofResult, h, trace, program, eval]
  | vis i k => cases i; simp [ofResult, h, trace, program, eval]
end DigCode

namespace Transcript
abbrev K := aspis_core.field.QM31
abbrev E := aspis_core.field.wide_exact.WideExact

def scalarKFinish (p : DigestBytes × T) (row : U8) : Result (K × T) := do
  let out ← aspis_r1_cost_probe.sampler.qm31_sample p.1
  let i ← lift (UScalar.cast .Usize row)
  let we ← aspis_core.field.wide_exact.WideExact.from_qm31 out
  aspis_r1_cost_probe.trace.value 4#u16 i we
  .ok (out, p.2)

def scalarFinish (p : DigestBytes × T) (row : U8) (nonzero : Bool) : Result (E × T) := do
  let out ← if nonzero then aspis_r1_cost_probe.sampler.gamma_sample p.1
    else aspis_r1_cost_probe.sampler.ordinary_sample p.1
  let i ← lift (UScalar.cast .Usize row)
  aspis_r1_cost_probe.trace.value 4#u16 i out
  .ok (out, p.2)

def scalar_k (self : T) (row : U8) (payload : Slice U8) : DigCode (K × T) :=
  (block self row payload).bind (fun p => .ofResult (scalarKFinish p row))

def scalar (self : T) (row : U8) (payload : Slice U8) (nonzero : Bool) : DigCode (E × T) :=
  (block self row payload).bind (fun p => .ofResult (scalarFinish p row nonzero))

theorem scalar_k_source (D : aspis_core.digest.Digest32 Unit)
    (self : T) (row : U8) (payload : Slice U8) :
    (scalar_k self row payload).run D =
      aspis_r1_cost_probe.transcript.Transcript.scalar_k D self row payload := by
  simp only [scalar_k, DigCode.run_bind, DigCode.run_ofResult, block_source,
    aspis_r1_cost_probe.transcript.Transcript.scalar_k, scalarKFinish]
  apply congrArg (Aeneas.Std.bind _)
  funext p
  cases p
  rfl

theorem scalar_source (D : aspis_core.digest.Digest32 Unit)
    (self : T) (row : U8) (payload : Slice U8) (nonzero : Bool) :
    (scalar self row payload nonzero).run D =
      aspis_r1_cost_probe.transcript.Transcript.scalar D self row payload nonzero := by
  simp only [scalar, DigCode.run_bind, DigCode.run_ofResult, block_source,
    aspis_r1_cost_probe.transcript.Transcript.scalar, scalarFinish]
  apply congrArg (Aeneas.Std.bind _)
  funext p
  cases p
  rfl

/-- Whole emitted-domain behavior, including a partial sampler's fail/div.
This exposes, rather than assumes, the remaining byte-to-rank obligation. -/
theorem scalar_k_byte_behavior (H : Oracle) (s : State) (row : U8)
    (bounded : row.val < 96) (payload : Slice U8) :
    let q := AspisR1.RawTranscriptFrameBytes.absorb s row.val
      (AspisR1.RawTranscriptFrameBytes.lengthBytes payload.val.length ++ payload.val.map byteOf)
    let a := H q
    let p := (bytesOf (step H a).1, (⟨bytesOf (step H a).2, ()⟩ : T))
    aspis_r1_cost_probe.transcript.Transcript.scalar_k (dig H) ⟨bytesOf s, ()⟩ row payload =
        scalarKFinish p row ∧
      DigCode.trace H (scalar_k ⟨bytesOf s, ()⟩ row payload) =
        [q, squeeze (bytes a), AspisV8R19.DuplexFrames.advance (bytes a)] := by
  dsimp only
  have hb := block_refines H s row bounded payload
  dsimp only at hb
  constructor
  · rw [← scalar_k_source, scalar_k, DigCode.run_bind, block_source, hb.1]
    simp only [bind_ok, DigCode.run_ofResult]
  · rw [scalar_k, DigCode.trace_bind _ _ _ _ (by rw [block_source]; exact hb.1),
      DigCode.trace_ofResult, List.append_nil]
    exact hb.2.1

theorem scalar_byte_behavior (H : Oracle) (s : State) (row : U8)
    (bounded : row.val < 96) (payload : Slice U8) (nonzero : Bool) :
    let q := AspisR1.RawTranscriptFrameBytes.absorb s row.val
      (AspisR1.RawTranscriptFrameBytes.lengthBytes payload.val.length ++ payload.val.map byteOf)
    let a := H q
    let p := (bytesOf (step H a).1, (⟨bytesOf (step H a).2, ()⟩ : T))
    aspis_r1_cost_probe.transcript.Transcript.scalar (dig H) ⟨bytesOf s, ()⟩ row payload nonzero =
        scalarFinish p row nonzero ∧
      DigCode.trace H (scalar ⟨bytesOf s, ()⟩ row payload nonzero) =
        [q, squeeze (bytes a), AspisV8R19.DuplexFrames.advance (bytes a)] := by
  dsimp only
  have hb := block_refines H s row bounded payload
  dsimp only at hb
  constructor
  · rw [← scalar_source, scalar, DigCode.run_bind, block_source, hb.1]
    simp only [bind_ok, DigCode.run_ofResult]
  · rw [scalar, DigCode.trace_bind _ _ _ _ (by rw [block_source]; exact hb.1),
      DigCode.trace_ofResult, List.append_nil]
    exact hb.2.1
end Transcript
#print axioms DigCode.run_ofResult
#print axioms DigCode.trace_ofResult
#print axioms Transcript.scalar_k_source
#print axioms Transcript.scalar_source
#print axioms Transcript.scalar_k_byte_behavior
#print axioms Transcript.scalar_byte_behavior
end AspisRefine
