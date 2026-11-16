import AspisDigBridge
import RawTranscriptFrameBytes

/-! Bind-by-bind reification of the pinned transcript byte layer.
The `*_source` equations check the value interpreter against the actual emitted
functions for every digest instance. Trace claims refer to the displayed call
syntax, whose digest sites correspond one-for-one to the emitted definitions.
No claim about arbitrary functions follows from value equality alone. -/
set_option autoImplicit false
namespace AspisRefine.Transcript
open Aeneas Aeneas.Std AspisX1
open AspisV8R19.DuplexFrames AspisV8R19.SourceDuplexStep
open AspisV8R19.MemoizedProgramLaw
abbrev T := aspis_r1_cost_probe.transcript.Transcript Unit
abbrev Variant := aspis_r1_cost_probe.transport.Variant

-- Each pure primitive below is precisely the corresponding emitted `lift`.
def absorbParts (self : T) (row : U8) (payload : Slice U8) : Parts :=
  let s := Aeneas.Std.Array.to_slice self.state
  let i := U8.wrapping_add 160#u8 row
  let s1 := Aeneas.Std.Array.to_slice (Aeneas.Std.Array.make 2#usize [0#u8, i])
  let i2 := UScalar.cast .U32 (Slice.len payload)
  let s2 := Aeneas.Std.Array.to_slice (core.num.U32.to_le_bytes i2)
  Aeneas.Std.Array.to_slice (Aeneas.Std.Array.make 4#usize [s, s1, s2, payload])

def taggedParts (state : DigestBytes) (tag : U8) : Parts :=
  let s := Aeneas.Std.Array.to_slice state
  let s1 := Aeneas.Std.Array.to_slice (Aeneas.Std.Array.make 1#usize [tag])
  Aeneas.Std.Array.to_slice (Aeneas.Std.Array.make 2#usize [s, s1])

def absorb (self : T) (row : U8) (payload : Slice U8) : DigCode T :=
  .call (absorbParts self row payload) (fun state => .done {self with state})

def block (self : T) (row : U8) (payload : Slice U8) : DigCode (DigestBytes × T) :=
  (absorb self row payload).bind fun self1 =>
    .call (taggedParts self1.state 1#u8) fun b =>
    .call (taggedParts self1.state 2#u8) fun state => .done (b, {self1 with state})

def resume (state : DigestBytes) : DigCode T := .done ⟨state, ()⟩

def variantTag : Variant → U8
  | .S1 => 1#u8 | .S2 => 2#u8 | .D => 3#u8

def newParts (state : DigestBytes) (variant : Variant) : Parts :=
  let domain := Aeneas.Std.Array.to_slice
    (Aeneas.Std.Array.make 29#usize [
      85#u8,78#u8,80#u8,82#u8,79#u8,86#u8,69#u8,68#u8,58#u8,82#u8,
      49#u8,58#u8,80#u8,82#u8,73#u8,86#u8,65#u8,84#u8,69#u8,45#u8,
      83#u8,65#u8,76#u8,84#u8,69#u8,68#u8,58#u8,80#u8,51#u8])
  let s := Aeneas.Std.Array.to_slice (Aeneas.Std.Array.make 1#usize [variantTag variant])
  let s1 := Aeneas.Std.Array.to_slice state
  Aeneas.Std.Array.to_slice (Aeneas.Std.Array.make 3#usize [domain,s,s1])

def start (state : DigestBytes) (variant : Variant) : DigCode T :=
  .call (newParts state variant) (fun state => .done ⟨state, ()⟩)

theorem absorb_source (D : aspis_core.digest.Digest32 Unit)
    (self : T) (row : U8) (payload : Slice U8) :
    (absorb self row payload).run D =
      aspis_r1_cost_probe.transcript.Transcript.absorb D self row payload := by
  simp [absorb, absorbParts, DigCode.run, aspis_r1_cost_probe.transcript.Transcript.absorb, lift]

theorem block_source (D : aspis_core.digest.Digest32 Unit)
    (self : T) (row : U8) (payload : Slice U8) :
    (block self row payload).run D =
      aspis_r1_cost_probe.transcript.Transcript.block D self row payload := by
  simp [block, DigCode.run_bind, absorb_source, aspis_r1_cost_probe.transcript.Transcript.block,
    DigCode.run, taggedParts, lift]

theorem resume_source (D : aspis_core.digest.Digest32 Unit) (state : DigestBytes) :
    (resume state).run D =
      aspis_r1_cost_probe.transcript.Transcript.resume D () state := rfl

theorem start_source (D : aspis_core.digest.Digest32 Unit)
    (state : DigestBytes) (variant : Variant) :
    (start state variant).run D =
      aspis_r1_cost_probe.transcript.Transcript.new D () state variant := by
  cases variant <;> simp [start, newParts, variantTag, DigCode.run,
    aspis_r1_cost_probe.transcript.Transcript.new,
    aspis_r1_cost_probe.transport.Variant.tag, lift]

theorem resume_view (H : Oracle) (state : DigestBytes) :
    eval H (resume state).program = ([], .ok ⟨state, ()⟩) := rfl

theorem absorb_view (H : Oracle) (self : T) (row : U8) (payload : Slice U8) :
    eval H (absorb self row payload).program =
      ([(flatten (absorbParts self row payload), H (flatten (absorbParts self row payload)))],
       .ok {self with state := bytesOf (H (flatten (absorbParts self row payload)))}) := rfl

theorem block_view (H : Oracle) (self : T) (row : U8) (payload : Slice U8) :
    let q := flatten (absorbParts self row payload)
    let a := bytesOf (H q)
    let q1 := flatten (taggedParts a 1#u8)
    let q2 := flatten (taggedParts a 2#u8)
    eval H (block self row payload).program =
      ([(q,H q),(q1,H q1),(q2,H q2)],
        .ok (bytesOf (H q1), {self with state := bytesOf (H q2)})) := rfl

theorem start_view (H : Oracle) (state : DigestBytes) (variant : Variant) :
    let q := flatten (newParts state variant)
    eval H (start state variant).program = ([(q,H q)], .ok ⟨bytesOf (H q), ()⟩) := rfl

#print axioms absorb_source
#print axioms block_source
#print axioms resume_source
#print axioms start_source
#print axioms resume_view
#print axioms absorb_view
#print axioms block_view
#print axioms start_view
end AspisRefine.Transcript
