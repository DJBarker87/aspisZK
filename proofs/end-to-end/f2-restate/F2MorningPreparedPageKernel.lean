import F2MorningPreparedCommonTape
import AspisRRPageOut3Final7

/-! The literal post-retry page kernel can be run from the restored
typed public row, including its candidate-afterstate framing. -/
set_option autoImplicit false
noncomputable section
namespace AspisE2E.F2Morning.Probe

open Aeneas Aeneas.Std Result ProverAspis
open HonestCall AspisRRPage
open AspisRRPageOut3Call AspisRRPageOut3PrepProg AspisRRPageOut3Final7
open AspisV8R19.DuplexFrames (Bytes)
open AspisV8R19.SourceDuplexStep (State)
open PTOP.R2L ManySpend.Multi ManySpend.RrFix
open PTOP.R2L.Fix32Core (progBind)
open PTOP.R2L.Asm2 (extractOk vecToBytes)
open AspisRRPageOut (bytesToSlice)
open F2Fac F2Night
open AspisE2E.WitnessHardnessN1 (Key)

private abbrev Late := aspis_statement.pool_v1.pair_tree_profile.PoolV1PairLatePublicStatementV1

def publicLate : TypedPublic → Late
  | .Transfer _ late => late
  | .Withdrawal _ late => late

/-- Match the actual framing tail using only the late public record. -/
def publicFrameTail (pub : TypedPublic) (body : alloc.vec.Vec U8) : Result (Option (alloc.vec.Vec U8)) := do
  let i := alloc.vec.Vec.len body
  let i1 ← ProverAspis.verifier.candidate.one_tx.format.PROOF_BYTES
  if i != i1 then
    ok none
  else
    let r2 ←
      ProverAspis.aspis_statement.pool_v1.pair_terminal.encode_pool_v1_pair_verified_afterstate_v1
        (publicLate pub).candidate_afterstate
    match r2 with
    | core.result.Result.Ok head =>
      let s2 ← lift (Array.to_slice head)
      let proof ← alloc.slice.Slice.to_vec core.clone.CloneU8 s2
      let s3 := alloc.vec.Vec.deref body
      let proof1 ← alloc.vec.Vec.extend_from_slice core.clone.CloneU8 proof s3
      ok (some proof1)
    | core.result.Result.Err _ =>
      ok none

/-- The actual post-retry program using only typed public data. -/
def publicPagePost (prep : PrepProgFn) (pub : TypedPublic) (w : WireI) :
    Program Bytes State (Reply WireI) :=
  match bytesToSlice w.1.proofBytes with
  | none => .done none
  | some rawSlice =>
    progBind (walletPackProg prep pub rawSlice) fun rRes =>
    match rRes.match with
    | .ok (core.result.Result.Ok body) =>
      let s1 := alloc.vec.Vec.deref body
      progBind (walletVerifyProg prep pub s1) fun r1Res =>
      match r1Res.match with
      | .ok (core.result.Result.Ok _) =>
        .done (extractOk (publicFrameTail pub body)
          (fun opt =>
            match opt with
            | some framed =>
                some ((⟨w.1.statement, vecToBytes framed, w.1.usedKey⟩ :
                  ManySpend2.AspisPublication.Publication), w.2)
            | none => none)
          none)
      | _ => .done none
    | _ => .done none

theorem publicPagePost_eq (prep : PrepProgFn) (c : CompiledPayment) (w : WireI) :
    publicPagePost prep (typed c) w = walletPostProg prep c.payment c.compiled w := by
  cases c with
  | mk effects payment compiled =>
    cases payment <;> rfl

/-- Use the post-retry kernel in the original counted page wrapper,
including identical SHA instructions and framing on every input reply. -/
theorem preparedPagePost_traceMask (cs : List CompiledPayment) (hn : 0 < cs.length) (key : Key)
    (hReturn : ∀ j : Fin cs.length, I3.CompileReturn32 cs[j].payment cs[j].compiled)
    (j : Fin cs.length) (w : WireI) :
    publicPagePost prepareViewProgTracked
      (restoreRow ⟨traceMaskSalts cs, mask cs hn (traceMaskIndex cs key)⟩
        ((traceMaskSalts cs).map (R0P.nullifierHash key)) j) w = walletPostProg7Map cs[j] w := by
  rw [restoreRow_traceMask cs hn key hReturn j]
  exact publicPagePost_eq prepareViewProgTracked cs[j] w

#print axioms publicPagePost_eq
#print axioms preparedPagePost_traceMask
end AspisE2E.F2Morning.Probe
