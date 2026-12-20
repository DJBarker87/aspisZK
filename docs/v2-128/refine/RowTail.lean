import TagCalls
namespace V2.Refine
open Aeneas Aeneas.Std AspisV2 V2.Sound V2.Sound.RO.Exchange
open AspisV2.aspis_core.field.quintic AspisV2.aspis_r1_cost_probe
noncomputable section
abbrev RowResult := core.result.Result (Usize × Block × Quintic × Quintic) verifier.Error

def rowTail (row : U8) (last : Usize) (val : Slice U8) (running : Quintic)
    (next : Block) (sample : Quintic) : Plan RowResult := do
  if row < 16#u8 then pure (.Ok (last,next,sample,running))
  else if row = 16#u8 then
    let o ← Quintic.from_le_bytes val
    match o with
    | none => pure (.Err .Semantic)
    | some v => pure (.Ok (last,next,sample,v))
  else
    let r ← f5w24_verify.wide_round_f5 val running sample
    let cf ← core.result.Result.Insts.CoreOpsTry.branch r
    match cf with
    | .Continue v => pure (.Ok (last,next,sample,v))
    | .Break e =>
      core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual
        (Usize × Block × Quintic × Quintic) (core.convert.FromSame verifier.Error) e

def tailValue (r : U8) (last : Usize) (data : Slice U8) (old : Quintic)
    (next : Block) (t : Quintic) : Result RowResult := do
  if r < 16#u8 then Result.ok (.Ok (last,next,t,old))
  else if r = 16#u8 then
    let v ← Quintic.from_le_bytes data
    match v with
    | none => Result.ok (.Err .Semantic)
    | some u => Result.ok (.Ok (last,next,t,u))
  else
    let v ← f5w24_verify.wide_round_f5 data old t
    match v with
    | .Ok u => Result.ok (.Ok (last,next,t,u))
    | .Err e => Result.ok (.Err e)

theorem local_view {α β : Type} (v : Result α) (f : α → Plan β) (n : ℕ) :
    ((monadLift v : Plan α) >>= f).view n =
      Dialogue.seq (fun a => (f a).view n) (.stop v) := rfl

theorem tail_read (r : U8) (last : Usize) (data : Slice U8) (old : Quintic)
    (next : Block) (t : Quintic) (n : ℕ) :
    (rowTail r last data old next t).view n = .stop (tailValue r last data old next t) := by
  simp only [rowTail,tailValue]
  split
  · rfl
  split
  · obtain ⟨v,run,_⟩ := f_decode data
    rw [run,local_ok,bind_ok]
    cases v <;> rfl
  cases run : f5w24_verify.wide_round_f5 data old t with
  | ret v =>
    cases v <;> simp only [local_ok,bind_ok,core.result.Result.Insts.CoreOpsTry.branch,
      core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
      core.convert.FromSame,core.convert.FromSame.from,bind_tc_ok] <;> rfl
  | div =>
    rw [bind_div]
    rw [local_view,Dialogue.seq,Result.match.div]
  | vis i k =>
    cases i with
    | fail e =>
      have eq : Result.vis (.fail e) k = Result.fail e := by
        rw [Result.fail_eq_vis]; congr 1; funext x; exact x.elim
      rw [eq,bind_fail]
      rw [local_view,Dialogue.seq,Result.match.fail]

#print axioms local_view
#print axioms tail_read
end
end V2.Refine
