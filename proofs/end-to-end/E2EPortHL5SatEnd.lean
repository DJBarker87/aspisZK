import E2EPortHL5SatPost
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
noncomputable section

namespace AspisE2E.PortH.L5.Sat

open Aeneas Aeneas.Std AspisX2 Aeneas.Std.Result
open AspisRefine AspisRefine.Stage2 AspisRefine.Semantic AspisRefine.Payment AspisRefine.Adapter
open AspisRefine.Pool AspisRefine.Pool.Logged28 AspisRefine.Pool.Combined30 AspisRefine.Pool.Combined32
open AspisRefine.Pool.Faithful31 AspisRefine.Pool.Faithful32 AspisRefine.Pool.InvocationEnv7
open AspisRefine.NativeSol AspisRefine.Pool.VaultConfig AspisRefine.BorrowFix6Corrected
open AspisE2E.ForestBase AspisE2E.PortH.G3 AspisE2E.PortH.M1
open AspisE2E.F16Audit
attribute [local instance] Classical.propDecidable
open AspisRefine.State.Log5 AspisRefine.State.Fold8 AspisRefine.State.Runtime6
local notation "solana" =>
  processor.SolanaPoolCpiRuntimeV1.Insts.Aspis_poolProcessorPoolCpiRuntimeV1

open AspisE2E.PortH AspisE2E.OracleRow AspisRefine.Pool.InvocationEnv7.PortS AspisX2.PortS
open AspisRefine.PoolHash3
namespace Nine.Input.Outputs
private theorem finish_step {R A : Type} (a : A) (s : List (Entry32 R)) :
    (liftM (ok a) : Trace32 R A) s = .ok (a, s) := by
  change plain32 (ok a) s = _
  simp only [plain32, bind_ok]

private theorem step {R A B : Type} (a : A) (f : A → Trace32 R B) (s : List (Entry32 R)) :
    (do let b ← liftM (ok a); f b) s = f a s := by
  change (do let (c, u) ← plain32 (ok a) s; f c u) = _
  simp only [plain32, bind_tc_eq, bind_ok]

private theorem run_step {R A B : Type} (m : Trace32 R A) (f : A → Trace32 R B) (s t : List (Entry32 R))
    (a : A) (hm : m s = .ok (a, t)) :
    (do let b ← m; f b) s = f a t := by
  change (do let (c, u) ← m s; f c u) = _
  simp only [hm, bind_tc_eq, bind_ok]


def initTag := Array.make 4#usize [65#u8, 83#u8, 56#u8, 73#u8]

variable {n : Nine} {x : Input n} {data : Slice U8} {y : x.Images data} (z : Outputs y)
    (p : x.Addresses) (sp : TerminalSpec) (env : InvocationSyscalls7)

structure Outer : Prop where
  magic : data.val.take 4 = [65#u8, 83#u8, 56#u8, 73#u8]
  rent : env.rent = .ok (.Ok x.rent)
  top : ∃ h, env.stackHeight = .ok h ∧ solana_instruction.TRANSACTION_LEVEL_STACK_HEIGHT = .ok h
  clear : solana_program.program.set_return_data (Array.to_slice (Std.Array.empty Std.U8)) = .ok ()

variable (ho : Outer (x := x) (data := data) env)
include ho

theorem len : ¬ data.len < 4#usize := by
  have hm := congrArg List.length ho.magic
  simp only [List.length_take, List.length_cons, List.length_nil] at hm
  change ¬ data.val.length < 4
  omega

theorem cut :
    core.slice.index.Slice.index (core.slice.index.SliceIndexRangeToUsizeSlice Std.U8)
      data { «end» := 4#usize } = .ok initTag.to_slice := by
  simp only [core.slice.index.Slice.index]
  unfold core.slice.index.SliceIndexRangeToUsizeSlice.index
  dsimp only
  split
  · apply congrArg ok
    apply Slice.ext
    simpa [initTag, Slice.val, Slice.from, List.slice, Data.ListN.ListN.from_to_inverse,
      Array.to_slice, Array.make_val] using ho.magic
  · have hl := len env ho
    change ¬ data.val.length < 4 at hl
    exact False.elim (by rename_i hn; exact hn (show 4 ≤ data.val.length by omega))

include p

theorem dispatch :
    dispatchTraceAt7S sp env n.pool x.accounts data [] = .ok (.Ok (.Ok ()), z.log.map liftEntry30) := by
  have hi : initializeTrace32 solana n.pool x.accounts data x.rent () [] =
      .ok ((.Ok (), ()), z.log.map liftEntry30) := by
    simp only [initializeTrace32, liftTrace30, (z.forward p).1, bind_ok, List.nil_append]
    rfl
  have he : core.array.Array.index (core.ops.index.IndexSlice
      (core.slice.index.SliceIndexRangeFullSlice Std.U8)) initTag () = .ok initTag.to_slice := rfl
  unfold initTag at he
  have hc := cut env ho
  unfold initTag at hc
  simp only [dispatchTraceAt7S, hc, he, step, byte_slice_eq3, decide_true, ↓reduceIte,
    ho.rent, core.result.Result.Insts.CoreOpsTry.branch]
  rw [run_step _ _ _ _ _ hi]
  apply finish_step

theorem process :
    processTraceAt7S sp env n.pool x.accounts data [] = .ok (.Ok (), z.log.map liftEntry30) := by
  obtain ⟨h, hh, htop⟩ := ho.top
  have ht : processor.require_transaction_level_invocation_v1 h = .ok (.Ok ()) := by
    simp [processor.require_transaction_level_invocation_v1, htop, bind_ok]
  simp only [processTraceAt7S, lift, step, ho.clear, hh, ht, core.result.Result.Insts.CoreOpsTry.branch,
    len env ho, ↓reduceIte]
  rw [run_step _ _ _ _ _ (z.dispatch p sp env ho)]
  apply finish_step

theorem endpoint (lp : TransferLamportsPostState)
    (hs : x.root.RootSuccess)
    (hf : RuntimeFaithfulPool33S sp env n.pool x.accounts data idInvokePost n.batch.signed
      idInvokePost concreteWritePost lp x.root) :
    x.root.post = z.post := by
  have h := hf hs _ (z.process p sp env ho)
  unfold Endpoint32 at h
  rw [fold32_map_liftEntry30] at h
  exact h

include z in
theorem entrypoint : processAt7V sp.host env n.pool x.accounts data = .ok (.Ok ()) := by
  have h := processTraceAt7_simulationS (sp := sp) env n.pool x.accounts data []
  unfold Projects at h
  rw [z.process p sp env ho, bind_ok] at h
  exact h.symm

theorem actual (lp : TransferLamportsPostState)
    (hs : x.root.RootSuccess)
    (hf : RuntimeFaithfulPool33S sp env n.pool x.accounts data idInvokePost n.batch.signed
      idInvokePost concreteWritePost lp x.root) :
    (∀ j ∈ z.images, j.Complete (n.batch.run x.root.pre n.jobs) x.root.post) ∧
    (x.root.post n.payer).copied_lamports.val + cost n.jobs = n.budget.val ∧
    (∀ k, k ≠ n.payer → k ∉ n.jobs.map Fixture.key → x.root.post k = x.root.pre k) := by
  rw [z.endpoint p sp env ho lp hs hf]
  exact z.computed

#print axioms entrypoint
#print axioms actual
end Nine.Input.Outputs
end AspisE2E.PortH.L5.Sat
