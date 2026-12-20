import E2EPortHL5SatJoined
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
open AspisRefine.PoolHash3 AspisRefine.BorrowFix12 AspisRefine.PoolHash2 AspisRefine.PoolHash1
open AspisSequenceInvariants.NativeBounds32
open AspisE2E.LeafProvenance AspisE2E.LeafTreeCore
open AspisE2E.PortH AspisE2E.OracleRow AspisRefine.Pool.InvocationEnv7.PortS AspisX2.PortS
namespace Nine.Input
variable {n : Nine} {x : Input n} {data : Slice U8} (y : x.Images data)

theorem Images.imageAt (i : Fin 8) :
    ∃ im, Slice.index_usize y.lanes.deref (laneId i) = .ok im := by
  obtain ⟨im, _, hi, _⟩ := genesis_lane_images_extract _ _ _ y.buildLanes i
  exact ⟨im, hi⟩

def Images.image (i : Fin 8) := Classical.choose (y.imageAt i)

include y in
theorem Images.magic : data.val.take 4 = [65#u8, 83#u8, 56#u8, 73#u8] := by
  have hd := y.decode
  unfold pair_forest.decode_forest_initialization_box_v1 at hd
  obtain ⟨r,hr,hd⟩ := AspisRefine.Pool.bind_ok_inv _ _ _ hd
  cases r with
  | Err e =>
    simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_ok,
      core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual] at hd
    obtain ⟨_,_,hd⟩ := AspisRefine.Pool.bind_ok_inv _ _ _ hd
    cases Result.ok_injective hd
  | Ok init =>
    unfold pair_forest.decode_pair_forest_initialize_instruction_v1 at hr
    dsimp only at hr
    split at hr
    · cases Result.ok_injective hr
    obtain ⟨s,hs,hr⟩ := AspisRefine.Pool.bind_ok_inv _ _ _ hr
    obtain ⟨s1,hs1,hr⟩ := AspisRefine.Pool.bind_ok_inv _ _ _ hr
    obtain ⟨b,hb,hr⟩ := AspisRefine.Pool.bind_ok_inv _ _ _ hr
    cases b with
    | true => cases Result.ok_injective hr
    | false =>
      have h : s.val = data.val.take 4 := by
        simp only [core.slice.index.Slice.index] at hs
        unfold core.slice.index.SliceIndexRangeToUsizeSlice.index at hs
        dsimp only at hs
        split at hs
        · rw [← Result.ok_injective hs]
          simp [Slice.val, Slice.from, List.slice, Data.ListN.ListN.from_to_inverse]
        · exact False.elim (fail_not_ok hs)
      rw [← h]
      simp only [core.cmp.PartialEq.ne.trait_default, core.cmp.PartialEq.ne.default, byte_slice_eq3, bind_tc_eq, bind_ok] at hb
      have he : s = s1 := by simpa using (Result.ok_injective hb)
      simp only [core.array.Array.index, core.ops.index.IndexSlice, core.slice.index.Slice.index,
        core.slice.index.SliceIndexRangeFullSlice] at hs1
      rw [he, ← Result.ok_injective hs1]
      unfold pair_forest.POOL_V1_PAIR_FOREST_INITIALIZE_INSTRUCTION_MAGIC
      simp [Array.to_slice, Slice.val, Slice.from, Data.ListN.ListN.from_to_inverse, Array.make_val]

theorem run (p : x.Addresses) (r : x.Exempt)
    (wm : account_write.write_account_data_v1 x.ma 0#usize 384#usize y.master.to_slice = .ok (.Ok ()))
    (wl : ∀ i, account_write.write_account_data_v1 (x.la i) 0#usize 768#usize
      (y.image i).to_slice = .ok (.Ok ()))
    (sp : TerminalSpec) (env : InvocationSyscalls7)
    (rent : env.rent = .ok (.Ok x.rent))
    (top : ∃ h, env.stackHeight = .ok h ∧ solana_instruction.TRANSACTION_LEVEL_STACK_HEIGHT = .ok h)
    (clear : solana_program.program.set_return_data (Array.to_slice (Std.Array.empty Std.U8)) = .ok ())
    (u v : InvocationPostState) (sg : SignedInvocationPostState) (w : WriteDataPostState)
    (lp : TransferLamportsPostState) (hw : AspisContracts.AccountWriteBoundary.poolWriteData w)
    (hs : x.root.RootSuccess)
    (hf : RuntimeFaithfulPool33S sp env n.pool x.accounts data u sg v w lp x.root)
    (ha : n.batch.Agrees sg x.root.pre n.jobs) :
    processAt7V sp.host env n.pool x.accounts data = .ok (.Ok ()) ∧
    (x.root.post x.ma.key).copied_data.deref.val = y.master.to_slice.val ∧
    (∀ i, (x.root.post (x.la i).key).copied_data.deref.val = (y.image i).to_slice.val) ∧
    (x.root.post n.payer).copied_lamports.val + cost n.jobs = n.budget.val ∧
    (∀ k, k ≠ n.payer → k ∉ n.jobs.map Fixture.key → x.root.post k = x.root.pre k) := by
  have ho : Outputs.Outer (x := x) (data := data) env := ⟨y.magic, rent, top, clear⟩
  let z := x.outputs y p r y.image (fun i => Classical.choose_spec (y.imageAt i)) wm wl
  have he := z.joined hw u v sg p sp env ho lp hs hf ha
  rw [he]
  refine ⟨z.entrypoint p sp env ho, (z.computed.1 z.master (List.mem_cons_self ..)).2.2,
    ?_, z.computed.2⟩
  intro i
  have hi : z.lane i ∈ z.images := by fin_cases i <;> simp [Outputs.images]
  exact (z.computed.1 _ hi).2.2

#print axioms run
end Nine.Input
end AspisE2E.PortH.L5.Sat
