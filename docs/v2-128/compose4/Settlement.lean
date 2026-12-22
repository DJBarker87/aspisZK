import compose4.Handler

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 600000
set_option maxRecDepth 4096
namespace V2.Compose.Step3
open Aeneas Aeneas.Std AspisV2Pool AspisV2Pool.pair_forest_w24
open V2.Funds2.RuntimeRows24 V2.Funds5 V2.Funds5P V2.Funds10 V2.Funds10.Sample
open V2.Funds2.MarkerUniqueness24 V2.Funds3.WholeDispatch24 V2.Funds5P.InitState

def atFee (a : Slice AI) (i : Usize) (v : AI) :=
  Slice.index_usize a i = .ok v ∧ ∃ back,
    solana_account_info.AccountInfo.Insts.CoreCloneClone.clone v = .ok (v,back)

/-- The fee uses the same mint, vault, authority and token program as
the withdrawal. Only the destination changes. -/
def Parts (a : Slice AI) (i : Usize) (first second : Slice AI) :=
  five a i = .ok first ∧
  ∃ mint vault payout auth token,
    atFee a i mint ∧ atFee a (Usize.wrapping_add i 1#usize) vault ∧
    atFee a (Usize.wrapping_add (Usize.wrapping_add i 4#usize) 1#usize) payout ∧
    atFee a (Usize.wrapping_add (Usize.wrapping_add i 2#usize) 1#usize) auth ∧
    atFee a (Usize.wrapping_add (Usize.wrapping_add i 3#usize) 1#usize) token ∧
    (Array.make 5#usize [mint,vault,payout,auth,token]).to_slice = second

theorem settlement {a i m k f g mid t}
    (parts : Parts a i f g)
    (first : Transfer m f (firstPlan k) mid) (second : Transfer m g (secondPlan k) t) :
    settle_custody_w24 a m i true (withdrawal k).withdrawal (withdrawal k).fee = .ok (.Ok ()) := by
  obtain ⟨part,mi,v,d,h,tk,⟨h0,_,c0⟩,⟨h1,_,c1⟩,⟨h2,_,c2⟩,⟨h3,_,c3⟩,⟨h4,_,c4⟩,rfl⟩ := parts
  change settle_custody_w24 a m i true (some (.Spl (firstPlan k))) (some (.Spl (secondPlan k))) = _
  unfold five at part
  unfold settle_custody_w24
  simp only [lift,bind_ok,part,first.settle,try_branch_ok,fee_account_indices_w24]
  nextCall (array_index_usize_eq _ 0#usize i rfl)
  nextCall h0
  nextCall c0
  nextCall (array_index_usize_eq _ 1#usize (Usize.wrapping_add i 1#usize) rfl)
  nextCall h1
  nextCall c1
  nextCall (array_index_usize_eq _ 2#usize
    (Usize.wrapping_add (Usize.wrapping_add i 4#usize) 1#usize) rfl)
  nextCall h2
  nextCall c2
  nextCall (array_index_usize_eq _ 3#usize
    (Usize.wrapping_add (Usize.wrapping_add i 2#usize) 1#usize) rfl)
  nextCall h3
  nextCall c3
  nextCall (array_index_usize_eq _ 4#usize
    (Usize.wrapping_add (Usize.wrapping_add i 3#usize) 1#usize) rfl)
  nextCall h4
  nextCall c4
  nextCall second.settle
  nextCall (try_branch_ok _)
  rfl

#print axioms settlement
end V2.Compose.Step3
