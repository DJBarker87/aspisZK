import ClientB3
noncomputable section
namespace V2.ClientProof.Construction.Request
open Aeneas Aeneas.Std AspisV2Client aspis_statement.pool_v1.f5w24_trace
open aspis_statement.pool_v1.f5w24_types aspis_statement.poseidon24
open V2.ClientProof.Interval (returned)
open V2.ClientProof.Matrix V2.Funds.BoundedCollision
open Perm (DigestCanonical digest24OfArray)
set_option autoImplicit false
set_option maxRecDepth 4096
set_option maxHeartbeats 400000

def candidate (s : Snapshot) (l r : Words) (b : Bool) := do
  let d ← pair_leaf_compress_24 l r b
  (tree s).append_one d

def state (t : IncrementalMerkleTree24) : PairVerifiedAfterstate24 :=
  ⟨t.next_leaf_index,t.root,t.frontier⟩

def calculated (s : Snapshot) (l r : Words) (b : Bool) (after : PairVerifiedAfterstate24) :=
  ∃ next i, candidate s l r b = .ok (.Ok (next,i)) ∧ after = state next

theorem afterAppend (s : Snapshot) (l r : Words) (b : Bool) (d : Words) (u v : CTrace)
    (a : PairVerifiedAfterstate24)
    (pair : pair_leaf_compress_24 l r b = .ok d)
    (run : build_late_append_24 u s d = .ok (.Ok a,v)) : calculated s l r b a := by
  unfold build_late_append_24 at run
  split at run
  · simp at run
  obtain ⟨ok,_,run⟩ := returned run
  cases ok with
  | Err => simp [core.result.Result.Insts.CoreOpsTry.branch,
      core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual] at run
  | Ok =>
    simp only [core.result.Result.Insts.CoreOpsTry.branch,bind_ok] at run
    obtain ⟨result,app,run⟩ := returned run
    cases result with
    | Err => simp [core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual] at run
    | Ok z =>
      obtain ⟨next,i⟩ := z
      simp only [bind_ok] at run
      obtain ⟨⟨_,_⟩,_,run⟩ := returned run
      obtain ⟨eq,_,run⟩ := returned run
      cases eq
      · refine ⟨next,i,?_,?_⟩
        · rw [candidate,pair,bind_tc_ok]; exact app
        exact (core.result.Result.Ok.inj (congrArg Prod.fst (Result.ok_injective run))).symm
      simp at run

theorem computed (x : Input) (y z f : U32) (s : Snapshot) (t : CTrace)
    (l r : Words) (b : Bool) (g : Good t) (cl : DigestCanonical l) (cr : DigestCanonical r)
    (amt : Amounts x.value y z f) (bit : x.pair_leaf.second_occupied.val < P24) (hs : Live s) :
    ∃ pair v w u after out,
      write_pair_leaf_24 t 33#usize l r b = .ok (pair,v) ∧
      write_value_aux_24 v (Array.make 3#usize [x.value,y,z]) = .ok w ∧
      write_input_occupancy_24 w x.pair_leaf.second_occupied x.selected_second = .ok u ∧
      build_late_append_24 u s pair = .ok (.Ok after,out) ∧ calculated s l r b after := by
  obtain ⟨p,v,w,u,a,out,hw,hv,ho,ha,_⟩ := finishPayment x y z f s t l r b g cl cr amt bit hs
  obtain ⟨d,_,hd,_,cd,ed⟩ := leaf t 33#usize l r b g (by decide)
    (cleanOfCanonical _ cl) (cleanOfCanonical _ cr)
  have dp : d = p := congrArg Prod.fst (Result.ok_injective (hd.symm.trans hw))
  obtain ⟨q,hq,cq,eq⟩ := Path.pairHash l r b
  rw [← sameWords cd cq (ed.trans eq.symm),dp] at hq
  exact ⟨p,v,w,u,a,out,hw,hv,ho,ha,afterAppend _ _ _ _ _ _ _ _ hq ha⟩

#print axioms afterAppend
#print axioms computed
end V2.ClientProof.Construction.Request
