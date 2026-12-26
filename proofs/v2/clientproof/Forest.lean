import Digest

namespace V2.ClientProof.Forest
open Aeneas Aeneas.Std AspisV2Client aspis_statement.pool_v1.f5w24_types
open f5w24_prover.client_wallet aspis_statement.poseidon24
open V2.Funds5P.InitState (array_index_usize_eq digest24_canonical_of_lt)
set_option autoImplicit false
set_option maxHeartbeats 500000
set_option maxRecDepth 4096

abbrev Lane := alloc.vec.Vec PairLeafWitness24
abbrev Tree := Array Lane 8#usize
def clean (d : Words) := ∀ j < 10, ∀ m, d.val[j]? = some m → m.val < 2147483647

theorem checked (d : Words) (ok : clean d) : digest24_canonical d = .ok true := by
  have eq : digest24_canonical d = AspisV2Pool.aspis_statement.poseidon24.digest24_canonical d := by
    with_unfolding_all rfl
  rw [eq]
  exact digest24_canonical_of_lt d ok

theorem decoded_clean (d : Raw) (a : Words) (h : dg24 d = .ok (.Ok a)) : clean a := by
  rcases digest d with ⟨good,b,same,hb⟩ | ⟨_,bad⟩
  · rw [h] at hb
    cases core.result.Result.Ok.inj (Result.ok_injective hb)
    intro j lt m e
    exact Option.some.inj ((same j lt).symm.trans e) ▸ good j lt
  · rw [h] at bad
    cases Result.ok_injective bad

def single (cm : Words) : PairLeafWitness24 :=
  ⟨cm,0#u32,Array.repeat 10#usize 0#u32,0#u32⟩
def double (cm change : Words) : PairLeafWitness24 := ⟨cm,1#u32,change,0#u32⟩

def index (l : U8) := core.convert.num.FromUsizeU8.from l

def add (tree : Tree) (l : U8) (leaf : PairLeafWitness24) :=
  fun after : Tree => ∃ v w : Lane, tree.val[(index l).val]? = some v ∧
    w.val = v.val ++ [leaf] ∧ after = Aeneas.Std.Array.set tree (index l) w

private theorem push (v : Lane) (leaf : PairLeafWitness24) (fits : v.val.length < Usize.max) :
    ∃ w : Lane, alloc.vec.Vec.push v leaf = .ok w ∧ w.val = v.val ++ [leaf] := by
  unfold alloc.vec.Vec.push
  simp [show v.val.length + 1 ≤ Usize.max from fits,alloc.vec.Vec.from_val]

def lane (w : U32) := UScalar.cast .U8 w &&& 7#u8
theorem routing (d : Words) (m : U32) (ok : clean d) (first : d.val[0]? = some m) :
    pair_forest_output_lane_24 d = .ok (.Ok (lane m)) := by
  simp only [pair_forest_output_lane_24,checked d ok,bind_ok,ite_true,
    array_index_usize_eq d 0#usize m first,lift,lane]

theorem transfer_append (tree : Tree) (asset : U32) (req : PairForestTerminalRequest24)
    (p : PrivateTransferPublic24) (pay : req.payment = .PrivateTransfer p)
    (m : U32) (nf : clean p.nullifier) (head : p.nullifier.val[0]? = some m)
    (route : req.output_lane = lane m)
    (first : clean p.recipient_commitment) (change : clean p.change_commitment)
    (v : Lane) (old : tree.val[(index (lane m)).val]? = some v) (fits : v.val.length < Usize.max) :
    ∃ after, forest24 tree asset (.Spend req) = .ok (.Ok (),after) ∧
      add tree (lane m) (double p.recipient_commitment p.change_commitment) after := by
  obtain ⟨w,hw,append⟩ := push v (double p.recipient_commitment p.change_commitment) fits
  refine ⟨Aeneas.Std.Array.set tree (index (lane m)) w,?_,v,w,old,append,rfl⟩
  simp only [forest24,pay,PairLeafWitness24.two_outputs,checked _ first,checked _ change,
    bind_ok,ite_true,core.result.Result.map_err,core.result.Result.Insts.CoreOpsTry.branch,
    PaymentPublic24.nullifier,routing _ _ nf head,route,bne_self_eq_false,Bool.false_eq_true,
    ite_false,lift,Array.index_mut_usize,array_index_usize_eq tree (core.convert.num.FromUsizeU8.from (lane m)) v old,bind_tc_ok,uncurry]
  unfold double at hw
  simp only [aspis_core.field.M31.ZERO,aspis_core.field.M31.ONE,hw,bind_ok,index]

#print axioms transfer_append

theorem withdrawal_append (tree : Tree) (asset : U32) (req : PairForestTerminalRequest24)
    (p : WithdrawalPublic24) (pay : req.payment = .Withdrawal p)
    (m : U32) (nf : clean p.nullifier) (head : p.nullifier.val[0]? = some m)
    (route : req.output_lane = lane m)
    (change : clean p.change_commitment)
    (v : Lane) (old : tree.val[(index (lane m)).val]? = some v) (fits : v.val.length < Usize.max) :
    ∃ after, forest24 tree asset (.Spend req) = .ok (.Ok (),after) ∧
      add tree (lane m) (single p.change_commitment) after := by
  obtain ⟨w,hw,append⟩ := push v (single p.change_commitment) fits
  refine ⟨Aeneas.Std.Array.set tree (index (lane m)) w,?_,v,w,old,append,rfl⟩
  simp only [forest24,pay,PairLeafWitness24.single_output,checked _ change,
    bind_ok,ite_true,core.result.Result.map_err,core.result.Result.Insts.CoreOpsTry.branch,
    PaymentPublic24.nullifier,routing _ _ nf head,route,bne_self_eq_false,Bool.false_eq_true,
    ite_false,lift,Array.index_mut_usize,array_index_usize_eq tree (core.convert.num.FromUsizeU8.from (lane m)) v old,bind_tc_ok,uncurry]
  unfold single at hw
  simp only [aspis_core.field.M31.ZERO,hw,bind_ok,index]

#print axioms withdrawal_append
#print axioms decoded_clean
#print axioms routing

theorem deposit_append (tree : Tree) (asset : U32) (l : U8) (owner : Words) (amount : U32)
    (v : Lane) (old : tree.val[(index l).val]? = some v) (fits : v.val.length < Usize.max)
    (pos : U64) (here : UScalar.cast .U64 (alloc.vec.Vec.len v) = pos)
    (valid : is_valid_deposit_position_24 l pos = .ok true)
    (salt cm : Words) (hs : derive_deposit_salt_24 l pos = .ok salt)
    (hc : note_commitment_24 owner amount asset salt = .ok cm) (ok : clean cm) :
    ∃ after, forest24 tree asset (.Deposit l pos owner amount) = .ok (.Ok (),after) ∧
      add tree l (single cm) after := by
  obtain ⟨w,hw,append⟩ := push v (single cm) fits
  refine ⟨Aeneas.Std.Array.set tree (index l) w,?_,v,w,old,append,rfl⟩
  unfold single at hw
  simp only [forest24,lift,bind_ok,array_index_usize_eq tree (core.convert.num.FromUsizeU8.from l) v old,
    here,bne_self_eq_false,Bool.false_eq_true,ite_false,valid,ite_true,hs,hc,
    PairLeafWitness24.single_output,checked _ ok,core.result.Result.map_err,
    core.result.Result.Insts.CoreOpsTry.branch,Array.index_mut_usize,bind_tc_ok,
    uncurry,aspis_core.field.M31.ZERO,hw]
  rfl

#print axioms deposit_append
end V2.ClientProof.Forest
