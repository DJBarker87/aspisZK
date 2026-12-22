import compose5.Adapter
import compose5.Concrete
noncomputable section
open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 1500000
set_option maxRecDepth 4096
namespace V2.Compose.Step3.Capture
open Aeneas Aeneas.Std AspisV2Pool AspisV2Pool.pair_forest_w24
open V2.Funds2.RuntimeRows24 V2.Funds5 V2.Funds5P V2.Funds10 V2.Funds10.Sample V2.Compose.Step3.Pool

open AspisV2Pool.aspis_statement.pool_v1.f5w24_types
open AspisV2Pool.aspis_statement.pool_v1.pair_forest_accounts
open V2.Refine.Iff.Fixture

def seqs := Array.make 8#usize [1#u64,1#u64,2#u64,1#u64,1#u64,1#u64,1#u64,1#u64]
def master : PoolV1PairForestMasterV1 :=
  ⟨254#u8,⟨pk_master,pk_mint,pk_token,77#u32,domain⟩,
   ⟨3#u8,owner 7,Array.repeat 32#usize 0#u8,Array.repeat 32#usize 7#u8⟩,
   255#u8,true,2#u64,seqs⟩
def payment : WithdrawalPublic24 :=
  match fixturePub.payment with
  | .Withdrawal w => ⟨pk_master,domain,1#u64,w.anchor_root,nf,77#u32,250#u32,
      pk_dest,w.change_commitment,37#u32,pk_payout,w.delivery_digest⟩
  | .PrivateTransfer _ => ⟨pk_master,domain,1#u64,nf,nf,77#u32,250#u32,
      pk_dest,nf,37#u32,pk_payout,domain⟩
def terminal : PairForestTerminalRequest24 :=
  ⟨profile,release,program,3#u8,1#u64,.Withdrawal payment⟩
def checkpoint : PairForestCheckpoint24 :=
  ⟨pk_master,domain,1#u64,payment.anchor_root,seqs,254#u8⟩
def lane : PairForestLaneState24 :=
  let live := fixturePub.transition.live_snapshot
  ⟨pk_master,3#u8,255#u8,⟨1#u64,live.current_root,live.frontier⟩⟩
def answer : PairForestTerminalResult24 :=
  ⟨binding,⟨2#u64,Pool.next_root,fixturePub.transition.candidate_afterstate.next_frontier⟩⟩
def updated : PairForestLaneState24 :=
  ⟨pk_master,3#u8,255#u8,⟨2#u64,Pool.next_root,answer.afterstate.next_frontier⟩⟩

-- Array comparison lemmas adapted from refine/iff/NonVacuity.lean.
private theorem all_eq_u8 (xs ys : List U8) (h : xs.length = ys.length) :
    (List.zip xs ys).allM (fun p => do
      let b ← core.cmp.PartialEqU8.ne p.1 p.2
      Result.ok (decide (¬ b = true))) = Result.ok (decide (xs = ys)) := by
  have hfn : (fun p : U8 × U8 => do
      let b ← core.cmp.PartialEqU8.ne p.1 p.2
      Result.ok (decide (¬ b = true))) = (fun p => Result.ok (decide (p.1 = p.2))) := by
    funext p
    have hne : core.cmp.PartialEqU8.ne p.1 p.2 = Result.ok (decide (p.1 ≠ p.2)) := by
      simp [liftFun2, core.cmp.impls.PartialEqU8.ne]
    rw [hne, bind_ok]
    by_cases h1 : p.1 = p.2 <;> simp [h1]
  rw [hfn]
  induction xs generalizing ys with
  | nil =>
    cases ys with
    | nil => simp [Pure.pure]
    | cons _ _ => simp at h
  | cons a xs ih =>
    cases ys with
    | nil => simp at h
    | cons b ys =>
      simp only [List.length_cons, Nat.add_right_cancel_iff] at h
      simp only [List.zip_cons_cons, List.allM_cons]
      by_cases hab : a = b
      · subst hab; simp [ih ys h]
      · simp [hab, Pure.pure]

theorem partialEqArray_u8_eq (a b : Array U8 32#usize) :
    core.array.equality.PartialEqArray.eq core.cmp.PartialEqU8 a b =
      Result.ok (decide (a.val = b.val)) := by
  unfold core.array.equality.PartialEqArray.eq
  have hlen : a.length = b.length := by change a.val.length = b.val.length; rw [a.property, b.property]
  rw [ite_eq_left hlen]
  exact all_eq_u8 a.val b.val (by rw [a.property, b.property])

private theorem partialEqArray_u8_ne_zero (a : Array U8 32#usize) (i : ℕ) (hi : i < 32)
    (hne : a.val[i]? ≠ some 0#u8) :
    core.array.equality.PartialEqArray.eq core.cmp.PartialEqU8 a (Array.repeat 32#usize 0#u8) =
      Result.ok false := by
  rw [partialEqArray_u8_eq]
  congr 1
  simp only [decide_eq_false_iff_not]
  intro heq
  apply hne
  have := congrArg (fun l : List U8 => l[i]?) heq
  simp only [Array.repeat_val, List.getElem?_replicate, show i < (32#usize).val from hi, ↓reduceIte] at this
  exact this

private theorem partialEqArray_refl_ne {T : Type} {n : Usize}
    (inst : core.cmp.PartialEq T T)
    (hrefl : ∀ x : T, inst.ne x x = Result.ok false) (a : Array T n) :
    core.array.equality.PartialEqArray.ne inst a a = Result.ok false := by
  unfold core.array.equality.PartialEqArray.ne
  have heq : core.array.equality.PartialEqArray.eq inst a a = Result.ok true := by
    unfold core.array.equality.PartialEqArray.eq
    rw [ite_eq_left rfl]
    have hzip : ∀ xs : List T,
        (List.zip xs xs).allM (fun p => do
          let b ← inst.ne p.1 p.2
          Result.ok (!b)) = Result.ok true := by
      intro xs; induction xs with
      | nil => simp [Pure.pure]
      | cons x xs ih => simp [List.zip_cons_cons, List.allM_cons, hrefl x, ih, Bind.bind]
    exact hzip a.val
  rw [heq]; simp [Bind.bind]


theorem spl (s : PoolPubkeyBytesRow) : vault.is_native_sol_identity_v1 master.identity = .ok false := by
  unfold vault.is_native_sol_identity_v1 vault.NATIVE_SOL_ASSET_MINT
  rw [mk s,bind_ok,view s,bind_ok,partialEqArray_u8_eq,bind_ok,ite_eq_right (by decide)]

theorem identity (s : PoolPubkeyBytesRow) :
    check_inputs_identity_w24 (keyAt s 0) (keyAt s 1) master checkpoint lane terminal 3#u8 =
      .ok (.Ok ()) := by
  have z := partialEqArray_u8_ne_zero pk_dest 0 (by decide) (by decide)
  have z1 := partialEqArray_u8_ne_zero (address 1) 0 (by decide) (by decide)
  have f (x : aspis_core.field.M31) :
      aspis_core.field.M31.Insts.CoreCmpPartialEqM31.ne x x = .ok false := by
    change core.cmp.PartialEq.ne.default _ x x = _
    simp [core.cmp.PartialEq.ne.default,aspis_core.field.M31.Insts.CoreCmpPartialEqM31.eq,Bind.bind]
  have g := partialEqArray_refl_ne aspis_core.field.M31.Insts.CoreCmpPartialEqM31 f payment.anchor_root
  have asset : core.cmp.PartialEq.ne.trait_default aspis_core.field.M31.Insts.CoreCmpPartialEqM31
      77#u32 77#u32 = .ok false := by
    exact f 77#u32
  have mask : (255#u8 &&& U8.wrapping_shl 1#u8 (core.convert.num.FromU32U8.from 3#u8)) ≠ 0#u8 := by decide
  have k : AspisV2Pool.solana_pubkey.Pubkey.to_bytes (keyAt s 0) = .ok pk_master := view s _
  unfold check_inputs_identity_w24
  simp only [terminal,PaymentPublic24.pool,PaymentPublic24.deployment_domain,PaymentPublic24.anchor_sequence,
    PaymentPublic24.anchor_root,PaymentPublic24.asset_id,show payment.pool = pk_master from rfl,
    show payment.deployment_domain = domain from rfl,show payment.anchor_sequence = 1#u64 from rfl,
    show payment.asset_id = 77#u32 from rfl,show payment.destination_token_account = pk_dest from rfl,
    master,checkpoint,lane,k,show AspisV2Pool.solana_pubkey.Pubkey.to_bytes (keyAt s 1) = _ from view s (address 1),
    z,z1,equal32,asset,g,bind_ok,bne_self_eq_false,Bool.false_eq_true,↓reduceIte,lift,mask]

#print axioms identity
end V2.Compose.Step3.Capture
