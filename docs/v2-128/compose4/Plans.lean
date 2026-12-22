import compose4.PoolData

noncomputable section
open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 550000
set_option maxRecDepth 4096

namespace V2.Compose.Step3
open Pool
open Aeneas Aeneas.Std AspisV2Pool AspisV2Pool.pair_forest_w24
open V2.Funds2.RuntimeRows24 V2.Funds5 V2.Funds5P V2.Funds10 V2.Funds10.Sample
open solana_instruction.account_meta alloc.vec

-- Specialisation of CheckedGeometry.vec_push_ok to one byte.
private theorem push (v : Vec U8) (x : U8) (h : v.val.length < U32.max) :
    ∃ w, Vec.push v x = Result.ok w ∧ w.val = v.val ++ [x] := by
  have fits : v.val.length < U32.max ∨ v.val.length < Usize.max := Or.inl h
  unfold Vec.push
  simp [fits]

private theorem extend (v : Vec U8) (a : Array U8 8#usize) (one : v.val.length = 1) :
    ∃ w, Vec.extend_from_slice core.clone.CloneU8 v a.to_slice = .ok w ∧
      w.val = v.val ++ a.val := by
  have fits : v.length + a.to_slice.length ≤ Usize.max := by
    change v.val.length + a.to_slice.val.length ≤ _
    rw [one,Array.val_to_slice,a.property]
    scalar_tac
  have copy (l : List U8) : List.clone core.clone.CloneU8.clone l = Result.ok ⟨l,rfl⟩ := by
    unfold List.clone
    rw [show core.clone.CloneU8.clone = fun x => Result.ok x from rfl]
    induction l with
    | nil => rfl
    | cons a l ih => simp [List.mapM_with_length,ih,pure]
  unfold Vec.extend_from_slice
  rw [dite_eq_left fits,copy]
  simp [Bind.bind]

def spl (k : Keys) (dest : PK) (n vb va db da : U64) : vault.LegacyWithdrawalTransferPlanV1 :=
  let metas : Array AccountMeta 4#usize :=
    Array.make 4#usize [⟨k.vault,false,true⟩,⟨k.mint,false,false⟩,
      ⟨dest,false,true⟩,⟨k.authority,true,false⟩]
  let data := Array.make 10#usize ([12#u8] ++ (core.num.U64.to_le_bytes n).val ++ [6#u8])
  ⟨⟨k.token,alloc.slice.Slice.into_vec metas.to_slice,alloc.slice.Slice.into_vec data.to_slice⟩,
    k.mint,k.vault,dest,k.authority,n,vb,va,db,da,6#u8,254#u8⟩

/-- Only the four external constructors at vault.rs and the SPL
program ID for this instruction. No transfer call occurs here. -/
def metadata (k : Keys) (dst : PK) : Prop :=
  AccountMeta.new k.vault false = .ok ⟨k.vault,false,true⟩ ∧
  AccountMeta.new_readonly k.mint false = .ok ⟨k.mint,false,false⟩ ∧
  AccountMeta.new dst false = .ok ⟨dst,false,true⟩ ∧
  AccountMeta.new_readonly k.authority true = .ok ⟨k.authority,true,false⟩ ∧
  vault.LEGACY_SPL_TOKEN_PROGRAM_ID = .ok k.token

theorem checked {k dest} (hm : metadata k dest) (amount : U32) (n vb va db da : U64)
    (scale : U64.checked_mul (core.convert.num.FromU64U32.from amount) 1000#u64 = some n)
    (debit : U64.checked_sub vb n = some va) (credit : U64.checked_add db n = some da) :
    vault.withdrawal_plan_from_checked_values_v1 k.mint k.vault dest k.authority amount vb db
      6#u8 254#u8 = .ok (.Ok (spl k dest n vb va db da)) := by
  obtain ⟨v,hv,ev⟩ := push (Vec.with_capacity U8 10#usize) 12#u8
    (by change 0 < U32.max; scalar_tac)
  have one : v.val = [12#u8] := ev
  obtain ⟨w,hw,ew⟩ := extend v (core.num.U64.to_le_bytes n) (by rw [one]; rfl)
  obtain ⟨u,hu,eu⟩ := push w 6#u8
    (by rw [ew,one,List.length_append,Array.property]; simp; scalar_tac)
  have val : vault.value_to_base_units_v1 amount 6#u8 = .ok (.Ok n) := by
    unfold vault.value_to_base_units_v1
    simp only [show vault.value_unit_from_decimals 6#u8 = .ok (.Ok 1000#u64) from rfl,
      bind_ok,try_branch_ok,lift,scale]
  obtain ⟨vm,mm,dm,am,tk⟩ := hm
  unfold vault.withdrawal_plan_from_checked_values_v1 vault.SPL_TOKEN_TRANSFER_CHECKED_DISCRIMINANT
  simp only [val,bind_ok,try_branch_ok,lift,debit,credit,hv,hw,hu,vm,mm,dm,am,tk]
  have eq : u = alloc.slice.Slice.into_vec
      (Array.make 10#usize ([12#u8] ++ (core.num.U64.to_le_bytes n).val ++ [6#u8])).to_slice := by
    apply Vec.ext
    rw [eu,ew,one]
    simp only [alloc.slice.Slice.into_vec,Vec.val,Array.to_slice,Slice.from_val,Array.make_val]
  rw [eq]
  rfl

def firstPlan (k : Keys) :=
  spl k k.recipient 250000#u64 970000#u64 720000#u64 23000#u64 273000#u64
def secondPlan (k : Keys) :=
  spl k k.payout 37000#u64 720000#u64 683000#u64 54000#u64 91000#u64

theorem plans {k} (a : metadata k k.recipient) (b : metadata k k.payout) :
    vault.withdrawal_plan_from_checked_values_v1 k.mint k.vault k.recipient k.authority
      250#u32 970000#u64 23000#u64 6#u8 254#u8 = .ok (.Ok (firstPlan k)) ∧
    vault.withdrawal_plan_from_checked_values_v1 k.mint k.vault k.payout k.authority
      37#u32 720000#u64 54000#u64 6#u8 254#u8 = .ok (.Ok (secondPlan k)) ∧
    (withdrawal k).withdrawal = some (.Spl (firstPlan k)) ∧
    (withdrawal k).fee = some (.Spl (secondPlan k)) ∧ tokens midVault = 720000 := by
  exact ⟨checked a _ _ _ _ _ _ rfl rfl rfl,checked b _ _ _ _ _ _ rfl rfl rfl,rfl,rfl,rfl⟩

#print axioms checked
#print axioms plans
end V2.Compose.Step3
