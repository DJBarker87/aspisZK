import compose5.Forward
noncomputable section
open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 1500000
set_option maxRecDepth 4096
namespace V2.Compose.Step3.Capture
open Aeneas Aeneas.Std AspisV2Pool AspisV2Pool.pair_forest_w24
open V2.Funds2.RuntimeRows24 V2.Funds5 V2.Funds5P V2.Funds10 V2.Funds10.Sample Pool

open V2.Compose.Step3.Linked.Withdrawal
open V2.Funds2.MarkerUniqueness24
variable {cb : PoolCellBytes24} {cl : PoolCellLamports24}
  (s : PoolPubkeyBytesRow) (h : Handles cb cl)
local notation "a" => info s h


/-- These are witness conditions for this particular call only. The four
writes still include the internal account_write wrappers. -/
structure Operations : Prop where
  spl : SplWitness s h
  cpi : CpiWitness s h
  height : stackHeightLivenessRow
  clear : clearReturnDataLivenessRow
  verifier : AspisV2.set_return_data_v1 response.to_slice = .ok ()
  publish : AspisV2Pool.solana_program.program.set_return_data response.to_slice = .ok ()
  recipient : metadata (keys s) (keys s).recipient
  payout : metadata (keys s) (keys s).payout
  lane : readable (a 2)
  page : readable (a 3)
  lw : account_write.write_account_data_v1 (a 2) 0#usize 928#usize laneImage.to_slice = .ok (.Ok ())
  rw1 : account_write.write_account_data_v1 (a 3) 144#usize 184#usize newRoot.to_slice = .ok (.Ok ())
  rw2 : account_write.write_account_data_v1 (a 3) 56#usize 58#usize count.to_slice = .ok (.Ok ())
  mw : account_write.write_account_data_v1 (a 4) 0#usize 48#usize markerBytes = .ok (.Ok ())

theorem concrete {rb clk rent}
    (sdk : AdoptedV1SdkRows24 (pk s program) (keyAt s 6) cb rb cl)
    (clock : sysvarLivenessRow clk rent)
    (x : Checks (pk s program) (inputs s h) clk rent (keys s))
    (lay : x.layout = layout s) (len : x.len = some 48#usize)
    (run : adapter s h) (o : Operations s h) :
    ∃ t, processAtW24 (pk s program) ⟨(keys s).vault,false⟩ cb cl (initial s) t
      (.spend (withdrawal (keys s))) ∧ AcceptedW24 (pk s program) (withdrawal (keys s)) ∧
      cash ⟨(keys s).vault,false⟩ (initial s) = 970000 ∧
      cash ⟨(keys s).vault,false⟩ (physical s (middle s)) = 720000 ∧
      cash ⟨(keys s).vault,false⟩ t = 683000 ∧
      (t (keyAt s 2)).copied_data.val = laneImage.val ∧
      (t (keyAt s 3)).copied_data.val =
        spliceBytes (spliceBytes (contents 3).val 144 newRoot.val) 56 count.val ∧
      (t (keyAt s 4)).copied_data.val = markerImage24Bytes serialBytes := by
  have tag := tagged s h o.cpi
  have fwd := dispatchLink s h run o.verifier
  have pp := parts s h o.spl.copies
  rw [← lay] at tag fwd
  have mm := Result.ok_injective (x.masterAt.symm.trans (position s h 0 _ rfl))
  have marker := x.markerAt
  rw [lay] at marker
  have mk4 := Result.ok_injective (marker.symm.trans (position s h 4 _ rfl))
  have tr := transfers s h sdk.pubkeyEq o.spl
  rw [← mm] at tr
  have start : x.layout.token_start = 11#usize := by rw [lay]; rfl
  rw [← start] at pp
  have l := lengthAt s h sdk.borrowCarried 2 o.lane
  have p := lengthAt s h sdk.borrowCarried 3 o.page
  have size {n : Usize} (b : Array U8 n) : b.to_slice.len = n := by
    apply UScalar.val_eq_imp
    rw [Slice.len_val]
    change b.to_slice.val.length = _
    rw [Array.val_to_slice,Array.property]
  rw [show contents 2 = data2.to_slice from rfl,size] at l
  rw [show contents 3 = data3.to_slice from rfl,size] at p
  have keep : physical s (prepared s) (keys s).vault = initial s (keys s).vault :=
    (onSlot s (prepared s) 12).trans (lookup s 12).symm
  obtain ⟨atom,left,right⟩ := frames s
  have lane : physical s (paidOut s) (a 2).key = copyAt s 2 := onSlot s (paidOut s) 2
  have page : physical s (paidOut s) (a 3).key = copyAt s 3 := onSlot s (paidOut s) 3
  have mark : physical s (paidOut s) (a 4).key = prepared s 4 := onSlot s (paidOut s) 4
  have ls : (physical s (paidOut s) (a 2).key).copied_data.val.length = 928 := by
    rw [lane]; change data2.to_slice.val.length = _; rw [Array.val_to_slice,Array.property]; rfl
  have ps : (physical s (paidOut s) (a 3).key).copied_data.val.length = 5184 := by
    rw [page]; change data3.to_slice.val.length = _; rw [Array.val_to_slice,Array.property]; rfl
  have neq (i j : Slot) (ne : i ≠ j) := (injective s).ne ne
  obtain ⟨t,_,_,hist,accepted,_,before,mid,after,_,ltree,ptree,mtree⟩ :=
    step sdk o.height o.clear clock (matches_keys s) (entry s h) (vault_start s) x tag fwd
      o.publish atom keep o.recipient o.payout pp tr.1 tr.2 left right
      (position s h 2 _ rfl) (position s h 3 _ rfl) (header := pageHeader s)
      (by rw [lay]; rfl) rfl l p (by rw [len]; rfl) o.lw o.rw1 o.rw2
      (by rw [mk4]; exact o.mw) (neq 12 2 (by decide)) (neq 12 3 (by decide))
      (by rw [mk4]; exact neq 12 4 (by decide)) (neq 3 2 (by decide))
      (by rw [mk4]; exact neq 4 2 (by decide)) (by rw [mk4]; exact neq 4 3 (by decide))
      ls ps (by rw [mk4,mark]; rfl) (by rw [mk4,mark]; rfl)
  rw [mk4] at mtree
  rw [page] at ptree
  exact ⟨t,hist,accepted,before,mid,after,ltree,ptree,mtree⟩
#print axioms concrete
end V2.Compose.Step3.Capture
