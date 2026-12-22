import compose4.Bridge
import compose4.Settlement
import compose4.FinalWrites

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 800000
set_option maxRecDepth 4096
namespace V2.Compose.Step3
open Aeneas Aeneas.Std AspisV2Pool AspisV2Pool.pair_forest_w24
open V2.Funds2.RuntimeRows24 V2.Funds2.MarkerUniqueness24
open V2.Funds5 V2.Funds5P V2.Funds10 V2.Funds10.Sample
open V2.Compose.Step3.Linked.Withdrawal Pool

/-- A reduction to specific subcalls, without assuming processAtW24,
success of the terminal handler or the universal terminal effect link.
The Checks and Transfer arguments include internal computations that
must still be proved to obtain an existence result. -/
theorem step {p sys cb rb cl a clk rent k s prep mid settled f g l pg header owner n}
    (sdk : AdoptedV1SdkRows24 p sys cb rb cl)
    (height : stackHeightLivenessRow) (clear : clearReturnDataLivenessRow)
    (clock : sysvarLivenessRow clk rent)
    (keys : Matches k) (entry : AccountsMatchState24 cb cl s a)
    (initial : s k.vault = ⟨owner,n,alloc.slice.Slice.into_vec before_vault.to_slice⟩)
    (x : Checks p a clk rent k)
    (tag : TaggedReturn a request.to_slice x.layout response.to_slice)
    (forward : DispatchLinkW24 a x.layout request.to_slice response.to_slice)
    (publish : AspisV2Pool.solana_program.program.set_return_data response.to_slice = .ok ())
    (atom : AtomPoolOwnerWriteRow24 p s prep) (same : prep k.vault = s k.vault)
    (recipient : metadata k k.recipient) (payout : metadata k k.payout)
    (parts : Parts a x.layout.token_start f g)
    (first : Transfer x.m f (firstPlan k) mid) (second : Transfer x.m g (secondPlan k) settled)
    (left : AtomPoolOwnerWriteRow24 p prep mid) (right : AtomPoolOwnerWriteRow24 p mid settled)
    (laneAt : Slice.index_usize a 2#usize = .ok l)
    (pageAt : Slice.index_usize a 3#usize = .ok pg)
    (mode : x.layout.page = .SamePage header)
    (two : header.filled = 2#u16)
    (laneLen : account_data_len_24 l = .ok (.Ok 928#usize))
    (pageLen : account_data_len_24 pg = .ok (.Ok 5184#usize))
    (markLen : created_or_account_data_len_24 x.len x.mark = .ok (.Ok 48#usize))
    (lw : account_write.write_account_data_v1 l 0#usize 928#usize laneImage.to_slice = .ok (.Ok ()))
    (rw1 : account_write.write_account_data_v1 pg 144#usize 184#usize newRoot.to_slice = .ok (.Ok ()))
    (rw2 : account_write.write_account_data_v1 pg 56#usize 58#usize count.to_slice = .ok (.Ok ()))
    (mw : account_write.write_account_data_v1 x.mark 0#usize 48#usize markerBytes = .ok (.Ok ()))
    (vl : k.vault ≠ l.key) (vp : k.vault ≠ pg.key) (vm : k.vault ≠ x.mark.key)
    (pl : pg.key ≠ l.key) (ml : x.mark.key ≠ l.key) (mp : x.mark.key ≠ pg.key)
    (ls : (settled l.key).copied_data.val.length = 928)
    (ps : (settled pg.key).copied_data.val.length = 5184)
    (ms : (settled x.mark.key).copied_data.val.length = 48)
    (mo : (settled x.mark.key).copied_owner = p) :
    ∃ t, Matches k ∧ processor.process_instruction p a instruction = .ok (.Ok ()) ∧
      processAtW24 p ⟨k.vault,false⟩ cb cl s t (.spend (withdrawal k)) ∧
      AcceptedW24 p (withdrawal k) ∧ (withdrawal k).ret.val.length = 888 ∧
      cash ⟨k.vault,false⟩ s = 970000 ∧ cash ⟨k.vault,false⟩ mid = 720000 ∧
      cash ⟨k.vault,false⟩ t = 683000 ∧ t k.vault = settled k.vault ∧
      (t l.key).copied_data.val = laneImage.val ∧
      (t pg.key).copied_data.val =
        spliceBytes (spliceBytes (settled pg.key).copied_data.val 144 newRoot.val) 56 count.val ∧
      (t x.mark.key).copied_data.val = markerImage24Bytes serialBytes := by
  have start : cash ⟨k.vault,false⟩ s = 970000 := by
    change balance (s k.vault) = _
    rw [initial,as_balance,observed_deltas.1]
  have pre : cash ⟨k.vault,false⟩ prep = 970000 := by
    change balance (prep k.vault) = _
    rw [same]
    exact start
  obtain ⟨wd,fee,inter,amount⟩ :=
    legs sdk.pubkeyEq sdk.accountClone recipient payout first second left right pre
  have pick : terminal_page_write_24 x.layout.page l.key x.lane.tree.root next_root 2#u64 =
      .ok (.Ok (3#usize,appendRoot,error.PoolV1ProgramError.InvalidAccountType)) := by
    rw [mode]
    exact select_append _ _ _ two root_encoding
  have calls := write_calls (layout := x.layout) laneAt pageAt x.markerAt pick
    laneLen pageLen markLen lw rw1 rw2 mw
  obtain ⟨t,writes,vaultEq,laneEq,pageEq,markerEq⟩ :=
    finish (v := ⟨k.vault,false⟩) laneAt pageAt x.markerAt pick vl vp vm pl ml mp ls ps ms mo
  have terminal := handler x sdk.pubkeyEq tag (settlement parts first second) calls publish
  have top := dispatch clock terminal
  have effects := link x tag forward atom same wd fee writes
  have run : processAtW24 p ⟨k.vault,false⟩ cb cl s t (.spend (withdrawal k)) := by
    refine withdrawal_step height clear instruction_prefix.1 instruction_prefix.2.1 top entry ?_
    intro r hr
    cases core.result.Result.Ok.inj (Result.ok_injective (clock.2.symm.trans hr))
    exact effects
  have accepted := ((processAtW24_sound sdk run).2.2 _ (List.mem_singleton_self _)).1
  refine ⟨t,keys,withdrawal_entry height clear instruction_prefix.1 top,run,accepted,
    accepted_length accepted,start,inter,?_,vaultEq,laneEq,pageEq,markerEq⟩
  change balance (t k.vault) = _
  rw [vaultEq]
  exact amount

#print axioms step
end V2.Compose.Step3
