import compose4.Handler

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 900000
set_option maxRecDepth 4096
namespace V2.Compose.Step3
open Aeneas Aeneas.Std AspisV2Pool AspisV2Pool.pair_forest_w24
open AspisV2Pool.aspis_statement.pool_v1.f5w24_types
open V2.Funds2.RuntimeRows24 V2.Funds2.MarkerUniqueness24
open V2.Funds5 V2.Funds5P V2.Funds10 V2.Funds10.Sample
open V2.Compose.Step3.Linked.Withdrawal Pool

/-- Determinism identifies every intermediate value used by the FUNDS10
effect link. In particular the CPI result used in the link is the one
returned to the translated handler. -/
theorem link {p a clk rent k s t prep mid settled} (x : Checks p a clk rent k)
    (tag : TaggedReturn a request.to_slice x.layout response.to_slice)
    (forward : DispatchLinkW24 a x.layout request.to_slice response.to_slice)
    (atom : AtomPoolOwnerWriteRow24 p s prep) (same : prep k.vault = s k.vault)
    (first : Leg p x.m ⟨k.vault,false⟩ prep mid (withdrawal k).withdrawal)
    (second : Leg p x.m ⟨k.vault,false⟩ mid settled (withdrawal k).fee)
    (final : TerminalWritesAt p ⟨k.vault,false⟩ a x.layout x.lane.tree.root next_root
      2#u64 laneImage serialBytes settled t) :
    terminalW24Link p ⟨k.vault,false⟩ s t a instruction rent (.spend (withdrawal k)) := by
  rintro n req hints b0 b1 b2 b3 payment master lane native wd amount hasFee layout m mark
    payer system main fee serial encoded len ret image root idx
    ⟨hn,hreq,hh,h0,h1,h2,h3,hpay,hin,hw,ha,hf,hnat,hl,hm,hmark,hpayer,hsys,
      hp,hs,he,hprep,cpi,verified,_,_⟩
  cases Result.ok_injective (terminal_request_24_bytes_eq.symm.trans hn)
  cases Result.ok_injective (prefix429.symm.trans hreq)
  cases Result.ok_injective (suffix4.symm.trans hh)
  cases Result.ok_injective ((show Slice.index_usize bumps 0#usize = .ok 255#u8 from by
    simp [bumps,Slice.index_usize]).symm.trans h0)
  cases Result.ok_injective ((show Slice.index_usize bumps 1#usize = .ok 0#u8 from by
    simp [bumps,Slice.index_usize]).symm.trans h1)
  cases Result.ok_injective ((show Slice.index_usize bumps 2#usize = .ok 254#u8 from by
    simp [bumps,Slice.index_usize]).symm.trans h2)
  cases Result.ok_injective ((show Slice.index_usize bumps 3#usize = .ok 253#u8 from by
    simp [bumps,Slice.index_usize]).symm.trans h3)
  cases core.result.Result.Ok.inj (Result.ok_injective (x.decoded.symm.trans hpay))
  cases core.result.Result.Ok.inj (Result.ok_injective (x.inputs.symm.trans hin))
  cases Result.ok_injective (x.wd.symm.trans hw)
  cases Result.ok_injective (x.fee.symm.trans ha)
  cases core.result.Result.Ok.inj (Result.ok_injective (fee_hints.symm.trans hf))
  cases Result.ok_injective (x.splOnly.symm.trans hnat)
  cases core.result.Result.Ok.inj (Result.ok_injective (x.layoutOk.symm.trans hl))
  cases Result.ok_injective (x.masterAt.symm.trans hm)
  cases core.result.Result.Ok.inj (Result.ok_injective (x.planned.symm.trans hp))
  cases Result.ok_injective (x.serial.symm.trans hs)
  cases Result.ok_injective (serial_encoding.symm.trans he)
  cases terminalVerifierCpiReturn24_unique tag.cpi cpi
  cases core.result.Result.Ok.inj (Result.ok_injective (x.verified.symm.trans verified))
  exact ⟨by rw [x.masterKey]; rfl,forward,prep,mid,settled,atom,same,first,second,final⟩

#print axioms link
end V2.Compose.Step3
