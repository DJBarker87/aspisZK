import Lean
import TopForward
import fwd8.OrderedScaledPin3
import fwd8.TopForward8
import fwd8.Withdrawal8
import fwd8.Adaptive8
import rev.TopReverse
import rev.WireBound
import iff.TopIff
import iff.NonVacuity
import iff.TransferNonVacuity
import iff.AcceptingFixture
import iff.Referee.BchDischargeProbe
import BCHLink.Refinement
import PrefixBound
import Campaign
import Forward
import Interleaved
import LinkCall
import OrderedCalls
import SharedExecution
import SharedSound
import WireSteps

/-!
# Independent Referee Probe for `REFINE-PIN3B` (`Referee.Refine3bProbe`)

Checks inside the compiled Lean `4.36.0-rc2` environment (built from `AspisV2/Funs.lean`
`fe9969cc`):
1. `#print axioms` on all `54` `V2-PIN-3` headlines (`38` `REFINE-PIN3B.md` + `16` `REFINE-PIN3.md`),
   the `3` retained `V2-PIN-2` `BCHLink.Refinement` headlines, and `11` supporting declarations
   (`68` total).
2. Transitive type-and-definition constant-cone audit across all `57` headlines proving zero
   `V2.Sound.IOP.Payment.completeAir` (`pin2_air`) in every `V2-PIN-3` headline, and full
   `Pin3Wire` + `Payment.Pin3` coverage in `Fwd8.Pin3.*`, `Rev.wire_bound_proved`,
   `Rev.v2_online_byteOracle_scanOrder*_proved`, `Iff.wireMiss_iff_exact`, and `Accepting.*`.
3. Direct compiled `.olean` inspection of all embedded fixture strings (`withdrawalProofHead`,
   `withdrawalHead`, `transferProofHead`) confirming `ASPIS5FG` and `byte6 = 70`.
4. Kernel proof that the compiled `AspisV2.Funs` environment has `COPY_LINKS_24_COUNT = 139#usize`
   and `MAGIC` byte 6 = `70` (`ASPIS5FG`), confirming zero `d43f8547` pin contamination.
-/

/-! ### Part 1: #print axioms for all 68 audited declarations -/
-- 16 REFINE-PIN3.md rows
#print axioms V2.Campaign.Meter.dispatch_eq
#print axioms V2.Campaign.Meter.prefix_bound
#print axioms V2.Campaign.charge_prefixes
#print axioms V2.Campaign.Links.linked
#print axioms V2.Campaign.execution_trail
#print axioms V2.Campaign.returned_of_scheduled
#print axioms V2.Campaign.seen_consistent
#print axioms V2.Campaign.on_shared_tape
#print axioms V2.Campaign.emitted_interleaved
#print axioms V2.Campaign.realized_valid
#print axioms V2.Campaign.sound_interleaved
#print axioms V2.Campaign.issued_bound
#print axioms V2.Campaign.recover_plays
#print axioms V2.Campaign.emitted
#print axioms V2.Redirect.unprogrammed
#print axioms V2.Redirect.interleaved

-- 38 REFINE-PIN3B.md rows
#print axioms V2.Refine.Iff.verify_iff_model_recorded_pure
#print axioms V2.Refine.Iff.verify_iff_model_from_publicMatch_pure
#print axioms V2.Refine.Iff.verify_iff_model_byteRun_pure
#print axioms V2.Refine.Iff.verify_iff_model_all_interfaces
#print axioms V2.Refine.Iff.wireMiss_iff_exact
#print axioms V2.Refine.Iff.Fixture.fixture_verify_iff_model_recorded_pure
#print axioms V2.Refine.Iff.TransferFixture.transfer_verify_iff_model_recorded_pure
#print axioms V2.Refine.Iff.Accepting.fixture_true_iff_true
#print axioms V2.Refine.Iff.Accepting.fixture_reject_empty_trace
#print axioms V2.Refine.Iff.Accepting.fixture_reject_mutated_c1_root
#print axioms V2.Refine.Iff.Accepting.withdrawalFailure_inhabited
#print axioms V2.Refine.Iff.Accepting.wireMiss_on_frozenTrace
#print axioms V2.Refine.Iff.Accepting.verifierWireFailure_inhabited
#print axioms V2.Refine.Iff.Referee.iff_soundness_bound_proved
#print axioms V2.Refine.Iff.Referee.iff_adaptive_soundness_bound_proved
#print axioms V2.Refine.Iff.Referee.iff_soundness_bound_at_2_96_proved
#print axioms V2.Refine.Iff.Referee.iff_soundness_bound_at_2_127_proved
#print axioms V2.Refine.Iff.Referee.iff_adaptive_soundness_bound_at_2_96_proved
#print axioms V2.Refine.Iff.Referee.iff_adaptive_soundness_bound_at_2_127_proved
#print axioms V2.Refine.Iff.Referee.fixture_soundness_bound_at_2_96_proved
#print axioms V2.Refine.Iff.Referee.fixture_soundness_bound_at_2_127_proved
#print axioms V2.Refine.Fwd8.emitted_accepts_v8_library4
#print axioms V2.Refine.Fwd8.withdrawal_order
#print axioms V2.Refine.Fwd8.forward_extracts_real
#print axioms V2.Refine.Fwd8.Pin3.v2_ordered_scaled_online_byteOracle_pin3_proved
#print axioms V2.Refine.Fwd8.Pin3.v2_ordered_scaled_online_byteOracle_pin3_at_2_96_proved
#print axioms V2.Refine.Fwd8.Pin3.v2_ordered_scaled_online_byteOracle_pin3_at_2_127_proved
#print axioms V2.Refine.Fwd8.forward_failure_bound_proved
#print axioms V2.Refine.Fwd8.forward_failure_bound_at_2_96_proved
#print axioms V2.Refine.Fwd8.adaptive_failure_bound_proved
#print axioms V2.Refine.Fwd8.interleaved_failure_bound_proved
#print axioms V2.Refine.Fwd8.withdrawal_failure_bound_proved
#print axioms V2.Refine.Rev.verifier_ok_of_wire
#print axioms V2.Refine.Rev.emitted_ok_v2
#print axioms V2.Refine.Rev.v2_online_byteOracle_scanOrder_proved
#print axioms V2.Refine.Rev.v2_online_byteOracle_scanOrder_at_2_96_proved
#print axioms V2.Refine.Rev.v2_online_byteOracle_scanOrder_at_2_127_proved
#print axioms V2.Refine.Rev.wire_bound_proved

-- 3 retained V2-PIN-2 BCHLink.Refinement rows
#print axioms V2.Refine.Fwd8.v2_ordered_scaled_online_byteOracle_proved
#print axioms V2.Refine.Fwd8.v2_ordered_scaled_online_byteOracle_at_2_96_proved
#print axioms V2.Refine.Fwd8.v2_ordered_scaled_online_byteOracle_at_2_127_proved

-- 11 supporting declarations
#print axioms V2.Campaign.sound
#print axioms V2.Refine.OnlineProof.emitted_accepts_v2
#print axioms V2.Refine.Rev.wire_bound
#print axioms V2.Refine.Fwd8.adaptive_failure_bound
#print axioms V2.Refine.Iff.iff_adaptive_soundness_bound
#print axioms V2.Refine.Iff.verifierWireFailure_implies_wireMiss_on_clean
#print axioms V2.Refine.Iff.Accepting.fixture_wireAcceptance
#print axioms V2.Refine.Iff.Accepting.fixture_modelAccepted_true
#print axioms V2.Refine.Iff.Accepting.fixture_verify_true
#print axioms V2.Refine.Iff.Accepting.frozenTrace_no_extract
#print axioms V2.Refine.Iff.Accepting.withdrawalFailure_on_frozenTrace

/-! ### Part 2: Transitive constant-cone check + compiled fixture literal audit -/
section ConeCheck
open Lean Elab Command

private def collectTypeConsts (env : Environment) (root : Name) : NameSet :=
  Id.run do
    let mut visited : NameSet := {}
    let mut queue : Array Name := #[]
    if let some ci := env.find? root then
      for c in ci.type.getUsedConstants do
        if !visited.contains c then
          visited := visited.insert c
          queue := queue.push c
    let mut idx := 0
    while idx < queue.size do
      let n := queue[idx]!
      idx := idx + 1
      if let some ci := env.find? n then
        for c in ci.type.getUsedConstants do
          if !visited.contains c then
            visited := visited.insert c
            queue := queue.push c
        if let some v := ci.value? then
          for c in v.getUsedConstants do
            if !visited.contains c then
              visited := visited.insert c
              queue := queue.push c
    return visited

#eval show CommandElabM Unit from do
  let env ← getEnv
  let pin3Decls : List Name := [
    `V2.Campaign.Meter.dispatch_eq,
    `V2.Campaign.Meter.prefix_bound,
    `V2.Campaign.charge_prefixes,
    `V2.Campaign.Links.linked,
    `V2.Campaign.execution_trail,
    `V2.Campaign.returned_of_scheduled,
    `V2.Campaign.seen_consistent,
    `V2.Campaign.on_shared_tape,
    `V2.Campaign.emitted_interleaved,
    `V2.Campaign.realized_valid,
    `V2.Campaign.sound_interleaved,
    `V2.Campaign.issued_bound,
    `V2.Campaign.recover_plays,
    `V2.Campaign.emitted,
    `V2.Redirect.unprogrammed,
    `V2.Redirect.interleaved,
    `V2.Refine.Iff.verify_iff_model_recorded_pure,
    `V2.Refine.Iff.verify_iff_model_from_publicMatch_pure,
    `V2.Refine.Iff.verify_iff_model_byteRun_pure,
    `V2.Refine.Iff.verify_iff_model_all_interfaces,
    `V2.Refine.Iff.wireMiss_iff_exact,
    `V2.Refine.Iff.verifierWireFailure_implies_wireMiss_on_clean,
    `V2.Refine.Iff.Fixture.fixture_verify_iff_model_recorded_pure,
    `V2.Refine.Iff.TransferFixture.transfer_verify_iff_model_recorded_pure,
    `V2.Refine.Iff.Accepting.fixture_true_iff_true,
    `V2.Refine.Iff.Accepting.fixture_reject_empty_trace,
    `V2.Refine.Iff.Accepting.fixture_reject_mutated_c1_root,
    `V2.Refine.Iff.Accepting.withdrawalFailure_inhabited,
    `V2.Refine.Iff.Accepting.wireMiss_on_frozenTrace,
    `V2.Refine.Iff.Accepting.verifierWireFailure_inhabited,
    `V2.Refine.Iff.Referee.iff_soundness_bound_proved,
    `V2.Refine.Iff.Referee.iff_adaptive_soundness_bound_proved,
    `V2.Refine.Iff.Referee.iff_soundness_bound_at_2_96_proved,
    `V2.Refine.Iff.Referee.iff_soundness_bound_at_2_127_proved,
    `V2.Refine.Iff.Referee.iff_adaptive_soundness_bound_at_2_96_proved,
    `V2.Refine.Iff.Referee.iff_adaptive_soundness_bound_at_2_127_proved,
    `V2.Refine.Iff.Referee.fixture_soundness_bound_at_2_96_proved,
    `V2.Refine.Iff.Referee.fixture_soundness_bound_at_2_127_proved,
    `V2.Refine.Fwd8.emitted_accepts_v8_library4,
    `V2.Refine.Fwd8.withdrawal_order,
    `V2.Refine.Fwd8.forward_extracts_real,
    `V2.Refine.Fwd8.Pin3.v2_ordered_scaled_online_byteOracle_pin3_proved,
    `V2.Refine.Fwd8.Pin3.v2_ordered_scaled_online_byteOracle_pin3_at_2_96_proved,
    `V2.Refine.Fwd8.Pin3.v2_ordered_scaled_online_byteOracle_pin3_at_2_127_proved,
    `V2.Refine.Fwd8.forward_failure_bound_proved,
    `V2.Refine.Fwd8.forward_failure_bound_at_2_96_proved,
    `V2.Refine.Fwd8.adaptive_failure_bound_proved,
    `V2.Refine.Fwd8.interleaved_failure_bound_proved,
    `V2.Refine.Fwd8.withdrawal_failure_bound_proved,
    `V2.Refine.Rev.verifier_ok_of_wire,
    `V2.Refine.Rev.emitted_ok_v2,
    `V2.Refine.Rev.v2_online_byteOracle_scanOrder_proved,
    `V2.Refine.Rev.v2_online_byteOracle_scanOrder_at_2_96_proved,
    `V2.Refine.Rev.v2_online_byteOracle_scanOrder_at_2_127_proved,
    `V2.Refine.Rev.wire_bound_proved,
    `V2.Refine.OnlineProof.emitted_accepts_v2
  ]
  let pin2Decls : List Name := [
    `V2.Refine.Fwd8.v2_ordered_scaled_online_byteOracle_proved,
    `V2.Refine.Fwd8.v2_ordered_scaled_online_byteOracle_at_2_96_proved,
    `V2.Refine.Fwd8.v2_ordered_scaled_online_byteOracle_at_2_127_proved
  ]
  let targets : List (String × Name) := [
    ("pin2_hdr", `V2.Sound.RO.Exchange.header),
    ("pin3_hdr", `V2.Refine.Pin3Wire.pin3Header),
    ("mapTrace", `V2.Refine.Pin3Wire.mapTrace),
    ("swapMagic", `V2.Refine.Pin3Wire.swapMagic),
    ("pin2_air", `V2.Sound.IOP.Payment.completeAir),
    ("pin2_rel", `V2.Sound.IOP.Payment.relation),
    ("pin3_air", `V2.Sound.IOP.Payment.Pin3.completeAir),
    ("pin3_rel", `V2.Sound.IOP.Payment.Pin3.relation),
    ("pin3_model", `V2Model.Pin3AirRelation),
    ("pin3_extra", `V2Model.Pin3TraceExtra),
    ("f5_verify", `AspisV2.aspis_r1_cost_probe.f5w24_one_tx.verify_unobserved_with_slices)
  ]
  for d in pin3Decls do
    let cs := collectTypeConsts env d
    let hits := targets.filterMap fun (lbl, nm) => if cs.contains nm then some lbl else none
    if cs.contains `V2.Sound.IOP.Payment.completeAir then
      throwError "PIN-2 AIR (Payment.completeAir) leaked into PIN-3 headline {d}!"
    IO.println s!"CONE_PIN3\t{d}\t{String.intercalate "," hits}"
  for d in pin2Decls do
    let cs := collectTypeConsts env d
    let hits := targets.filterMap fun (lbl, nm) => if cs.contains nm then some lbl else none
    IO.println s!"CONE_PIN2\t{d}\t{String.intercalate "," hits}"

  for nm in [
    `V2.Refine.Iff.Fixture.withdrawalProofHead,
    `V2.Refine.Fwd8.withdrawalHead,
    `V2.Refine.Iff.TransferFixture.transferProofHead
  ] do
    if let some ci := env.find? nm then
      if let some (.lit (.strVal s)) := ci.value? then
        let prefix16 := (s.toList.take 16).map Char.toNat
        let magic := String.ofList (s.toList.take 8)
        if magic != "ASPIS5FG" || prefix16[6]! != 70 then
          throwError "Unexpected fixture magic in {nm}: {magic}"
        IO.println s!"FIXTURE_STR\t{nm}\tlen={s.toList.length}\tmagic={magic}\tbyte6={prefix16[6]!}\tfirst16={prefix16}"
      else
        throwError "FIXTURE_STR {nm} is not a string literal"
end ConeCheck

/-! ### Part 3: Kernel verification that compiled AspisV2.Funs is PIN-3 (fe9969cc, not d43f8547) -/
namespace V2.Refine.Referee3b
open Aeneas Aeneas.Std AspisV2

theorem compiled_copy_links_eq_139 :
    aspis_statement.pool_v1.f5w24_copy.COPY_LINKS_24_COUNT = 139#usize := by
  unfold aspis_statement.pool_v1.f5w24_copy.COPY_LINKS_24_COUNT; rfl

theorem compiled_magic_byte6_eq_70 :
    aspis_r1_cost_probe.f5w24_format.MAGIC.val[6]? = some 70#u8 := by
  unfold aspis_r1_cost_probe.f5w24_format.MAGIC; rfl

#print axioms compiled_copy_links_eq_139
#print axioms compiled_magic_byte6_eq_70
end V2.Refine.Referee3b
