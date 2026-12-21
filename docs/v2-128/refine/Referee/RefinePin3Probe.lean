import Lean
import TopForward
import fwd8.TopForward8
import fwd8.Withdrawal8
import fwd8.Adaptive8
import rev.TopReverse
import rev.WireBound
import iff.TopIff
import iff.NonVacuity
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

/-! ### Part 1: #print axioms for all 52 declarations -/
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
#print axioms V2.Campaign.sound
#print axioms V2.Refine.Iff.verify_iff_model_recorded_pure
#print axioms V2.Refine.Iff.verify_iff_model_from_publicMatch_pure
#print axioms V2.Refine.Iff.verify_iff_model_byteRun_pure
#print axioms V2.Refine.Iff.verify_iff_model_all_interfaces
#print axioms V2.Refine.Iff.wireMiss_iff_exact
#print axioms V2.Refine.Iff.Fixture.fixture_verify_iff_model_recorded_pure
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
#print axioms V2.Refine.Fwd8.v2_ordered_scaled_online_byteOracle_proved
#print axioms V2.Refine.Fwd8.v2_ordered_scaled_online_byteOracle_at_2_96_proved
#print axioms V2.Refine.Fwd8.v2_ordered_scaled_online_byteOracle_at_2_127_proved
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
#print axioms V2.Redirect.unprogrammed
#print axioms V2.Redirect.interleaved
#print axioms V2.Refine.OnlineProof.emitted_accepts_v2
#print axioms V2.Refine.Rev.wire_bound
#print axioms V2.Refine.Fwd8.adaptive_failure_bound
#print axioms V2.Refine.Iff.iff_adaptive_soundness_bound

/-! ### Part 2: Transitive constant-cone check on the TYPE of each headline + fixture literal inspection -/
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
  let decls : List Name := [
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
    `V2.Refine.Iff.verify_iff_model_recorded_pure,
    `V2.Refine.Iff.verify_iff_model_from_publicMatch_pure,
    `V2.Refine.Iff.verify_iff_model_byteRun_pure,
    `V2.Refine.Iff.verify_iff_model_all_interfaces,
    `V2.Refine.Iff.wireMiss_iff_exact,
    `V2.Refine.Iff.Fixture.fixture_verify_iff_model_recorded_pure,
    `V2.Refine.Iff.Referee.iff_soundness_bound_proved,
    `V2.Refine.Iff.Referee.iff_adaptive_soundness_bound_proved,
    `V2.Refine.Fwd8.emitted_accepts_v8_library4,
    `V2.Refine.Fwd8.forward_extracts_real,
    `V2.Refine.Fwd8.v2_ordered_scaled_online_byteOracle_proved,
    `V2.Refine.Fwd8.forward_failure_bound_proved,
    `V2.Refine.Fwd8.adaptive_failure_bound_proved,
    `V2.Refine.Fwd8.interleaved_failure_bound_proved,
    `V2.Refine.Fwd8.withdrawal_failure_bound_proved,
    `V2.Refine.Rev.verifier_ok_of_wire,
    `V2.Refine.Rev.emitted_ok_v2,
    `V2.Refine.Rev.v2_online_byteOracle_scanOrder_proved,
    `V2.Refine.Rev.wire_bound_proved,
    `V2.Redirect.unprogrammed,
    `V2.Redirect.interleaved,
    `V2.Refine.OnlineProof.emitted_accepts_v2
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
  for d in decls do
    let cs := collectTypeConsts env d
    let hits := targets.filterMap fun (lbl, nm) => if cs.contains nm then some lbl else none
    IO.println s!"CONE\t{d}\t{String.intercalate "," hits}"

  for nm in [`V2.Refine.Iff.Fixture.withdrawalProofHead, `V2.Refine.Fwd8.withdrawalHead] do
    if let some ci := env.find? nm then
      if let some (.lit (.strVal s)) := ci.value? then
        let prefix16 := (s.toList.take 16).map Char.toNat
        let magic := String.ofList (s.toList.take 8)
        IO.println s!"FIXTURE_STR\t{nm}\tlen={s.toList.length}\tmagic={magic}\tbyte6={prefix16[6]!}\tfirst16={prefix16}"
      else
        IO.println s!"FIXTURE_STR\t{nm}\tNOT_STR_LIT"
end ConeCheck

/-! ### Part 3: Kernel proofs that PIN-3 rejects any proof with byte 6 != 'F' (70) -/
namespace V2.Refine.RefereePin3
open Aeneas Aeneas.Std AspisV2
open AspisV2.aspis_r1_cost_probe f5w24_one_tx f5w24_verify f5w24_format
open aspis_statement.pool_v1.f5w24_types
open V2.Sound V2.Sound.IOP V2.Sound.RO V2.Sound.RO.Exchange
open V2.Sound.RO.Exchange.Strict V2.Sound.RO.Exchange.Strict.Run
open V2.Refine V2.Refine.Pin3Wire V2.Refine.Iff V2.Refine.Iff.Fixture V2.Refine.Fwd8
open scoped Classical
noncomputable section
set_option autoImplicit false

theorem magicBytes_eq_pin3MagicBytes : magicBytes = pin3MagicBytes := by
  unfold magicBytes pin3MagicBytes
  rfl

theorem not_wireHead_of_byte6_ne_70 {x : Bytes} (hb6 : x[6]? ≠ some (70 : UInt8)) :
    ¬ wireHead x := by
  intro ⟨_, htake⟩
  have h6 := congrArg (fun l : Bytes => l[6]?) htake
  rw [List.getElem?_take_of_lt (by decide), magicBytes_eq_pin3MagicBytes] at h6
  have hfg : (pin3MagicBytes ++ [2] ++ List.replicate 7 0)[6]? = some (70 : UInt8) := by decide
  rw [hfg] at h6
  exact hb6 h6

theorem verify_err_of_byte6_ne_70
    (d : aspis_core.digest.Digest32 SolanaDigest)
    (pub : PairForestTerminalStatement24) (o : Option CanonicalPublicSlices)
    (b : Slice U8) (s : SolanaDigest)
    (hb6 : (bytes b.val)[6]? ≠ some (70 : UInt8)) :
    verify_unobserved_with_slices d pub o b s = Result.ok (.Err .Parse) := by
  have hp : parse_shape_f5 b = Result.ok (.Err .Parse) := by
    rw [parse_shape, ite_eq_right (not_wireHead_of_byte6_ne_70 hb6)]
  unfold verify_unobserved_with_slices
  simp only [hp, bind_ok, core.result.Result.Insts.CoreOpsTry.branch,
    core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
    core.convert.FromSame.from, bind_tc_ok]

theorem verify_ne_ok_of_byte6_ne_70
    (d : aspis_core.digest.Digest32 SolanaDigest)
    (pub : PairForestTerminalStatement24) (o : Option CanonicalPublicSlices)
    (b : Slice U8) (s : SolanaDigest)
    (hb6 : (bytes b.val)[6]? ≠ some (70 : UInt8)) :
    verify_unobserved_with_slices d pub o b s ≠ Result.ok (.Ok ()) := by
  rw [verify_err_of_byte6_ne_70 d pub o b s hb6]
  simp

theorem not_modelAccepted_of_byte6_ne_70
    (pay : Payment.Public) (env : Envelope) (Q : ℕ) (z : Exchange.Trace) (x : Bytes)
    (hb6 : x[6]? ≠ some (70 : UInt8)) :
    ¬ ModelAccepted pay env Q z x := by
  rintro ⟨l, log, success, leaves, claims, stops, hwire⟩
  have hparsed := hwire.1.1
  obtain ⟨r, hr⟩ := Option.ne_none_iff_exists'.mp hparsed
  have hfmt : Strict.Sequential.format (Pin3Wire.swapMagic x) := by
    unfold Strict.Sequential.parseProof at hr
    by_cases hc : (publicBytes pay env).length = 2037 ∧
        Strict.Sequential.format (Pin3Wire.swapMagic x)
    · exact hc.2
    · simp only [Bind.bind, Option.bind_eq_bind, guard, ite_eq_right hc] at hr
      cases hr
  have hp3 : pin3Format x := (pin3Format_iff_format_swapMagic x).mpr hfmt
  exact not_wireHead_of_byte6_ne_70 hb6 ⟨hp3.1, by rw [magicBytes_eq_pin3MagicBytes]; exact hp3.2.1⟩

theorem withdrawalFailure_false_of_byte6_ne_70
    (hb6 : (bytes withdrawal37.val)[6]? ≠ some (70 : UInt8))
    (pay : Payment.Public) (Q : ℕ) (z : Exchange.Trace) :
    ¬ WithdrawalFailure pay Q z := by
  rintro ⟨_, pub, o, s, _, _, _, ok, _⟩
  exact verify_ne_ok_of_byte6_ne_70 _ pub o withdrawal37 s hb6 ok

#print axioms verify_err_of_byte6_ne_70
#print axioms verify_ne_ok_of_byte6_ne_70
#print axioms not_modelAccepted_of_byte6_ne_70
#print axioms withdrawalFailure_false_of_byte6_ne_70
end
end V2.Refine.RefereePin3
