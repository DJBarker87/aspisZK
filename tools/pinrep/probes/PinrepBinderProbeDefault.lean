import Lean
import FixChainTheorem
import FixClosureSat
import FixClosureTheorem
import FixKeysSat
import FixKeysTheorem
import FixStorePrivacy
import R2LFinalSat
import R2LFinalTheorem
import R2LPAllCampaign
import R2LPAllSatFinal
import R2LRepairJoinTarget
import W32iDefaultFixChain
import W32iDefaultFixClosure
import W32iDefaultFixKeys
import W32iDefaultFixStore
import W32iDefaultR2LFinal
open Lean Meta Elab Command

run_cmd liftTermElabM do
  let names : List Name := [`PTOP.R2L.W32i.privacy_many_payments_emitted_rust, `PTOP.R2L.W32i.privacy_two_exhibited_payments_emitted_rust, `PTOP.R2L.W32i.privacy_many_payments_emitted_rust_pack_verify, `PTOP.R2L.W32i.privacy_two_exhibited_payments_emitted_rust_pack, `PTOP.R2L.W32i.privacy_many_payments_emitted_rust_closure, `PTOP.R2L.W32i.privacy_two_exhibited_payments_emitted_rust_closure, `PTOP.R2L.W32i.privacy_many_payments_emitted_rust_upload_keys, `PTOP.R2L.W32i.privacy_two_exhibited_payments_emitted_rust_upload_keys, `PTOP.R2L.W32i.privacy_many_payments_emitted_rust_general_store, `PTOP.R2L.W32i.privacy_two_exhibited_payments_inMemoryPairKeyStore, `PTOP.R2L.Repair.attempt_outcome_target_quick_allSlots, `ManySpend.Quick.AllSlots.privacy_many_payments_quick_real_allSlots, `ManySpend.Quick.AllSlots.privacy_two_exhibited_payments_quick_real_allSlots, `PTOP.R2L.Final.privacy_many_payments_emitted_rust, `PTOP.R2L.Final.privacy_two_exhibited_payments_emitted_rust, `PTOP.R2L.FixChain.privacy_many_payments_emitted_rust_pack_verify, `PTOP.R2L.FixChain.privacy_two_exhibited_payments_emitted_rust_pack, `PTOP.R2L.FixClosure.privacy_many_payments_emitted_rust, `PTOP.R2L.FixClosure.privacy_two_exhibited_payments_emitted_rust, `PTOP.R2L.FixKeys.privacy_many_payments_emitted_rust_upload_keys, `PTOP.R2L.FixKeys.privacy_two_exhibited_payments_emitted_rust_upload_keys, `PTOP.R2L.FixStore.privacy_many_payments_emitted_rust_general_store]
  for n in names do
    let ci ← getConstInfo n
    forallTelescope ci.type fun xs _ => do
      let mut props : Array String := #[]
      let mut data : Array String := #[]
      let mut total : Nat := 0
      for x in xs do
        let d ← x.fvarId!.getDecl
        if d.binderInfo.isExplicit then
          total := total + 1
          if ← isProp d.type then props := props.push d.userName.toString else data := data.push d.userName.toString
      logInfo m!"PROBE {n} explicit={total} prop={props.size} props={String.intercalate "," props.toList} data={String.intercalate "," data.toList}"
