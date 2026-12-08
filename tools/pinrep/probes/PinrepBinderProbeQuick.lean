import Lean
import Rel2Exhibit
import Rel2NonceFile
import Rel2RelBrowser
import Rel2RelRust
import WrapDCore
import WrapDRel
open Lean Meta Elab Command

run_cmd liftTermElabM do
  let names : List Name := [`PTOP.R2L.WrapDCore.thin_hostSha256_caller_eq, `PTOP.R2L.WrapDCore.wrapD_eq_clientQuick_retry_then_post, `PTOP.R2L.WrapD.emittedWrapDCampaignObs_eq_rust_page_release, `PTOP.R2L.Rel2.pageNonceFileStore_contractLive, `PTOP.R2L.Rel2.privacy_browser_page_release, `PTOP.R2L.Rel2.privacy_browser_page_release_rounded, `PTOP.R2L.Rel2.privacy_browser_page_release_q100_n1, `PTOP.R2L.Rel2.privacy_browser_page_release_q100_n20, `PTOP.R2L.Rel2.privacy_browser_page_release_nonceFile, `PTOP.R2L.Rel2.privacy_browser_page_release_inMemoryStore, `PTOP.R2L.Rel2.rel2Exhibit_regimes_reached_by_allowed_campaign, `PTOP.R2L.Rel2.privacy_two_exhibited_payments_browser_page_release, `PTOP.R2L.Rel2.privacy_rust_page_release, `PTOP.R2L.Rel2.privacy_rust_page_release_rounded, `PTOP.R2L.Rel2.privacy_rust_page_release_q100_n1, `PTOP.R2L.Rel2.privacy_rust_page_release_q100_n20, `PTOP.R2L.Rel2.privacy_rust_page_release_nonceFile, `PTOP.R2L.Rel2.privacy_rust_page_release_inMemoryStore]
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
