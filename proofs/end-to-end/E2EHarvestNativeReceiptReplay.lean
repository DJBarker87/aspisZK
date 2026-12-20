import E2EHarvestNativeReceiptSource
import E2EPortHG1ReplayTerminal

set_option autoImplicit false
noncomputable section

namespace AspisE2E.PortH.RuntimeNP

open Aeneas Aeneas.Std AspisX2
open AspisRefine AspisRefine.Payment AspisRefine.Pool AspisRefine.Pool.VaultConfig.Sequence13
open AspisRefine.Pool.Logged28 AspisRefine.Pool.Combined32 AspisRefine.Pool.Combined32.PortS
open AspisE2E.PortH AspisE2E.PortH.G1 AspisE2E.PortH.Night.Sha
open AspisV8R19.DuplexFrames AspisV8R19.SourceDuplexStep AspisV8R19.MemoizedProgramLaw

local notation "solana" => processor.SolanaPoolCpiRuntimeV1.Insts.Aspis_poolProcessorPoolCpiRuntimeV1

/-- Select the canonical terminal call using the slot and rent observed
by this exact source occurrence. -/
def nativeReceiptRequest (pool : solana_pubkey.Pubkey) (e : Execution21)
    (receipt : NativeReceiptSource) : Option (ShaCall Unit) :=
  match e with
  | .call ix infos _ _ _ _ _ =>
    some (.terminal (terminalInput pool infos ix.data.slice receipt.clock.slot receipt.rent))
  | _ => none

/-- The equalities needed to run the same terminal under the campaign
oracle. The verifier equality concerns reached replies in the actual
SDK log and the digest equality concerns reached preparation reads. -/
def nativeReceiptAgreement (dc : DataCells) (lc : LamportCells) (H : Oracle)
    (pool : solana_pubkey.Pubkey) (e : Execution21) (receipt : NativeReceiptSource) : Prop :=
  match e with
  | .call ix infos _ _ _ _ _ =>
    ReplyOn32 solanaSpec (oracleSpec dc lc H) receipt.log ∧
      reachedAgreement H pool infos ix.data.slice receipt.rent
  | _ => False

/-- Success in the visible frame follows from its matching input,
the source execution, and the two reached oracle comparisons. -/
theorem delivered_of_native_request
    {dc : DataCells} {lc : LamportCells} {H : Oracle} {pool : solana_pubkey.Pubkey}
    {e : Execution21} {receipt : NativeReceiptSource} {event : VisibleCall}
    (source : nativeReceiptAt pool e receipt)
    (request : nativeReceiptRequest pool e receipt = some event.1)
    (agree : nativeReceiptAgreement dc lc H pool e receipt)
    (run : event.2.1 = event.1.run dc lc H) :
    delivered pool e event := by
  cases e with
  | atom => exact False.elim source
  | seq => exact False.elim source
  | call ix infos sg before after ok body =>
    obtain ⟨_, _, _, _, sdk⟩ := source
    obtain ⟨replies, digests⟩ := agree
    rcases event with ⟨call, answer, history⟩
    have same : ShaCall.terminal (terminalInput pool infos ix.data.slice receipt.clock.slot receipt.rent) = call :=
      Option.some.inj request
    subst call
    have replay := terminalTrace32S_replay solanaSpec (oracleSpec dc lc H)
      (fun host bytes after wrote => by
        cases host
        cases after
        rfl)
      solana pool infos ix.data.slice receipt.clock.slot receipt.rent () ()
    have traced : terminalTrace32S (sp := oracleSpec dc lc H) solana pool infos ix.data.slice
        receipt.clock.slot receipt.rent () () [] = .ok ((.Ok (), (), ()), receipt.log) :=
      Replay32.run replay (initial := []) replies (by simpa only [List.nil_append] using sdk)
    obtain ⟨inputs, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, load, _⟩ :=
      terminalTrace32_stagesS solana pool infos ix.data.slice receipt.clock.slot receipt.rent
        () () () () [] receipt.log traced
    let c := terminalInput pool infos ix.data.slice receipt.clock.slot receipt.rent
    change answer = c.run dc lc H at run
    have returned := run.trans ((c.run_eq_sdk_of_reached dc lc H inputs load (digests inputs load)).trans traced)
    exact ⟨receipt.clock.slot, receipt.rent, receipt.log, history, by rw [returned]⟩

/-- Order the inputs of the selected visible calls. The return keys in
receiptOrder then follow from canonical frame evaluation together with
the per-occurrence source rows and reached comparisons. -/
theorem receipt_order_of_native_requests {S : Type}
    (dc : DataCells) (lc : LamportCells) (H : Oracle) (pool : solana_pubkey.Pubkey)
    (select : S → ShaHistory → Program Bytes State (ShaCall Unit))
    (step : S → (c : ShaCall Unit) → c.Answer → S)
    (n : Nat) (state : S) (ts : List ObservedTransaction13)
    (picked : List VisibleCall)
    (ordered : picked.Sublist ((eval H (canonicalShaCampaign dc lc select step n state [])).2.map ShaFrame.visible))
    (matched : List.Forall₂ (fun e event => ∃ receipt,
        nativeReceiptAt pool e receipt ∧ nativeReceiptRequest pool e receipt = some event.1 ∧
          nativeReceiptAgreement dc lc H pool e receipt) (committedTerminals pool ts) picked) :
    receiptOrder pool ts ((eval H (canonicalShaCampaign dc lc select step n state [])).2.map ShaFrame.visible) := by
  apply (receiptOrder_iff _ _).mpr
  have frame : ∀ event ∈ picked, event.2.1 = event.1.run dc lc H := by
    intro event member
    obtain ⟨f, mem, rfl⟩ := List.mem_map.mp (ordered.subset member)
    exact ((canonicalShaCampaign_trace dc lc select step H n state []).2.2 _ mem).1
  refine ⟨picked, ordered, ?_⟩
  clear ordered
  generalize committedTerminals pool ts = roots at matched ⊢
  induction matched with
  | nil => exact .nil
  | cons first _ ih =>
    obtain ⟨receipt, source, req, agree⟩ := first
    exact .cons (delivered_of_native_request source req agree (frame _ List.mem_cons_self))
      (ih (fun event member => frame event (List.mem_cons_of_mem _ member)))

/-- A stream-free root classification cannot itself supply delivery
when there is a committed terminal occurrence. -/
theorem receiptOrder_nil_iff (pool : solana_pubkey.Pubkey) (ts : List ObservedTransaction13) :
    receiptOrder pool ts [] ↔ committedTerminals pool ts = [] := by
  unfold receiptOrder
  cases roots : committedTerminals pool ts <;> simp [roots]

#print axioms delivered_of_native_request
#print axioms receipt_order_of_native_requests
end AspisE2E.PortH.RuntimeNP
