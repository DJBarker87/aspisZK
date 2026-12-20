import F2AverageProviderBound
import F2MorningSourceSeal

/-! Replay an indexed ciphertext already produced by the stopped
controller. This supplies a public plan, not a new encryption algorithm. -/
set_option autoImplicit false
set_option maxRecDepth 8192
noncomputable section
namespace AspisE2E.F2Average.Provider
open F2Morning F2Night Native Aeneas.Std PTOP.R2L
open AspisRefine AspisRefine.G37 AspisRefine.PublicWitnessW14
open ManySpend.Multi (CompiledPayment)
attribute [local irreducible] forestDeliveryReceipt

variable (H : List U8 → DeliveryDigest)

def replay (rr : Option Receipt) : Sealing :=
  match rr.bind Prod.fst with
  | some (.ok (rc,body)) =>
    ⟨H,rc.isSome,true,fun _ => rc,fun _ => some (frameChangePayload body)⟩
  | _ => ⟨H,false,false,fun _ => none,fun _ => none⟩

def binds (p : I3.Payment32) (rc : Option RecipientCipher) (body : ChangePayload) :=
  let digest := H (walletDigestParts rc (frameChangePayload body)).flatten
  match p with
  | .PrivateTransfer t => rc.isSome = true ∧ digest = t.delivery_digest
  | .Withdrawal t => rc = none ∧ digest = t.delivery_digest

theorem replay_receipt {p : I3.Payment32} {c : I1.Compilation}
    (call : Invocation p c) (hw : WalletBuilt p)
    (hi : c.public_statement.live_snapshot.next_pair_index.val < 524288)
    (r : Receipt) (hr : framed r) (rc : Option RecipientCipher) (body : ChangePayload)
    (ho : r.1 = some (.ok (rc,body))) (hb : binds H p rc body) :
    receipt (replay H (some r)) call := by
  have hv := hr _ ho
  simp only [replay,Option.bind_some,ho]
  cases call with
  | transfer t w ctx s _ h =>
    rw [(compileReturnAt_snapshot (.PrivateTransfer t) s c ⟨w,ctx,h⟩).2] at hi
    cases rc with
    | none => exact Bool.noConfusion hb.1
    | some ct =>
      simp only [checkCiphertexts,frame_ok,ite_true] at hv
      exact sourceTransfer_sealReceipt t w ctx s c h hw hi H (fun _ => some ct)
        (fun _ => some (frameChangePayload body)) ct _ rfl rfl hv (frame_ok body) hb.2
  | withdraw t w ctx s _ h =>
    rw [(compileReturnAt_snapshot (.Withdrawal t) s c ⟨w,ctx,h⟩).2] at hi
    obtain ⟨rfl,hd⟩ := hb
    exact sourceWithdrawal_sealReceipt t w ctx s c h hw hi H (fun _ => none)
      (fun _ => some (frameChangePayload body)) _ rfl (frame_ok body) hd

def attached (c : CompiledPayment) (rr : Option Receipt) :=
  WalletBuilt c.payment ∧ c.compiled.public_statement.live_snapshot.next_pair_index.val < 524288 ∧
    ∃ r ct body, rr = some r ∧ r.1 = some (.ok (ct,body)) ∧ binds H c.payment ct body

theorem replay_good (c : CompiledPayment) (ctrl : Policy) (n : Nat)
    (hist : List Receipt) (raw : Tape n) (j : Nat) :
    let rr := (receipts (controller ctrl) n hist raw)[j]?
    attached H c rr → ¬ fault c (chooseRecord c (replay H rr)) := by
  intro rr ha
  obtain ⟨hw,hi,r,ct,body,he,ho,hb⟩ := ha
  have hf := campaign_framed ctrl n hist (List.ofFn raw) r (List.mem_of_getElem? he)
  rw [he]
  rintro (h|⟨h,hn⟩)
  · exact h hw
  · exact hn (replay_receipt H _ hw hi r hf ct body ho hb)

#print axioms replay_receipt
#print axioms replay_good
end AspisE2E.F2Average.Provider
