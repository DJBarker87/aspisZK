import F2AverageReadyFrames

/-! A row-to-receipt comparison independent of the digest and output
payment. Under this comparison a missing row is exactly a refusal. -/
set_option autoImplicit false
noncomputable section
namespace AspisE2E.F2Average.Native
open Classical F2Night F2Morning Routing WitnessHardnessN1 IdealKeyRecovery Aeneas.Std PTOP.R2L
open R0P (poseidonPermutation)
attribute [local irreducible] R0P.poseidonPermutation buildTypedDelivery20 buildFields20 sealFields20

def shape (t : I3.Payment32) (f : HonestFields) : Prop :=
  match t with
  | .PrivateTransfer _ => f.recipient.isSome
  | .Withdrawal _ => f.recipient = none

theorem shape_return (t : I3.Payment32) (f : HonestFields)
    (h : shape t f) (d : DeliveryDigest) : paymentWithFields t f d ≠ none := by
  rcases f with ⟨nf,a,c,_|r⟩ <;> cases t <;> simp_all [shape,paymentWithFields]

def linked (k : Key) (row : ScheduleRecipe) (receipt : Receipt) :=
  let a := original k row
  let r := a.1
  ∃ f, run poseidonPermutation (buildFields20 a.2.1 a.2.2 r.fields) = some f ∧
    shape r.template f ∧
    run poseidonPermutation (sealFields20 r.okRecipient r.okChange r.finishRecipient r.finishChange
      r.pool r.domain r.snapshot.next_pair_index.val r.fields f) =
      receipt.1.bind deliveryCheckerInput

theorem missing_iff (H : List U8 → DeliveryDigest) (k : Key) (row : ScheduleRecipe)
    (receipt : Receipt) (h : linked k row receipt) (hf : framed receipt) :
    (delivery H k row).2 = none ↔ ¬ success receipt := by
  obtain ⟨f,hfie,hs,he⟩ := h
  unfold delivery SnapshotRecipe.delivery
  rw [buildTypedDelivery20_after_fields _ _ _ _ _ _ _ _ _ _ _ _ _ _ hfie]
  simp only [he,success]
  cases hr : receipt.1 with
  | none => simp [finishDelivery]
  | some r =>
    cases r with
    | error => simp [deliveryCheckerInput,finishDelivery]
    | ok out =>
      let ct := frameChangePayload out.2
      let d := H (walletDigestParts out.1 ct).flatten
      have hd : (finishDelivery H (deliveryCheckerInput (.ok out))).2 = some d :=
        (finishDelivery_success_iff H _ _).mpr ⟨out.1,ct,rfl,hf out hr,rfl⟩
      simp only [Option.bind_some,hd]
      exact ⟨fun hn => (shape_return _ _ hs _ hn).elim,fun hh => (hh ⟨out,rfl⟩).elim⟩

theorem linked_refusal (H : List U8 → DeliveryDigest) (k : Key) (row : ScheduleRecipe)
    (c : Policy) (n : Nat) (hist : List Receipt) (raw : Tape n)
    (hm : (delivery H k row).2 = none)
    (hl : ∃ r ∈ receipts (controller c) n hist raw, linked k row r) :
    ¬ clean (receipts (controller c) n hist raw) := by
  obtain ⟨r,hr,he⟩ := hl
  exact fun h => (missing_iff H k row r he
    (campaign_framed c n hist (List.ofFn raw) r hr)).mp hm (h r hr)

#print axioms shape_return
#print axioms missing_iff
#print axioms linked_refusal
end AspisE2E.F2Average.Native
