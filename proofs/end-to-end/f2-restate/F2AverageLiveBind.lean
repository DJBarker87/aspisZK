import F2AverageProviderLog
import F2NightDeliveryCompile

/-! Projection of the wallet binding tests. A rejected proposal emits no
compiled row. Its native receipt remains visible to the controller. -/
set_option autoImplicit false
noncomputable section
namespace AspisE2E.F2Average.Live
open Classical F2Night F2Morning Native Aeneas.Std PTOP.R2L
open AspisRefine.G37
open ManySpend.Multi (CompiledPayment)

inductive Update where
  | check
  | bind
  | reseal

structure Pending where
  item : CompiledPayment
  mode : Update

def accepted : I3.Payment32 → Bool
  | .PrivateTransfer p =>
    decide ((p.recipient_commitment[7]!).val ≠ 0) && decide ((p.change_commitment[7]!).val ≠ 0)
  | .Withdrawal p => decide ((p.change_commitment[7]!).val ≠ 0)

def transfer : I3.Payment32 → Bool
  | .PrivateTransfer _ => true
  | .Withdrawal _ => false

def digest : I3.Payment32 → DeliveryDigest
  | .PrivateTransfer p => p.delivery_digest
  | .Withdrawal p => p.delivery_digest

def allowed (m : Update) (old d : DeliveryDigest) : Prop :=
  match m with
  | .check => old = d
  | .bind => True
  | .reseal => old ≠ d

def finish (x : Pending) (out : PublishedDelivery) : Option CompiledPayment :=
  let p := x.item.payment
  if accepted p = true ∧ transfer p = out.1.isSome ∧ allowed x.mode (digest p) out.2.2 then
    some { x.item with payment := bindPayment p out.2.2 }
  else none

def emit (H : List U8 → DeliveryDigest) (x : Pending) (r : Receipt) :=
  match r.1.map (publishSealedDelivery H) with
  | some (.ok out) => finish x out
  | _ => none

theorem check_unchanged (x : Pending) (out : PublishedDelivery) (c : CompiledPayment)
    (hm : x.mode = .check) (he : finish x out = some c) : c = x.item := by
  dsimp only [finish] at he
  split at he
  · rename_i h
    have hd : digest x.item.payment = out.2.2 := by
      simpa only [hm,allowed] using h.2.2
    have hi (p : I3.Payment32) : bindPayment p (digest p) = p := by cases p <;> rfl
    rw [← hd,hi] at he
    exact (Option.some.inj he).symm
  · contradiction

theorem published (x : Pending) (out : PublishedDelivery) (c : CompiledPayment)
    (he : finish x out = some c) :
    c.compiled = x.item.compiled ∧ c.effects = x.item.effects ∧
    (I3.CompileReturn32 c.payment c.compiled ↔
      I3.CompileReturn32 x.item.payment x.item.compiled) ∧
    WalletBuilt c.payment ∧ transfer c.payment = out.1.isSome ∧
    digest c.payment = out.2.2 ∧ (x.mode = .reseal → digest c.payment ≠ digest x.item.payment) := by
  dsimp only [finish] at he
  split at he
  · rename_i h
    obtain ⟨ha,ht,hd⟩ := h
    cases Option.some.inj he
    refine ⟨rfl,rfl,compile_return_delivery _ _ _,?_⟩
    have hf (hm : x.mode = .reseal) : out.2.2 ≠ digest x.item.payment :=
      Ne.symm (by simpa only [hm,allowed] using hd)
    change WalletBuilt (bindPayment x.item.payment out.2.2) ∧
      transfer (bindPayment x.item.payment out.2.2) = out.1.isSome ∧
      digest (bindPayment x.item.payment out.2.2) = out.2.2 ∧
      (x.mode = .reseal → digest (bindPayment x.item.payment out.2.2) ≠ digest x.item.payment)
    cases hp : x.item.payment with
    | PrivateTransfer p =>
      rw [hp] at ha ht hf
      simp only [accepted,Bool.and_eq_true,decide_eq_true_eq] at ha
      exact ⟨ha.1,ht,rfl,hf⟩
    | Withdrawal p =>
      rw [hp] at ha ht hf
      simp only [accepted,decide_eq_true_eq] at ha
      exact ⟨ha,ht,rfl,hf⟩
  · contradiction

theorem attached_of_emit (H : List U8 → DeliveryDigest) (x : Pending)
    (r : Receipt) (c : CompiledPayment) (h : emit H x r = some c)
    (hi : c.compiled.public_statement.live_snapshot.next_pair_index.val < 524288) :
    Provider.attached H c (some r) := by
  unfold emit at h
  cases hr : r.1 with
  | none => rw [hr] at h; contradiction
  | some y =>
    cases y with
    | error e => rw [hr] at h; contradiction
    | ok out =>
      rcases out with ⟨rc,body⟩
      simp only [hr,Option.map_some,publishSealedDelivery] at h
      obtain ⟨_,_,_,hw,ht,hd,_⟩ := published _ _ _ h
      refine ⟨hw,hi,r,rc,body,rfl,hr,?_⟩
      cases hp : c.payment <;> rw [hp] at ht hd
      · exact ⟨ht.symm,hd.symm⟩
      · exact ⟨by cases rc <;> first | rfl | contradiction,hd.symm⟩

#print axioms check_unchanged
#print axioms published
#print axioms attached_of_emit
end AspisE2E.F2Average.Live
