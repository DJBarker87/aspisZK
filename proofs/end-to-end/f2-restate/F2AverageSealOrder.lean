import F2AverageSealTape

set_option autoImplicit false
set_option maxRecDepth 8192
noncomputable section
namespace AspisE2E.F2Average.Checked
open Aeneas Aeneas.Std ProverAspis PTOP.R2L
open aspis_statement.pool_v1.pair_forest_trace
open aspis_statement.pool_v1.pair_tree_profile
open aspis_statement.pool_v1.payment_relation
open AspisRefine AspisRefine.G37 AspisRefine.PublicWitnessW14
open AspisR1 SpendRelation
open F2Night F2Morning Live Provider
open ManySpend.Multi (CompiledPayment)
open AspisV8R15.ExactTowerBase (M31Exact)
open F2CountExt
open WitnessHardnessN1 (Key)
open R0P (poseidonPermutation nullifierHash)
attribute [local irreducible] R0P.poseidonPermutation buildTypedDelivery finishForestSnapshot
open Classical
open F2Fac (Words)

attribute [local irreducible] compile_pool_v1_pair_forest_private_transfer_merged_c1_v1
  compile_pool_v1_pair_forest_withdrawal_merged_c1_v1

def publicPayment : Source.Request → I3.Payment32
  | .transfer p _ => .PrivateTransfer p
  | .withdraw p _ => .Withdrawal p

variable (avail : Nat → Fin 16 → Bool)

def withDigest (q : Source.Input) (d : DeliveryDigest) : Source.Input :=
  {q with request := Source.updated q d}

theorem compiled_after (q : Source.Input) (d : DeliveryDigest) :
    Source.compile avail (withDigest q d) =
      (Source.compile avail q).map (fun p =>
        {p with item := {p.item with payment := bindPayment p.item.payment d}}) := by
  rcases q with ⟨(_|_),ctx,s,data,hist,st,m⟩
  · simp only [withDigest,Source.updated,Source.compile,compile_transfer_delivery]
    split <;> rfl
  · simp only [withDigest,Source.updated,Source.compile,compile_withdrawal_delivery]
    split <;> rfl

theorem proposed (q : Source.Input) (p : Pending) (h : Source.compile avail q = some p) :
    p.item.payment = publicPayment q.request ∧ p.mode = q.mode := by
  rcases q with ⟨(_|_),ctx,s,data,hist,st,m⟩ <;> simp only [Source.compile] at h <;>
    split at h <;> try contradiction
  all_goals cases Option.some.inj h; constructor <;> rfl

def ordered (H : List U8 → DeliveryDigest) (e : Event) : Option Issued :=
  let q := e.job.q
  let r := payload e.result
  match r.1.map (publishSealedDelivery H) with
  | some (.ok out) =>
    let p := publicPayment q.request
    if accepted p = true ∧ transfer p = out.1.isSome ∧ allowed q.mode (digest p) out.2.2 then
      (Source.compile avail (withDigest q out.2.2)).map fun x => (x.item,r)
    else none
  | _ => none

theorem issue_ordered (H : List U8 → DeliveryDigest) (e : Event) :
    issue avail H e = ordered avail H e := by
  change (Source.compile avail e.job.q).bind (fun p =>
    (emit H p (payload e.result)).bind fun y => some (y,payload e.result)) = _
  unfold ordered
  dsimp only
  cases hc : Source.compile avail e.job.q with
  | none =>
    simp only [Option.bind_none]
    split
    · rw [compiled_after,hc]
      split <;> rfl
    · rfl
  | some p =>
    obtain ⟨hp,hm⟩ := proposed avail _ _ hc
    simp only [Option.bind_some,emit]
    cases hz : (payload e.result).1.map (publishSealedDelivery H) with
    | none => rfl
    | some y =>
      cases y with
      | error => rfl
      | ok out =>
        simp only [compiled_after,hc,Option.map_some,finish,hp,hm]
        split <;> rfl

theorem ordered_schedule (index : Index) {n : Nat} (x : Sample n) :
    outputs index avail x = (events index x).filterMap (ordered avail x.H) := by
  rw [outputs,show issue avail x.H = ordered avail x.H from funext (issue_ordered avail x.H)]

#print axioms compiled_after
#print axioms proposed
#print axioms issue_ordered
#print axioms ordered_schedule
end AspisE2E.F2Average.Checked
