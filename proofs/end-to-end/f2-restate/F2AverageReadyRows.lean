import F2AverageRouteWallet

/-! Preparation fails exactly when some unmasked delivery fails, without
a salt-index match, a compiler afterstate or an independence premise. -/
set_option autoImplicit false
noncomputable section
namespace AspisE2E.F2Average.Routing
open Classical F2Night F2Morning WitnessHardnessN1
open Aeneas.Std PTOP.R2L
open ManySpend.Multi (CompiledPayment)
open R0P (poseidonPermutation ownerKey nullifierHash)
attribute [local irreducible] R0P.poseidonPermutation buildTypedDelivery20

def original (k : Key) : ScheduleRecipe → SnapshotRecipe × Key × Key
  | .selected _ r => (r,ownerKey k,nullifierHash k r.fields.inputSalt)
  | .other pk nf r => (r,pk,nf)

def delivery (H : List U8 → DeliveryDigest) (k : Key) (r : ScheduleRecipe) :=
  let a := original k r
  a.1.delivery poseidonPermutation H a.2.1 a.2.2

theorem row_ready (H : List U8 → DeliveryDigest) (k : Key) (r : ScheduleRecipe)
    (compiled : I1.Compilation) :
    (r.build poseidonPermutation H (ownerKey k)).2.isSome = (delivery H k r).2.isSome := by
  cases r with
  | other pk nf r =>
    simp only [ScheduleRecipe.build,SnapshotRecipe.build,Option.isSome_map,buildSnapshotPublic20_isSome]
    rfl
  | selected i r =>
    simp only [ScheduleRecipe.build,SnapshotRecipe.build,Option.isSome_map,buildSnapshotPublic20_isSome]
    have h := (buildTypedDelivery20_replace poseidonPermutation H r.okRecipient r.okChange
      r.finishRecipient r.finishChange r.pool r.domain r.snapshot.next_pair_index.val (ownerKey k)
      (nullifierHash k r.fields.inputSalt) 0 r.fields r.template compiled).2
    have he := congrArg Option.isSome h
    simp only [Option.isSome_map] at he
    exact he

theorem failed_iff (cs : List CompiledPayment) (hn : 0 < cs.length)
    (rows : Fin cs.length → ScheduleRecipe) (H : List U8 → DeliveryDigest)
    (k : Key) (salts : List Key) :
    prepared cs hn rows H k salts = none ↔
      ∃ j, (delivery H k (rows j)).2 = none := by
  let attempts := fun i => (rows i).build poseidonPermutation H (ownerKey k)
  have he (i : Fin cs.length) : (attempts i).2.isSome = (delivery H k (rows i)).2.isSome :=
    row_ready H k (rows i) cs[i].compiled
  change (assemblePlan hn attempts).map (fun plan => PreparedWalletPlan.mk salts plan) = none ↔ _
  unfold assemblePlan
  split
  · rename_i hall
    constructor
    · intro h; contradiction
    · rintro ⟨i,hi⟩
      have h := hall i
      rw [he,hi] at h
      contradiction
  · rename_i h
    obtain ⟨i,hi⟩ := not_forall.mp h
    rw [he] at hi
    exact ⟨fun _ => ⟨i,by simpa using hi⟩,fun _ => rfl⟩

#print axioms row_ready
#print axioms failed_iff
end AspisE2E.F2Average.Routing
