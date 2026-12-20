import F2AverageSealPool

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

inductive WalletError where
  | invalidBinding
  | invalidCommitment
  | invalidValue
  | failed

def refusal : Refusal → WalletError
  | .binding | .opening => .invalidBinding
  | .value => .invalidValue
  | .commitment => .invalidCommitment

def visible : Failure → WalletError
  | .pair | .shape => .invalidBinding
  | .recipient e | .change e => refusal e
  | .recipientSeal _ | .changeSeal _ => .failed

def widths (j : Job) : Outcome → List Nat
  | .error .pair | .error .shape | .error (.recipient _) => []
  | .error (.recipientSeal _) => [64]
  | .error (.change _) => if j.recipient.isSome then [64] else []
  | .error (.changeSeal _) | .ok _ => if j.recipient.isSome then [64,24] else [24]

theorem complete (j : Job) (idx : U64) (raw : List RawFillCell) (hlen : 2 ≤ raw.length) :
    let r := (cursor j idx raw).1
    ∃ out, r.1 = some out ∧ r.2.map Prod.fst = widths j out := by
  obtain _|⟨x,_|⟨y,ys⟩⟩ := raw
  · contradiction
  · contradiction
  unfold cursor program
  dsimp only
  split
  · exact ⟨_,rfl,rfl⟩
  · cases hr : j.recipient with
    | none =>
      cases hm : (fields j.q.request).recipient with
      | some => exact ⟨_,rfl,rfl⟩
      | none =>
        cases hc : prepareNote (fields j.q.request) (2*idx.val) (fields j.q.request).change
            j.change with
        | error => simp [changeStage,hc,runEntropyCursor,widths,hr]
        | ok c =>
          cases hb : sealChangePayload j.primitives c j.key (x 24) <;>
            simp [changeStage,hc,runEntropyCursor,hb,widths,hr]
    | some pair =>
      rcases pair with ⟨o,pk⟩
      cases hm : (fields j.q.request).recipient with
      | none => exact ⟨_,rfl,rfl⟩
      | some cm =>
        cases hp : prepareNote (fields j.q.request) (2*idx.val) cm o with
        | error => simp [hp,runEntropyCursor,widths]
        | ok p =>
          cases ht : sealRecipientPrimitives j.primitives p pk (x 64) with
          | error => simp [hp,ht,runEntropyCursor,widths]
          | ok ct =>
            cases hc : prepareNote (fields j.q.request) (2*idx.val+1) (fields j.q.request).change
                j.change with
            | error => simp [hp,ht,runEntropyCursor,changeStage,hc,widths,hr]
            | ok c =>
              cases hb : sealChangePayload j.primitives c j.key (y 24) <;>
                simp [hp,ht,changeStage,hc,runEntropyCursor,hb,widths,hr]

#print axioms complete
end AspisE2E.F2Average.Checked
