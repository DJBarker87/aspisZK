import F2AverageSealProgram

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

/-- Used only by the emission projection. The controller retains the full receipt. -/
def payload (r : Receipt) : Native.Receipt :=
  (match r.1 with
    | some (.ok d) => some (.ok d)
    | _ => none, r.2)

def material (j : Job) (idx : U64) (a : Native.Action) :=
  let f := fields j.q.request
  a.primitives = j.primitives ∧ a.key = j.key ∧
  prepareNote f (2 * idx.val + if f.recipient.isSome then 1 else 0) f.change j.change =
    .ok a.change ∧
  match j.recipient,f.recipient,a.recipient with
  | none,none,none => True
  | some (o,pk),some cm,some (input,k) =>
    k = pk ∧ prepareNote f (2 * idx.val) cm o = .ok input
  | _,_,_ => False

theorem successful (j : Job) (idx : U64) (raw : List RawFillCell)
    (hs : Native.success (payload (cursor j idx raw).1)) :
    idx.val < 524288 ∧ ∃ a, material j idx a ∧
      runEntropyCursor 2 a.program raw =
        (payload (cursor j idx raw).1,(cursor j idx raw).2) := by
  have hi : idx.val < 524288 := by
    by_contra hn
    obtain ⟨e,he⟩ := upper j idx raw (Nat.le_of_not_gt hn)
    rw [he] at hs
    obtain ⟨d,hd⟩ := hs
    contradiction
  refine ⟨hi,?_⟩
  obtain ⟨d,hd⟩ := hs
  have hl : ¬ idx.val ≥ 1048576 := by omega
  cases hr : j.recipient with
  | none =>
    cases hm : (fields j.q.request).recipient with
    | some cm => simp [payload,cursor,program,hl,hr,hm,runEntropyCursor] at hd
    | none =>
      cases hc : prepareNote (fields j.q.request) (2*idx.val) (fields j.q.request).change
          j.change with
      | error e => simp [payload,cursor,program,hl,hr,hm,changeStage,hc,runEntropyCursor] at hd
      | ok c =>
        refine ⟨⟨j.primitives,none,c,j.key⟩,?_,?_⟩
        · simp [material,hr,hm,hc]
        · cases raw with
          | nil => simp [payload,cursor,program,hl,hr,hm,changeStage,hc,runEntropyCursor] at hd
          | cons x xs =>
            cases hb : sealChangePayload j.primitives c j.key (x 24) <;>
              simp [payload,cursor,program,hl,hr,hm,changeStage,hc,runEntropyCursor,hb,
                Native.Action.program,nativeSealFillProgram,nativeChangeFillProgram,Except.map] at hd ⊢
  | some pair =>
    rcases pair with ⟨o,pk⟩
    cases hm : (fields j.q.request).recipient with
    | none => simp [payload,cursor,program,hl,hr,hm,runEntropyCursor] at hd
    | some cm =>
      cases hp : prepareNote (fields j.q.request) (2*idx.val) cm o with
      | error => simp [payload,cursor,program,hl,hr,hm,hp,runEntropyCursor] at hd
      | ok p =>
        cases raw with
        | nil => simp [payload,cursor,program,hl,hr,hm,hp,runEntropyCursor] at hd
        | cons x xs =>
          cases ht : sealRecipientPrimitives j.primitives p pk (x 64) with
          | error => simp [payload,cursor,program,hl,hr,hm,hp,ht,runEntropyCursor] at hd
          | ok ct =>
            cases hc : prepareNote (fields j.q.request) (2*idx.val+1) (fields j.q.request).change
                j.change with
            | error => simp [payload,cursor,program,hl,hr,hm,hp,ht,runEntropyCursor,changeStage,hc] at hd
            | ok c =>
              refine ⟨⟨j.primitives,some (p,pk),c,j.key⟩,?_,?_⟩
              · simp [material,hr,hm,hc,hp]
              · cases xs with
                | nil => simp [payload,cursor,program,hl,hr,hm,hp,ht,runEntropyCursor,changeStage,hc] at hd
                | cons y ys =>
                  cases hb : sealChangePayload j.primitives c j.key (y 24) <;>
                    simp [payload,cursor,program,hl,hr,hm,hp,ht,changeStage,hc,runEntropyCursor,hb,
                      Native.Action.program,nativeSealFillProgram,nativeChangeFillProgram,Except.map] at hd ⊢

#print axioms successful
end AspisE2E.F2Average.Checked
