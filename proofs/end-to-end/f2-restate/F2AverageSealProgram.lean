import F2AverageSealInput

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

abbrev Outcome := Except Failure DeliveryPayload
abbrev Receipt := EntropyReceipt RawFillCell Outcome
abbrev Program := HonestCall.Program Nat RawFillCell Outcome

def changeStage (j : Job) (leaf : Nat) (rc : Option RecipientCipher) : Program :=
  let f := fields j.q.request
  match prepareNote f leaf f.change j.change with
  | .error e => .done (.error (.change e))
  | .ok input =>
    .ask 24 fun cell =>
      match sealChangePayload j.primitives input j.key (cell 24) with
      | .error e => .done (.error (.changeSeal e))
      | .ok body => .done (.ok (rc,body))

def program (j : Job) (idx : U64) : Program :=
  let f := fields j.q.request
  if idx.val ≥ 1048576 then .done (.error .pair)
  else
    match j.recipient,f.recipient with
    | none,none => changeStage j (2 * idx.val) none
    | some (o,pk),some cm =>
      match prepareNote f (2 * idx.val) cm o with
      | .error e => .done (.error (.recipient e))
      | .ok input =>
        .ask 64 fun cell =>
          match sealRecipientPrimitives j.primitives input pk (cell 64) with
          | .error e => .done (.error (.recipientSeal e))
          | .ok ct => changeStage j (2 * idx.val + 1) (some ct)
    | _,_ => .done (.error .shape)

def cursor (j : Job) (idx : U64) (raw : List RawFillCell) :=
  runEntropyCursor 2 (program j idx) raw

theorem upper (j : Job) (idx : U64) (raw : List RawFillCell) (hi : 524288 ≤ idx.val) :
    ∃ e, cursor j idx raw = ((some (.error e),[]),raw) := by
  have hn : ¬ 2 * idx.val < 1048576 := by omega
  unfold cursor program
  dsimp only
  split
  · exact ⟨.pair,rfl⟩
  · split
    · simp only [changeStage,prepareNote,dite_eq_right hn]
      exact ⟨.change .binding,rfl⟩
    · simp only [prepareNote,dite_eq_right hn]
      exact ⟨.recipient .binding,rfl⟩
    · exact ⟨.shape,rfl⟩

theorem between (j : Job) (idx : U64) (hi : idx.val < 1048576)
    (o : Opening) (pk : ExactBytes 1216) (cm : Words) (input : NoteSealInput)
    (x : RawFillCell) (xs : List RawFillCell) (ct : RecipientCipher) (e : Refusal)
    (hr : j.recipient = some (o,pk)) (hcm : (fields j.q.request).recipient = some cm)
    (hin : prepareNote (fields j.q.request) (2*idx.val) cm o = .ok input)
    (hout : sealRecipientPrimitives j.primitives input pk (x 64) = .ok ct)
    (hc : prepareNote (fields j.q.request) (2*idx.val + 1) (fields j.q.request).change
      j.change = .error e) :
    cursor j idx (x :: xs) = ((some (.error (.change e)),[(64,x)]),xs) := by
  simp only [cursor,program,ite_eq_right (Nat.not_le.mpr hi),hr,hcm,hin,
    runEntropyCursor,hout,changeStage,hc]

#print axioms upper
#print axioms between
end AspisE2E.F2Average.Checked
