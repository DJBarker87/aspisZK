import F2AverageBrowserTransfer

set_option autoImplicit false
noncomputable section
namespace AspisE2E.F2Average.Browser
open Classical F2Night F2Morning WitnessHardnessN1
open Aeneas.Std
open IdealKeyRecovery ExtractorCost F2CountExt
open F2WitnessIdeal (run_bind qs_bind)
open R0P (poseidonPermutation)
open AspisV8R15.ExactTowerBase (M31Exact)
attribute [local irreducible] R0P.poseidonPermutation

open F2Fac (wordsOf)
open Checked (Job)
open PTOP.R2L
attribute [local irreducible] R0P.ownerKey R0P.nullifierHash R0P.noteCommitment wordsOf

def amount (n : Note) : U32 := U32.ofNatCore n.value.val (by
  change n.value.val < 2^32
  have := n.value.isLt
  omega)

def cm (n : Note) := wordsOf (R0P.noteCommitment n.owner n.value.val 77 n.salt)

def opening (n : Note) : Checked.Opening :=
  ⟨Checked.encoded (wordsOf n.owner), amount n, 77#u32, Checked.encoded (wordsOf n.salt)⟩

structure Template where
  q : Source.Input
  primitives : NoteSealPrimitives
  pk : ExactBytes 1216
  key : ExactBytes 32

def request (y : Choice) (b : Template) (k : Key) : Option Source.Request :=
  let nf := wordsOf (R0P.nullifierHash k y.input.salt)
  let c := y.change
  let q := b.q
  match q.request,y.recipient with
    | .transfer p w,some r =>
      let input := {w.input with pair := {w.input.pair with
        nullifier_key := wordsOf k, salt := wordsOf y.input.salt, value := amount y.input}}
      let recipient := {w.recipient with owner_key := wordsOf r.owner, salt := wordsOf r.salt, value := amount r}
      let change := {w.change with owner_key := wordsOf c.owner, salt := wordsOf c.salt, value := amount c}
      some (Source.Request.transfer {p with nullifier := nf, asset_id := 77#u32, recipient_commitment := cm r, change_commitment := cm c} {w with input,recipient,change})
    | .withdraw p w,none =>
      let input := {w.input with pair := {w.input.pair with
        nullifier_key := wordsOf k, salt := wordsOf y.input.salt, value := amount y.input}}
      let change := {w.change with owner_key := wordsOf c.owner, salt := wordsOf c.salt, value := amount c}
      some (Source.Request.withdraw {p with nullifier := nf, asset_id := 77#u32, change_commitment := cm c} {w with input,change})
    | _,_ => none
def assemble (y : Choice) (b : Template) : Option Job :=
  y.input.key.bind fun k =>
    if R0P.ownerKey k = y.input.owner then
      (request y b k).map fun req =>
        ⟨{b.q with request := req,mode := .bind},b.primitives,
          y.recipient.map (fun r => (opening r,b.pk)),opening y.change,b.key⟩
    else none

def matchesInput (k : Key) (input : Note) : Source.Request → Prop
  | .transfer p w => w.input.pair.nullifier_key = wordsOf k ∧
    w.input.pair.salt = wordsOf input.salt ∧ w.input.pair.value = amount input ∧
    p.nullifier = wordsOf (R0P.nullifierHash k input.salt)
  | .withdraw p w => w.input.pair.nullifier_key = wordsOf k ∧
    w.input.pair.salt = wordsOf input.salt ∧ w.input.pair.value = amount input ∧
    p.nullifier = wordsOf (R0P.nullifierHash k input.salt)


end AspisE2E.F2Average.Browser
