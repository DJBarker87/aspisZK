import AspisVaultNoAdministrativeCpi
import AspisVaultConfiguration

namespace AspisRefine.Pool.VaultConfig
open Aeneas Aeneas.Std AspisX2 Logged28

/-- Configuration projection only: token amounts and lamports are deliberately
absent. This file does not express conservation. -/
structure Image where
  programOwner : solana_pubkey.Pubkey
  authority : solana_pubkey.Pubkey
  hasDelegate : Bool
  delegatedAmount : Nat
  hasCloseAuthority : Bool
  isNative : Bool
  live : Bool

def imageOf (owner : solana_pubkey.Pubkey) (token : vault.LegacyTokenAccountV1) : Image :=
  ⟨owner,token.authority,token.has_delegate,token.delegated_amount.val,
    token.has_close_authority,token.is_native,true⟩

def Configured (tokenProgram pda : solana_pubkey.Pubkey) (image : Image) : Prop :=
  image.programOwner = tokenProgram ∧ image.authority = pda ∧
  image.hasDelegate = false ∧ image.delegatedAmount = 0 ∧
  image.hasCloseAuthority = false ∧ image.isNative = false ∧ image.live = true

theorem decoded_configured (owner pda : solana_pubkey.Pubkey) (token : vault.LegacyTokenAccountV1)
    (ha : token.authority = pda) (hc : Clean token) : Configured owner pda (imageOf owner token) := by
  rcases hc with ⟨hd,hamount,hclose,hnative⟩
  refine ⟨rfl,ha,hd,?_,hclose,hnative,rfl⟩
  change token.delegated_amount.val = 0
  rw [hamount]
  rfl

/-- Overapproximation of legacy SPL authorization. When a delegate or close
authority is present, this relation permits ANY signer. Consequently the proof
uses their absence, without presuming an unparsed authority key. -/
def CanAuthorize (before : Image) (signer : solana_pubkey.Pubkey) : Prop :=
  signer = before.authority ∨ before.hasDelegate = true ∨ before.hasCloseAuthority = true

/-- Configuration-effect abstraction for the adopted SPL/RUNTIME rows.
`unchanged` includes transfers, balance/rent effects, failed calls and rollback.
`poolAdmin` retains the ACTUAL logged instruction and its decoded opcode.
`outsideAdmin` permits arbitrary configuration changes when a non-Pool-PDA
signer can authorize them. It deliberately overapproximates each admin effect.
The concrete validator/deployment interpretation is the named hypothesis below. -/
inductive Step {R : Type} (pda : solana_pubkey.Pubkey) (log : List (CallRecord R)) : Image → Image → Prop
  | unchanged (image : Image) : Step pda log image image
  | poolAdmin (before after : Image) (entry : CallRecord R)
      (member : entry ∈ log) (admin : Administrative (instruction entry)) : Step pda log before after
  | outsideAdmin (before after : Image) (signer : solana_pubkey.Pubkey)
      (authorized : CanAuthorize before signer) (notPda : signer ≠ pda) : Step pda log before after

/-- RuntimeFaithful31-style persistence boundary, NOT an adopted row: the
complete physical interval is represented by the configuration-effect trace.
The log must cover ALL Pool invocations in the interval, including ancestors
of forwarded PDA signatures and all relevant deployed Pool versions. The
projection includes live/closed status and account program ownership.
This hypothesis supplies execution fidelity, never the configuration invariant. -/
def RuntimeFaithful31 {Physical R : Type} (physicalStep : Physical → Physical → Prop)
    (read : Physical → Image) (pda : solana_pubkey.Pubkey) (log : List (CallRecord R)) : Prop :=
  ∀ before after, physicalStep before after →
    Relation.ReflTransGen (Step pda log) (read before) (read after)

theorem step_preserves {R : Type} (tokenProgram pda : solana_pubkey.Pubkey)
    (log : List (CallRecord R)) (noAdmin : ∀ entry ∈ log, ¬ Administrative (instruction entry))
    (before after : Image) (hc : Configured tokenProgram pda before) (hs : Step pda log before after) :
    Configured tokenProgram pda after := by
  cases hs with
  | unchanged => exact hc
  | poolAdmin before after entry member admin => exact False.elim (noAdmin entry member admin)
  | outsideAdmin before after signer authorized notPda =>
    rcases hc with ⟨howner,ha,hd,hamount,hclose,hnative,hlive⟩
    rcases authorized with he | he | he
    · exact False.elim (notPda (he.trans ha))
    · rw [hd] at he
      contradiction
    · rw [hclose] at he
      contradiction

theorem trace_preserves {R : Type} (tokenProgram pda : solana_pubkey.Pubkey)
    (log : List (CallRecord R)) (noAdmin : ∀ entry ∈ log, ¬ Administrative (instruction entry))
    (before after : Image) (hc : Configured tokenProgram pda before)
    (trace : Relation.ReflTransGen (Step pda log) before after) : Configured tokenProgram pda after := by
  induction trace with
  | refl => exact hc
  | @tail middle after trace step ih => exact step_preserves tokenProgram pda log noAdmin middle after ih step

/-- Conditional persistence over the complete physical interval. The source
log restriction is an explicit theorem input to be supplied by the four emitted
handler proofs; RuntimeFaithful31 remains an execution/deployment obligation. -/
theorem physical_persistence {Physical R : Type} (physicalStep : Physical → Physical → Prop)
    (read : Physical → Image) (tokenProgram pda : solana_pubkey.Pubkey) (log : List (CallRecord R))
    (faithful : RuntimeFaithful31 physicalStep read pda log)
    (noAdmin : ∀ entry ∈ log, ¬ Administrative (instruction entry))
    (before after : Physical) (base : Configured tokenProgram pda (read before))
    (run : physicalStep before after) : Configured tokenProgram pda (read after) :=
  trace_preserves tokenProgram pda log noAdmin _ _ base (faithful before after run)

#check @decoded_configured
#print axioms decoded_configured
#check @step_preserves
#print axioms step_preserves
#check @trace_preserves
#print axioms trace_preserves
#check @physical_persistence
#print axioms physical_persistence
end AspisRefine.Pool.VaultConfig
