import AspisRRSalt147View
import AspisRRSalt148Stopped

set_option autoImplicit false
noncomputable section
namespace AspisRR.RoundSalt148
open FS FS2 AspisV8PairedCommitment AspisR1
open AspisV8R19.DuplexFrames AspisV8R19.SourceDuplexStep
open AspisV8R19.MemoizedProgramLaw AspisV8R19.OracleProgramOps
open PVSim.Round23 PVSim.Round23.Provenance
open AspisRR.RoundSalt8 AspisRR.RoundSalt46 AspisRR.RoundSalt143
open AspisRR.RoundSalt144 AspisRR.RoundSalt145 AspisRR.RoundSalt146 AspisRR.RoundSalt147

/-- The oracle prefix that fixes a selected family's actual payload. It stops
before that family is read. Installed salts are explicit product coordinates. -/
def payloadPrefix {Private : Type} {n : Nat} (D : OrderedData Private)
    (v : Values n) (m : Fin n) (k : Fin 8) (f : Fin 3) :
    Program Bytes State (Nat → Bytes) :=
  let p := D.privateInput m.val k.val
  if f = 0 then .done (D.pay m.val k.val p 0 []) else
  bind (program nodeC
    (famAddr 0 (D.pay m.val k.val p 0 []) (familySalt (saltsAt v m k 0))) 18 0) fun r0 =>
  if f = 1 then .done (D.pay m.val k.val p 1 [r0]) else
  bind (program nodeC
    (famAddr 1 (D.pay m.val k.val p 1 [r0]) (familySalt (saltsAt v m k 1))) 18 0) fun r1 =>
  bind (receivedTranscript (D.transcript m.val k.val p r0 r1)) fun cs =>
    .done (D.pay m.val k.val p 2 ([r0,r1] ++ cs))

/-- The selected payload is computed by this prefix of the actual ordered
materialisation, including the received adaptive squeeze answers. -/
theorem payload_prefix_actual {Private : Type} {n : Nat} (D : OrderedData Private)
    (v : Values n) (m : Fin n) (k : Fin 8) (f : Fin 3) (H : Bytes → State) :
    (eval H (payloadPrefix D v m k f)).2 = selectedPayload D v m k f H := by
  have h10 : (1 : Fin 3) ≠ 0 := by decide
  by_cases h0 : f = 0
  · simp only [payloadPrefix, selectedPayload, familyAt, builtAt, installedTrace,
      h0, ite_true, eval]
  · by_cases h1 : f = 1 <;>
      simp only [payloadPrefix, selectedPayload, familyAt, builtAt, installedTrace,
        h0, h1, h10, ite_true, ite_false, eval_bind, eval] <;> rfl

#print axioms payload_prefix_actual
end AspisRR.RoundSalt148
end
