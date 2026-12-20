import F2MorningSelectedCall
import F2MorningPublicRowDraw

/-! Direct attachment to the counted driver's allowed call branch.
The selected call keeps the exact journal, store, reads and patches. -/
set_option autoImplicit false
set_option maxRecDepth 8192
noncomputable section
namespace AspisE2E.F2Morning.Probe

open HonestCall HonestCall.Rev2 AspisRR.RealWitnessGame
open AspisE2E.F2Count AspisE2E.F2Reduction
open ManySpend ManySpend.Multi ManySpend.FiniteLaw ManySpend.AdaptivePublic
open PTOP.AspisPrivacyCertificate50P (PC50)
open PVSim.Causal
open AspisV8R19.DuplexFrames (Bytes)
open AspisV8R19.SourceDuplexStep (State)

variable {K E : Type} [Field K] [Field E] [Fintype K] [Fintype E] {pivot : Fin 10 → Bool}
variable {m : Nat} (rows : Fin m → Row pivot K E) (fallback : Fin m) (entry : Nat → Fin m)
variable (serialize : Serializer8)
private abbrev Pub := ManySpend2.AspisPublication.Publication
private abbrev Script (K : Type) := Explicit AspisRR.Public (ManySpend.Witness K) Request Pub Bytes State Unit

variable (RP : ProgProvider Unit AspisRR.Public (ManySpend.Witness K) Request Pub Bytes State Unit
  WalletStore WalletStore (MultiTable.Seed rows) PC50 (MultiTable.SimSample rows))
variable (env : Environment AspisRR.Public (ManySpend.Witness K) Pub Bytes State Unit (MultiTable.Seed rows))

/-- Equality of the query program, before running any of the remaining
KDF instructions. The originally handed statement is kept in order. -/
theorem compileJ_allowed_selected
    (hdistinct : Function.Injective (fun j => (rows j).publicInput))
    (hPhase : RP.simulateP = MultiRpl.phases rows fallback serialize)
    (v : WView Bytes State (MultiTable.Seed rows)) (x0 : AspisRR.Public)
    (r : Request) (hRoute : Allowed (schedulePolicy rows entry) r) (hAllowed : RP.base.allowed () r)
    (deliver : Bool) (next : Option (Reply Pub) → Script K)
    (st ss : WalletStore) (i j o : Nat) (s : OracleState Bytes State)
    (O : Unit × Request → Option AspisRR.Public) (hO : O ((),r) = some r.publicInput) :
    let rowIndex := entry r.note
    let row := rows rowIndex
    let t := (selectedCall row.protocol row.ready serialize i r.publicInput ss
      (v.simSamplerCoins i).simCoins ((v.simSamplerCoins i).tapes rowIndex)).runFrom v.oracle s
    let cont := compileJ RP env v x0 (next (if deliver then some t.result.1 else none))
      () st t.result.2 (i+1) j o t.final
    let mapped := push cont (fun z => ⟨z.result,
      .inl (.event (.request i r r.publicInput)) :: .inl (.event (.checked i r.publicInput true)) ::
        (t.journal ++ (.inl (.event (.replyReturned i t.result.1 deliver)) :: z.journal)), z.final⟩)
    (compileJ RP env v x0 (.call r deliver next) () st ss i j o s).toKQ O =
      (mapped.toKQ O).map (fun z => (z.1, r.publicInput :: z.2)) := by
  intro rowIndex row t cont mapped
  letI := RP.base.allowedDecidable () r
  rw [compileJ, ite_eq_left (decide_eq_true hAllowed), Inter.toKQ, hO]
  have hp := simPhaseCall_selected rows fallback entry hdistinct serialize i r ss hRoute RP hPhase
      (v.simSamplerCoins i) (v.simCodeCoins i)
  dsimp only [Option.getD, Option.toList]
  rw [hp]
  rfl

/-- A refused call uses no selected row tape and keeps the two stores
and shared oracle state that it received. -/
theorem compileJ_refused_step
    (v : WView Bytes State (MultiTable.Seed rows)) (x0 : AspisRR.Public)
    (r : Request) (hRefused : ¬ RP.base.allowed () r)
    (deliver : Bool) (next : Option (Reply Pub) → Script K)
    (st ss : WalletStore) (i j o : Nat) (s : OracleState Bytes State) :
    compileJ RP env v x0 (.call r deliver next) () st ss i j o s =
      push (compileJ RP env v x0 (next (if deliver then some none else none)) () st ss (i+1) j o s)
        (fun z => ⟨z.result, .inl (.event (.request i r x0)) :: .inl (.event (.checked i x0 false)) ::
          .inl (.event (.replyReturned i none deliver)) :: z.journal, z.final⟩) := by
  letI := RP.base.allowedDecidable () r
  rw [compileJ]
  simp only [decide_eq_false hRefused, Bool.false_eq_true, ↓reduceIte]

#print axioms compileJ_allowed_selected
#print axioms compileJ_refused_step
end AspisE2E.F2Morning.Probe
