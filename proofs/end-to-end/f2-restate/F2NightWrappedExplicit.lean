import F2NightWrappedCall
import F2CountCampaign

/-! Embed the original model campaign into the explicit journal compiler.
The embedding preserves the adaptive callbacks and introduces zero KDF nodes. -/
set_option autoImplicit false
noncomputable section

namespace AspisE2E.F2Night

open HonestCall AspisRREnv AspisRR.RustGame AspisRROwnFree
open AspisE2E.F2Count
open AspisE2E.WitnessHardnessN1 (Key)
open AspisRRPageOut (pageOutBudget)
open AspisRRPageOut2Call (pageOutMaskWrap2 pageOutMaskWrap2_inClass)
open AspisRRIdxGame (WireI untag_inClass)
open AspisRRIdxFinal (ownTriv)
open AspisV8R19.DuplexFrames (Bytes)
open AspisV8R19.SourceDuplexStep (State)
open ManySpend.Multi (CompiledPayment)

variable {Public Witness Request Publication Q A Ctx : Type}

/-- Explicit syntax for the six original campaign constructors. In particular,
the submit code and both of its possible continuations are kept. -/
def explicitModel : Campaign Public Witness Request Publication Q A Ctx →
    Explicit Public Witness Request Publication Q A Ctx
  | .stop b => .stop b
  | .ask q next => .ask q (fun a => explicitModel (next a))
  | .call r deliver next => .call r deliver (fun reply => explicitModel (next reply))
  | .prove x w next => .prove x w (fun reply => explicitModel (next reply))
  | .submit code next => .submit code (fun verdict => explicitModel (next verdict))
  | .advance c next => .advance c (explicitModel next)

theorem forget_explicitModel (F : Point → Key)
    (C : Campaign Public Witness Request Publication Q A Ctx) :
    forget F (explicitModel C) = C := by
  induction C <;> simp only [explicitModel, forget, *]

theorem within_explicitModel_zero (C : Campaign Public Witness Request Publication Q A Ctx) :
    Within (explicitModel C) 0 := by
  induction C <;> simp [explicitModel, Within, *]

section Wrapped

variable {W V U : Type}
variable (own : WrapperOwn W) (tag : State → Nat)
variable (pubOf : AspisRefine.Stage2.EntryContext → WrappedWire)
variable (adm : AspisRefine.Stage2.EntryContext → Bool)
variable (post : CompiledPayment → WireI → Program Bytes State (Reply WireI))
variable (schedule : List CompiledPayment) (fallback : Fin schedule.length)
variable (allowed : Unit → ManySpend.Request → Prop)
variable (allowedDec : ∀ c r, Decidable (allowed c r))
variable (rngCap : Nat → Nat) (aCap : Nat) (ioOk : U → Bool) (ioNext : U → U)

theorem wrappedModel_inClass (b : Budget) (C : WrappedSource W) (idx : Nat) (u : U)
    (hC : OwnInClass own b C) :
    InClass (pageOutBudget b) (wrappedModel (V := V) own tag pubOf adm
      (pageOutMaskWrap2 post schedule fallback allowed allowedDec rngCap aCap ioOk ioNext C idx u)) := by
  unfold wrappedModel
  apply inClass_toModel
  apply ctxInClass_inlineFree
  apply untag_inClass
  exact pageOutMaskWrap2_inClass post schedule fallback allowed allowedDec rngCap aCap
    ioOk ioNext own b C idx u hC

end Wrapped

#print axioms forget_explicitModel
#print axioms within_explicitModel_zero
#print axioms wrappedModel_inClass
end AspisE2E.F2Night
