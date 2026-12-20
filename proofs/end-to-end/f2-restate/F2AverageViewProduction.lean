import F2AverageViewTagged

set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace AspisE2E.F2Average.Sim
open F2Morning HonestCall
open ManySpend ManySpend.FiniteLaw ManySpend.PublicSampler
open PTOP.AspisPrivacyCertificate50P (PC50)
open AspisV8R19.DuplexFrames (Bytes)
open AspisV8R19.SourceDuplexStep (State)
open V1Close (PublicProtocol)
open AspisRR.RealWitnessGame
open Classical

open F2Keyed WitnessHardnessN1 F2Law
open ManySpend.Multi (CompiledPayment compiledRows)
open AspisRRFastDec
open PTOP.Satisfier (walletNu)
open AspisRRIdxLaw (wallet_keysTag muTag nuTag)
open PTOP.R2L
attribute [local instance] FieldInstance54.m31PrimeFact FieldInstance54.cm31Rootless FieldInstance54.qm31Rootless

abbrev Protocols := Σ m : Nat, Fin m → PublicProtocol Compile.maskPivot PTOP.Satisfier.F PTOP.Satisfier.E

def rows (c : Protocols) := c.2

def wallet (s : Equiv.Perm State) :=
  PublicCampaign.walletLaw (muTag s walletNu) (nuTag s walletNu) (wallet_keysTag s)

variable {I A : Type} (sched : I → List CompiledPayment)
    (rest : ∀ i, MultiCampaign.Rest (MultiTable.protocols (compiledRows (sched i))))
    (b : Budget) (dom : Finset Bytes) (s : Equiv.Perm State) (coins : Bank.Coins)
    (outer : I → A)

def protocolsAt (i : I) : Protocols :=
  ⟨(sched i).length, MultiTable.protocols (compiledRows (sched i))⟩

def auxiliary (w : Σ i, TapeDraw sched i) : A × Tagged rows :=
  tagged rows (protocolsAt sched) outer w.1 w.2

def inputs (i : I) : A × Info rows dom :=
  info rows dom (protocolsAt sched) rest outer i

theorem draw_profile (i : I) (test : A × Tagged rows → Prop) :
    (drawLaw sched rest b dom s coins i).mass (fun d => test (auxiliary sched outer ⟨i,d⟩)) =
      conditional rows dom b.calls (wallet s) (inputs sched rest dom outer i) test :=
  profile rows dom b.calls (wallet s) (protocolsAt sched) rest outer i test

theorem draw_uniform_iff (Phi : Law I) (key : I → Key) :
    KeyUniformIndep (Law.sigmaD Phi (drawLaw sched rest b dom s coins))
      (fun w => key w.1) (auxiliary sched outer) ↔
    KeyUniformIndep Phi key (inputs sched rest dom outer) :=
  tagged_uniform_iff rows dom b.calls (wallet s) Phi (protocolsAt sched) rest outer key

theorem auxiliary_view (w : Σ i, TapeDraw sched i) :
    (auxiliary sched outer w).2.2 = wview w.2 := rfl

#print axioms draw_profile
#print axioms draw_uniform_iff
#print axioms auxiliary_view

end AspisE2E.F2Average.Sim
