import F2AverageSourceModel
import F2MorningSimulatorReady

/-! The compiled-source experiment already supplies one fixed public
availability function. Use this same function in the literal simulator. -/
set_option autoImplicit false
noncomputable section
namespace AspisE2E.F2Morning.Probe

open HonestCall F2Average
open ManySpend ManySpend.Multi ManySpend.RrFix
open PTOP.R2L PTOP.Satisfier PVSim.Causal
open PTOP.AspisPrivacyCertificate50P (PC50)
open AspisV8R19.SourceDuplexStep (State)
open V1Close (PublicProtocol)

attribute [local instance] FieldInstance54.m31PrimeFact FieldInstance54.cm31Rootless FieldInstance54.qm31Rootless
attribute [local irreducible] Compile.unissuedPublic CompileB.sourceTerminal compiledRow

/-- For every supported compiler row the existing source configuration
provides exactly the readiness seen by the simulator's eight attempts. -/
theorem source_code_ready {n : Nat} (avail : Nat → Fin 16 → Bool)
    (Phi : Law (Source.Ready avail n)) (i : Source.Ready avail n) (hi : i ∈ Phi.weights.map Prod.fst)
    (j : Fin (Source.entries avail i).length)
    (P : PublicProtocol Compile.maskPivot F E) (serialize : Serializer8)
    (x : AspisRR.Public) (st : WalletStore) (pc : PC50) (tape : SimulatorTape P) :
    publicCode P (compiledRow (Source.entries avail i)[j]).ready serialize x st pc tape =
      publicCode P (fun _ => avail) serialize x st pc tape := by
  apply publicCode_ready
  intro k hk
  have he : (compiledRow (Source.entries avail i)[j]).ready =
      fun _ t => ((Source.entries avail i)[j].effects.data t).available :=
    compiledRow_ready_eq _ _ (fun _ => rfl)
  rw [he]
  exact Source.hA_avail avail Phi i hi j ⟨k, hk⟩

#print axioms source_code_ready
end AspisE2E.F2Morning.Probe
