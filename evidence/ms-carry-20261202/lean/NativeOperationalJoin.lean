import ManySpendObligations
import HonestCallExecutionLemmas
import AspisPrivacyCertificate62n1

/-! Abstract interpreter congruence, with the concrete call kept opaque. -/
set_option autoImplicit false
noncomputable section
namespace ManySpend.OperationalJoin
open AspisV8R19.DuplexFrames AspisV8R19.SourceDuplexStep
open AspisV8R19.MemoizedProgramLaw AspisV8R19.OracleProgramOps
open PVSim.Causal PVSim.Prelude
open PTOP.ComposeArithmetic18P PTOP.ComposeArithmetic22P PTOP.ComposeArithmetic23P
open PTOP.AspisPrivacyCertificate50P PTOP.AspisPrivacyCertificate57fP PTOP.AspisPrivacyCertificate58dP
open PTOP.ComposeFactor33P PTOP.ComposeStaged32P

/-- Conversion and interface lifting preserve every native read, in order. -/
theorem run_convert {R Public Request Publication Ctx : Type} (p : NativeProgram Bytes State R)
    (H : Bytes → State) (origin : HonestCall.Origin) :
    (HonestCall.lift (Public := Public) (Request := Request) (Publication := Publication)
      (Ctx := Ctx) origin (convert p)).run H =
      ((eval H p).2, (eval H p).1.map (fun qa => HonestCall.Entry.read origin qa.1 qa.2)) := by
  induction p with
  | done r => rfl
  | ask q next ih => simp only [convert, HonestCall.lift, HonestCall.Trace.run, eval, ih, List.map_cons]

/-- A record followed by a pure receipt map changes no asks. -/
theorem run_receipt {R T Public Request Publication Ctx : Type} (p : NativeProgram Bytes State R)
    (H : Bytes → State) (origin : HonestCall.Origin) (f : List (Bytes × State) × R → T) :
    (HonestCall.lift (Public := Public) (Request := Request) (Publication := Publication)
      (Ctx := Ctx) origin ((convert (PVSim.Causal.record p)).bind (fun z => .done (f z)))).run H =
      (f (eval H p), (eval H p).1.map (fun qa => HonestCall.Entry.read origin qa.1 qa.2)) := by
  rw [HonestCall.lift_bind, HonestCall.run_bind, run_convert]
  simp only [record_eval, HonestCall.lift, HonestCall.Trace.run, List.append_nil]

/-- The labelled model and the native provider use the same guarded program. -/
theorem guarded_program {C D : Type} (s : CallInputs21 C D) (store : Store) :
    erase33 (guarded33 s store) = honestCallGuarded21 s store :=
  (erase_guarded33 s store).trans (guarded_fallback32 s store)

variable {F E : Type} [Field F] [Field E] [Fintype F] [Fintype E]
variable (pivot : Fin 10 → Bool)
  (g : PTOP.SpecAttempt.Public F E (SemanticChallenges22 F) 10 64 22)
  (base : Subfield F)
  (layout : TraceLayoutObligation23 pivot g (PTOP.TraceModelP.elig pivot g) (PTOP.TraceModelP.depR pivot g))
  (words : CanonicalWords18 base) (tower : PTOP.LinkModel.TowerBasis base)
  (ext : _root_.Equiv PVSim.Causal.E5 E)
  (terminal : (Fin 3 → Fin 17 → F) → List F → SemanticChallenges22 F → F)
  (domain queryPoint : Nat → F × F) (foldPoint : Nat → E × E)
  (earlyGuard : List Q4 → Bool) (traceGuard guard4 : PublicChallenges7 → Bool)
  (allocateWeights : OpeningMaterial21 → E5 → Bool)
  (allocateEvaluation : Vector5 256 → Bool)

variable (serialize : PVSim.Causal.Serializer8)
  (uploadKeys : AspisRR.Public → PVSim.Causal.Publication → List Bytes)

/-- The original native operational obligation, including bottom, public
failure, refused attempts, final reservations, and chronological history. -/
theorem nativeOperationalJoin :
    ManySpend.Obligations.NativeOperationalJoin pivot g base layout words tower ext terminal
      domain queryPoint foldPoint earlyGuard traceGuard guard4 allocateWeights allocateEvaluation
      serialize uploadKeys := by
  intro i r x w pc st seed H
  have h := run_receipt (honestCallGuarded21 (withCoins50
    (input pivot g base layout words tower ext terminal domain queryPoint foldPoint earlyGuard traceGuard guard4
      allocateWeights allocateEvaluation w x st.history) pc) st.nonces) H (.code i)
    (Public := AspisRR.Public) (Request := Request) (Publication := Publication) (Ctx := Unit)
    (fun z => (realReply serialize uploadKeys x z.2, {(retainReads st z.1) with nonces := z.2.store}))
  exact ⟨congrArg Prod.fst h, congrArg Prod.snd h⟩

end ManySpend.OperationalJoin
end
#print axioms ManySpend.OperationalJoin.run_convert
#print axioms ManySpend.OperationalJoin.run_receipt
#print axioms ManySpend.OperationalJoin.guarded_program
#print axioms ManySpend.OperationalJoin.nativeOperationalJoin
