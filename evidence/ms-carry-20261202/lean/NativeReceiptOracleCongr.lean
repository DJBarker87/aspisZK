import NativeOperationalJoin

/-! Abstract congruence only; the guarded native program never reduces. -/
set_option autoImplicit false
namespace ManySpend.OperationalJoin
open AspisV8R19.DuplexFrames AspisV8R19.SourceDuplexStep
open AspisV8R19.MemoizedProgramLaw

 theorem receipt_oracle_congr {R T Public Request Publication Ctx : Type}
    (p : NativeProgram Bytes State R) (H K : Bytes → State) (origin : HonestCall.Origin)
    (f : List (Bytes × State) × R → T) (same : eval H p = eval K p) :
    (HonestCall.lift (Public := Public) (Request := Request) (Publication := Publication)
      (Ctx := Ctx) origin ((convert (PVSim.Causal.record p)).bind (fun z => .done (f z)))).run H =
    (HonestCall.lift (Public := Public) (Request := Request) (Publication := Publication)
      (Ctx := Ctx) origin ((convert (PVSim.Causal.record p)).bind (fun z => .done (f z)))).run K := by
  rw [run_receipt,run_receipt,same]
end ManySpend.OperationalJoin
#print axioms ManySpend.OperationalJoin.receipt_oracle_congr
