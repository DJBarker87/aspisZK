import ProgrammedCutObserver
set_option autoImplicit false
noncomputable section
open Classical
namespace ManySpend.CutObserver
open HonestCall HonestCall.Rev2 ManySpend.TraceFold ManySpend.CampaignSplice
variable {Secrets Public Witness Request Publication Q A Ctx Store SimStore Seed Sample SimSample Pi : Type}
variable [Fintype A]
variable (RP : ProgProvider Secrets Public Witness Request Publication Q A Ctx Store SimStore Seed Sample SimSample)
variable (E : Environment Public Witness Publication Q A Ctx Seed)

/-- Exact after-program evaluation at a reached cut; the selected reply is
bound after the public policy check, so denied and withheld cases are retained. -/
theorem after_selected (d : Draw Secrets Q A Seed) (replyOf : Request → Pi → Reply Publication)
    (test : Observation (Public := Public) (Request := Request) (Publication := Publication)
      (Q := Q) (A := A) (Ctx := Ctx) → Bool)
    (obs : Pi) (front : Receipt (Public := Public) (Witness := Witness) (Request := Request)
      (Publication := Publication) (Q := Q) (A := A) (Ctx := Ctx) (Store := Store) (SimStore := SimStore))
    (c : Ctx) (r : Request) (deliver : Bool)
    (next : Option (Reply Publication) → Campaign Public Witness Request Publication Q A Ctx)
    (st : Store) (ss : SimStore) (k j o : Nat) (reply : Reply Publication) (H : Q → A)
    (reached : front.result = .selected c r deliver next st ss k j o)
    (replyMatch : (if RP.base.allowed c r then replyOf r obs else none) = reply) :
    let tail := (pscheduled RP E (fun _ => .simulated) d
      (next (if deliver then some reply else none)) c st ss (k+1) j o).runFrom H front.final
    evalProgram H (after RP E d replyOf test obs front) =
      test (tail.result.1,visible (entries front.journal) ++ [.called r] ++
        (if deliver then [.reply reply] else []) ++ visible (entries tail.journal)) := by
  simp only [after,reached,replyMatch,evalProgram_bind,fold_run,evalProgram]
end ManySpend.CutObserver
end
#print axioms ManySpend.CutObserver.after_selected
