import ProgrammedAfterEndpoint
import AspisPrivacyCertificate62b

/-! The endpoint continuation needs the joint wire reply and replay patches,
not the hidden selected wallet store or an exposed reconstruction of patches. -/
noncomputable section
open Classical
set_option autoImplicit false
namespace ManySpend.CutObserver
open HonestCall HonestCall.Rev2 ManySpend.TraceFold ManySpend.CampaignSplice
open PTOP.AspisPrivacyCertificate39P
variable {Secrets Public Witness Request Publication Q A Ctx Store SimStore Seed Sample SimSample Pi : Type}
variable [Fintype A]
variable (RP : ProgProvider Secrets Public Witness Request Publication Q A Ctx Store SimStore Seed Sample SimSample)
variable (E : Environment Public Witness Publication Q A Ctx Seed)

/-- Once selected, the after program uses the raw observation only through the
checked wire reply. Withheld replies and the full remaining campaign remain. -/
theorem after_reply (d : Draw Secrets Q A Seed) (replyOf : Request → Pi → Reply Publication)
    (test : Observation (Public := Public) (Request := Request) (Publication := Publication)
      (Q := Q) (A := A) (Ctx := Ctx) → Bool)
    (obs : Pi) (front : Receipt (Public := Public) (Witness := Witness) (Request := Request)
      (Publication := Publication) (Q := Q) (A := A) (Ctx := Ctx) (Store := Store) (SimStore := SimStore))
    (c : Ctx) (r : Request) (deliver : Bool)
    (next : Option (Reply Publication) → Campaign Public Witness Request Publication Q A Ctx)
    (st : Store) (ss : SimStore) (k j o : Nat)
    (reached : front.result = .selected c r deliver next st ss k j o) :
    after RP E d replyOf test obs front =
      after RP E d (fun _ reply => reply) test (replyOf r obs) front := by
  simp only [after,reached]

/-- Full continuation test on the reply/patch pair. The shared predicate
is the analytic decoder's public carve-out; the base table retains the prefix. -/
def jointAfter (d : Draw Secrets Q A Seed)
    (test : Observation (Public := Public) (Request := Request) (Publication := Publication)
      (Q := Q) (A := A) (Ctx := Ctx) → Bool)
    (front : Receipt (Public := Public) (Witness := Witness) (Request := Request)
      (Publication := Publication) (Q := Q) (A := A) (Ctx := Ctx) (Store := Store) (SimStore := SimStore))
    (shared : Q → Prop) (H : Q → A) (z : Reply Publication × Patch Q A) : Bool :=
  evalProgram (fun q => (detOfLog39 shared z.2 q).getD (H q))
    (after RP E d (fun _ reply => reply) test z.1 front)

end ManySpend.CutObserver
end
#print axioms ManySpend.CutObserver.after_reply
#print axioms ManySpend.CutObserver.jointAfter
