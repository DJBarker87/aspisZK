import ProgrammedReadFootprint
import ProgrammedSharedDiagnostics
import ProgrammedCampaignSplice

/-! Canonical diagnostics localize at the actual cut without changing the
raw execution's result or oracle state. -/
set_option autoImplicit false
namespace ManySpend.CanonicalLocalization
open HonestCall HonestCall.Rev2 HonestCall.RevPublic ManySpend.CampaignSplice
variable {Public Request Publication Q A Ctx X Y : Type}
variable [DecidableEq Q] [DecidableEq A]

 theorem bind_run (H : Q → A) (p : PTrace Public Request Publication Q A Ctx X)
    (f : X → PTrace Public Request Publication Q A Ctx Y) (s : OracleState Q A) :
    ((coalesce (p.bind f)).runFrom H s) =
      let front := p.runFrom H s
      let tail := (coalesce (f front.result)).runFrom H front.final
      ⟨tail.result, ((coalesce p).runFrom H s).journal ++ tail.journal, tail.final⟩ := by
  rw [coalesce_bind,runFrom_bind]
  dsimp only
  rw [(coalesce_run H p s).1,(coalesce_run H p s).2.2]

 theorem programming_mono (k : Nat) (small large : List (Aux Q A))
    (incl : ∀ e ∈ small, e ∈ large) (bad : ProgrammingBad k small) : ProgrammingBad k large := by
  rcases bad with ⟨owner,q,a,out,mem,rest⟩ | ⟨origin,q,owner,mem,rest⟩
  · exact Or.inl ⟨owner,q,a,out,incl _ mem,rest⟩
  · exact Or.inr ⟨origin,q,owner,incl _ mem,rest⟩

variable {Secrets Witness Store SimStore Seed Sample SimSample : Type}
variable (RP : ProgProvider Secrets Public Witness Request Publication Q A Ctx Store SimStore Seed Sample SimSample)
variable (E : Environment Public Witness Publication Q A Ctx Seed)

/-- All diagnostics of the selected checked call belong to the full canonical
endpoint. Arbitrary mixed prefixes and schedules are allowed. -/
theorem selected_aux_in_endpoint (mode : Nat → World) (k : Nat)
    (d : Draw Secrets Q A Seed) (C : Campaign Public Witness Request Publication Q A Ctx)
    (c c' : Ctx) (r : Request) (deliver : Bool)
    (next : Option (Reply Publication) → Campaign Public Witness Request Publication Q A Ctx)
    (st : Store) (ss : SimStore) (j o : Nat)
    (reached : ((seek RP E mode k d C c RP.base.initial RP.base.simInitial
      0 0 0).runFrom d.oracle OracleState.empty).result = .selected c' r deliver next st ss k j o) :
    let front := (seek RP E mode k d C c RP.base.initial RP.base.simInitial
      0 0 0).runFrom d.oracle OracleState.empty
    ∀ e ∈ auxOf ((coalesce (pcheckedCall RP (mode k) d k c' r st ss)).runFrom d.oracle front.final).journal,
      e ∈ auxOf (canonicalExecution RP E mode c C d).journal := by
  dsimp only
  intro e he
  unfold canonicalExecution
  rw [← seek_resume RP E mode k d C c RP.base.initial RP.base.simInitial 0 0 0,bind_run]
  simp only [aux_append]
  apply List.mem_append_right
  rw [reached]
  simp only [resume,bind_run,aux_append]
  exact List.mem_append_left _ he

/-- In the allowed simulated branch the phase is the selected operation;
no publication or successful proof is needed. -/
theorem phase_aux_in_checked (d : Draw Secrets Q A Seed) (k : Nat) (c : Ctx) (r : Request)
    (st : Store) (ss : SimStore) (H : Q → A) (s : OracleState Q A)
    (allowed : @decide (RP.base.allowed c r) (RP.base.allowedDecidable c r) = true) :
    ∀ e ∈ auxOf ((coalesce (simPhaseCall RP k c r (RP.base.publicOf d.family c r) ss
      (d.simSamplerCoins k) (d.simCodeCoins k))).runFrom H s).journal,
      e ∈ auxOf ((coalesce (pcheckedCall RP .simulated d k c r st ss)).runFrom H s).journal := by
  intro e he
  simpa only [pcheckedCall,allowed,if_true,coalesce,PTrace.runFrom,coalesce_bind,runFrom_bind,
    auxOf,aux_append,List.append_nil] using he
end ManySpend.CanonicalLocalization
#print axioms ManySpend.CanonicalLocalization.bind_run
#print axioms ManySpend.CanonicalLocalization.programming_mono
#print axioms ManySpend.CanonicalLocalization.selected_aux_in_endpoint
#print axioms ManySpend.CanonicalLocalization.phase_aux_in_checked
