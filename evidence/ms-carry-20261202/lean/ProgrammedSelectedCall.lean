import ProgrammedSelectedMetadata
import ProgrammedEmbeddedReadBudget
import ProgrammedCampaignSplice
set_option autoImplicit false
namespace ManySpend.OracleRelation
open HonestCall HonestCall.Rev2 HonestCall.RevPublic
variable {Secrets Public Witness Request Publication Q A Ctx Store SimStore Seed Sample SimSample X : Type}
variable [DecidableEq Q]

 theorem selected_plift (k : Nat) (origin : Origin) (own : phaseOrdinal origin = some k)
    (p : Program Q A X) : Selected (Public := Public) (Request := Request) (Publication := Publication)
      (Ctx := Ctx) k (plift origin p) := by
  induction p with
  | done _ => trivial
  | ask q next ih => exact ⟨own,ih⟩

 theorem selected_phase {St M : Type}
    (F : Phases Public Request Publication Q A Ctx St Seed M)
    (k : Nat) (so co : Origin) (hs : phaseOrdinal so = some k) (hc : phaseOrdinal co = some k)
    (c : Ctx) (r : Request) (x : Public) (st : St) (sc cc : Seed) :
    Selected k (embed (phaseCall F so co k c r x st sc cc)) := by
  simp only [phaseCall,embed,embed_bind,Selected]
  apply selected_bind
  · exact selected_plift k so hs _
  · intro z
    exact selected_plift k co hc _

variable (RP : ProgProvider Secrets Public Witness Request Publication Q A Ctx Store SimStore Seed Sample SimSample)

 theorem selected_simPhase (k : Nat) (c : Ctx) (r : Request) (x : Public)
    (ss : SimStore) (sc cc : Seed) : Selected k (simPhaseCall RP k c r x ss sc cc) := by
  simp only [simPhaseCall,Selected]
  apply selected_bind
  · exact selected_plift k _ rfl _
  · intro z
    apply selected_bind
    · exact selected_plift k _ rfl _
    · intro w; exact ⟨rfl,True.intro⟩

 theorem selected_checked (world : World) (d : Draw Secrets Q A Seed) (k : Nat)
    (c : Ctx) (r : Request) (st : Store) (ss : SimStore) :
    Selected k (pcheckedCall RP world d k c r st ss) := by
  cases world with
  | real =>
    simp only [pcheckedCall,checkedCall]
    split
    · simp only [embed,embed_bind,Selected]
      apply selected_bind
      · exact selected_phase _ k _ _ rfl rfl _ _ _ _ _ _
      · intro z; trivial
    · trivial
  | simulated =>
    simp only [pcheckedCall]
    split
    · simp only [Selected]
      apply selected_bind
      · exact selected_simPhase RP k c r _ ss _ _
      · intro z; trivial
    · trivial

/-- Any selected native or simulated call admits the same metadata transport.
It does not require success, disclosure, source validity or fresh keys. -/
theorem checked_metadata (world : World) (d : Draw Secrets Q A Seed) (k : Nat)
    (c : Ctx) (r : Request) (st : Store) (ss : SimStore) (H : Q → A) (s : OracleState Q A) :
    Metadata k ((pcheckedCall RP world d k c r st ss).runFrom H s).final s :=
  selected_metadata k H _ (selected_checked RP world d k c r st ss) s

open ManySpend.CampaignSplice
/-- The actual all-real prefix never programs, including external verifier
and own-prover reads and disallowed calls. -/
theorem seek_patches (E : Environment Public Witness Publication Q A Ctx Seed)
    (d : Draw Secrets Q A Seed) (k : Nat) (H : Q → A)
    (C : Campaign Public Witness Request Publication Q A Ctx) :
    ∀ c st ss i j o s,
      ((seek RP E (fun _ => .real) k d C c st ss i j o).runFrom H s).final.patches = s.patches := by
  induction C with
  | stop b => intros; rfl
  | ask q next ih => intro c st ss i j o s; exact ih _ _ _ _ _ _ _ _
  | call r deliver next ih =>
    intro c st ss i j o s
    by_cases eq : i = k
    · simp only [seek,if_pos eq,PTrace.runFrom]
    · simp only [seek,if_neg eq,runFrom_bind,PTrace.runFrom,ih,pcheckedCall]
      exact (runFrom_embed_effective H _ s).2.2
  | prove x w next ih =>
    intro c st ss i j o s
    simp only [seek,runFrom_bind,PTrace.runFrom,ih]
    exact (runFrom_embed_effective H _ s).2.2
  | submit code next ih =>
    intro c st ss i j o s
    simp only [seek,runFrom_bind,PTrace.runFrom,ih]
    rw [(runFrom_embed_effective H _ _).2.2,(runFrom_embed_effective H _ _).2.2]
  | advance proposed next ih => intro c st ss i j o s; exact ih _ _ _ _ _ _ _
end ManySpend.OracleRelation
#print axioms ManySpend.OracleRelation.checked_metadata
#print axioms ManySpend.OracleRelation.seek_patches
