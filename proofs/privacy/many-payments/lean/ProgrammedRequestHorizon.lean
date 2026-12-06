import ProgrammedCallOrigins

/-! A branch-uniform request ordinal invariant. The repeated-request campaign
has horizon two on EVERY schedule and oracle, including rejected calls. -/
set_option autoImplicit false
namespace ManySpend.RequestHorizon
open HonestCall HonestCall.Rev2
variable {Public Request Publication Q A Ctx R S : Type}

def RequestMark (P : Nat → Prop) : Event Public Request Publication Ctx → Prop
  | .request i _ _ => P i
  | _ => True

def MarksOnly (P : Nat → Prop) : PTrace Public Request Publication Q A Ctx R → Prop
  | .done _ => True
  | .read _ _ next => ∀ a, MarksOnly P (next a)
  | .mark e next => RequestMark P e ∧ MarksOnly P next
  | .program _ _ next => MarksOnly P next

theorem bind_marks (P : Nat → Prop) (T : PTrace Public Request Publication Q A Ctx R)
    (f : R → PTrace Public Request Publication Q A Ctx S)
    (h : MarksOnly P T) (hf : ∀ r, MarksOnly P (f r)) : MarksOnly P (T.bind f) := by
  induction T with
  | done r => exact hf r
  | read o q next ih => exact fun a => ih a (h a)
  | mark e next ih => exact ⟨h.1,ih h.2⟩
  | program i p next ih => exact ih h

theorem plift_marks (P : Nat → Prop) (o : Origin) (p : Program Q A R) :
    MarksOnly P (plift (Public := Public) (Request := Request) (Publication := Publication) (Ctx := Ctx) o p) := by
  induction p with
  | done r => trivial
  | ask q next ih => exact ih

theorem run_marks [DecidableEq Q] (P : Nat → Prop)
    (T : PTrace Public Request Publication Q A Ctx R) (h : MarksOnly P T)
    (H : Q → A) (s : OracleState Q A) :
    ∀ j r x, Entry.event (.request j r x) ∈ entries (T.runFrom H s).journal → P j := by
  induction T generalizing s with
  | done r => simp [PTrace.runFrom,entries]
  | read o q next ih =>
    intro j r x hm
    cases hp : findPatch s.patches q <;>
      simp only [PTrace.runFrom,hp,entries_inl,entries_append,entries_inr,entries_nil,
        List.nil_append,List.mem_cons,reduceCtorEq,false_or] at hm <;>
      exact ih _ (h _) _ j r x hm
  | mark e next ih =>
    intro j r x hm
    simp only [PTrace.runFrom,entries_inl,List.mem_cons] at hm
    rcases hm with eq | hm
    · cases eq; exact h.1
    · exact ih h.2 s j r x hm
  | program i p next ih =>
    simpa only [PTrace.runFrom,entries_append,entries_map_inr,List.nil_append] using ih h (install i p s).1

variable {Secrets Witness Store SimStore Seed Sample SimSample : Type}
variable (RP : ProgProvider Secrets Public Witness Request Publication Q A Ctx Store SimStore Seed Sample SimSample)

theorem checked_marks (P : Nat → Prop) (world : World) (d : Draw Secrets Q A Seed) (i : Nat)
    (c : Ctx) (r : Request) (st : Store) (ss : SimStore) (hi : P i) :
    MarksOnly P (pcheckedCall RP world d i c r st ss) := by
  cases world with
  | real =>
    unfold pcheckedCall checkedCall
    dsimp only
    split
    · simp only [embed,embed_bind,phaseCall]
      refine ⟨hi,True.intro,?_⟩
      apply bind_marks
      · refine ⟨True.intro,?_⟩
        apply bind_marks
        · exact plift_marks _ _ _
        · intro z
          exact ⟨True.intro,plift_marks _ _ _⟩
      · intro z; trivial
    · exact ⟨hi,True.intro,True.intro⟩
  | simulated =>
    unfold pcheckedCall
    dsimp only
    split
    · refine ⟨hi,True.intro,?_⟩
      apply bind_marks
      · unfold simPhaseCall
        refine ⟨True.intro,?_⟩
        apply bind_marks
        · exact plift_marks _ _ _
        · intro z
          refine ⟨True.intro,?_⟩
          apply bind_marks
          · exact plift_marks _ _ _
          · intro w; trivial
      · intro z; trivial
    · exact ⟨hi,True.intro,True.intro⟩

theorem repeated_marks (E : Environment Public Witness Publication Q A Ctx Seed)
    (mode : Nat → World) (d : Draw Secrets Q A Seed) (r : Request) (c : Ctx)
    (st : Store) (ss : SimStore) (i j o : Nat) :
    MarksOnly (fun a => i ≤ a ∧ a < i+2)
      (pscheduled RP E mode d (.call r true (fun _ => .call r true (fun _ => .stop false))) c st ss i j o) := by
  dsimp only [pscheduled]
  apply bind_marks
  · exact checked_marks RP _ _ _ _ _ _ _ _ (by omega)
  · intro z
    refine ⟨True.intro,?_⟩
    apply bind_marks
    · exact checked_marks RP _ _ _ _ _ _ _ _ (by omega)
    · intro z; exact ⟨True.intro,True.intro⟩

theorem repeated_horizon [DecidableEq Q] (E : Environment Public Witness Publication Q A Ctx Seed)
    (mode : Nat → World) (d : Draw Secrets Q A Seed) (r : Request) (c : Ctx) :
    ∀ j r' x, Entry.event (.request j r' x) ∈ entries (pscheduledExecution RP E mode c
      (.call r true (fun _ => .call r true (fun _ => .stop false))) d).journal → j < 2 := by
  intro j r' x hm
  exact (run_marks _ _ (repeated_marks RP E mode d r c RP.base.initial RP.base.simInitial 0 0 0)
    d.oracle OracleState.empty j r' x hm).2

end ManySpend.RequestHorizon
#print axioms ManySpend.RequestHorizon.run_marks
#print axioms ManySpend.RequestHorizon.checked_marks
#print axioms ManySpend.RequestHorizon.repeated_horizon
