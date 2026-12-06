import ProgrammedCampaignSplice
import ProgrammedEmbeddedReadBudget

/-! Store invariants through the actual all-real seek prefix. External programs,
including requester submissions, own proofs and verifier reads, are handled by
one read-hook preservation lemma. No query count or no-bad premise is used. -/
set_option autoImplicit false
namespace ManySpend.PrefixInvariant
open HonestCall HonestCall.Rev2 HonestCall.RevPublic ManySpend.CampaignSplice
variable {Secrets Public Witness Request Publication Q A Ctx Store SimStore Seed Sample SimSample : Type}
variable [DecidableEq Q]
variable (RP : ProgProvider Secrets Public Witness Request Publication Q A Ctx Store SimStore Seed Sample SimSample)

 theorem external_preserves (Inv : Store → SimStore → Prop)
    (read : ∀ q a st ss, Inv st ss → Inv (RP.base.observeRead q a st) (RP.base.simObserveRead q a ss))
    {X : Type} (origin : Origin) (p : Program Q A X) (H : Q → A) :
    ∀ st ss, Inv st ss →
    Inv ((external RP.base origin p st ss).run H).1.2.1
      ((external RP.base origin p st ss).run H).1.2.2 := by
  induction p with
  | done x => intros; assumption
  | ask q next ih =>
    intro st ss h
    exact ih (H q) _ _ (read q (H q) st ss h)

 theorem programmed_external_preserves (Inv : Store → SimStore → Prop)
    (read : ∀ q a st ss, Inv st ss → Inv (RP.base.observeRead q a st) (RP.base.simObserveRead q a ss))
    {X : Type} (origin : Origin) (p : Program Q A X) (H : Q → A)
    (state : OracleState Q A) (st : Store) (ss : SimStore) (h : Inv st ss) :
    Inv ((embed (external RP.base origin p st ss)).runFrom H state).result.2.1
      ((embed (external RP.base origin p st ss)).runFrom H state).result.2.2 := by
  rw [(runFrom_embed_effective H _ state).1]
  exact external_preserves RP Inv read origin p _ st ss h

 theorem real_simStore (d : Draw Secrets Q A Seed) (i : Nat) (c : Ctx) (r : Request)
    (st : Store) (ss : SimStore) (H : Q → A) (state : OracleState Q A) :
    ((pcheckedCall RP .real d i c r st ss).runFrom H state).result.2.2 = ss := by
  rw [pcheckedCall,(runFrom_embed_effective H _ state).1]
  simp only [checkedCall,Trace.run]
  split <;> simp only [Trace.run,run_bind]

 def atCut (Inv : Nat → Store → SimStore → Prop) (k : Nat) :
    Cut Public Witness Request Publication Q A Ctx Store SimStore → Prop
  | .finished z => ∃ i, i ≤ k ∧ Inv i z.2.1 z.2.2
  | .selected _ _ _ _ st ss i _ _ => i = k ∧ Inv i st ss

 theorem seek_preserves (E : Environment Public Witness Publication Q A Ctx Seed)
    (d : Draw Secrets Q A Seed) (Inv : Nat → Store → SimStore → Prop)
    (read : ∀ i q a st ss, Inv i st ss →
      Inv i (RP.base.observeRead q a st) (RP.base.simObserveRead q a ss))
    (call : ∀ i c r st ss H state, Inv i st ss →
      Inv (i+1) ((pcheckedCall RP .real d i c r st ss).runFrom H state).result.2.1
        ((pcheckedCall RP .real d i c r st ss).runFrom H state).result.2.2)
    (k : Nat) (H : Q → A) (C : Campaign Public Witness Request Publication Q A Ctx) :
    ∀ c st ss i j o state, i ≤ k → Inv i st ss →
      atCut Inv k ((seek RP E (fun _ => .real) k d C c st ss i j o).runFrom H state).result := by
  induction C with
  | stop b => intro c st ss i j o state hi h; exact ⟨i,hi,h⟩
  | ask q next ih =>
    intro c st ss i j o state hi h
    simp only [seek,PTrace.runFrom]
    exact ih _ _ _ _ _ _ _ _ hi (read i q _ st ss h)
  | call r deliver next ih =>
    intro c st ss i j o state hi h
    by_cases eq : i = k
    · simp only [seek,if_pos eq,PTrace.runFrom,atCut]
      exact ⟨eq,h⟩
    · simp only [seek,if_neg eq,runFrom_bind,PTrace.runFrom]
      exact ih _ _ _ _ _ _ _ _ (by omega) (call i c r st ss H state h)
  | prove x w next ih =>
    intro c st ss i j o state hi h
    simp only [seek,runFrom_bind,PTrace.runFrom]
    exact ih _ _ _ _ _ _ _ _ hi
      (programmed_external_preserves RP (Inv i) (read i) _ _ H state st ss h)
  | submit code next ih =>
    intro c st ss i j o state hi h
    simp only [seek,runFrom_bind,PTrace.runFrom]
    apply ih _ _ _ _ _ _ _ _ hi
    apply programmed_external_preserves RP (Inv i) (read i)
    exact programmed_external_preserves RP (Inv i) (read i) _ code H state st ss h
  | advance proposed next ih =>
    intro c st ss i j o state hi h
    simp only [seek,PTrace.runFrom]
    exact ih _ _ _ _ _ _ _ hi h

end ManySpend.PrefixInvariant
#print axioms ManySpend.PrefixInvariant.programmed_external_preserves
#print axioms ManySpend.PrefixInvariant.real_simStore
#print axioms ManySpend.PrefixInvariant.seek_preserves
