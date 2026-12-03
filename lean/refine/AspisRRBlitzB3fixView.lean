import AspisRRRealSwap
set_option autoImplicit false
namespace AspisRR.BlitzB3fix.View
open HonestCall HonestCall.Rev2 AspisRR.RealHidden AspisRR.RealSwap AspisRR.RealSimSplit AspisRR.RealCoupling
variable {Public Request Publication Q A Ctx : Type} [DecidableEq Q]

/-- Same answers everywhere; same patch availability away from D. -/
def ViewExcept (D : Q → Prop) (H : Q → A) (s₁ s₂ : OracleState Q A) : Prop :=
  ∀ q, effective s₁.patches H q = effective s₂.patches H q ∧
    (¬ D q → (Free s₁ q ↔ Free s₂ q))

/-- An operational condition on one run, including attempted (even dropped) patches.
For a suffix after call i, every program node is a later call's patch. -/
def NoLateReadClash {R : Type} (D : Q → Prop) (H : Q → A) :
    PTrace Public Request Publication Q A Ctx R → OracleState Q A → Prop
  | .done _, _ => True
  | .read o q next, s => NoLateReadClash D H (next (effective s.patches H q))
      {s with reads := (q,o) :: s.reads}
  | .mark _ next, s => NoLateReadClash D H next s
  | .program i p next, s => (∀ qa ∈ p, ¬ D qa.1) ∧ NoLateReadClash D H next (install i p s).1

def LateReadClash {R : Type} (D : Q → Prop) (H : Q → A)
    (T : PTrace Public Request Publication Q A Ctx R) (s : OracleState Q A) : Prop :=
  ¬ NoLateReadClash D H T s

theorem view_read (D : Q → Prop) (H : Q → A) (s₁ s₂ : OracleState Q A) (q : Q) (o : Origin)
    (h : ViewExcept D H s₁ s₂) :
    ViewExcept D H {s₁ with reads := (q,o)::s₁.reads} {s₂ with reads := (q,o)::s₂.reads} := by
  intro q'
  refine ⟨(h q').1, ?_⟩
  intro hn
  have hf := (h q').2 hn
  unfold Free at hf ⊢
  by_cases e : q = q'
  · subst q'; simp [findReader]
  · simpa [findReader, e] using hf

theorem view_patch (D : Q → Prop) (H : Q → A) (s₁ s₂ : OracleState Q A) (q : Q) (a : A) (n : Nat)
    (h : ViewExcept D H s₁ s₂) :
    ViewExcept D H {s₁ with patches := (q,a,n)::s₁.patches}
      {s₂ with patches := (q,a,n)::s₂.patches} := by
  intro q'
  by_cases e : q = q'
  · subst q'; simp [effective, findPatch, Free]
  · have ha := (h q').1
    refine ⟨?_, ?_⟩
    · simpa [effective, findPatch, e] using ha
    · intro hn
      simpa [Free, findPatch, e] using (h q').2 hn

theorem view_install (D : Q → Prop) (o : Nat) (p : Patch Q A) :
    ∀ (H : Q → A) (s₁ s₂ : OracleState Q A), ViewExcept D H s₁ s₂ →
      (∀ qa ∈ p, ¬ D qa.1) → ViewExcept D H (install o p s₁).1 (install o p s₂).1 := by
  induction p with
  | nil => intro H s₁ s₂ h _; exact h
  | cons qa rest ih =>
    intro H s₁ s₂ h hp
    obtain ⟨q,a⟩ := qa
    have hq := (h q).2 (hp (q,a) (List.mem_cons_self ..))
    rw [← AspisRR.RealSwap.classify_installed, ← AspisRR.RealSwap.classify_installed] at hq
    have ht : ∀ qa ∈ rest, ¬ D qa.1 := fun qa hm => hp qa (List.mem_cons_of_mem _ hm)
    have hv := view_patch D H s₁ s₂ q a o h
    cases h1 : classify s₁ q <;> cases h2 : classify s₂ q <;>
      simp only [install, h1, h2] <;> apply ih H _ _ _ ht
    all_goals first
      | exact h
      | exact hv
      | (rw [h1,h2] at hq; simp at hq)

/-- The deterministic invariance requested for the quotient: same result and
ordinary journal unless a subsequent attempted patch meets the removed reads.
Auxiliary dropped-patch reasons and raw read lists need not agree. -/
theorem runFrom_viewExcept {R : Type} (T : PTrace Public Request Publication Q A Ctx R) :
    ∀ (D : Q → Prop) (H : Q → A) (s₁ s₂ : OracleState Q A), ViewExcept D H s₁ s₂ →
      NoLateReadClash D H T s₁ →
      (T.runFrom H s₁).result = (T.runFrom H s₂).result ∧
      entries (T.runFrom H s₁).journal = entries (T.runFrom H s₂).journal ∧
      ViewExcept D H (T.runFrom H s₁).final (T.runFrom H s₂).final := by
  induction T with
  | done r => intro D H s₁ s₂ h _; exact ⟨rfl,rfl,h⟩
  | read o q next ih =>
    intro D H s₁ s₂ h hc
    have ha := (h q).1
    obtain ⟨r1,r2,r3⟩ := ih (effective s₁.patches H q) D H _ _ (view_read D H s₁ s₂ q o h) hc
    rw [runFrom_read_eq, runFrom_read_eq]
    simp only [entries_inl, entries_append, entries_hitList, List.nil_append]
    rw [← ha]
    exact ⟨r1, by rw [r2], r3⟩
  | mark e next ih =>
    intro D H s₁ s₂ h hc
    obtain ⟨r1,r2,r3⟩ := ih D H s₁ s₂ h hc
    simp only [PTrace.runFrom, entries_inl]
    exact ⟨r1, by rw [r2], r3⟩
  | program n p next ih =>
    intro D H s₁ s₂ h hc
    obtain ⟨hp,ht⟩ := hc
    obtain ⟨r1,r2,r3⟩ := ih D H _ _ (view_install D n p H s₁ s₂ h hp) ht
    simp only [PTrace.runFrom, entries_append, entries_map_inr, List.nil_append]
    exact ⟨r1,r2,r3⟩

/-- Origins carry the ordinal as well as the simulator phase. -/
def ownRead (i : Nat) : Origin → Bool
  | .simulator j _ => decide (j = i)
  | _ => false

def eraseCallReads (i : Nat) (s : OracleState Q A) : OracleState Q A :=
  {s with reads := s.reads.filter (fun qo => !ownRead i qo.2)}

def removed (i : Nat) (s : OracleState Q A) (q : Q) : Prop :=
  ∃ o, (q,o) ∈ s.reads ∧ ownRead i o = true

theorem reader_filter (i : Nat) (rs : List (Q × Origin)) (q : Q)
    (hn : ¬ ∃ o, (q,o) ∈ rs ∧ ownRead i o = true) :
    findReader (rs.filter fun qo => !ownRead i qo.2) q = findReader rs q := by
  induction rs with
  | nil => rfl
  | cons qo rs ih =>
    have ht : ¬ ∃ o, (q,o) ∈ rs ∧ ownRead i o = true := by
      rintro ⟨o,hm,ho⟩; exact hn ⟨o,List.mem_cons_of_mem _ hm,ho⟩
    by_cases he : qo.1 = q
    · have ho : ownRead i qo.2 = false := by
        cases h : ownRead i qo.2 with
        | false => rfl
        | true => exact False.elim (hn ⟨qo.2, by simp [← he], h⟩)
      simp [List.filter_cons, ho, findReader, he]
    · cases ho : ownRead i qo.2 <;> simp [List.filter_cons, ho, findReader, he, ih ht]

theorem erase_view (i : Nat) (H : Q → A) (s : OracleState Q A) :
    ViewExcept (removed i s) H s (eraseCallReads i s) := by
  intro q
  refine ⟨rfl, ?_⟩
  intro hn
  unfold Free eraseCallReads
  rw [reader_filter i s.reads q hn]

#check @runFrom_viewExcept
#check @erase_view
#print axioms runFrom_viewExcept
#print axioms erase_view
end AspisRR.BlitzB3fix.View
