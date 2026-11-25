import T1AssemblyPivot
import TypedSpecPivot

noncomputable section
open Classical
open scoped BigOperators
set_option maxHeartbeats 800000
set_option synthInstance.maxSize 4096
set_option linter.unusedSectionVars false
namespace PTOP.TypedAssemblyPivot
open PTOP.SpecAttemptPivot PTOP.TypedSpecPivot PTOP.ProtocolRecords PTOP.EarlyRows PTOP.EndRecord PTOP.FoldCoset PTOP.LateRowsPivot
open PTOP.SpecAttempt (Public)
open PTOP.PrivacyGame PTOP.PrivacyGame.Chain PTOP.T1AssemblyPivot
attribute [local instance] Classical.propDecidable Classical.decEq

section Field
variable {F E A B Ch C : Type*} [Field F] [Field E]
  [AddCommGroup A] [AddCommGroup B]
  [Fintype F] [Fintype E] [Fintype A] [Fintype B] [Fintype C]
  {n m nq : ℕ}
variable (pivot : Fin n → Bool)
variable (base : Subfield F)
variable (aSource : A →+ Columns F n) (bSource : B →+ Columns F n)
  (terminal : (Fin 3 → Fin 17 → F) → List F → Ch → F)
  (bTyped : ∀ b, bSource b ∈ typedColumns base)
  (issued : C → Public F E Ch n m nq)

/-- Arbitrary challenge weights. The support pivot and all weights are witness-free. -/
def publicLawT (wc : C → ℚ)
    (o : PTOP.SpecAttemptPivot.Output (F:=F) (E:=E) (n:=n) (m:=m) (nq:=nq) (C:=C)) : ℚ :=
  ∑ i : C, wc i * if specPassT pivot base aSource bSource (issued i) bTyped then
    (∑ y ∈ supportT pivot base terminal (issued i), if publishT pivot base issued i y = o then (1:ℚ) else 0) /
      (supportT pivot base terminal (issued i)).card
    else if none = o then 1 else 0

theorem publicLawT_none (wc : C → ℚ) :
    publicLawT pivot base aSource bSource terminal bTyped issued wc none =
      ∑ i, if specPassT pivot base aSource bSource (issued i) bTyped then 0 else wc i := by
  unfold publicLawT
  apply Finset.sum_congr rfl
  intro i _
  by_cases hp : specPassT pivot base aSource bSource (issued i) bTyped <;> simp [hp, publishT]

set_option maxHeartbeats 800000 in
theorem spec_public_sampler_weighted
    (wc : C → ℚ)
    (aTyped : ∀ a, aSource a ∈ typedColumns base)
    (degree : ∀ i, terminalDegree terminal (issued i))
    (joint : Columns F n → C → A × B → ℚ)
    (productLaw : ∀ T, T ∈ typedColumns base → specValid pivot aSource bSource terminal issued T →
      ∀ i p, joint T i p = wc i *
        (1/(Fintype.card A:ℚ)) * (1/(Fintype.card B:ℚ)))
    (T : Columns F n) (hT : T ∈ typedColumns base) (valid : specValid pivot aSource bSource terminal issued T) :
    lawT pivot base aSource bSource terminal bTyped issued joint T hT = publicLawT pivot base aSource bSource terminal bTyped issued wc := by
  funext o
  unfold lawT publicLawT
  apply Finset.sum_congr rfl
  intro i _
  simp_rw [productLaw T hT valid]
  by_cases hp : specPassT pivot base aSource bSource (issued i) bTyped
  · simp only [obsT, hp, ↓reduceIte]
    have hu := uniform_support (valueT pivot base aSource bSource terminal (issued i) bTyped T hT)
      (supportT pivot base terminal (issued i))
      ((Triangular.coset (sMT pivot base bSource (issued i) bTyped).ker 0).card *
        (Triangular.coset ((sE pivot aSource (issued i)).prod (sL pivot aSource (issued i))).ker 0).card)
      (fun y => by
        convert typed_count pivot base aSource bSource terminal (issued i) bTyped aTyped (degree i) T hT (valid i) hp y using 1
        · congr 1
          ext p
          simp only [Finset.mem_filter, Finset.mem_univ, true_and]
        · by_cases hy : y ∈ supportT pivot base terminal (issued i) <;> simp only [hy, ↓reduceIte])
      (fun y => if publishT pivot base issued i y = o then 1 else 0)
    rw [Fintype.card_prod, Nat.cast_mul] at hu
    rw [← hu]
    simp_rw [div_eq_mul_inv]
    rw [Finset.sum_mul, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro p _
    split_ifs <;> simp <;> ring
  · simp only [obsT, hp, ↓reduceIte]
    have ha : (Fintype.card A:ℚ) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero
    have hb : (Fintype.card B:ℚ) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero
    by_cases ho : (none : PTOP.SpecAttemptPivot.Output (F:=F) (E:=E) (n:=n) (m:=m) (nq:=nq) (C:=C)) = o
    · simp only [ho, ↓reduceIte, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, Fintype.card_prod, Nat.cast_mul]
      field_simp
    · simp [ho]

theorem spec_field_privacy_weighted
    (wc : C → ℚ) (_nonneg : ∀ c, 0 ≤ wc c) (_total : ∑ c, wc c = 1)
    (aTyped : ∀ a, aSource a ∈ typedColumns base)
    (degree : ∀ i, terminalDegree terminal (issued i))
    (joint : Columns F n → C → A × B → ℚ)
    (productLaw : ∀ T, T ∈ typedColumns base → specValid pivot aSource bSource terminal issued T →
      ∀ i p, joint T i p = wc i * (1/(Fintype.card A:ℚ)) * (1/(Fintype.card B:ℚ)))
    (T T' : Columns F n)
    (hT : T ∈ typedColumns base) (hT' : T' ∈ typedColumns base)
    (valid : specValid pivot aSource bSource terminal issued T)
    (valid' : specValid pivot aSource bSource terminal issued T') :
    lawT pivot base aSource bSource terminal bTyped issued joint T hT = lawT pivot base aSource bSource terminal bTyped issued joint T' hT' := by
  exact (spec_public_sampler_weighted pivot base aSource bSource terminal bTyped issued wc aTyped degree joint
    productLaw T hT valid).trans
    (spec_public_sampler_weighted pivot base aSource bSource terminal bTyped issued wc aTyped degree joint productLaw T' hT' valid').symm
end Field

section Attempt
variable {F E A B Ch C TC TA TB TR O : Type*} [Field F] [Field E]
  [AddCommGroup A] [AddCommGroup B]
  [Fintype F] [Fintype E] [Fintype A] [Fintype B] [Fintype C]
  [Fintype TC] [Fintype TA] [Fintype TB] [Fintype TR] [Fintype O]
  [Nonempty TC] [Nonempty TA] [Nonempty TB] [Nonempty TR] {n m nq : ℕ}
variable (pivot : Fin n → Bool)
variable (base : Subfield F)
variable (aSource : A →+ Columns F n) (bSource : B →+ Columns F n)
  (terminal : (Fin 3 → Fin 17 → F) → List F → Ch → F)
  (bTyped : ∀ b, bSource b ∈ typedColumns base)
  (issued : C → Public F E Ch n m nq)

local instance fieldOutputFinite : Fintype (PTOP.SpecAttemptPivot.Output (F:=F) (E:=E) (n:=n) (m:=m) (nq:=nq) (C:=C)) := by
  unfold SpecAttemptPivot.Output SpecAttemptPivot.V LateRowsPivot.URecord LateRowsPivot.Full LateRowsPivot.Late LateRowsPivot.Tail
    LateRowsPivot.Endpoints LateRowsPivot.Originals EarlyRows.Chart EarlyRows.Early EarlyRows.Rounds
    EarlyRows.Wire EarlyRows.Free EarlyRows.Claims EarlyRows.UClaims FoldCoset.Opening ProtocolRecords.Vec
  infer_instance
/-- An expectation version of the weighted field law. -/
theorem field_expect (wc : C → ℚ)
    (aTyped : ∀ a, aSource a ∈ typedColumns base)
    (degree : ∀ i, terminalDegree terminal (issued i))
    (T : Columns F n) (hT : T ∈ typedColumns base) (valid : specValid pivot aSource bSource terminal issued T)
    (g : PTOP.SpecAttemptPivot.Output (F:=F) (E:=E) (n:=n) (m:=m) (nq:=nq) (C:=C) → ℚ) :
    (∑ c, wc c * average (fun p : A × B => g (obsT pivot base aSource bSource terminal bTyped issued T hT c p.1 p.2))) =
      expect (publicLawT pivot base aSource bSource terminal bTyped issued wc) g := by
  let joint : Columns F n → C → A × B → ℚ := fun _ c _ =>
    wc c * (1/(Fintype.card A:ℚ)) * (1/(Fintype.card B:ℚ))
  rw [← spec_public_sampler_weighted pivot base aSource bSource terminal bTyped issued wc aTyped degree joint
    (fun _ _ _ _ _ => rfl) T hT valid]
  unfold expect lawT
  simp_rw [Finset.sum_mul]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro c _
  rw [Finset.sum_comm]
  simp only [average, Fintype.card_prod, Nat.cast_mul, joint]
  rw [Finset.sum_div, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro p _
  simp only [ite_mul, zero_mul]
  simp
  ring

variable (cOf : TC → C) (aOf : TA → Option A) (bOf : TB → Option B)
  (publishOut : C × (URecord F nq × V F E n m nq) → TR → O)
  (failed refused : O)



/-- Only these four channels are read. Concrete disjoint slot sets and channel
factorisation of the program are separate instantiation obligations. -/
def attemptT (T : Columns F n) (hT : T ∈ typedColumns base) (t : AttemptTape TC TA TB TR) : O :=
  (aOf t.2.1).elim failed (fun a => (bOf t.2.2.1).elim failed (fun b =>
    (obsT pivot base aSource bSource terminal bTyped issued T hT (cOf t.1) a b).elim refused
      (fun y => publishOut y t.2.2.2)))


/-- Explicit public law: sampler exhaustion plus public field law pivot and the
independent public remainder. No trace/witness argument occurs here. -/
def attemptLawT (o : O) : ℚ :=
  (1 - successMass aOf bOf) * (if failed = o then 1 else 0) +
  successMass aOf bOf * expect
    (publicLawT pivot base aSource bSource terminal bTyped issued (push uniform cOf))
    (fun x => average (fun r : TR =>
      if x.elim refused (fun y => publishOut y r) = o then 1 else 0))

/-- Exact tape law, with unconditioned failure mass retained. -/
theorem attempt_public_lawT
    (aTyped : ∀ a, aSource a ∈ typedColumns base)
    (degree : ∀ i, terminalDegree terminal (issued i))
    (aBalanced : ∀ a a', Nat.card {t // aOf t = some a} = Nat.card {t // aOf t = some a'})
    (bBalanced : ∀ b b', Nat.card {t // bOf t = some b} = Nat.card {t // bOf t = some b'})
    (T : Columns F n) (hT : T ∈ typedColumns base) (valid : specValid pivot aSource bSource terminal issued T) :
    push uniform (attemptT pivot base aSource bSource terminal bTyped issued cOf aOf bOf publishOut failed refused T hT) =
      attemptLawT pivot base aSource bSource terminal bTyped issued cOf aOf bOf publishOut failed refused := by
  funext o
  rw [push, mass_uniform_average]
  unfold attemptLawT
  rw [← field_expect pivot base aSource bSource terminal bTyped issued (push uniform cOf) aTyped degree T hT valid]
  rw [← mean_map cOf]
  change average (fun t : AttemptTape TC TA TB TR => indicator
    (attemptT pivot base aSource bSource terminal bTyped issued cOf aOf bOf publishOut failed refused T hT t = o)) = _
  simp only [average_prod]
  change average (fun c : TC => average (fun ta : TA => average (fun tb : TB => average
    (fun r : TR => indicator ((aOf ta).elim failed (fun a => (bOf tb).elim failed (fun b =>
      (obsT pivot base aSource bSource terminal bTyped issued T hT (cOf c) a b).elim refused
        (fun y => publishOut y r))) = o))))) = _
  have ra (c : TC) :
      average (fun ta : TA => average (fun tb : TB => average (fun r : TR =>
        indicator ((aOf ta).elim failed (fun a => (bOf tb).elim failed (fun b =>
          (obsT pivot base aSource bSource terminal bTyped issued T hT (cOf c) a b).elim refused
            (fun y => publishOut y r))) = o)))) =
      (1-successMass aOf bOf) * indicator (failed=o) +
      successMass aOf bOf * average (fun p : A × B => average (fun r : TR =>
        indicator ((obsT pivot base aSource bSource terminal bTyped issued T hT (cOf c) p.1 p.2).elim refused
          (fun y => publishOut y r) = o))) := by
    have moveA : ∀ ta : TA, average (fun tb : TB => average (fun r : TR =>
        indicator ((aOf ta).elim failed (fun a => (bOf tb).elim failed (fun b =>
          (obsT pivot base aSource bSource terminal bTyped issued T hT (cOf c) a b).elim refused
            (fun y => publishOut y r))) = o))) =
        (aOf ta).elim (indicator (failed=o)) (fun a => average (fun tb : TB =>
          (bOf tb).elim (indicator (failed=o)) (fun b => average (fun r : TR =>
            indicator ((obsT pivot base aSource bSource terminal bTyped issued T hT (cOf c) a b).elim refused
              (fun y => publishOut y r) = o))))) := by
      intro ta
      cases aOf ta with
      | none => simp only [Option.elim_none, average_const]
      | some a =>
        simp only [Option.elim_some]
        apply congrArg average; funext tb
        cases bOf tb <;> simp only [Option.elim_none, Option.elim_some, average_const]
    simp_rw [moveA]
    rw [sampler_mean aOf aBalanced]
    simp_rw [sampler_mean bOf bBalanced]
    simp only [average_prod]
    unfold average successMass
    simp only [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, nsmul_eq_mul,
      ← Finset.mul_sum]
    have hn : (Fintype.card A : ℚ) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero
    field_simp
    <;> ring
  simp_rw [ra]
  simp only [average_prod]
  unfold average
  simp only [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, nsmul_eq_mul,
    ← Finset.mul_sum]
  have hn : (Fintype.card TC : ℚ) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero
  unfold indicator
  field_simp
  <;> ring

/-- Helper poles are an honest witness-dependent stop, mapped to refusal. -/
def stoppedAttemptT (stop : Columns F n → C → Prop) (T : Columns F n)
    (hT : T ∈ typedColumns base) (t : AttemptTape TC TA TB TR) : O :=
  if (aOf t.2.1).isSome ∧ (bOf t.2.2.1).isSome ∧ stop T (cOf t.1) then refused else
    attemptT pivot base aSource bSource terminal bTyped issued cOf aOf bOf publishOut failed refused T hT t

/-- The stop costs at most its challenge mass, in max-event TV.
The bound is uniform over valid traces and contains no observer. -/
theorem attempt_near_publicT
    (aTyped : ∀ a, aSource a ∈ typedColumns base)
    (degree : ∀ i, terminalDegree terminal (issued i))
    (aBalanced : ∀ a a', Nat.card {t // aOf t = some a} = Nat.card {t // aOf t = some a'})
    (bBalanced : ∀ b b', Nat.card {t // bOf t = some b} = Nat.card {t // bOf t = some b'})
    (stop : Columns F n → C → Prop) (eps : ℚ)
    (stopBound : ∀ T, T ∈ typedColumns base → specValid pivot aSource bSource terminal issued T →
      mass (push uniform cOf) (stop T) ≤ eps)
    (T : Columns F n) (hT : T ∈ typedColumns base) (valid : specValid pivot aSource bSource terminal issued T) :
    Near (push uniform (stoppedAttemptT pivot base aSource bSource terminal bTyped issued cOf aOf bOf
      publishOut failed refused stop T hT))
      (attemptLawT pivot base aSource bSource terminal bTyped issued cOf aOf bOf publishOut failed refused) eps := by
  rw [← attempt_public_lawT pivot base aSource bSource terminal bTyped issued cOf aOf bOf publishOut failed refused
    aTyped degree aBalanced bBalanced T hT valid]
  apply near_coupling uniform uniform_nonneg _ _ (fun t => stop T (cOf t.1))
  · intro t ht; simp [stoppedAttemptT, ht]
  · rw [mass_uniform_average]
    change average (fun t : AttemptTape TC TA TB TR => indicator (stop T (cOf t.1))) ≤ eps
    simp only [average_prod, average_const]
    change average (fun t : TC => if stop T (cOf t) then (1:ℚ) else 0) ≤ eps
    rw [← mass_uniform_average, ← push_event]
    exact stopBound T hT valid
/-- The explicit public attempt pivot law pivot is a probability law pivot on valid inputs. -/
theorem attemptLawT_probability
    (aTyped : ∀ a, aSource a ∈ typedColumns base)
    (degree : ∀ i, terminalDegree terminal (issued i))
    (aBalanced : ∀ a a', Nat.card {t // aOf t = some a} = Nat.card {t // aOf t = some a'})
    (bBalanced : ∀ b b', Nat.card {t // bOf t = some b} = Nat.card {t // bOf t = some b'})
    (T : Columns F n) (hT : T ∈ typedColumns base) (valid : specValid pivot aSource bSource terminal issued T) :
    (∀ o, 0 ≤ attemptLawT pivot base aSource bSource terminal bTyped issued cOf aOf bOf publishOut failed refused o) ∧
      (∑ o, attemptLawT pivot base aSource bSource terminal bTyped issued cOf aOf bOf publishOut failed refused o = 1) := by
  rw [← attempt_public_lawT pivot base aSource bSource terminal bTyped issued cOf aOf bOf publishOut failed refused
    aTyped degree aBalanced bBalanced T hT valid]
  exact ⟨push_nonneg uniform uniform_nonneg _, push_total _⟩

/-- Independent retry composition, including all refused markers and exhaustion.
Set fuel=8. `collapse` is public and must map every retry-triggering error to none.
This is the retryMass model; program attachment of fresh attempts remains separate. -/
theorem retry_publicT {H : Type*} [Fintype H]
    (collapse : O → Option H)
    (aTyped : ∀ a, aSource a ∈ typedColumns base)
    (degree : ∀ i, terminalDegree terminal (issued i))
    (aBalanced : ∀ a a', Nat.card {t // aOf t = some a} = Nat.card {t // aOf t = some a'})
    (bBalanced : ∀ b b', Nat.card {t // bOf t = some b} = Nat.card {t // bOf t = some b'})
    (T : Columns F n) (hT : T ∈ typedColumns base) (valid : specValid pivot aSource bSource terminal issued T)
    (k fuel : ℕ) (v : EndCertified.RetryView H) :
    EndCertified.retryMass (fun _ (w : ↥(typedColumns base)) => push
      (push uniform (attemptT pivot base aSource bSource terminal bTyped issued cOf aOf bOf publishOut failed refused w.val w.property)) collapse)
      ⟨T, hT⟩ k fuel v =
    EndCertified.retryMass (fun _ (_ : Unit) => push
      (attemptLawT pivot base aSource bSource terminal bTyped issued cOf aOf bOf publishOut failed refused) collapse)
      () k fuel v := by
  have he := attempt_public_lawT pivot base aSource bSource terminal bTyped issued cOf aOf bOf publishOut failed refused
    aTyped degree aBalanced bBalanced T hT valid
  induction fuel generalizing k v with
  | zero => cases v <;> rfl
  | succ fuel ih =>
    cases v with
    | exhausted => rfl
    | accepted h => simp only [EndCertified.retryMass, he]
    | refused rest => simp only [EndCertified.retryMass, he, ih]

end Attempt

theorem assembly_T1Approx
    {F E A B Ch C TC TA TB TR Addr Ans PC Pi : Type*}
    [Field F] [Field E] [AddCommGroup A] [AddCommGroup B]
    [Fintype F] [Fintype E] [Fintype A] [Fintype B] [Fintype C]
    [Fintype TC] [Fintype TA] [Fintype TB] [Fintype TR]
    [Nonempty TC] [Nonempty TA] [Nonempty TB] [Nonempty TR]
    [Fintype Addr] [Fintype Ans] [Nonempty Ans] [Fintype PC] [Fintype Pi]
    {n m nq N : ℕ} (S : Finset Addr) (pivot : Fin n → Bool)
    (base : Subfield F)
    (aSource : A →+ Columns F n) (bSource : B →+ Columns F n)
    (terminal : (Fin 3 → Fin 17 → F) → List F → Ch → F)
    (bTyped : ∀ b, bSource b ∈ typedColumns base)
    (aTyped : ∀ a, aSource a ∈ typedColumns base)
    (issued : (↥S → Ans) → C → Public F E Ch n m nq)
    (cOf : (↥S → Ans) → TC → C)
    (aOf : (↥S → Ans) → TA → Option A) (bOf : (↥S → Ans) → TB → Option B)
    (publishOut : (↥S → Ans) → C × (URecord F nq × V F E n m nq) → TR → Pi)
    (failed refused : (↥S → Ans) → Pi)
    (stop : (↥S → Ans) → Columns F n → C → Prop)
    (family : Columns F n → PC → Tree Addr Ans Pi N) (valid : Columns F n → Prop)
    (validTyped : ∀ T, valid T → T ∈ typedColumns base)
    (split : ∀ sigma : ↥S → Ans, _root_.Equiv (Tape Ans PC N) (AttemptTape TC TA TB TR))
    (factor : ∀ T (ht : valid T), ∀ sigma z,
      (fresh S (family T z.1) (fun _ => none) z.2 sigma).output =
        stoppedAttemptT pivot base aSource bSource terminal bTyped (issued sigma) (cOf sigma)
          (aOf sigma) (bOf sigma) (publishOut sigma) (failed sigma) (refused sigma)
          (stop sigma) T (validTyped T ht) (split sigma z))
    (degree : ∀ sigma i, terminalDegree terminal (issued sigma i))
    (aBalanced : ∀ sigma a a', Nat.card {t // aOf sigma t = some a} =
      Nat.card {t // aOf sigma t = some a'})
    (bBalanced : ∀ sigma b b', Nat.card {t // bOf sigma t = some b} =
      Nat.card {t // bOf sigma t = some b'})
    (validSpec : ∀ T, valid T → ∀ sigma, specValid pivot aSource bSource terminal (issued sigma) T)
    (eps : ℚ)
    (stopBound : ∀ sigma T, T ∈ typedColumns base → specValid pivot aSource bSource terminal (issued sigma) T →
      mass (push uniform (cOf sigma)) (stop sigma T) ≤ eps) :
    T1Approx S family valid (fun sigma =>
      attemptLawT pivot base aSource bSource terminal bTyped (issued sigma) (cOf sigma) (aOf sigma)
        (bOf sigma) (publishOut sigma) (failed sigma) (refused sigma)) eps := by
  intro T ht sigma e
  have h := attempt_near_publicT pivot base aSource bSource terminal bTyped (issued sigma) (cOf sigma)
    (aOf sigma) (bOf sigma) (publishOut sigma) (failed sigma) (refused sigma)
    aTyped (degree sigma) (aBalanced sigma) (bBalanced sigma) (stop sigma) eps (stopBound sigma)
    T (validTyped T ht) (validSpec T ht sigma) e
  rw [push_event] at h ⊢
  have transport : mass uniform (fun z : Tape Ans PC N =>
      e (fresh S (family T z.1) (fun _ => none) z.2 sigma).output) =
      mass uniform (fun t : AttemptTape TC TA TB TR =>
        e (stoppedAttemptT pivot base aSource bSource terminal bTyped (issued sigma) (cOf sigma)
          (aOf sigma) (bOf sigma) (publishOut sigma) (failed sigma) (refused sigma)
          (stop sigma) T (validTyped T ht) t)) := by
    rw [mass_uniform_average, mass_uniform_average]
    calc
      _ = average (fun z : Tape Ans PC N => if e
          (stoppedAttemptT pivot base aSource bSource terminal bTyped (issued sigma) (cOf sigma)
            (aOf sigma) (bOf sigma) (publishOut sigma) (failed sigma) (refused sigma)
            (stop sigma) T (validTyped T ht) (split sigma z)) then 1 else 0) := by
        apply congrArg average
        funext z
        rw [factor T ht sigma z]
      _ = _ := average_equiv (split sigma) (fun t : AttemptTape TC TA TB TR => if e
        (stoppedAttemptT pivot base aSource bSource terminal bTyped (issued sigma) (cOf sigma)
          (aOf sigma) (bOf sigma) (publishOut sigma) (failed sigma) (refused sigma)
          (stop sigma) T (validTyped T ht) t) then 1 else 0)
  rw [transport]
  exact h


#print axioms publicLawT_none
#print axioms spec_public_sampler_weighted
#print axioms spec_field_privacy_weighted
#print axioms field_expect
#print axioms attempt_public_lawT
#print axioms attempt_near_publicT
#print axioms attemptLawT_probability
#print axioms retry_publicT
#print axioms assembly_T1Approx
end PTOP.TypedAssemblyPivot
