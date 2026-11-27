import ComposeStaged32P
import CausalWitness20V
import CallLaw31V

/-! Pass 37 (ComposeStaged32V).  NEW file, suffix V; imports ComposeStaged32P, CausalWitness20V, CallLaw31V; no existing
file edited.  The attempt law of the staged model WITHOUT a validity premise at pole challenges:
  * `field_expect32V`        : the fixed-challenge field law at a challenge satisfying `clear`, using validity AT THAT
                               CHALLENGE only (old: field_expect32, valid20 at every challenge);
  * `attemptLaw32_nonneg/sum_le` : the attempt law is a sub-probability law, with no validity at all;
  * `staged_pt32V`, `staged_pt_env32V` : the per-(challenge, tape) identity between the public staged attempt and the
                               attempt law at `clear` challenges (balanced sampler / environment terminal);
  * `law32_split`            : SplitLaw (CallLaw31V) of the public staged attempt against the attempt law, with good =
                               "the decoded challenge satisfies `clear`". -/
noncomputable section
open Classical
open scoped BigOperators
namespace PTOP.ComposeStaged32V
variable (pivot : Fin 10 → Bool)
open ProtocolRecords EarlyRows LateRowsPivot SpecAttemptPivot TypedSpecPivot TypedAssemblyPivot
open CausalWitness20P CausalWitness20V T1AssemblyPivot PrivacyGame PrivacyGame.Chain CallLawPivot
open ComposeArithmetic22P ComposeObligations26P ComposeArithmetic27P ComposeSplit28P
open ComposeMemo29P ComposeCollision30P ComposeTerminal31P ComposeStaged32P CallLaw31V
open AspisV8R19.DuplexFrames AspisV8R19.SourceDuplexStep
open AspisV8R19.MemoizedProgramLaw AspisV8R19.OracleProgramOps
open PVSim.Causal PVSim.Prelude PVSim.PreludeJoin
open PTOP.SpecAttempt (Public)
attribute [local instance] Classical.propDecidable Classical.decEq
set_option autoImplicit false
set_option maxHeartbeats 800000
set_option maxRecDepth 2048
set_option synthInstance.maxSize 4096
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
set_option linter.unusedTactic false
set_option linter.unnecessarySeqFocus false

theorem avg_le32V {X : Type} [Fintype X] (f h : X → ℚ) (hh : ∀ x, f x ≤ h x) : average f ≤ average h := by
  unfold average
  gcongr with x hx
  exact hh x

theorem avg_nonneg32V {X : Type} [Fintype X] (f : X → ℚ) (hh : ∀ x, 0 ≤ f x) : 0 ≤ average f := by
  unfold average
  exact div_nonneg (Finset.sum_nonneg (fun x _ => hh x)) (Nat.cast_nonneg _)

theorem avg_sum32V {X O : Type} [Fintype X] [Fintype O] (f : O → X → ℚ) :
    ∑ o, average (f o) = average (fun x => ∑ o, f o x) := by
  unfold average
  rw [← Finset.sum_div, Finset.sum_comm]

section Attempt
variable {F E A B Ch C TC J TR Pi PC : Type}
  [Field F] [Field E] [AddCommGroup A] [AddCommGroup B]
  [Fintype F] [Fintype E] [Fintype A] [Fintype B] [Fintype C]
  [Fintype TC] [Fintype J] [Fintype TR] [Fintype Pi]
  [Nonempty TC] [Nonempty J] [Nonempty TR] {n m nq : Nat} (pivot : Fin n → Bool)
  (base : Subfield F) (aSource : A →+ Columns F n) (bSource : B →+ Columns F n)
  (terminal : (Fin 3 → Fin 17 → F) → List F → Ch → F)
  (bTyped : ∀ b, bSource b ∈ typedColumns base)
  (issued : C → Public F E Ch n m nq) (cOf : TC → C)
  (joint : J → Option (A × B))
  (publish : C × (URecord F nq × V F E n m nq) → TR → Pi)

local instance outputFinite32V : Fintype
    (SpecAttemptPivot.Output (F:=F) (E:=E) (n:=n) (m:=m) (nq:=nq) (C:=C)) := by
  unfold SpecAttemptPivot.Output SpecAttemptPivot.V LateRowsPivot.URecord LateRowsPivot.Full LateRowsPivot.Late LateRowsPivot.Tail
    LateRowsPivot.Endpoints LateRowsPivot.Originals EarlyRows.Chart EarlyRows.Early EarlyRows.Rounds
    EarlyRows.Wire EarlyRows.Free EarlyRows.Claims EarlyRows.UClaims FoldCoset.Opening ProtocolRecords.Vec
  infer_instance

theorem sum_indicator32V {Y : Type} [Fintype Y] (a : Y) : ∑ o, indicator (a = o) = (1:ℚ) := by
  unfold indicator
  simp

/-- The point-mass weights at a challenge. -/
abbrev dirac32V (c : C) : C → ℚ := fun d => if d = c then 1 else 0

theorem publicLawT_delta_nonneg (c : C)
    (o : SpecAttemptPivot.Output (F:=F) (E:=E) (n:=n) (m:=m) (nq:=nq) (C:=C)) :
    0 ≤ publicLawT pivot base aSource bSource terminal bTyped issued (dirac32V c) o := by
  unfold publicLawT
  apply Finset.sum_nonneg
  intro d _
  apply mul_nonneg
  · by_cases h : d = c <;> simp [dirac32V, h]
  · split_ifs
    · exact div_nonneg (Finset.sum_nonneg (fun y _ => by split_ifs <;> norm_num)) (Nat.cast_nonneg _)
    · norm_num
    · norm_num

theorem publicLawT_delta_sum_le (c : C) :
    ∑ o, publicLawT pivot base aSource bSource terminal bTyped issued (dirac32V c) o ≤ 1 := by
  have hc : ∀ o, publicLawT pivot base aSource bSource terminal bTyped issued (dirac32V c) o =
      (if specPassT pivot base aSource bSource (issued c) bTyped then
        (∑ y ∈ supportT pivot base terminal (issued c), if publishT pivot base issued c y = o then (1:ℚ) else 0) /
          (supportT pivot base terminal (issued c)).card
        else if none = o then 1 else 0) := by
    intro o
    unfold publicLawT
    simp only [dirac32V, ite_mul, one_mul, zero_mul, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
  simp_rw [hc]
  by_cases hp : specPassT pivot base aSource bSource (issued c) bTyped
  · simp only [hp, ite_true]
    have hswap : (∑ o : SpecAttemptPivot.Output (F:=F) (E:=E) (n:=n) (m:=m) (nq:=nq) (C:=C),
        ∑ y ∈ supportT pivot base terminal (issued c), if publishT pivot base issued c y = o then (1:ℚ) else 0) =
        ∑ y ∈ supportT pivot base terminal (issued c), ∑ o : SpecAttemptPivot.Output (F:=F) (E:=E) (n:=n) (m:=m) (nq:=nq) (C:=C),
          if publishT pivot base issued c y = o then (1:ℚ) else 0 := Finset.sum_comm
    rw [← Finset.sum_div, hswap]
    have h1 : ∀ y ∈ supportT pivot base terminal (issued c),
        (∑ o, if publishT pivot base issued c y = o then (1:ℚ) else 0) = 1 := by
      intro y _
      have := sum_indicator32V (Y := SpecAttemptPivot.Output (F:=F) (E:=E) (n:=n) (m:=m) (nq:=nq) (C:=C))
        (publishT pivot base issued c y)
      simpa [indicator] using this
    rw [Finset.sum_congr rfl h1]
    by_cases h0 : (supportT pivot base terminal (issued c)).card = 0
    · simp [h0]
    · have : (0:ℚ) < (supportT pivot base terminal (issued c)).card := by
        exact_mod_cast Nat.pos_of_ne_zero h0
      simp only [Finset.sum_const, nsmul_eq_mul, mul_one]
      rw [div_self (ne_of_gt this)]
  · simp [hp]

theorem expect_const32V {X : Type} [Fintype X] (w : X → ℚ) (k : ℚ) :
    expect w (fun _ => k) = (∑ x, w x) * k := by
  unfold expect
  rw [Finset.sum_mul]

theorem push_none_bounds32V :
    0 ≤ push (uniform : J → ℚ) joint none ∧ push (uniform : J → ℚ) joint none ≤ 1 := by
  refine ⟨push_nonneg _ (fun _ => uniform_nonneg _) _ _, ?_⟩
  have h := push_total (X := J) joint
  have h1 : push (uniform : J → ℚ) joint none ≤ ∑ y, push (uniform : J → ℚ) joint y :=
    Finset.single_le_sum (f := fun y => push (uniform : J → ℚ) joint y)
      (fun y _ => push_nonneg _ (fun _ => uniform_nonneg _) _ _) (Finset.mem_univ none)
  linarith

/-- The integrand of attemptLaw32 at a challenge-tape (tc, r). -/
def Bint32 {PC : Type} (e : Environment32 PC) (g : Gates32 C) (pc : PC) (tc : TC) (r : TR) (o : Outcome31 Pi) : ℚ :=
  push uniform joint none * indicator (render32 e g publish pc (cOf tc) r none = o) +
  (1-push uniform joint none) * expect
    (publicLawT pivot base aSource bSource terminal bTyped issued (dirac32V (cOf tc)))
    (fun y => indicator (render32 e g publish pc (cOf tc) r (some y) = o))

theorem attemptLaw32_eq {PC : Type} (e : Environment32 PC) (g : Gates32 C) (pc : PC) (o : Outcome31 Pi) :
    attemptLaw32 pivot base aSource bSource terminal bTyped issued cOf joint publish e g pc o =
      average (fun tc : TC => average (fun r : TR =>
        Bint32 pivot base aSource bSource terminal bTyped issued cOf joint publish e g pc tc r o)) := rfl

theorem Bint32_nonneg {PC : Type} (e : Environment32 PC) (g : Gates32 C) (pc : PC) (tc : TC) (r : TR) (o : Outcome31 Pi) :
    0 ≤ Bint32 pivot base aSource bSource terminal bTyped issued cOf joint publish e g pc tc r o := by
  obtain ⟨hf0, hf1⟩ := push_none_bounds32V joint
  unfold Bint32
  have hi : ∀ p : Prop, 0 ≤ indicator p := fun p => by unfold indicator; split_ifs <;> norm_num
  apply add_nonneg
  · exact mul_nonneg hf0 (hi _)
  · apply mul_nonneg (by linarith)
    unfold expect
    apply Finset.sum_nonneg
    intro y _
    exact mul_nonneg (publicLawT_delta_nonneg pivot base aSource bSource terminal bTyped issued _ y) (hi _)

theorem Bint32_sum_le {PC : Type} (e : Environment32 PC) (g : Gates32 C) (pc : PC) (tc : TC) (r : TR) :
    ∑ o, Bint32 pivot base aSource bSource terminal bTyped issued cOf joint publish e g pc tc r o ≤ 1 := by
  obtain ⟨hf0, hf1⟩ := push_none_bounds32V joint
  unfold Bint32
  rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum, sum_indicator32V]
  have h2 : ∑ o, expect
      (publicLawT pivot base aSource bSource terminal bTyped issued (dirac32V (cOf tc)))
      (fun y => indicator (render32 e g publish pc (cOf tc) r (some y) = o)) =
      ∑ y, publicLawT pivot base aSource bSource terminal bTyped issued (dirac32V (cOf tc)) y := by
    unfold expect
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro y _
    rw [← Finset.mul_sum, sum_indicator32V, mul_one]
  rw [h2]
  have h3 := publicLawT_delta_sum_le pivot base aSource bSource terminal bTyped issued (cOf tc)
  nlinarith

theorem attemptLaw32_nonneg {PC : Type} (e : Environment32 PC) (g : Gates32 C) (pc : PC) (o : Outcome31 Pi) :
    0 ≤ attemptLaw32 pivot base aSource bSource terminal bTyped issued cOf joint publish e g pc o := by
  rw [attemptLaw32_eq]
  exact avg_nonneg32V _ (fun tc => avg_nonneg32V _ (fun r =>
    Bint32_nonneg pivot base aSource bSource terminal bTyped issued cOf joint publish e g pc tc r o))

theorem attemptLaw32_sum_le {PC : Type} (e : Environment32 PC) (g : Gates32 C) (pc : PC) :
    ∑ o, attemptLaw32 pivot base aSource bSource terminal bTyped issued cOf joint publish e g pc o ≤ 1 := by
  simp_rw [attemptLaw32_eq]
  rw [avg_sum32V]
  have : average (fun tc : TC => ∑ o, average (fun r : TR =>
      Bint32 pivot base aSource bSource terminal bTyped issued cOf joint publish e g pc tc r o)) ≤
      average (fun _ : TC => (1:ℚ)) := by
    apply avg_le32V
    intro tc
    rw [avg_sum32V]
    calc _ ≤ average (fun _ : TR => (1:ℚ)) := by
          apply avg_le32V
          intro r
          exact Bint32_sum_le pivot base aSource bSource terminal bTyped issued cOf joint publish e g pc tc r
      _ = 1 := average_const 1
  exact this.trans (le_of_eq (average_const 1))

/-- The fixed-challenge field law at a `clear` challenge: validity is used at that challenge only. -/
theorem field_expect32V (clear : C → Prop) (c : C) (hc : clear c)
    (aTyped : ∀ a, aSource a ∈ typedColumns base)
    (degree : ∀ c, specPassT pivot base aSource bSource (issued c) bTyped → terminalDegree terminal (issued c))
    (W : C → Columns F n) (hW : ∀ c, W c ∈ typedColumns base)
    (valid : validClear pivot base aSource bSource terminal bTyped issued clear W)
    (f : SpecAttemptPivot.Output (F:=F) (E:=E) (n:=n) (m:=m) (nq:=nq) (C:=C) → ℚ) :
    average (fun p : A × B => f (obs20 pivot base aSource bSource terminal bTyped issued W hW c p.1 p.2)) =
      expect (publicLawT pivot base aSource bSource terminal bTyped issued (dirac32V c)) f := by
  have h := field_expect20V pivot base aSource bSource terminal bTyped issued clear (dirac32V c)
    (fun i hi => by
      by_cases h : i = c
      · subst h; exact absurd hc hi
      · simp [dirac32V, h])
    aTyped degree W hW valid f
  simpa only [dirac32V, ite_mul, one_mul, zero_mul, Finset.sum_ite_eq', Finset.mem_univ, ite_true] using h

/-- Per (challenge, received tape) identity at a `clear` challenge: balanced sampler. -/
theorem staged_pt32V (clear : C → Prop)
    (aTyped : ∀ a, aSource a ∈ typedColumns base)
    (degree : ∀ c, specPassT pivot base aSource bSource (issued c) bTyped → terminalDegree terminal (issued c))
    (balanced : ∀ p q, Nat.card {t // joint t = some p} = Nat.card {t // joint t = some q})
    {PC : Type} (e : Environment32 PC) (g : Gates32 C) (pc : PC)
    (W : C → Columns F n) (hW : ∀ c, W c ∈ typedColumns base)
    (valid : validClear pivot base aSource bSource terminal bTyped issued clear W)
    (tc : TC) (hc : clear (cOf tc)) (r : TR) (o : Outcome31 Pi) :
    average (fun j : J => indicator (render32 e g publish pc (cOf tc) r
      ((joint j).map (fun p => obs20 pivot base aSource bSource terminal bTyped issued W hW (cOf tc) p.1 p.2)) = o)) =
    Bint32 pivot base aSource bSource terminal bTyped issued cOf joint publish e g pc tc r o := by
  have hm := sampler_mean joint balanced
    (indicator (render32 e g publish pc (cOf tc) r none = o))
    (fun p : A × B => indicator (render32 e g publish pc (cOf tc) r
      (some (obs20 pivot base aSource bSource terminal bTyped issued W hW (cOf tc) p.1 p.2)) = o))
  have move (j : J) : indicator (render32 e g publish pc (cOf tc) r
      ((joint j).map (fun p => obs20 pivot base aSource bSource terminal bTyped issued W hW (cOf tc) p.1 p.2)) = o) =
      (joint j).elim (indicator (render32 e g publish pc (cOf tc) r none = o))
        (fun p => indicator (render32 e g publish pc (cOf tc) r
          (some (obs20 pivot base aSource bSource terminal bTyped issued W hW (cOf tc) p.1 p.2)) = o)) := by
    cases joint j <;> rfl
  simp_rw [move]
  rw [hm]
  unfold Bint32
  congr 1
  congr 1
  exact field_expect32V pivot base aSource bSource terminal bTyped issued clear (cOf tc) hc aTyped degree W hW valid
    (fun y => indicator (render32 e g publish pc (cOf tc) r (some y) = o))

/-- The same identity when the prelude of the environment is a terminal (no sampler balance needed). -/
theorem staged_pt_env32V (clear : C → Prop)
    (aTyped : ∀ a, aSource a ∈ typedColumns base)
    (degree : ∀ c, specPassT pivot base aSource bSource (issued c) bTyped → terminalDegree terminal (issued c))
    {PC : Type} (e : Environment32 PC) (g : Gates32 C) (pc : PC) (tag : Terminal21)
    (he : e.prelude pc = some tag)
    (W : C → Columns F n) (hW : ∀ c, W c ∈ typedColumns base)
    (valid : validClear pivot base aSource bSource terminal bTyped issued clear W)
    (tc : TC) (hc : clear (cOf tc)) (r : TR) (o : Outcome31 Pi) :
    average (fun j : J => indicator (render32 e g publish pc (cOf tc) r
      ((joint j).map (fun p => obs20 pivot base aSource bSource terminal bTyped issued W hW (cOf tc) p.1 p.2)) = o)) =
    Bint32 pivot base aSource bSource terminal bTyped issued cOf joint publish e g pc tc r o := by
  have hr : ∀ (x : Option (Option (C × (URecord F nq × V F E n m nq)))),
      render32 e g publish pc (cOf tc) r x = (Sum.inl tag : Outcome31 Pi) := by
    intro x
    simp [render32, he]
  have hE := field_expect32V pivot base aSource bSource terminal bTyped issued clear (cOf tc) hc aTyped degree W hW valid
    (fun _ => indicator ((Sum.inl tag : Outcome31 Pi) = o))
  rw [average_const] at hE
  unfold Bint32
  simp only [hr]
  rw [← hE]
  simp only [average_const]
  ring

/-- SplitLaw of the public staged attempt against the attempt law. -/
theorem law32_split (clear : C → Prop) {PC : Type} (e : Environment32 PC) (g : Gates32 C) (pc : PC)
    (W : C → Columns F n) (hW : ∀ c, W c ∈ typedColumns base)
    (hpt : ∀ tc, clear (cOf tc) → ∀ (r : TR) (o : Outcome31 Pi),
      average (fun j : J => indicator (render32 e g publish pc (cOf tc) r
        ((joint j).map (fun p => obs20 pivot base aSource bSource terminal bTyped issued W hW (cOf tc) p.1 p.2)) = o)) =
      Bint32 pivot base aSource bSource terminal bTyped issued cOf joint publish e g pc tc r o) :
    SplitLaw (fun t : JointTape22 TC J TR => clear (cOf t.1))
      (publicStagedAttempt32 pivot base aSource bSource terminal bTyped issued cOf joint publish e g pc W hW)
      (attemptLaw32 pivot base aSource bSource terminal bTyped issued cOf joint publish e g pc) := by
  let b : TC → Outcome31 Pi → ℚ := fun tc o => average (fun r : TR =>
    Bint32 pivot base aSource bSource terminal bTyped issued cOf joint publish e g pc tc r o)
  have hb0 : ∀ tc o, 0 ≤ b tc o := fun tc o => avg_nonneg32V _ (fun r =>
    Bint32_nonneg pivot base aSource bSource terminal bTyped issued cOf joint publish e g pc tc r o)
  have hbs : ∀ tc, ∑ o, b tc o ≤ 1 := by
    intro tc
    show ∑ o, average (fun r : TR => Bint32 pivot base aSource bSource terminal bTyped issued cOf joint publish e g pc tc r o) ≤ 1
    rw [avg_sum32V]
    calc _ ≤ average (fun _ : TR => (1:ℚ)) := avg_le32V _ _ (fun r =>
          Bint32_sum_le pivot base aSource bSource terminal bTyped issued cOf joint publish e g pc tc r)
      _ = 1 := average_const 1
  have hv : ∀ o, attemptLaw32 pivot base aSource bSource terminal bTyped issued cOf joint publish e g pc o =
      average (fun tc => b tc o) := fun o => rfl
  have hchi : ∀ o, mass (uniform : JointTape22 TC J TR → ℚ)
      (fun t => clear (cOf t.1) ∧ publicStagedAttempt32 pivot base aSource bSource terminal bTyped issued cOf joint
        publish e g pc W hW t = o) = average (fun tc => if clear (cOf tc) then b tc o else 0) := by
    intro o
    rw [mass_uniform_average, average_prod]
    apply congrArg average
    funext tc
    by_cases hc : clear (cOf tc)
    · simp only [hc, true_and, ite_true]
      rw [average_prod, average_comm]
      apply congrArg average
      funext r
      have := hpt tc hc r o
      refine Eq.trans ?_ this
      apply congrArg average
      funext j
      by_cases h : render32 e g publish pc (cOf tc) r ((joint j).map (fun p =>
        obs20 pivot base aSource bSource terminal bTyped issued W hW (cOf tc) p.1 p.2)) = o <;>
        simp [indicator, publicStagedAttempt32, h]
    · simp [hc, average_const]
  refine ⟨fun o => ?_, ?_⟩
  · rw [hchi, hv]
    apply avg_le32V
    intro tc
    by_cases hc : clear (cOf tc) <;> simp [hc, hb0 tc o]
  · refine ⟨fun o => average (fun tc => if clear (cOf tc) then 0 else b tc o), fun o => ?_, ?_, fun o => ?_⟩
    · exact avg_nonneg32V _ (fun tc => by by_cases hc : clear (cOf tc) <;> simp [hc, hb0 tc o])
    · rw [avg_sum32V]
      have hm : mass (uniform : JointTape22 TC J TR → ℚ) (fun t => ¬ clear (cOf t.1)) =
          average (fun tc : TC => if clear (cOf tc) then (0:ℚ) else 1) := by
        rw [mass_uniform_average, average_prod]
        apply congrArg average
        funext tc
        by_cases hc : clear (cOf tc) <;> simp [hc, average_const]
      rw [hm]
      apply avg_le32V
      intro tc
      by_cases hc : clear (cOf tc)
      · simp [hc]
      · simp only [hc, ite_false]
        exact hbs tc
    · rw [hchi, hv, ← average_add]
      apply avg_le32V
      intro tc
      by_cases hc : clear (cOf tc) <;> simp [hc]

end Attempt

end PTOP.ComposeStaged32V
end
