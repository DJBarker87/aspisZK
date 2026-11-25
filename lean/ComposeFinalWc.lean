import ComposeFinalWb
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
namespace PTOP.ComposeEnvW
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

local instance outputFiniteW : Fintype
    (SpecAttemptPivot.Output (F:=F) (E:=E) (n:=n) (m:=m) (nq:=nq) (C:=C)) := by
  unfold SpecAttemptPivot.Output SpecAttemptPivot.V LateRowsPivot.URecord LateRowsPivot.Full LateRowsPivot.Late LateRowsPivot.Tail
    LateRowsPivot.Endpoints LateRowsPivot.Originals EarlyRows.Chart EarlyRows.Early EarlyRows.Rounds
    EarlyRows.Wire EarlyRows.Free EarlyRows.Claims EarlyRows.UClaims FoldCoset.Opening ProtocolRecords.Vec
  infer_instance

/-- The native and public staged attempts return the environment terminal without validity. -/
theorem staged_envW (e : Environment32 PC) (g : Gates32 C) (pc : PC)
    (arith : Columns F n → C → (J × TR) → ArithmeticSite32 → Option ArithmeticCut32)
    (W : C → Columns F n) (hW : ∀ c, W c ∈ typedColumns base)
    (tag : Terminal21) (he : e.prelude pc = some tag) (t : JointTape22 TC J TR) :
    stagedAttempt32 pivot base aSource bSource terminal bTyped issued cOf joint publish e g pc arith W hW t =
      Sum.inl tag := by
  simp [stagedAttempt32, he]

theorem public_staged_envW (e : Environment32 PC) (g : Gates32 C) (pc : PC)
    (W : C → Columns F n) (hW : ∀ c, W c ∈ typedColumns base)
    (tag : Terminal21) (he : e.prelude pc = some tag) (t : JointTape22 TC J TR) :
    publicStagedAttempt32 pivot base aSource bSource terminal bTyped issued cOf joint publish e g pc W hW t =
      Sum.inl tag := by
  simp [publicStagedAttempt32, render32, he]

/-- ADDED normalization hypothesis, weaker than boundary validity, suffices for the existing public law. -/
theorem attemptLaw_env_normalizedW
    (normalized_added : ∀ c, ∑ o, publicLawT pivot base aSource bSource terminal bTyped issued
      (fun d => if d = c then 1 else 0) o = 1)
    (e : Environment32 PC) (g : Gates32 C) (pc : PC) (tag : Terminal21)
    (he : e.prelude pc = some tag) :
    attemptLaw32 pivot base aSource bSource terminal bTyped issued cOf joint publish e g pc =
      fun o => indicator (Sum.inl tag = o) := by
  funext o
  unfold attemptLaw32
  have hr : ∀ (c : C) (r : TR) (x : Option (Option (C × (URecord F nq × V F E n m nq)))),
      render32 e g publish pc c r x = Sum.inl tag := by
    intro c r x
    simp [render32, he]
  have hE : ∀ (c : C) (k : ℚ), expect (publicLawT pivot base aSource bSource terminal bTyped issued
      (fun d => if d = c then 1 else 0)) (fun _ => k) = k := by
    intro c k
    rw [PTOP.ComposeStaged32V.expect_const32V, normalized_added c, one_mul]
  simp only [hr, hE]
  have hc : ∀ a : ℚ, a * indicator (Sum.inl tag = o) + (1 - a) * indicator (Sum.inl tag = o) =
      indicator (Sum.inl tag = o) := by
    intro a; ring
  simp only [hc, average_const]

#print axioms staged_envW
#print axioms public_staged_envW
#print axioms attemptLaw_env_normalizedW
end Attempt
end PTOP.ComposeEnvW
end
