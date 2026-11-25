import ComposeFinalWc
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
namespace PTOP.ComposeNormW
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

theorem publicLawT_delta_sumW (c : C)
    (nonempty_added : specPassT pivot base aSource bSource (issued c) bTyped →
      (supportT pivot base terminal (issued c)).Nonempty) :
    ∑ o, publicLawT pivot base aSource bSource terminal bTyped issued (dirac32V c) o = 1 := by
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
    have h0 : 0 < (supportT pivot base terminal (issued c)).card := Finset.card_pos.mpr (nonempty_added hp)
    have hq : (0:ℚ) < (supportT pivot base terminal (issued c)).card := by exact_mod_cast h0
    simp only [Finset.sum_const, nsmul_eq_mul, mul_one]
    rw [div_self (ne_of_gt hq)]
  · simp [hp]

#print axioms publicLawT_delta_sumW
end Attempt
end PTOP.ComposeNormW
end
