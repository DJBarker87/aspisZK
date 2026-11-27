import ComposeCheckZeroSum
import ComposeCheckZeroStages

noncomputable section
open Classical
namespace PTOP.ComposeCheckZero
open ProtocolRecords EarlyRows TypedSpecPivot SpecAttemptPivot
open PVSim PVSim.Causal PVSim.Prelude PVSim.PreludeJoin
open AspisV8R19.SourceDuplexStep AspisV8R19.DuplexFrames
open AspisV8R19.MemoizedProgramLaw
set_option autoImplicit false
set_option maxHeartbeats 400000
set_option maxRecDepth 4096
attribute [local instance] Classical.propDecidable Classical.decEq

section Consume
variable {F E A B Ch I Z D : Type} [Field F] [Field E] [AddCommGroup A] [AddCommGroup B]
    {n m nq : Nat} {pivot : Fin n → Bool} {base : Subfield F}
    {aSource : A →+ Columns F n} {bSource : B →+ Columns F n}
    {terminal : (Fin 3 → Fin 17 → F) → List F → Ch → F}
    {bTyped : ∀ b, bSource b ∈ typedColumns base}
    {issued : I → SpecAttempt.Public F E Ch n m nq}
    {cov : Prop} {clear : I → Prop} {W : I → Columns F n}
    {s : CallInputs21 Z D} {rep : _root_.Equiv Q4 F}
    {boundaryValue : Values4 28 → F} {terminalValue : Z → Semantic.Success → List Q4 → F}
    (valid_added : validSpend_added pivot base aSource bSource terminal bTyped issued cov clear W
      s rep boundaryValue terminalValue)
include valid_added

theorem spend_boundary_pass
    (boundary_interpretation_added : ∀ v q,
      s.arith4.boundaryOk v q = decide (boundaryValue v = rep q))
    (mat : Material4) (alpha : List Q4) (hl : alpha.length < 10) :
    let a := liftArith421 s.arith4
    let z := a.columns mat
    a.boundaryOk (a.interpolate (a.roundValues z alpha alpha.length)) (expectedRunning a z mat.semantic alpha) = true := by
  dsimp only [liftArith421]
  rw [boundary_interpretation_added]
  exact decide_eq_true (valid_added.boundaries mat alpha hl)

theorem spend_terminal_pass
    (terminal_interpretation_added : ∀ z sem alpha q,
      (liftArith421 s.arith4).terminalOk z sem alpha q = decide (terminalValue z sem alpha = rep q))
    (mat : Material4) (alpha : List Q4) (hl : alpha.length = 10) :
    let a := liftArith421 s.arith4
    let z := a.columns mat
    a.terminalOk z mat.semantic alpha (expectedRunning a z mat.semantic alpha) = true := by
  dsimp only
  rw [terminal_interpretation_added]
  exact decide_eq_true (valid_added.terminal_equality mat alpha hl)

theorem spend_semantic_safe (public_error_absent : ∀ lambda chi, s.helper lambda chi ≠ .error .publicError)
    (x : AspisRR.Public) (H : Hash) (a : Nat) (coins : Coins) (store : Store)
    (ready : Ready) (st : State) (prior : List EEvent) (enc : Semantic.EncodeC2) (mask : Semantic.MaskSum) :
    (semanticFrom3 x H a coins store ready st prior s.helper
      (Semantic.applyPadding (s.padding (restrictReady21 ready))) enc mask).outcome = .stopped (.helper .activePole) ∨
    ∃ sem, (semanticFrom3 x H a coins store ready st prior s.helper
      (Semantic.applyPadding (s.padding (restrictReady21 ready))) enc mask).outcome = .success sem := by
  apply semantic_only_pole_or_success x H a coins store ready st prior s.helper _ enc mask public_error_absent
  intro lambda chi raw hh
  obtain ⟨hs,hp,hl⟩ := valid_added.padding_length (restrictReady21 ready) lambda chi raw hh
  exact ⟨hs,hp,hl,valid_added.helper_total _ _ _ _ _ hh hp⟩

end Consume

#print axioms spend_boundary_pass
#print axioms spend_terminal_pass
#print axioms spend_semantic_safe
end PTOP.ComposeCheckZero
end
