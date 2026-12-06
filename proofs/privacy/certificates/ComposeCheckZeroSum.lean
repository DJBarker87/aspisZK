import ComposeCheckZeroSpend

noncomputable section
open Classical
namespace PTOP.ComposeCheckZero
open PVSim PVSim.Causal PVSim.Prelude
open AspisV8R19.SourceDuplexStep AspisV8R19.DuplexFrames
open AspisV8R19.MemoizedProgramLaw
set_option autoImplicit false
set_option maxHeartbeats 400000
set_option maxRecDepth 4096
attribute [local instance] Classical.propDecidable Classical.decEq

/-- Pure arithmetic core. Extra-mask refusal remains allowed, in source order.
No outcome success or no-check premise is assumed. -/
theorem sum_path_no_checks {Z : Type} (a : Arith4 Z) (z : Z) (sem : Semantic.Success)
    (x : AspisRR.Public) (H : Hash)
    (boundaries_added : ∀ alpha : List Q4, alpha.length < 10 →
      a.boundaryOk (a.interpolate (a.roundValues z alpha alpha.length))
        (expectedRunning a z sem alpha) = true)
    (terminal_added : ∀ alpha : List Q4, alpha.length = 10 →
      a.terminalOk z sem alpha (expectedRunning a z sem alpha) = true)
    {n r : Nat} {c : Cursor4} {o : SumResult4}
    (path : SumPath4 a z sem x H n r c o)
    (total : n + r = 10) (length : c.alpha.length = r)
    (running : c.running = expectedRunning a z sem c.alpha) :
    o.cut = none ∨ ∃ k, o.cut = some (.extraMask k) := by
  revert total length running
  induction path with
  | terminal r c =>
    intro total length running
    have ht := terminal_added c.alpha (by omega)
    simp only [running, ht, ite_true]
    exact Or.inl True.intro
  | boundary n r c hb =>
    intro total length running
    have h := boundaries_added c.alpha (by omega)
    have he : a.boundaryOk (roundPolynomial4 a z c r) c.running = true := by
      simpa only [roundPolynomial4, length, running] using h
    rw [he] at hb
    cases hb
  | extra n r c hb he =>
    intro total length running
    exact Or.inr ⟨r,rfl⟩
  | next n r c o hb he tail ih =>
    intro total length running
    apply ih (by omega)
    · simp only [acceptedRound4, challenged4, List.length_append, List.length_singleton]
      omega
    · simp only [acceptedRound4, challenged4, expectedRunning_append]
      simp only [roundPolynomial4, length]

/-- Each of the ten native boundary terminal constructors is excluded. -/
theorem sum_boundary_impossible {Z : Type} (a : Arith4 Z) (z : Z) (sem : Semantic.Success)
    (x : AspisRR.Public) (H : Hash)
    (boundaries_added : ∀ alpha : List Q4, alpha.length < 10 →
      a.boundaryOk (a.interpolate (a.roundValues z alpha alpha.length))
        (expectedRunning a z sem alpha) = true)
    (terminal_added : ∀ alpha : List Q4, alpha.length = 10 →
      a.terminalOk z sem alpha (expectedRunning a z sem alpha) = true)
    (k : Nat) :
    (eval H (sumcheckCode a z sem x 10 0 (initialCursor4 a z sem))).2.cut ≠ some (.boundary k) := by
  obtain ⟨o,path,ev⟩ := sumcheckCode_eval a z sem x H 10 0 (initialCursor4 a z sem)
  have good := sum_path_no_checks a z sem x H boundaries_added terminal_added path rfl rfl rfl
  rw [ev]
  rcases good with h | ⟨r,h⟩ <;> rw [h] <;> simp

 theorem sum_terminal_impossible {Z : Type} (a : Arith4 Z) (z : Z) (sem : Semantic.Success)
    (x : AspisRR.Public) (H : Hash)
    (boundaries_added : ∀ alpha : List Q4, alpha.length < 10 →
      a.boundaryOk (a.interpolate (a.roundValues z alpha alpha.length))
        (expectedRunning a z sem alpha) = true)
    (terminal_added : ∀ alpha : List Q4, alpha.length = 10 →
      a.terminalOk z sem alpha (expectedRunning a z sem alpha) = true) :
    (eval H (sumcheckCode a z sem x 10 0 (initialCursor4 a z sem))).2.cut ≠ some .terminal := by
  obtain ⟨o,path,ev⟩ := sumcheckCode_eval a z sem x H 10 0 (initialCursor4 a z sem)
  have good := sum_path_no_checks a z sem x H boundaries_added terminal_added path rfl rfl rfl
  rw [ev]
  rcases good with h | ⟨r,h⟩ <;> rw [h] <;> simp

#print axioms sum_path_no_checks
#print axioms sum_boundary_impossible
#print axioms sum_terminal_impossible
end PTOP.ComposeCheckZero
end
