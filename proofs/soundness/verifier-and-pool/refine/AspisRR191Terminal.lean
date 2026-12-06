import AspisRR191Statement

/-! Round 191, item 3 (terminal arm): the three-term first-bad estimate for
`N` calls. Round 183's abstract estimate is generic in the coordinate counts
`(B, S, G)`; here it is instantiated at the N-call census
`(Bc N, Sc N, Gc N) = (N * 262142, N, N * 524287)` and the resulting bound is
`threeTermN N W Q`. The marginal premises are carried as hypotheses on an
abstract carrier; they are PROVED, not assumed, on the independent product
carrier (all three families are coordinate projections), which shows the
premises satisfiable. The tree-derived guard marginals of the real N-tree
carrier are NOT proved here (round 186 proves them for two trees). -/
set_option autoImplicit false
noncomputable section
namespace AspisRR.Round191
open FS FS2 AspisV8PairedCommitment AspisR1
open AspisV8R19.DuplexFrames AspisV8R19.SourceDuplexStep
open AspisV8R19.MemoizedProgramLaw AspisV8R19.OracleProgramOps
open AspisV8R19.OracleResampling AspisRR.Repaired AspisRR.Operational AspisRR.VisitTrace
open OraclePortStoredExperimentC4
attribute [local instance] Classical.propDecidable

/-- The three-term estimate at the N-call census, abstract carrier, marginals
as premises. -/
theorem terminal_three_term_N {O X : Type} [Fintype X] [Nonempty X] (good : X → Prop)
    (N W Q : Nat)
    (lab : Fin (Bc N) → X → State) (sd : Fin (Sc N) → X → State) (gd : Fin (Gc N) → X → State)
    (labMarginal : ∀ j, Round183.SubUniform good (lab j))
    (sdMarginal : ∀ i, Round183.SubUniform good (sd i))
    (gdMarginal : ∀ g, Round183.SubUniform good (gd g))
    (seedDecode : Fin (Sc N) → Bytes → Bytes) (guardDecode : Fin (Gc N) → Bytes → Bytes)
    (p : Program Bytes State O) (base : Table Bytes State)
    (windows : ∀ H, Round133.W (Round167.inputReads (eval (complete base H) p).1) ≤ W)
    (queries : ∀ H, (eval (complete base H) p).1.length ≤ Q) :
    mean (fun x : X => lazyMean p base (fun r =>
      if good x ∧ ∃ input answer, (input,answer) ∈ r.1 ∧
        Round183.abstractDanger lab sd gd seedDecode guardDecode x input then (1:ℚ) else 0)) ≤
      threeTermN N W Q :=
  Round183.abstract_three_term good W Q lab sd gd labMarginal sdMarginal gdMarginal
    seedDecode guardDecode p base windows queries

/-- On the independent product carrier with `Bc N + Sc N + Gc N` coordinates the
premises hold and the estimate is `threeTermN N W Q`, for every program `p`
(any adversary continuation plus the terminal verifier) and base cache. -/
theorem terminal_three_term_N_product {O : Type} (N W Q : Nat)
    (seedDecode : Fin (Sc N) → Bytes → Bytes) (guardDecode : Fin (Gc N) → Bytes → Bytes)
    (p : Program Bytes State O) (base : Table Bytes State)
    (windows : ∀ H, Round133.W (Round167.inputReads (eval (complete base H) p).1) ≤ W)
    (queries : ∀ H, (eval (complete base H) p).1.length ≤ Q) :
    mean (fun values : Fin (Bc N + Sc N + Gc N) → State => lazyMean p base (fun r =>
      if ∃ input answer, (input,answer) ∈ r.1 ∧
        Round177.danger (fun j : Fin (Bc N) => (⟨j.val, by omega⟩ : Fin (Bc N + Sc N + Gc N)))
          (fun i : Fin (Sc N) => (⟨Bc N + i.val, by omega⟩ : Fin (Bc N + Sc N + Gc N)))
          (fun g : Fin (Gc N) => (⟨Bc N + Sc N + g.val, by omega⟩ : Fin (Bc N + Sc N + Gc N)))
          seedDecode guardDecode values input then (1:ℚ) else 0)) ≤ threeTermN N W Q :=
  Round183.abstract_recovers_reference (Bc N + Sc N + Gc N) (Bc N) (Sc N) (Gc N) W Q
    _ _ _ seedDecode guardDecode p base windows queries

/-! ### The hidden-label census: `Bc N` unopened coordinates. -/

theorem hidden_inner :
    (Finset.univ.filter (fun p : Fin 262144 => 2 ≤ p.val)).card = 262142 := by
  have h := Finset.card_bij (s := (Finset.univ : Finset (Fin 262142)))
    (t := Finset.univ.filter (fun p : Fin 262144 => 2 ≤ p.val))
    (fun q _ => (⟨q.val + 2, by omega⟩ : Fin 262144))
    (by intro q _; simp)
    (by intro a _ b _ e; ext; simpa [Fin.ext_iff] using e)
    (by
      intro p hp
      refine ⟨⟨p.val - 2, by omega⟩, Finset.mem_univ _, ?_⟩
      have := (Finset.mem_filter.mp hp).2
      ext; simp; omega)
  simpa using h.symm

/-- Exactly `N * 262142` hidden coordinates: every call has all but the two
opened leaf positions unopened. -/
theorem hidden_census (N : Nat) :
    (Finset.univ.filter (fun x : Fin N × Fin 262144 => 2 ≤ x.2.val)).card = Bc N := by
  have e : (Finset.univ.filter (fun x : Fin N × Fin 262144 => 2 ≤ x.2.val)) =
      (Finset.univ : Finset (Fin N)) ×ˢ (Finset.univ.filter (fun p : Fin 262144 => 2 ≤ p.val)) := by
    ext x; simp
  rw [e, Finset.card_product, hidden_inner]
  simp [Bc]

#print axioms terminal_three_term_N
#print axioms terminal_three_term_N_product
#print axioms hidden_inner
#print axioms hidden_census
end AspisRR.Round191
end
