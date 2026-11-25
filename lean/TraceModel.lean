import LinkModel
import ConcreteSources2
import MaskValidity2
import TraceLink

/-! Per-proof public-data transcriptions, not emission attachments.
This pass stops at T2(d): literal terminal accesses do not avoid dependent
or eligible cells. A selector-sensitive semantic dependence relation would
be a different definition and is deliberately not substituted here. -/
noncomputable section
namespace PTOP.TraceModel
open ProtocolRecords EarlyRows LateRows SpecAttempt TypedSpec LinkModel
open scoped BigOperators
attribute [local instance] Classical.propDecidable Classical.decEq

/-- Physical rows use the client's MSB-first Boolean convention. -/
def physicalRow (j : Fin 1024) : TraceRows := fun i => j.val.testBit (9-i.val)

def lastRow : TraceRows := physicalRow 1023

theorem lastRow_ne_zero : lastRow ≠ zeroRow := by
  intro h
  have he := congrFun h 0
  change true = false at he
  cases he

variable {F E Ch : Type} [Field F] [Field E]
  (c : Public F E Ch 10 64 22)

/-- TRANSCRIPTION, TO BE ATTACHED.
crates/aspis-r1-cost-probe/src/prover.rs:1706-1716, emitted
ProverAspis.prover.guard_eligible (Funs.lean:55037).
The public predicate includes the dependent cell; the caller's row<1023
restriction is separate (prover.rs:1731-1743). No randomness occurs here. -/
def eligR (_c : Public F E Ch 10 64 22) (l : Fin 16) : Finset TraceRows :=
  (Finset.univ.filter fun j : Fin 1024 => TraceLink.eligible j.val l.val).image physicalRow

/-- Candidate rows in increasing inventory order. The inventory is column
major then row major: crates/aspis-statement/src/pool_v1/pair_forest_hiding.rs:
334-350. `guard_eligible` is the layout predicate being transcribed here;
its identification with that inventory is still a source attachment. -/
def depCandidates (l : Fin 16) : Finset (Fin 1024) :=
  Finset.univ.filter fun j => TraceLink.eligible j.val l.val ∧ physicalRow j ∈ allInactive c

/-- TRANSCRIPTION, TO BE ATTACHED.
crates/aspis-prover/src/state_only_hiding.rs:1144-1173, emitted
ProverAspis.aspis_prover.state_only_hiding.inactive_dependent_rows and
inactive_dependent_rows_step (Funs.lean:11961,11902).
The last inactive eligible row of the lane, NOT the first inactive row used
for mask-only columns. A missing candidate is rejected by the caller at
1253-1279; zeroRow is only a total extension for that rejected shape.
`PublicShape` below ensures this extension is never used. -/
def depR (l : Fin 16) : TraceRows :=
  if h : (depCandidates c l).Nonempty then physicalRow ((depCandidates c l).max' h)
  else zeroRow

/-- The independent-cell convention erases the overwritten draw. -/
def elig (l : Fin 16) : Finset TraceRows := (eligR c l).erase (depR c l)

/-- TRANSCRIPTION, TO BE ATTACHED. Successful terminal path only.
crates/aspis-statement/src/pool_v1/pair_forest_semantic_terminal.rs:
1202-1207,1266-1269; emitted
ProverAspis.aspis_statement.pool_v1.pair_forest_semantic_terminal.selected_claim
and composition_parts (Funs.lean:29229,31894), including its three closures.
Each from_fn builds 16 entries, unconditionally, before selectors are used.
Thus every trace lane at every point is read at every argument row.
This records physical accesses, including operands later multiplied by zero. -/
def ReadR (_c : Public F E Ch 10 64 22) (_r : TraceRows) (p : Fin 3) (l : Fin 16) : Prop :=
  (p,l) ∈ (Finset.univ : Finset (Fin 3 × Fin 16))

/-- Public shape used for the focused pre-stop facts. To be attached to the
fixed inactive schedule; it is not a draw law, rank assumption or count. -/
structure PublicShape : Prop where
  lastInactive : lastRow ∈ allInactive c

/-- The arithmetic is one small layout branch, not a cube computation. -/
theorem last_eligible (l : Fin 16) : TraceLink.eligible 1023 l.val := by
  norm_num [TraceLink.eligible]

theorem last_candidate (h : PublicShape c) (l : Fin 16) :
    (1023 : Fin 1024) ∈ depCandidates c l := by
  exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, last_eligible l, h.lastInactive⟩

theorem depR_eq_last (h : PublicShape c) (l : Fin 16) : depR c l = lastRow := by
  have hm := last_candidate c h l
  have hn : (depCandidates c l).Nonempty := ⟨1023,hm⟩
  have he : (depCandidates c l).max' hn = (1023 : Fin 1024) := by
    apply Fin.ext
    have ht := Finset.le_max' (depCandidates c l) 1023 hm
    have hb := ((depCandidates c l).max' hn).isLt
    change 1023 ≤ ((depCandidates c l).max' hn).val at ht
    omega
  simp only [depR, dite_eq_left hn, he, lastRow]

/-- T2(a), including the rejected-shape total extension. -/
theorem dep_in_inactive (l : Fin 16) : depR c l ∈ allInactive c := by
  unfold depR
  split_ifs with h
  · exact (Finset.mem_filter.mp (Finset.max'_mem _ h)).2.2
  · exact Finset.mem_insert_self _ _

/-- T2(b) on the stated public shape. -/
theorem dep_ne_zero (h : PublicShape c) (l : Fin 16) : depR c l ≠ zeroRow := by
  rw [depR_eq_last c h l]
  exact lastRow_ne_zero

/-- T2(c), by the declared independent-cell convention. -/
theorem dep_not_eligible (l : Fin 16) : depR c l ∉ elig c l := by
  intro h
  exact (Finset.mem_erase.mp h).1 rfl

/-- The raw eligibility set INCLUDES the dependent draw on PublicShape. -/
theorem raw_contains_dep (h : PublicShape c) (l : Fin 16) : depR c l ∈ eligR c l := by
  rw [depR_eq_last c h l]
  exact Finset.mem_image.mpr ⟨1023, Finset.mem_filter.mpr
    ⟨Finset.mem_univ _, last_eligible l⟩, rfl⟩

/-- Corrected inserted support convention. This is a public schedule statement,
not a statement fixing any value read from the draw environment. -/
def TraceCellSupport2 (drawn : Fin 16 → TraceRows → Prop) : Prop :=
  ∀ l r, drawn l r ↔ r ∈ insert (depR c l) (elig c l)

theorem raw_schedule_support (h : PublicShape c) :
    TraceCellSupport2 c (fun l r => r ∈ eligR c l) := by
  intro l r
  rw [elig, Finset.insert_erase (raw_contains_dep c h l)]

/-- Literal access membership is independent of row values and selectors. -/
theorem terminal_reads (r : TraceRows) (p : Fin 3) (l : Fin 16) : ReadR c r p l :=
  Finset.mem_univ _

/-- T2(d) is FALSE, on every public shape, independently of shifts, counts,
rank, witness and drawn values. At r=depR c 0, p=0, s=r the basis is 1.
This is a counterexample to the requested physical-read condition, not a
claim that the selector-weighted terminal output depends on this cell. -/
theorem public_read_support_false :
    ¬ ConcreteSources2.PublicReadSupport c (elig c) (depR c) (ReadR c) := by
  intro h
  have hb : MaskValidity2.basis
      (claimPoints c.shift (MaskValidity2.point (depR c 0)) 0) (depR c 0) ≠ (0 : F) := by
    change MaskValidity2.basis (MaskValidity2.point (depR c 0) : List F) (depR c 0) ≠ 0
    rw [MaskValidity2.basis_point, ite_eq_left rfl]
    exact one_ne_zero
  exact (h (depR c 0) 0 0 (depR c 0) (terminal_reads c _ _ _) hb).2 rfl

/-- Requested corrected dependent-cell statement, retained as a named Prop.
Its unread conjunct is false for ReadR, so it cannot be instantiated. -/
def TraceDependentCells2 : Prop := ∀ l,
  depR c l ∈ allInactive c ∧ depR c l ∉ elig c l ∧ depR c l ≠ zeroRow ∧
  ∀ r p, ReadR c r p l →
    MaskValidity2.basis (claimPoints c.shift (MaskValidity2.point r) p) (depR c l) = (0 : F)

/- STOP at T2(d), as required. The later items have not been attempted.
In particular no stronger public-shape restriction repairs literal ReadR:
public_read_support_false has no public-shape premise.
T2(e): named below; no inclusion proof claimed after the stop.
T2(f): named below; no cardinality proof claimed after the stop.
T3/T4/T5: blocked, no all-premise instance or onto theorem claimed. -/
def EligibilityChainPending : Prop := TraceEligibilityChain (elig c)
def CountsPending : Prop :=
  (∑ l : Fin 16, (elig c l).card) = 3787 ∧
  ((allInactive c).erase zeroRow).card = 809

/-- T3 source-field obligation; literal access support prevents its derivation. -/
def SourceFieldsPending (base : Subfield F) : Prop :=
  TraceDependentCells2 c ∧
  (∀ (b : BIndependent c base (elig c)) i,
    inactiveL c.inactive (ConcreteSources2.bSource2 c base (elig c) (depR c) b (uLane i)) = 0) ∧
  (∀ (b : BIndependent c base (elig c)) r, r ≠ zeroRow → r ∉ c.inactive →
    ConcreteSources2.bSource2 c base (elig c) (depR c) b 26 r = 0) ∧
  ConcreteSources2.PublicReadSupport c (elig c) (depR c) (ReadR c)

/-- T4 conclusion only, retained as an obligation. No concrete guard matrices
or rank premises were constructed after the mandatory T2(d) stop. -/
def OntoPending (base : Subfield F) : Prop := Function.Surjective
  (sMT base (ConcreteSources2.bSource2 c base (elig c) (depR c)) c
    (ConcreteSources2.bTyped c base (elig c) (depR c)))

/-- A concrete shared-model public datum, with the same transcriptions.
The counterexample does not require a small-row adaptation of the layout. -/
def counterPublic : Public ℚ ℚ Unit 10 64 22 :=
  { ConcreteSources2.Toy.pub with inactive := {lastRow} }

theorem counter_shape : PublicShape counterPublic :=
  ⟨Finset.mem_insert_of_mem (Finset.mem_singleton_self _)⟩

theorem counter_zero_excluded : zeroRow ∉ counterPublic.inactive := by
  change zeroRow ∉ ({lastRow} : Finset TraceRows)
  simpa only [Finset.mem_singleton] using Ne.symm lastRow_ne_zero

theorem counter_dependent : depR counterPublic 0 = lastRow :=
  depR_eq_last counterPublic counter_shape 0

theorem counterexample :
    ¬ ConcreteSources2.PublicReadSupport counterPublic (elig counterPublic)
      (depR counterPublic) (ReadR counterPublic) := public_read_support_false counterPublic

#print axioms lastRow_ne_zero
#print axioms last_eligible
#print axioms last_candidate
#print axioms depR_eq_last
#print axioms dep_in_inactive
#print axioms dep_ne_zero
#print axioms dep_not_eligible
#print axioms raw_contains_dep
#print axioms raw_schedule_support
#print axioms terminal_reads
#print axioms public_read_support_false
#print axioms counter_shape
#print axioms counter_zero_excluded
#print axioms counter_dependent
#print axioms counterexample
end PTOP.TraceModel
