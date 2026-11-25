import LinkModel
import LinkModelPivot
import ConcreteSources2
import ConcreteSources2Pivot
import MaskValidity2
import MaskValidity2Pivot
import TraceLinkP
/- Pass 36 pivot port of lean/TraceModel.lean (sha256 90a1b0d4cd3606c7): module/namespace suffix P, specification pivot twins, explicit pivot parameter. Edits against the old file are listed in COMPOSE-RESULT, thirty-sixth pass. -/

/-! Per-proof public-data transcriptions, not emission attachments.
This pass stops at T2(d): literal terminal accesses do not avoid dependent
or eligible cells. A selector-sensitive semantic dependence relation would
be a different definition and is deliberately not substituted here. -/
noncomputable section
namespace PTOP.TraceModelP
variable (pivot : Fin 10 → Bool)
open ProtocolRecords EarlyRows LateRowsPivot SpecAttemptPivot TypedSpecPivot LinkModel LinkModelPivot
open PTOP.SpecAttempt hiding Output V boundaryValid geo law mem_support obs pubLaw pubLaw_none publish sE sL sM sN sOffset sRhs sU sVP specPass specPass_public specValid spec_complete spec_count spec_field_privacy spec_public_sampler support terminalDegree uniform_support value weights
open scoped BigOperators
attribute [local instance] Classical.propDecidable Classical.decEq

/-- Physical rows use the client's MSB-first Boolean convention. -/
def physicalRow (j : Fin 1024) : TraceRows := fun i => j.val.testBit (9-i.val)

def lastRow : TraceRows := physicalRow 1023

/-- ADDED premise `hne : pivot ≠ lastRow` (old statement: lastRow ≠ zeroRow; false at pivot = lastRow).
Trace lanes: the physical dependent draw is lastRow; the pivot here is the padding/mask-only pivot. -/
theorem lastRow_ne_zero (hne : pivot ≠ lastRow) : lastRow ≠ pivot := fun h => hne h.symm

/-- The all-false vector is not lastRow (the old model's pivot satisfies the ADDED premise). -/
theorem false_ne_lastRow : (fun _ => false : TraceRows) ≠ lastRow := by
  intro h
  have he := congrFun h 0
  change false = true at he
  cases he

variable {F E Ch : Type} [Field F] [Field E]
  (c : Public F E Ch 10 64 22)

/-- TRANSCRIPTION, TO BE ATTACHED.
crates/aspis-r1-cost-probe/src/prover.rs:1706-1716, emitted
ProverAspis.prover.guard_eligible (Funs.lean:55037).
The public predicate includes the dependent cell; the caller's row<1023
restriction is separate (prover.rs:1731-1743). No randomness occurs here. -/
def eligR (_c : Public F E Ch 10 64 22) (l : Fin 16) : Finset TraceRows :=
  (Finset.univ.filter fun j : Fin 1024 => TraceLinkP.eligible j.val l.val).image physicalRow

/-- Candidate rows in increasing inventory order. The inventory is column
major then row major: crates/aspis-statement/src/pool_v1/pair_forest_hiding.rs:
334-350. `guard_eligible` is the layout predicate being transcribed here;
its identification with that inventory is still a source attachment. -/
def depCandidates (l : Fin 16) : Finset (Fin 1024) :=
  Finset.univ.filter fun j => TraceLinkP.eligible j.val l.val ∧ physicalRow j ∈ allInactive pivot c

/-- TRANSCRIPTION, TO BE ATTACHED.
crates/aspis-prover/src/state_only_hiding.rs:1144-1173, emitted
ProverAspis.aspis_prover.state_only_hiding.inactive_dependent_rows and
inactive_dependent_rows_step (Funs.lean:11961,11902).
The last inactive eligible row of the lane, NOT the first inactive row used
for mask-only columns. A missing candidate is rejected by the caller at
1253-1279; pivot is only a total extension for that rejected shape.
`PublicShape pivot` below ensures this extension is never used. -/
def depR (l : Fin 16) : TraceRows :=
  if h : (depCandidates pivot c l).Nonempty then physicalRow ((depCandidates pivot c l).max' h)
  else pivot

/-- The independent-cell convention erases the overwritten draw. -/
def elig (l : Fin 16) : Finset TraceRows := (eligR c l).erase (depR pivot c l)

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
  lastInactive : lastRow ∈ allInactive pivot c

/-- The arithmetic is one small layout branch, not a cube computation. -/
theorem last_eligible (l : Fin 16) : TraceLinkP.eligible 1023 l.val := by
  norm_num [TraceLinkP.eligible]

theorem last_candidate (h : PublicShape pivot c) (l : Fin 16) :
    (1023 : Fin 1024) ∈ depCandidates pivot c l := by
  exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, last_eligible l, h.lastInactive⟩

theorem depR_eq_last (h : PublicShape pivot c) (l : Fin 16) : depR pivot c l = lastRow := by
  have hm := last_candidate pivot c h l
  have hn : (depCandidates pivot c l).Nonempty := ⟨1023,hm⟩
  have he : (depCandidates pivot c l).max' hn = (1023 : Fin 1024) := by
    apply Fin.ext
    have ht := Finset.le_max' (depCandidates pivot c l) 1023 hm
    have hb := ((depCandidates pivot c l).max' hn).isLt
    change 1023 ≤ ((depCandidates pivot c l).max' hn).val at ht
    omega
  simp only [depR, dite_eq_left hn, he, lastRow]

/-- T2(a), including the rejected-shape total extension. -/
theorem dep_in_inactive (l : Fin 16) : depR pivot c l ∈ allInactive pivot c := by
  unfold depR
  split_ifs with h
  · exact (Finset.mem_filter.mp (Finset.max'_mem _ h)).2.2
  · exact Finset.mem_insert_self _ _

/-- T2(b) on the stated public shape. -/
theorem dep_ne_zero (hne : pivot ≠ lastRow) (h : PublicShape pivot c) (l : Fin 16) : depR pivot c l ≠ pivot := by
  rw [depR_eq_last pivot c h l]
  exact lastRow_ne_zero pivot hne

/-- Second case (ADDED, cheap): at pivot = lastRow the physical dependent draw IS the pivot. -/
theorem dep_eq_pivot (hpv : pivot = lastRow) (h : PublicShape pivot c) (l : Fin 16) : depR pivot c l = pivot := by
  rw [depR_eq_last pivot c h l, hpv]

/-- T2(c), by the declared independent-cell convention. -/
theorem dep_not_eligible (l : Fin 16) : depR pivot c l ∉ elig pivot c l := by
  intro h
  exact (Finset.mem_erase.mp h).1 rfl

/-- The raw eligibility set INCLUDES the dependent draw on PublicShape. -/
theorem raw_contains_dep (h : PublicShape pivot c) (l : Fin 16) : depR pivot c l ∈ eligR c l := by
  rw [depR_eq_last pivot c h l]
  exact Finset.mem_image.mpr ⟨1023, Finset.mem_filter.mpr
    ⟨Finset.mem_univ _, last_eligible l⟩, rfl⟩

/-- Corrected inserted support convention. This is a public schedule statement,
not a statement fixing any value read from the draw environment. -/
def TraceCellSupport2 (drawn : Fin 16 → TraceRows → Prop) : Prop :=
  ∀ l r, drawn l r ↔ r ∈ insert (depR pivot c l) (elig pivot c l)

theorem raw_schedule_support (h : PublicShape pivot c) :
    TraceCellSupport2 pivot c (fun l r => r ∈ eligR c l) := by
  intro l r
  rw [elig, Finset.insert_erase (raw_contains_dep pivot c h l)]

/-- Literal access membership is independent of row values and selectors. -/
theorem terminal_reads (r : TraceRows) (p : Fin 3) (l : Fin 16) : ReadR c r p l :=
  Finset.mem_univ _

/-- T2(d) is FALSE, on every public shape, independently of shifts, counts,
rank, witness and drawn values. At r=depR pivot c 0, p=0, s=r the basis is 1.
This is a counterexample pivot to the requested physical-read condition, not a
claim that the selector-weighted terminal output depends on this cell. -/
theorem public_read_support_false :
    ¬ ConcreteSources2.PublicReadSupport c (elig pivot c) (depR pivot c) (ReadR c) := by
  intro h
  have hb : MaskValidity2.basis
      (claimPoints c.shift (MaskValidity2.point (depR pivot c 0)) 0) (depR pivot c 0) ≠ (0 : F) := by
    change MaskValidity2.basis (MaskValidity2.point (depR pivot c 0) : List F) (depR pivot c 0) ≠ 0
    rw [MaskValidity2.basis_point, ite_eq_left rfl]
    exact one_ne_zero
  exact (h (depR pivot c 0) 0 0 (depR pivot c 0) (terminal_reads c _ _ _) hb).2 rfl

/-- Requested corrected dependent-cell statement, retained as a named Prop.
Its unread conjunct is false for ReadR, so it cannot be instantiated. -/
def TraceDependentCells2 : Prop := ∀ l,
  depR pivot c l ∈ allInactive pivot c ∧ depR pivot c l ∉ elig pivot c l ∧ depR pivot c l ≠ pivot ∧
  ∀ r p, ReadR c r p l →
    MaskValidity2.basis (claimPoints c.shift (MaskValidity2.point r) p) (depR pivot c l) = (0 : F)

/- STOP at T2(d), as required. The later items have not been attempted.
In particular no stronger public-shape restriction repairs literal ReadR:
public_read_support_false pivot has no public-shape premise.
T2(e): named below; no inclusion proof claimed after the stop.
T2(f): named below; no cardinality proof claimed after the stop.
T3/T4/T5: blocked, no all-premise instance or onto theorem claimed. -/
def EligibilityChainPending : Prop := TraceEligibilityChain (elig pivot c)
def CountsPending : Prop :=
  (∑ l : Fin 16, (elig pivot c l).card) = 3787 ∧
  ((allInactive pivot c).erase pivot).card = 809

/-- T3 source-field obligation; literal access support prevents its derivation. -/
def SourceFieldsPending (base : Subfield F) : Prop :=
  TraceDependentCells2 pivot c ∧
  (∀ (b : BIndependent pivot c base (elig pivot c)) i,
    inactiveLAt pivot c.inactive (ConcreteSources2Pivot.bSource2 pivot c base (elig pivot c) (depR pivot c) b (uLane i)) = 0) ∧
  (∀ (b : BIndependent pivot c base (elig pivot c)) r, r ≠ pivot → r ∉ c.inactive →
    ConcreteSources2Pivot.bSource2 pivot c base (elig pivot c) (depR pivot c) b 26 r = 0) ∧
  ConcreteSources2.PublicReadSupport c (elig pivot c) (depR pivot c) (ReadR c)

/-- T4 conclusion only, retained as an obligation. No concrete guard matrices
or rank premises were constructed after the mandatory T2(d) stop. -/
def OntoPending (base : Subfield F) : Prop := Function.Surjective
  (sMT pivot base (ConcreteSources2Pivot.bSource2 pivot c base (elig pivot c) (depR pivot c)) c
    (ConcreteSources2Pivot.bTyped pivot c base (elig pivot c) (depR pivot c)))

/-- A concrete shared-model public datum, with the same transcriptions.
The counterexample pivot does not require a small-row adaptation of the layout. -/
def counterPublic : Public ℚ ℚ Unit 10 64 22 :=
  { ConcreteSources2.Toy.pub with inactive := {lastRow} }

theorem counter_shape : PublicShape pivot counterPublic :=
  ⟨Finset.mem_insert_of_mem (Finset.mem_singleton_self _)⟩

theorem counter_zero_excluded (hne : pivot ≠ lastRow) : pivot ∉ counterPublic.inactive := by
  change pivot ∉ ({lastRow} : Finset TraceRows)
  simpa only [Finset.mem_singleton] using hne

theorem counter_dependent : depR pivot counterPublic 0 = lastRow :=
  depR_eq_last pivot counterPublic (counter_shape pivot) 0

theorem counterexample :
    ¬ ConcreteSources2.PublicReadSupport counterPublic (elig pivot counterPublic)
      (depR pivot counterPublic) (ReadR counterPublic) := public_read_support_false pivot counterPublic

#print axioms lastRow_ne_zero
#print axioms false_ne_lastRow
#print axioms dep_eq_pivot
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
end PTOP.TraceModelP
