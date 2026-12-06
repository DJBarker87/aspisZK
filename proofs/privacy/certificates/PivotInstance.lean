import SpecAttemptPivotSpecial
import LateRowsPivotCarrier

/-! The pivot instance for the code's row set.

Attachment interface, not imported: the code's inactive set and pivot are fixed in
`PTOP.DomainInactive` (branch codex/pv-link-geo-20261118, lean/DomainInactive.lean), which imports
the Aeneas-extracted prover and cannot be loaded here.  The three facts consumed below are named
there:
  `DomainInactive.pivotVec_all_true`   : pivotVec = fun _ => true            (the code's pivot, row 1023)
  `DomainInactive.issued_pivot_notin`  : pivotVec ∉ issuedInactive
  `DomainInactive.issued_allfalse_mem` : (fun _ => false) ∈ issuedInactive    (row 0 is an ordinary inactive row)
  `DomainInactive.issued_insert_pivot` : insert pivotVec issuedInactive = codeInactive.image rowVec
Instantiating `Iss := DomainInactive.issuedInactive` in `code_instance` requires exactly those names;
the attachment is open until that module and this one are compiled in one environment.
Source helper statements only. -/
noncomputable section
open scoped BigOperators
namespace PTOP.SpecAttemptPivot
open ProtocolRecords FoldCoset EndRecord EarlyRows
open PTOP.SpecAttempt (Public)
attribute [local instance] Classical.propDecidable Classical.decEq

variable {F E Ch : Type*} [Field F] [Field E] {n m nq : ℕ}

/-- The code's pivot encoding: all factors present (row 1023 in the code's row encoding). -/
def allTrue : Fin n → Bool := fun _ => true

/-- The public conditions of `geo` other than the pivot condition. -/
def geoRest (c : Public F E Ch n m nq) : Prop :=
  (∀ i s, c.node (4*(c.queries i/4)+s.val) =
    (![c.lx i,-c.lx i,-c.ly i,c.ly i] : Vec E 4) s) ∧
  (∀ i, cheb (c.embedding (c.cx i)) = c.node (c.queries i)) ∧
  (∀ i, c.lx i*c.lx i+c.ly i*c.ly i=1) ∧
  (∀ i, c.embedding (c.cx i) ≠ 0) ∧ (∀ i, c.embedding (c.cy i) ≠ 0) ∧
  (∀ i, c.lx i ≠ 0) ∧ (∀ i, c.ly i ≠ 0) ∧
  (∀ i, cheb (c.lx i) ≠ 0) ∧ (2:E) ≠ 0 ∧ (4:E) ≠ 0 ∧
  Function.Injective c.nodes

theorem geo_iff_rest (pivot : Fin n → Bool) (c : Public F E Ch n m nq) :
    geo pivot c ↔ pivot ∉ c.inactive ∧ geoRest c := Iff.rfl

theorem old_geo_iff_rest (c : Public F E Ch n m nq) :
    PTOP.SpecAttempt.geo c ↔ (fun _ => false) ∉ c.inactive ∧ geoRest c := Iff.rfl

/-- The existing `geo` is false whenever all-false is an inactive row. -/
theorem old_geo_fails (c : Public F E Ch n m nq) (h : (fun _ => false) ∈ c.inactive) :
    ¬ PTOP.SpecAttempt.geo c := fun hg => hg.1 h

theorem geo_allTrue (c : Public F E Ch n m nq) (h : (allTrue : Fin n → Bool) ∉ c.inactive) :
    geo allTrue c ↔ geoRest c := by
  rw [geo_iff_rest]; exact ⟨fun hh => hh.2, fun hh => ⟨h, hh⟩⟩

/-- For any inactive set with row 0 inactive and the code's pivot outside it: the existing
specification's geometry predicate fails, the pivot one reduces to the remaining public conditions,
and the pivot balance has the sum-zero carrier on `insert allTrue Iss`. -/
theorem code_instance (Iss : Finset (Fin n → Bool)) (hpivot : (allTrue : Fin n → Bool) ∉ Iss)
    (hzero : (fun _ => false) ∈ Iss) (c : Public F E Ch n m nq) (hc : c.inactive = Iss) :
    ¬ PTOP.SpecAttempt.geo c ∧ (geo allTrue c ↔ geoRest c) ∧
    (∀ C : Column F n,
      PTOP.LateRowsPivot.inactiveLAt allTrue Iss (PTOP.LateRowsPivot.balancedAt allTrue Iss C) = 0) ∧
    Set.range (PTOP.LateRowsPivot.balancedAt (F := F) allTrue Iss) =
      {C | ∑ j ∈ insert allTrue Iss, C j = 0} := by
  subst hc
  exact ⟨old_geo_fails c hzero, geo_allTrue c hpivot,
    fun C => PTOP.LateRowsPivot.inactive_balancedAt allTrue c.inactive hpivot C,
    PTOP.LateRowsPivot.balancedAt_range allTrue c.inactive hpivot⟩

end PTOP.SpecAttemptPivot
#print axioms PTOP.SpecAttemptPivot.geo_iff_rest
#print axioms PTOP.SpecAttemptPivot.old_geo_iff_rest
#print axioms PTOP.SpecAttemptPivot.old_geo_fails
#print axioms PTOP.SpecAttemptPivot.geo_allTrue
#print axioms PTOP.SpecAttemptPivot.code_instance
