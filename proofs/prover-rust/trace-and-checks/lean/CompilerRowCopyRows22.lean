import CompilerRowCopyWeight22
noncomputable section
namespace I3
open Aeneas Aeneas.Std Result ProverAspis PVQM31
open AspisV8R15.ExactTowerBase
open aspis_statement.pool_v1.pair_trace aspis_statement.pool_v1.pair_forest_trace
set_option backward.isDefEq.respectTransparency false
set_option linter.unusedSimpArgs false

abbrev CLink := PoolV1PairCopyLinkV1
abbrev CTrace := PoolV1PairForestTraceV1

def linkW (trace : CTrace) (append : U64) (link : CLink) : aspis_core.field.M31 :=
  successfulValue (copy_weight link.weight append trace.variant)

def linkTP (chi : QM31Exact) (trace : CTrace) (append : U64) (lambda : aspis_core.field.QM31) (link : CLink) : QM31Exact :=
  copyHelperTerm chi (absQM31 (successfulValue (linkCompressRes trace link.tag link.producer lambda)))
    (baseToQ (absM31 (linkW trace append link)))

def linkTC (chi : QM31Exact) (trace : CTrace) (append : U64) (lambda : aspis_core.field.QM31) (link : CLink) : QM31Exact :=
  copyHelperTerm chi (absQM31 (successfulValue (linkCompressRes trace link.tag link.consumer lambda)))
    (baseToQ (absM31 (linkW trace append link)))

/-- Sum over the first `k` registry links of the producer (resp. consumer) terms landing on row `r`. -/
def regP (chi : QM31Exact) (trace : CTrace) (append : U64) (lambda : aspis_core.field.QM31)
    (R : List CLink) (k r : Nat) : QM31Exact :=
  ∑ j ∈ Finset.range k, match R[j]? with
    | some l => if l.producer.row.val=r then linkTP chi trace append lambda l else 0
    | none => 0

def regC (chi : QM31Exact) (trace : CTrace) (append : U64) (lambda : aspis_core.field.QM31)
    (R : List CLink) (k r : Nat) : QM31Exact :=
  ∑ j ∈ Finset.range k, match R[j]? with
    | some l => if l.consumer.row.val=r then linkTC chi trace append lambda l else 0
    | none => 0

theorem regP_succ (chi : QM31Exact) (trace : CTrace) (append : U64) (lambda : aspis_core.field.QM31)
    (R : List CLink) (k r : Nat) (l : CLink) (hl : R[k]?=some l) :
    regP chi trace append lambda R (k+1) r=regP chi trace append lambda R k r+
      (if l.producer.row.val=r then linkTP chi trace append lambda l else 0) := by
  unfold regP
  rw [Finset.sum_range_succ,hl]

theorem regC_succ (chi : QM31Exact) (trace : CTrace) (append : U64) (lambda : aspis_core.field.QM31)
    (R : List CLink) (k r : Nat) (l : CLink) (hl : R[k]?=some l) :
    regC chi trace append lambda R (k+1) r=regC chi trace append lambda R k r+
      (if l.consumer.row.val=r then linkTC chi trace append lambda l else 0) := by
  unfold regC
  rw [Finset.sum_range_succ,hl]

theorem regP_zero (chi : QM31Exact) (trace : CTrace) (append : U64) (lambda : aspis_core.field.QM31)
    (R : List CLink) (r : Nat) : regP chi trace append lambda R 0 r=0 := by simp [regP]

theorem regC_zero (chi : QM31Exact) (trace : CTrace) (append : U64) (lambda : aspis_core.field.QM31)
    (R : List CLink) (r : Nat) : regC chi trace append lambda R 0 r=0 := by simp [regC]

theorem registry_index_some (v : alloc.vec.Vec CLink) (i : Usize) (x : CLink)
    (h : alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice CLink) v i=ok x) :
    v.val[i.val]?=some x := by
  rw [alloc.vec.Vec.index_slice_index] at h
  unfold alloc.vec.Vec.index_usize at h
  split at h
  · simp at h
  · rename_i y he
    have := Result.ok_injective h
    subst this
    exact he

#print axioms regP_succ
#print axioms registry_index_some
end I3
