import StageInputs
import Pass
namespace V2.Refine
open Aeneas Aeneas.Std AspisV2 V2.Sound.RO.Exchange
open AspisV2.aspis_r1_cost_probe aspis_core.field.quintic aspis_core.field.decic
open f5w24_one_tx f5w24_verify f5w24_format
noncomputable section

abbrev Weights := Array Quintic 21#usize
abbrev BatchValues := Array Decic 30#usize

def sectionAt (b : Slice U8) (i j : Usize) :=
  core.slice.index.Slice.index (core.slice.index.SliceIndexRangeUsizeSlice U8)
    b {start := i, «end» := j}

def Relations (b : Slice U8) (p : PreparedF5W24) (g : BatchValues) (msg : Slice U8)
    (claim rhs : Decic) (geo : QueryGeometryF5) (cert : Slice U8) (w : Weights) (root : Block) :=
  ∃ hints openings proj joint lhs r0 d0 first r1 d1 folded arr,
    core.slice.index.Slice.index (core.slice.index.SliceIndexRangeFromUsizeSlice U8)
      b {start := 64952#usize} = Result.ok hints ∧
    checked_geometry_f5 p.queries hints = Result.ok (.Ok geo) ∧
    f5w24_weights.powers_f 21#usize p.rho = Result.ok w ∧
    sectionAt b 12952#usize 32440#usize = Result.ok openings ∧
    projected_f5 w geo = Result.ok (.Ok proj) ∧
    joint_base_g openings g proj.circle = Result.ok (.Ok joint) ∧
    line_sums_and_cubic_g openings p.queries geo w (alloc.vec.Vec.deref proj.line) p.alpha joint =
      Result.ok (lhs,lhs,rhs) ∧
    sectionAt b 9880#usize 10120#usize = Result.ok r0 ∧
    Array.index_usize p.alpha 0#usize = Result.ok d0 ∧
    finish_relation_round_g r0 d0 p.claim = Result.ok (.Ok first) ∧
    sectionAt b 10152#usize 10392#usize = Result.ok r1 ∧
    Array.index_usize p.alpha 1#usize = Result.ok d1 ∧
    finish_relation_round_g r1 d1 first = Result.ok (.Ok claim) ∧
    sectionAt b 10392#usize 12952#usize = Result.ok msg ∧
    sectionAt b 64472#usize 64952#usize = Result.ok cert ∧
    sectionAt b 10120#usize 10152#usize = Result.ok folded ∧
    core.array.TryFromArrayCopySlice.try_from 32#usize core.marker.CopyU8 folded = Result.ok arr ∧
    core.result.Result.unwrap core.fmt.DebugTryFromSliceError arr = Result.ok root

theorem cert_end : Usize.wrapping_add 64472#usize 480#usize = 64952#usize := by
  apply UScalar.eq_of_val_eq
  rw [Usize.wrapping_add_val_eq]
  exact Nat.mod_eq_of_lt (UScalar.hSize 64952#usize)

#print axioms cert_end
end
end V2.Refine
