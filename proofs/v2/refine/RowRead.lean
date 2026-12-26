import RowTail
import Observe29
namespace V2.Refine
open Aeneas Aeneas.Std AspisV2 V2.Sound V2.Sound.RO.Exchange
open AspisV2.aspis_core.field.quintic AspisV2.aspis_r1_cost_probe f5w24_format
noncomputable section

def rowEnd (r : U8) (i : Usize) :=
  Usize.wrapping_add (Usize.wrapping_add i 5#usize) (tagged r).2

def fetchRow (b : Slice U8) (i j : Usize) :=
  core.slice.Slice.get (core.slice.index.SliceIndexRangeUsizeSlice U8) b {start := i,«end» := j}

theorem late_size (r : U8) (hr : r.val < 27) (late : ¬ r < 17#u8) :
    Usize.wrapping_mul 27#usize F_BYTES = (tagged r).2 := by
  change ¬ r.val < 17 at late
  rw [F_BYTES,wrapping_product _ _ 540#usize rfl,tagged,
    ite_eq_right (by omega),ite_eq_right (by omega),ite_eq_right (by omega),ite_eq_left (by omega)]

theorem row_view (r : U8) (hr : r.val < 27) (b : Slice U8) (i : Usize) (s : SolanaDigest)
    (state : Block) (old : Quintic) (v data : Slice U8)
    (get : fetchRow b i (rowEnd r i) = Result.ok (some v))
    (parse : parse_record_f5 r v = Result.ok (.Ok data)) (n : ℕ) :
    (Observed.read_row r b i s state old).view n =
      (tagHash r (tagged r).2 v state s (rowTail r (rowEnd r i) data old)).view n := by
  unfold fetchRow rowEnd at *
  have form : row_shape_f5 r = Result.ok (some ((tagged r).1,(tagged r).2)) :=
    emitted_shape r hr.le
  unfold Observed.read_row
  split
  · simp only [form,local_ok,Aeneas.Std.lift,get,parse,core.result.Result.Insts.CoreOpsTry.branch]
    rfl
  · rename_i late
    simp only [local_ok,Aeneas.Std.lift,late_size r hr late,get,parse,
      core.result.Result.Insts.CoreOpsTry.branch]
    rfl

theorem row_rejected (r : U8) (hr : r.val < 27) (b : Slice U8) (i : Usize) (s : SolanaDigest)
    (state : Block) (old : Quintic) (v : Slice U8)
    (get : fetchRow b i (rowEnd r i) = Result.ok (some v))
    (parse : parse_record_f5 r v = Result.ok (.Err .Semantic)) (n : ℕ) :
    (Observed.read_row r b i s state old).view n = .stop (.ok (.Err .Semantic)) := by
  unfold fetchRow rowEnd at *
  have form : row_shape_f5 r = Result.ok (some ((tagged r).1,(tagged r).2)) :=
    emitted_shape r hr.le
  unfold Observed.read_row
  split
  · simp only [form,local_ok,Aeneas.Std.lift,get,parse,core.result.Result.Insts.CoreOpsTry.branch,
      core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
      core.convert.FromSame.from,bind_tc_ok]
    rfl
  · rename_i late
    simp only [local_ok,Aeneas.Std.lift,late_size r hr late,get,parse,
      core.result.Result.Insts.CoreOpsTry.branch,
      core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
      core.convert.FromSame.from,bind_tc_ok]
    rfl

theorem row_calls (H : Bytes → Block) (r : U8) (hr : r.val < 27)
    (b : Slice U8) (i : Usize) (s : SolanaDigest) (state : Block) (old : Quintic)
    (v data : Slice U8) (len : v.val.length = 5 + (tagged r).2.val)
    (get : fetchRow b i (rowEnd r i) = Result.ok (some v))
    (parse : parse_record_f5 r v = Result.ok (.Ok data)) :
    let p := Observed.read_row r b i s state old
    let d := H (taggedKey r state v)
    ∃ t, CanonF t ∧ absF t = RO.reduce sampleBasis (value (H (suffix d 1))) ∧
      ∀ n, (p.view n).read H = some (tagKeys H r state v,
        tailValue r (rowEnd r i) data old (H (suffix d 2)) t) := by
  obtain ⟨t,can,eq,ev⟩ := tag_calls H r state v s _ len (rowTail r (rowEnd r i) data old)
  refine ⟨t,can,eq,?_⟩
  intro n
  rw [row_view r hr b i s state old v data get parse,ev,tail_read,Dialogue.read,
    Option.map_some]
  rfl

#print axioms late_size
#print axioms row_view
#print axioms row_rejected
#print axioms row_calls
end
end V2.Refine
