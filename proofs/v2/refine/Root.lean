import Top
namespace V2.Refine
open Aeneas Aeneas.Std AspisV2 V2.Sound
noncomputable section
open V2.Sound.RO V2.Sound.RO.Exchange V2.Sound.RO.Exchange.Strict.Sequential
open AspisV2.aspis_r1_cost_probe.f5w24_one_tx AspisV2.aspis_r1_cost_probe.f5w24_verify
open AspisV2.aspis_r1_cost_probe.f5w24_format

def RootLaw : Prop :=
  ∀ (s : Slice U8) (r : Block),
    core.cmp.impls.PartialEqShared.ne
      (Slice.Insts.CoreCmpPartialEqArray 32#usize core.cmp.PartialEqU8) s r =
      Result.ok (decide (bytes s.val ≠ bytes r.val))

theorem octets_injective : Function.Injective octets := by
  intro x y h
  apply (finFunctionFinEquiv (m := 256) (n := 32)).symm.injective
  funext i
  unfold octets at h
  have e := congrArg UInt8.toNat (congrFun (List.ofFn_injective h) i)
  rw [nat8,nat8,Nat.mod_eq_of_lt (Fin.isLt _),Nat.mod_eq_of_lt (Fin.isLt _)] at e
  exact Fin.ext e

theorem root_read (law : RootLaw) (pn : PrefixedNode) (a : Digest) (r : Block) (h : Prefixed pn a) :
    ∃ s, core.array.Array.index (core.ops.index.IndexSlice
      (core.slice.index.SliceIndexRangeUsizeSlice U8)) pn { start := 8#usize, «end» := 40#usize }
      = Result.ok s ∧ core.cmp.impls.PartialEqShared.ne
        (Slice.Insts.CoreCmpPartialEqArray 32#usize core.cmp.PartialEqU8) s r =
        Result.ok (decide (a ≠ value r)) := by
  obtain ⟨s,e,f⟩ := read_right _ _ h
  exact ⟨s,e,by rw [law,f,← octets_value]; simp [octets_injective.eq_iff]⟩

theorem root_copy (first last : PrefixedNode) (d : Digest) (h : Prefixed last d) :
    ∃ u back s,
      core.array.Array.index_mut (core.ops.index.IndexMutSlice
        (core.slice.index.SliceIndexRangeUsizeSlice U8)) first {start := 8#usize,«end» := 40#usize}
        = Result.ok (u,back) ∧
      core.array.Array.index (core.ops.index.IndexSlice
        (core.slice.index.SliceIndexRangeUsizeSlice U8)) last {start := 8#usize,«end» := 40#usize}
        = Result.ok s ∧ core.slice.Slice.copy_from_slice core.marker.CopyU8 u s = Result.ok s ∧
      bytes ((back s).val.drop 8) = octets d := by
  obtain ⟨s,e,f⟩ := read_right _ _ h
  have len := congrArg List.length f
  simp [bytes,octets] at len
  obtain ⟨a,b,ea,eb,hb⟩ := copy_sibling first s len
  refine ⟨a,b,s,ea,e,eb,?_⟩
  rw [hb,List.drop_append_of_le_length (by simp)]
  simpa [bytes] using f

theorem last_ok {d : Bool} {ix : Keys} {src : Bank} {n : Usize} {xs : List Cell}
    (span : Span d ix src n 0#usize xs) (ord : Sorted xs) (range : Bounded xs)
    (hn : n.val ≤ 21) (pos : 0 < n.val) :
    Array.index_usize ix (predIx n) = Result.ok (get21 ix (predIx n)) ∧
    ¬ get21 ix (predIx n) ≥ U32.wrapping_shl 1#u32 (UScalar.cast .U32 TREE_LEVELS) ∧
    strict_order ix n = Result.ok (.Ok ()) := by
  have last : predIx n < n := by change (predIx n).val < n.val; rw [pred_val n pos]; omega
  obtain ⟨x,hx,e⟩ := span_key span (predIx n) (Nat.zero_le _) last
  refine ⟨get_ok _ _ (lt_of_lt_of_le last hn),?_,?_⟩
  · have cast : UScalar.cast .U32 TREE_LEVELS = 21#u32 := by
      apply UScalar.val_eq_imp
      rw [UScalar.cast_val_mod_pow_of_inBounds_eq _ _ (by rw [TREE_LEVELS]; decide),TREE_LEVELS]
      rfl
    rw [cast,e]
    exact not_le.mpr (show x.key.val < 2^21 from range x hx)
  · have h : Increasing ix n 1#usize := by
      intro j le lt
      apply span_lt span ord _ _ (Nat.zero_le _) _ lt
      rw [pred_val j le]
      change 1 ≤ j.val at le
      omega
    rw [order_test ix n hn,paddingVerdict,ite_eq_left h]

theorem repeated_tag (d : Bool) (v : PrefixedNode) (hv : tag v) :
    Tagged d (Array.repeat 21#usize v,Array.repeat 21#usize v) := by
  intro j hj
  have e : get21 (Array.repeat 21#usize v) j = v := by
    simp only [get21,Array.repeat,Array.from_val,UScalar.ofNatCore_val_eq,
      List.getElem?_replicate,hj,↓reduceIte,Option.getD_some]
  exact ⟨by rw [e]; exact hv,fun _ => by rw [e]; exact hv⟩

#print axioms octets_injective
#print axioms root_read
#print axioms root_copy
#print axioms last_ok
#print axioms repeated_tag
end
end V2.Refine
