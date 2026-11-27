import AspisSecondCoefficients
import AspisSecondCoefficientChannels
import AspisSecondFoldLoop
import AspisSecondFoldRead
import AspisSecondFoldRecord
import AspisSecondFoldFinish

set_option maxHeartbeats 1000000
namespace AspisRefine
open Aeneas Aeneas.Std AspisX1 AspisV8R15.ExactTowerBase
open aspis_r1_cost_probe.fast_pairing
open aspis_r1_cost_probe.verifier.candidate.one_tx
open scoped BigOperators

/-- Native second-fold execution on the strict opening-byte/model geometry
domain. The coefficient constructor, all 22 iterations, four reductions and
cubic are composed. Context-to-byte/model projections are separate callers. -/
theorem second_fold_model (openings : Slice U8) (queries : Array U32 22#usize)
    (rho : aspis_core.field.QM31) (cr : CanonQM31 rho)
    (g : aspis_r1_cost_probe.verifier.QueryGeometry)
    (q : Fin 22 → Fin 262144) (d : AspisR1.MatchingSupport.Data AspisWideTower.WideExact)
    (hlen : openings.val.length = 22*832)
    (hg : ∀ (i : Usize) (hi : i.val < 22), ∃ a : Array aspis_core.field.M31 5#usize,
      aspis_r1_cost_probe.verifier.QueryGeometry.for_query g i = .ok a ∧
      ∀ k : Fin 5, CanonM31 (a.val[k.val]'(by simp)) ∧
        absM31 (a.val[k.val]'(by simp)) = (modelGeometry (q ⟨i.val,hi⟩) k)⁻¹)
    (hf : ∀ i : Fin 22, ∀ k : Fin 4, AspisR1.FoldedLeafCodec.decodeWide
      (codecModelBytes (finalMessageCell (finalSecondLeaf (finalSecondRecord openings i.val)) k.val)) =
        some (d.V (AspisR1.childIndex (AspisR1.parentIndex (n := 65536) (q i)) k)))
    (c : Coefficients) (hc : coefficients rho g = .ok (.Ok c))
    (alpha : aspis_core.field.wide_exact.WideExact) (ca : CanonE alpha)
    (ea : absE alpha = d.alpha1) :
    ∃ fresh second right values z,
      EbyKDot.new = .ok fresh ∧
      second_fold openings queries c g (Array.make 4#usize [fresh,fresh,fresh,fresh]) fresh =
        .ok (.Ok (),second,right) ∧
      finish_e4 second = .ok values ∧ cubic alpha values = .ok z ∧ CanonE z ∧
      absE z = AspisFuture.StageD.rhs2Of
        (algebraMap QM31Exact AspisWideTower.WideExact) (absQM31 rho)
        (AspisR1.QueryResidualBridge.values d q) := by
  let iz : Nat → QM31Exact := fun j => if h : j < 22 then
    algebraMap M31Exact QM31Exact ((modelGeometry (q ⟨j,h⟩) ⟨4,by decide⟩)⁻¹) else 0
  have hgeom : ∀ i : Usize, i.val < 22 → ∃ a : Array aspis_core.field.M31 5#usize,
      aspis_r1_cost_probe.verifier.QueryGeometry.for_query g i = .ok a ∧
      (∀ k : Fin 5, CanonM31 (a.val[k.val]'(by simp))) ∧
      algebraMap M31Exact QM31Exact (absM31 (a.val[4]'(by simp))) = iz i.val := by
    intro i hi
    obtain ⟨a,ha,ev⟩ := hg i hi
    exact ⟨a,ha,fun k => (ev k).1,by simp [iz,hi,(ev ⟨4,by decide⟩).2]⟩
  obtain ⟨ll,lp,ec⟩ := second_coefficients_refines rho g iz cr hgeom c hc
  let term : Nat → Fin 4 → AspisWideTower.WideExact := fun j k => if h : j < 22 then
    algebraMap QM31Exact AspisWideTower.WideExact (absQM31 rho ^ j) *
      AspisR1.SecondFoldRestoration.channels d.V k (AspisR1.parentIndex (n := 65536) (q ⟨j,h⟩)) else 0
  have reads : ∀ i : Usize, i.val < 22 →
      ∃ (record : Slice U8) (v : SecondValues) (a : Array aspis_core.field.M31 5#usize)
        (l : SecondLine) (power : aspis_core.field.QM31),
      core.slice.index.Slice.index (core.slice.index.SliceIndexRangeUsizeSlice U8) openings
        {start := Usize.wrapping_mul i 832#usize,
         «end» := Usize.wrapping_mul (Usize.wrapping_add i 1#usize) 832#usize} = .ok record ∧
      core.array.from_fn 4#usize second_fold.closure.Insts.CoreOpsFunctionFnMutTupleUsizeWideExact record = .ok v ∧
      aspis_r1_cost_probe.verifier.QueryGeometry.for_query g i = .ok a ∧
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice SecondLine) c.line i = .ok l ∧
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice aspis_core.field.QM31) c.rho i = .ok power ∧
      (∀ k : Fin 4, CanonE (v.val[k.val]'(by simp))) ∧
      (∀ k : Fin 6, CanonQM31 (l.val[k.val]'(by simp))) ∧ CanonQM31 power ∧
      ∀ k : Fin 4, finalSecondRaw (absM31 (a.val[2]'(by simp))) (absM31 (a.val[3]'(by simp)))
        (fun k => absE (v.val[k.val]'(by simp))) k *
        algebraMap QM31Exact AspisWideTower.WideExact
          (absQM31 (l.val[if k.val < 2 then 0 else 3]'(by split <;> simp))) = term i.val k := by
    intro i hi
    have hrecord : (finalSecondRecord openings i.val).val.length = 832 := by
      simp only [finalSecondRecord,Slice.from_val,List.slice_length,hlen]
      rw [Nat.min_eq_right (by omega)]
      omega
    obtain ⟨v,hv,ev⟩ := final_second_values_read (finalSecondRecord openings i.val)
      (by rw [hrecord]; omega) _ (hf ⟨i.val,hi⟩)
    obtain ⟨a,ha,evg⟩ := hg i hi
    let l := c.line.val[i.val]'(by omega)
    let power := c.rho.val[i.val]'(by omega)
    have el := ec i.val hi
    refine ⟨finalSecondRecord openings i.val,v,a,l,power,?_,hv,ha,?_,?_,
      fun k => (ev k).1,el.1,el.2.2.2.1,?_⟩
    · rw [final_second_record_slice openings i hi,if_pos (by omega)]
    · simp [alloc.vec.Vec.index_slice_index,alloc.vec.Vec.index_usize,l,List.getD,
        List.getElem?_eq_getElem (show i.val < c.line.val.length by omega)]
    · simp [alloc.vec.Vec.index_slice_index,alloc.vec.Vec.index_usize,power,List.getD,
        List.getElem?_eq_getElem (show i.val < c.rho.val.length by omega)]
    · intro k
      have values : (fun k => absE (v.val[k.val]'(by simp))) =
          fun k => d.V (AspisR1.childIndex (AspisR1.parentIndex (n := 65536) (q ⟨i.val,hi⟩)) k) := by
        funext k; exact (ev k).2
      rw [(evg ⟨2,by decide⟩).2,(evg ⟨3,by decide⟩).2,values]
      simpa only [term,dif_pos hi,AspisR1.SecondFoldRestoration.channels] using
        second_coefficient_channel (q ⟨i.val,hi⟩) _ (absQM31 rho ^ i.val) l el.2.1
          (by simpa only [iz,dif_pos hi] using el.2.2.1) k
  obtain ⟨fresh,hfresh,bfresh,countfresh,efresh⟩ := final_eby_new
  let dots : SecondDots := Array.make 4#usize [fresh,fresh,fresh,fresh]
  have edots (k : Fin 4) : dots.val[k.val]'(by simp) = fresh := by
    rcases k with ⟨k,hk⟩; interval_cases k <;> rfl
  obtain ⟨second,right,hsecond,bs,br,cright⟩ := final_second_loop openings queries c g term reads
    ⟨0#usize,22#usize⟩ dots fresh rfl (by simp) (fun k => by rw [edots]; exact bfresh)
    bfresh (fun k => by rw [edots]; exact countfresh) countfresh
  obtain ⟨values,z,hvalues,hz,cz,ez⟩ := second_finish_cubic second (fun k => (bs k).1) alpha ca
  refine ⟨fresh,second,right,values,z,hfresh,?_,hvalues,hz,cz,?_⟩
  · simpa only [second_fold,aspis_r1_cost_probe.compact.QUERIES,dots] using hsecond
  · rw [ez,ea,final_rhs2_channel_dots]
    apply congrArg (finalCubic d.alpha1)
    funext k
    have ev := (bs k).2.2
    rw [edots,efresh,zero_add] at ev
    rw [ev]
    simp only [UScalar.ofNatCore_val_eq]
    rw [show Finset.Ico 0 22 = Finset.range 22 by ext j; simp, ← Fin.sum_univ_eq_sum_range]
    apply Finset.sum_congr rfl
    intro j _
    simp only [term,dif_pos j.isLt,map_pow]

#print axioms second_fold_model
end AspisRefine
