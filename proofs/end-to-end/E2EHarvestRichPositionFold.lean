import E2EHarvestRichFeedbackConflict
set_option autoImplicit false
noncomputable section

namespace AspisE2E.PortH.G1.Labelled

open Aeneas Aeneas.Std AspisX1 aspis_r1_cost_probe
open AspisRefine AspisRefine.Stage2 AspisRefine.Parser AspisRefine.Merkle
open FS FS2 AspisR1 OraclePortStoredExperimentC4
open AspisV8R19.DuplexFrames AspisV8R19.SourceDuplexStep
open AspisV8R19.MemoizedProgramLaw AspisV8R19.OracleProgramOps
open AspisBlitzRustCampW2 AspisBlitzRustConvW5
open AspisE2E.PortH.G1.ReplyBit AspisE2E.PortH.G1.ReplyCut
open AspisBlitzRustFinal AspisBlitzRustConv AspisBlitzRustConvW15
open AspisRefine.Messages
attribute [local irreducible] AspisR33.transcriptR33 LiteralByteSampler.samp

open AspisRefine.SemanticTranscript AspisRefine.SamplerValues
attribute [local irreducible] recordState causalState

open AspisV8R15.ExactTowerBase aspis_r1_cost_probe.fast_pairing verifier.candidate.one_tx
open scoped BigOperators
set_option maxHeartbeats 1000000

def positionalRhs (d : AspisR1.MatchingSupport.Data AspisWideTower.WideExact)
    (q : Fin 22 → Fin 262144) (word : Fin 22 → Fin 262144 → AspisWideTower.WideExact)
    (rho : QM31Exact) :=
  finalCubic d.alpha1 (fun k => ∑ i : Fin 22,
    (algebraMap QM31Exact AspisWideTower.WideExact rho)^i.val *
    SecondFoldRestoration.channels (word i) k (AspisR1.parentIndex (q i)))

theorem positional_fold_model (openings : Slice U8) (queries : Array U32 22#usize)
    (rho : aspis_core.field.QM31) (cr : CanonQM31 rho)
    (g : aspis_r1_cost_probe.verifier.QueryGeometry)
    (q : Fin 22 → Fin 262144) (d : AspisR1.MatchingSupport.Data AspisWideTower.WideExact)
    (word : Fin 22 → Fin 262144 → AspisWideTower.WideExact)
    (hlen : openings.val.length = 22*832)
    (hg : ∀ (i : Usize) (hi : i.val < 22), ∃ a : Array aspis_core.field.M31 5#usize,
      aspis_r1_cost_probe.verifier.QueryGeometry.for_query g i = .ok a ∧
      ∀ k : Fin 5, CanonM31 (a.val[k.val]'(by simp)) ∧
        absM31 (a.val[k.val]'(by simp)) = (modelGeometry (q ⟨i.val,hi⟩) k)⁻¹)
    (hf : ∀ i : Fin 22, ∀ k : Fin 4, AspisR1.FoldedLeafCodec.decodeWide
      (codecModelBytes (finalMessageCell (finalSecondLeaf (finalSecondRecord openings i.val)) k.val)) =
        some (word i (AspisR1.childIndex (AspisR1.parentIndex (n := 65536) (q i)) k)))
    (c : Coefficients) (hc : coefficients rho g = .ok (.Ok c))
    (alpha : aspis_core.field.wide_exact.WideExact) (ca : CanonE alpha)
    (ea : absE alpha = d.alpha1) :
    ∃ fresh second right values z,
      EbyKDot.new = .ok fresh ∧
      second_fold openings queries c g (Array.make 4#usize [fresh,fresh,fresh,fresh]) fresh =
        .ok (.Ok (),second,right) ∧
      finish_e4 second = .ok values ∧ cubic alpha values = .ok z ∧ CanonE z ∧
      absE z = positionalRhs d q word (absQM31 rho) := by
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
      AspisR1.SecondFoldRestoration.channels (word ⟨j,h⟩) k (AspisR1.parentIndex (n := 65536) (q ⟨j,h⟩)) else 0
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
          fun k => word ⟨i.val,hi⟩ (AspisR1.childIndex (AspisR1.parentIndex (n := 65536) (q ⟨i.val,hi⟩)) k) := by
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
  · rw [ez,ea,positionalRhs]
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

#print axioms positional_fold_model

theorem positional_fold_rhs (openings : Slice U8) (queries : Array U32 22#usize)
    (rho : aspis_core.field.QM31) (cr : CanonQM31 rho)
    (alpha : Array aspis_core.field.wide_exact.WideExact 2#usize)
    (g : Array aspis_core.field.wide_exact.WideExact 29#usize)
    (geometry : aspis_r1_cost_probe.verifier.QueryGeometry) (hook : Hook)
    (q : Fin 22 → Fin 262144) (d : AspisR1.MatchingSupport.Data AspisWideTower.WideExact)
    (word : Fin 22 → Fin 262144 → AspisWideTower.WideExact)
    (hlen : openings.val.length = 22*832)
    (hg : ∀ (i : Usize) (hi : i.val < 22), ∃ a : Array aspis_core.field.M31 5#usize,
      aspis_r1_cost_probe.verifier.QueryGeometry.for_query geometry i = .ok a ∧
      ∀ k : Fin 5, CanonM31 (a.val[k.val]'(by simp)) ∧
        absM31 (a.val[k.val]'(by simp)) = (modelGeometry (q ⟨i.val,hi⟩) k)⁻¹)
    (hf : ∀ i : Fin 22, ∀ k : Fin 4, AspisR1.FoldedLeafCodec.decodeWide
      (codecModelBytes (finalMessageCell (finalSecondLeaf (finalSecondRecord openings i.val)) k.val)) =
        some (word i (AspisR1.childIndex (AspisR1.parentIndex (n := 65536) (q i)) k)))
    (ca : CanonE (alpha.val[1]'(by simp)))
    (ea : absE (alpha.val[1]'(by simp)) = d.alpha1)
    (sums : FoldSums) (hsums : fold_sums openings queries rho alpha g geometry hook = .ok (.Ok sums)) :
    CanonE sums.rhs2 ∧ absE sums.rhs2 = positionalRhs d q word (absQM31 rho) := by
  obtain ⟨c,fresh,second,right,a,values,hc,hfresh,hsecond,ha,hvalues,hz⟩ :=
    second_fold_cut openings queries rho alpha g geometry hook sums hsums
  have ealpha : a = alpha.val[1]'(by simp) := by
    simpa [Array.index_usize] using ha.symm
  subst a
  obtain ⟨fresh',second',right',values',z,hfresh',hsecond',hvalues',hz',cz,ez⟩ :=
    positional_fold_model openings queries rho cr geometry q d word hlen hg hf c hc _ ca ea
  have efresh : fresh' = fresh := Result.ok.injEq.mp (hfresh'.symm.trans hfresh)
  subst fresh'
  have esecond : second' = second ∧ right' = right := by
    simpa only [Result.ok.injEq,Prod.mk.injEq,true_and] using hsecond'.symm.trans hsecond
  rcases esecond with ⟨esecond,eright⟩
  subst second'
  subst right'
  have evalues : values' = values := Result.ok.injEq.mp (hvalues'.symm.trans hvalues)
  subst values'
  have erhs : z = sums.rhs2 := Result.ok.injEq.mp (hz'.symm.trans hz)
  simpa only [erhs] using And.intro cz ez

#print axioms positional_fold_rhs

end AspisE2E.PortH.G1.Labelled
