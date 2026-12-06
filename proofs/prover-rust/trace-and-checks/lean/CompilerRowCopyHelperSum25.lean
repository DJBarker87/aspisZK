import CompilerRowCopyHvals25
noncomputable section
namespace I3
open Aeneas Aeneas.Std Result ProverAspis PVQM31
open AspisV8R15.ExactTowerBase
open aspis_statement.pool_v1.pair_trace aspis_statement.pool_v1.pair_forest_trace
open aspis_statement.pool_v1.pair_tree_hiding
open I2
open scoped BigOperators
set_option maxRecDepth 4096
set_option backward.isDefEq.respectTransparency false
set_option linter.unusedSimpArgs false
local instance : Inhabited PoolV1PairTupleLimbV1 := ⟨.Zero⟩
local instance : Inhabited PoolV1PairCopyLinkV1 :=
  ⟨⟨0#u16,0#u32,.OwnerOutput,.One,⟨0#u16,Array.repeat 16#usize .Zero⟩,⟨0#u16,Array.repeat 16#usize .Zero⟩⟩⟩

theorem copy_weight_total25 (w : PoolV1PairCopyWeightV1) (append : U64) (variant : PoolV1PairTraceVariantV1) :
    ∃ out, copy_weight w append variant = ok out := by
  cases w <;> (try cases variant) <;>
    simp [copy_weight,PoolV1PairTraceVariantV1.Insts.CoreCmpPartialEqPoolV1PairTraceVariantV1.eq,
      PoolV1PairTraceVariantV1.read_discriminant,lift,bind_ok,core.convert.num.FromU32Bool.from]

/-- The producer and consumer helper terms of one registry link cancel: a disabled link contributes
zero on both sides, an enabled one has equal tuple values (the I2 `LinkEqual`). -/
theorem link_terms_cancel25 (chi : QM31Exact) (trace : CTrace) (append : U64) (lambda : aspis_core.field.QM31)
    (l : CLink)
    (hpair : ∀ weight, copy_weight l.weight append trace.variant = ok weight →
      weight ≠ aspis_core.field.M31.ZERO → LinkEqual trace l) :
    linkTP chi trace append lambda l = linkTC chi trace append lambda l := by
  obtain ⟨w,hw⟩ := copy_weight_total25 l.weight append trace.variant
  have hLW : linkW trace append l = w := successfulValue_eq _ w hw
  unfold linkTP linkTC
  rw [hLW]
  by_cases hz : w = aspis_core.field.M31.ZERO
  · rw [hz,absM31_zero,map_zero,copyHelperTerm_zero_weight,copyHelperTerm_zero_weight]
  · obtain ⟨v,hp,hc⟩ := hpair w hw hz
    have e : linkCompressRes trace l.tag l.producer lambda = linkCompressRes trace l.tag l.consumer lambda := by
      unfold linkCompressRes
      rw [hp,hc]
    rw [e]

/-- Helper column sum (item 4).  For a successful emitted copy-helper build from canonical banks and
canonical `lambda`, `chi`, whose enabled registry links have equal producer and consumer tuple values
(the I2 pairing, an antecedent on the same registry), the helper column sums to zero over the 1024 rows. -/
theorem helper_sum_zero25 (platform : I1.PlatformWord64) (trace : CTrace) (append : U64)
    (lambda chi : aspis_core.field.QM31) (hs : I1.BankShape trace.stable.c1) (hl : I1.BankShape trace.late)
    (hlam : CanonQM31 lambda) (hc : CanonQM31 chi) (helper : alloc.vec.Vec aspis_core.field.QM31)
    (success : aspis_statement.pool_v1.pair_forest_semantic_oracle.build_pool_v1_pair_forest_copy_helper_v1
      trace append lambda chi = ok (.Ok helper))
    (hpair : ∀ R, build_pool_v1_pair_forest_copy_registry_v1 = ok (.Ok R) → ∀ l ∈ R.val, ∀ weight,
      copy_weight l.weight append trace.variant = ok weight → weight ≠ aspis_core.field.M31.ZERO →
      LinkEqual trace l) :
    helper.val.length = 1024 ∧ ∑ r ∈ Finset.range 1024, absQM31 helper.val[r]! = 0 := by
  have hvals : ∀ rows : alloc.vec.Vec CLRow, pool_v1_pair_forest_copy_rows_v1 trace append lambda = ok (.Ok rows) →
      ∀ r ∈ rows.val, RowValuesCanon r := by
    intro rows h
    obtain ⟨R',_,_,hv,_⟩ := copy_rows_vals25 platform 0 trace append lambda hs hl hlam rows h
    exact hv
  obtain ⟨rows,R,hrows,hR,hRlen,hlen,hall⟩ := copy_helper_v1_rows platform trace append lambda chi hc helper success hvals
  obtain ⟨R',hR',_,_,hbd⟩ := copy_rows_vals25 platform 0 trace append lambda hs hl hlam rows hrows
  have hRR : R' = R := by
    have := hR'.symm.trans hR
    exact core.result.Result.Ok.inj (Result.ok_injective this)
  subst hRR
  refine ⟨hlen,?_⟩
  have step : ∀ r ∈ Finset.range 1024, absQM31 helper.val[r]! =
      regP (absQM31 chi) trace append lambda R'.val 136 r - regC (absQM31 chi) trace append lambda R'.val 136 r :=
    fun r hr => (hall r (Finset.mem_range.mp hr)).1
  rw [Finset.sum_congr rfl step,Finset.sum_sub_distrib]
  have hpair' := hpair R' hR'
  have sideP : ∑ r ∈ Finset.range 1024, regP (absQM31 chi) trace append lambda R'.val 136 r =
      ∑ j ∈ Finset.range 136, match R'.val[j]? with
        | some l => linkTP (absQM31 chi) trace append lambda l
        | none => 0 := by
    unfold regP
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro j hj
    have hj' : j < R'.val.length := by rw [hRlen]; exact Finset.mem_range.mp hj
    rw [List.getElem?_eq_getElem hj']
    have hb := (hbd _ (List.getElem_mem hj')).1
    simp only [Finset.sum_ite_eq,Finset.mem_range,hb,↓reduceIte]
  have sideC : ∑ r ∈ Finset.range 1024, regC (absQM31 chi) trace append lambda R'.val 136 r =
      ∑ j ∈ Finset.range 136, match R'.val[j]? with
        | some l => linkTC (absQM31 chi) trace append lambda l
        | none => 0 := by
    unfold regC
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro j hj
    have hj' : j < R'.val.length := by rw [hRlen]; exact Finset.mem_range.mp hj
    rw [List.getElem?_eq_getElem hj']
    have hb := (hbd _ (List.getElem_mem hj')).2
    simp only [Finset.sum_ite_eq,Finset.mem_range,hb,↓reduceIte]
  rw [sideP,sideC,sub_eq_zero]
  apply Finset.sum_congr rfl
  intro j hj
  have hj' : j < R'.val.length := by rw [hRlen]; exact Finset.mem_range.mp hj
  rw [List.getElem?_eq_getElem hj']
  simp only
  exact link_terms_cancel25 _ trace append lambda _ (fun w hw hz => hpair' _ (List.getElem_mem hj') w hw hz)

/-- The same statement from the I2 registry pairing of the successful compilation `c`. -/
theorem helper_sum_zero25_of_paired (platform : I1.PlatformWord64) (c : I1.Compilation)
    (hcan : I1.CanonicalCompilation c) (hp : RegistryPaired c)
    (lambda chi : aspis_core.field.QM31) (hlam : CanonQM31 lambda) (hc : CanonQM31 chi)
    (helper : alloc.vec.Vec aspis_core.field.QM31)
    (success : aspis_statement.pool_v1.pair_forest_semantic_oracle.build_pool_v1_pair_forest_copy_helper_v1
      c.trace c.public_statement.live_snapshot.next_pair_index lambda chi = ok (.Ok helper)) :
    helper.val.length = 1024 ∧ ∑ r ∈ Finset.range 1024, absQM31 helper.val[r]! = 0 := by
  obtain ⟨registry,hreg,_,hpaired⟩ := hp
  refine helper_sum_zero25 platform c.trace _ lambda chi hcan.1 hcan.2.1 hlam hc helper success ?_
  intro R hR l hl w hw hz
  have hRR : R = registry := by
    have := hR.symm.trans hreg
    exact core.result.Result.Ok.inj (Result.ok_injective this)
  subst hRR
  exact hpaired l hl w hw hz

#print axioms copy_weight_total25
#print axioms link_terms_cancel25
#print axioms helper_sum_zero25
#print axioms helper_sum_zero25_of_paired
end I3
