import CompilerRowCopyHelperSum25
import I3PatternsReadback
noncomputable section
open scoped BigOperators
namespace I3
open Aeneas Aeneas.Std Result ProverAspis PVQM31
open AspisV8R15.ExactTowerBase
open aspis_statement.pool_v1.pair_trace aspis_statement.pool_v1.pair_forest_trace
open aspis_statement.pool_v1.pair_tree_hiding
open I2 Aeneas.Std.WP
set_option maxRecDepth 4096
set_option backward.isDefEq.respectTransparency false
set_option linter.unusedSimpArgs false
local instance : Inhabited PoolV1PairTupleLimbV1 := ⟨.Zero⟩
unseal Result

theorem slice_next_some25b (iter iter1 : core.slice.iter.Iter aspis_core.field.M31)
    (q : aspis_core.field.M31) (h : core.slice.iter.IteratorSliceIter.next iter = ok (some q,iter1)) :
    iter1.slice = iter.slice ∧ iter1.i = iter.i+1 ∧ iter.i < iter.slice.length ∧ q = iter.slice.val[iter.i]! := by
  unfold core.slice.iter.IteratorSliceIter.next at h
  split at h
  · rename_i hi
    cases Result.ok_injective h
    refine ⟨rfl,rfl,hi,?_⟩
    change iter.slice.val[iter.i] = iter.slice.val[iter.i]!
    exact (getElem!_pos iter.slice.val iter.i (by simpa using hi)).symm
  · cases Result.ok_injective h

theorem slice_next_none25 (iter iter1 : core.slice.iter.Iter aspis_core.field.M31)
    (h : core.slice.iter.IteratorSliceIter.next iter = ok (none,iter1)) : iter.slice.length ≤ iter.i := by
  unfold core.slice.iter.IteratorSliceIter.next at h
  split at h
  · cases Result.ok_injective h
  · rename_i hi
    simpa only [Slice.len_val] using (Nat.le_of_not_gt hi)

theorem compress_loop_model25 (s : Slice aspis_core.field.M31) (hs : ∀ y ∈ s.val, CanonM31 y)
    (lambda : aspis_core.field.QM31) (hl : CanonQM31 lambda) (tag : QM31Exact)
    (iter : core.slice.iter.Iter aspis_core.field.M31) (comp power : aspis_core.field.QM31)
    (hi : iter.slice = s) (hle : iter.i ≤ s.val.length) (hc : CanonQM31 comp) (hp : CanonQM31 power)
    (ec : absQM31 comp = tag + ∑ k ∈ Finset.range iter.i, (absQM31 lambda)^(k+1) * baseToQ (absM31 s.val[k]!))
    (ep : absQM31 power = (absQM31 lambda)^(iter.i+1)) (out : aspis_core.field.QM31)
    (h : aspis_statement.logup.compress_tagged_tuple_loop iter lambda comp power = ok out) :
    absQM31 out = tag + ∑ k ∈ Finset.range s.val.length, (absQM31 lambda)^(k+1) * baseToQ (absM31 s.val[k]!) := by
  unfold aspis_statement.logup.compress_tagged_tuple_loop at h
  exact I1.loop_return_invariant
    (fun st => aspis_statement.logup.compress_tagged_tuple_loop.body lambda st.1 st.2.1 st.2.2)
    (fun st => st.1.slice = s ∧ st.1.i ≤ s.val.length ∧ CanonQM31 st.2.1 ∧ CanonQM31 st.2.2 ∧
      absQM31 st.2.1 = tag + ∑ k ∈ Finset.range st.1.i, (absQM31 lambda)^(k+1) * baseToQ (absM31 s.val[k]!) ∧
      absQM31 st.2.2 = (absQM31 lambda)^(st.1.i+1))
    (fun q => absQM31 q = tag + ∑ k ∈ Finset.range s.val.length, (absQM31 lambda)^(k+1) * baseToQ (absM31 s.val[k]!))
    (by
      rintro ⟨it,c,p⟩ ⟨his,hile,hcc,hpc,hec,hep⟩ r hr
      dsimp only at his hile hcc hpc hec hep
      unfold aspis_statement.logup.compress_tagged_tuple_loop.body at hr
      obtain ⟨⟨o,it1⟩,hn,hr⟩ := I1.bind_returns _ _ _ hr
      cases o with
      | none =>
        cases Result.ok_injective hr
        have hge := slice_next_none25 it it1 hn
        rw [his] at hge
        have : it.i = s.val.length := by simp at hge; omega
        rw [this] at hec
        exact hec
      | some v =>
        obtain ⟨hs1,hi1,hlt,hv⟩ := slice_next_some25b it it1 v hn
        have hlt' : it.i < it.slice.val.length := by simpa using hlt
        have hmem : v ∈ it.slice.val := by
          rw [hv,List.getElem!_of_getElem? (List.getElem?_eq_getElem hlt')]
          exact List.getElem_mem hlt'
        rw [his] at hmem
        have vc : CanonM31 v := hs v hmem
        obtain ⟨q,hq,hr⟩ := I1.bind_returns _ _ _ hr
        obtain ⟨c1,hc1,hr⟩ := I1.bind_returns _ _ _ hr
        obtain ⟨p1,hp1,hr⟩ := I1.bind_returns _ _ _ hr
        cases Result.ok_injective hr
        obtain ⟨z,hz,cz,ez⟩ := qm31_mul_m31_refines p v hpc vc
        have eq1 : q = z := Result.ok_injective (hq.symm.trans hz)
        subst eq1
        obtain ⟨z2,hz2,cz2,ez2⟩ := qm31_add_refines c q hcc cz
        have eq2 : c1 = z2 := Result.ok_injective (hc1.symm.trans hz2)
        subst eq2
        obtain ⟨z3,hz3,cz3,ez3⟩ := qm31_mul_refines p lambda hpc hl
        have eq3 : p1 = z3 := Result.ok_injective (hp1.symm.trans hz3)
        subst eq3
        have hlt2 : it.i < s.val.length := by rw [← his]; exact hlt'
        have hvk : v = s.val[it.i]! := by rw [hv,his]
        refine ⟨hs1.trans his,by rw [hi1]; omega,cz2,cz3,?_,?_⟩
        · rw [ez2,hec,hi1,Finset.sum_range_succ,ez,hep,hvk]
          simp only [baseToQ,RingHom.comp_apply]
          ring
        · rw [ez3,hep,hi1]
          ring)
    (iter,comp,power) ⟨hi,hle,hc,hp,ec,ep⟩ out h

theorem compress_model25 (tag : aspis_core.field.M31) (values : Slice aspis_core.field.M31)
    (lambda q : aspis_core.field.QM31) (ht : CanonM31 tag) (hv : ∀ y ∈ values.val, CanonM31 y)
    (hl : CanonQM31 lambda)
    (h : aspis_statement.logup.compress_tagged_tuple tag values lambda = ok q) :
    absQM31 q = baseToQ (absM31 tag) + ∑ k ∈ Finset.range values.val.length,
      (absQM31 lambda)^(k+1) * baseToQ (absM31 values.val[k]!) := by
  unfold aspis_statement.logup.compress_tagged_tuple at h
  obtain ⟨c0,hc0,h⟩ := I1.bind_returns _ _ _ h
  obtain ⟨iter,hiter,h⟩ := I1.bind_returns _ _ _ h
  have eiter : iter = {slice := values,i := 0} := by
    simpa only [SharedSlice.Insts.CoreIterTraitsCollectIntoIteratorSharedIter.into_iter] using
      (Result.ok_injective hiter).symm
  rw [eiter] at h
  unfold aspis_statement.logup.lift at hc0
  obtain ⟨cm,hcm,hc0⟩ := I1.bind_returns _ _ _ hc0
  obtain ⟨z1,hz1,hz1c,ez1⟩ := cm31_from_m31_raw tag
  have eq1 : cm = z1 := Result.ok_injective (hcm.symm.trans hz1)
  subst eq1
  obtain ⟨z2,hz2,hz2c,ez2⟩ := qm31_from_cm31_raw cm
  have eq2 : c0 = z2 := Result.ok_injective (hc0.symm.trans hz2)
  subst eq2
  have e0 : absQM31 c0 = baseToQ (absM31 tag) := by rw [ez2,ez1]; rfl
  have := compress_loop_model25 values hv lambda hl (baseToQ (absM31 tag)) {slice := values,i := 0} c0 lambda
    rfl (by simp) (hz2c.mpr (hz1c.mpr ht)) hl (by simpa using e0) (by simp) q h
  exact this

/-- Model of the sixteen limb values of an endpoint tuple read from canonical banks. -/
theorem tuple_value_abs25 (platform : I1.PlatformWord64) (trace : PoolV1PairForestTraceV1)
    (hs : I1.BankShape trace.stable.c1) (hl : I1.BankShape trace.late)
    (row start count : Usize) (tweak : Bool) (t : PoolV1PairCopyTupleV1)
    (hr : row.val < 1024) (hc : count.val ≤ 16) (h8 : tweak = false ∨ count = 8#usize)
    (hst : start.val + count.val ≤ 16)
    (h : aspis_statement.pool_v1.pair_forest_trace.tuple_cells row start count tweak = ok t) :
    ∃ a, tuple_value trace t = ok a ∧ ∀ k, k < 16 → CanonM31 a[k]! ∧
      absM31 a[k]! = if k < count.val then
        absM31 (((bankByKind trace.stable.c1 trace.late (registryBankKind row.val))[start.val+k]!).val[row.val]!) +
          absM31 (tupleOffset9 tweak k) else 0 := by
  have hreads := tuple_reads25 platform row start count tweak t hc h8 h
  have shape : I1.BankShape (bankByKind trace.stable.c1 trace.late (registryBankKind row.val)) := by
    unfold registryBankKind
    cases intendedLate row.val <;> simp only [Bool.false_eq_true,↓reduceIte,bankByKind]
    · exact hs
    · exact hl
  have lane_ok : ∀ n : Nat, ∃ v, n < 16 → tuple_limb_value trace t.limbs[n]! = ok v ∧ CanonM31 v ∧
      absM31 v = if n < count.val then
        absM31 (((bankByKind trace.stable.c1 trace.late (registryBankKind row.val))[start.val+n]!).val[row.val]!) +
          absM31 (tupleOffset9 tweak n) else 0 := by
    intro n
    by_cases hn : n < 16
    · have iv := usizen9_val n (by omega)
      have rd := hreads (usizen9 n) (by rw [iv]; exact hn)
      rw [iv] at rd
      by_cases hlt : n < count.val
      · simp only [hlt,↓reduceIte] at rd
        have hcol : (Usize.wrapping_add start (usizen9 n)).val = start.val + n := by
          rw [wrap_add_small platform start (usizen9 n) (by rw [iv]; omega),iv]
        have cb : (Usize.wrapping_add start (usizen9 n)).val < 16 := by rw [hcol]; omega
        have cc := cast_column7 platform (Usize.wrapping_add start (usizen9 n)) cb
        have cr := cast_small7 platform row hr
        have ccan := bank_cell_canon25 (bankByKind trace.stable.c1 trace.late (registryBankKind row.val)) shape
          (Usize.wrapping_add start (usizen9 n)).val row.val cb hr
        have offcan : CanonM31 (tupleOffset9 tweak n) := by
          unfold tupleOffset9
          split_ifs
          · unfold CanonM31 P; decide
          · exact m31_zero_canon
        obtain ⟨z,hz,zc,ze⟩ := m31_add_refines
          (((bankByKind trace.stable.c1 trace.late (registryBankKind row.val))[(Usize.wrapping_add start (usizen9 n)).val]!).val[row.val]!)
          (tupleOffset9 tweak n) ccan offcan
        refine ⟨z,fun _ => ⟨?_,zc,?_⟩⟩
        · rw [rd]
          simp only [pathTupleLimb]
          have hoff : (if tweak = true ∧ (usizen9 n).val = 7 then 1051521018#u32 else aspis_core.field.M31.ZERO) =
              tupleOffset9 tweak n := by simp [tupleOffset9,iv]
          rw [hoff]
          exact tuple_cell_return7 trace _ _ _ _ z shape (by rw [cc]; exact cb) (by rw [cr]; exact hr)
            (by rw [cc,cr]; exact hz)
        · rw [if_pos hlt,ze,hcol]
      · simp only [hlt,↓reduceIte] at rd
        refine ⟨aspis_core.field.M31.ZERO,fun _ => ⟨by rw [rd]; simp [tuple_limb_value],m31_zero_canon,?_⟩⟩
        rw [if_neg hlt,absM31_zero]
    · exact ⟨aspis_core.field.M31.ZERO,fun h => absurd h hn⟩
  choose value hvalue using lane_ok
  obtain ⟨out,hout,hvals⟩ := tuple_value_returns7 platform trace t value (fun i hi => (hvalue i.val hi).1)
  refine ⟨out,hout,?_⟩
  intro k hk
  have hv := hvals k hk
  rw [hv]
  exact ⟨(hvalue k hk).2.1,(hvalue k hk).2.2⟩

theorem compress_loop_total25 (s : Slice aspis_core.field.M31) (hs : ∀ y ∈ s.val, CanonM31 y)
    (lambda : aspis_core.field.QM31) (hl : CanonQM31 lambda)
    (iter : core.slice.iter.Iter aspis_core.field.M31) (comp power : aspis_core.field.QM31)
    (hi : iter.slice = s) (hle : iter.i ≤ s.val.length) (hc : CanonQM31 comp) (hp : CanonQM31 power) :
    ∃ out, aspis_statement.logup.compress_tagged_tuple_loop iter lambda comp power = ok out := by
  have total : aspis_statement.logup.compress_tagged_tuple_loop iter lambda comp power ⦃ _ => True ⦄ := by
    unfold aspis_statement.logup.compress_tagged_tuple_loop
    apply loop.spec_decr_nat (fun st => s.val.length - st.1.i)
      (fun st => st.1.slice = s ∧ st.1.i ≤ s.val.length ∧ CanonQM31 st.2.1 ∧ CanonQM31 st.2.2)
    · rintro ⟨it,c,p⟩ ⟨his,hile,hcc,hpc⟩
      dsimp only at his hile hcc hpc ⊢
      unfold aspis_statement.logup.compress_tagged_tuple_loop.body
      by_cases hlt : it.i < it.slice.length
      · have hlt' : it.i < it.slice.val.length := by simpa using hlt
        obtain ⟨v,hn,hve⟩ : ∃ v, core.slice.iter.IteratorSliceIter.next it =
            ok (some v,{it with i := it.i+1}) ∧ v = it.slice.val[it.i]! := by
          unfold core.slice.iter.IteratorSliceIter.next
          split
          · rename_i hi
            exact ⟨_,rfl,(getElem!_pos it.slice.val it.i hlt').symm⟩
          · rename_i hi
            exact absurd hlt hi
        have hmem : v ∈ it.slice.val := by
          rw [hve,List.getElem!_of_getElem? (List.getElem?_eq_getElem hlt')]
          exact List.getElem_mem hlt'
        rw [his] at hmem
        have vc := hs _ hmem
        rw [hn]
        simp only [bind_tc_eq,bind_ok,Aeneas.Std.uncurry]
        obtain ⟨z,hz,cz,_⟩ := qm31_mul_m31_refines p _ hpc vc
        rw [hz]
        simp only [bind_ok]
        obtain ⟨z2,hz2,cz2,_⟩ := qm31_add_refines c z hcc cz
        rw [hz2]
        simp only [bind_ok]
        obtain ⟨z3,hz3,cz3,_⟩ := qm31_mul_refines p lambda hpc hl
        rw [hz3]
        simp only [bind_ok,spec_ok]
        have hlt2 : it.i < s.val.length := by rw [← his]; exact hlt'
        refine ⟨⟨his,by simp; omega,cz2,cz3⟩,?_⟩
        first
        | omega
        | (show s.val.length - (it.i+1) < s.val.length - it.i; omega)
        | (simp; omega)
      · have hn : core.slice.iter.IteratorSliceIter.next it = ok (none,it) := by
          unfold core.slice.iter.IteratorSliceIter.next
          split
          · rename_i hi
            exact absurd hi hlt
          · rfl
        rw [hn]
        simp only [bind_tc_eq,bind_ok,Aeneas.Std.uncurry]
        exact (spec_ok _).mpr trivial
    · exact ⟨hi,hle,hc,hp⟩
  obtain ⟨out,hout,_⟩ := spec_return7 _ _ total
  exact ⟨out,hout⟩

theorem compress_total25 (tag : aspis_core.field.M31) (values : Slice aspis_core.field.M31)
    (lambda : aspis_core.field.QM31) (ht : CanonM31 tag) (hv : ∀ y ∈ values.val, CanonM31 y)
    (hl : CanonQM31 lambda) : ∃ q, aspis_statement.logup.compress_tagged_tuple tag values lambda = ok q := by
  unfold aspis_statement.logup.compress_tagged_tuple
  unfold aspis_statement.logup.lift
  obtain ⟨z1,hz1,hz1c,_⟩ := cm31_from_m31_raw tag
  obtain ⟨z2,hz2,hz2c,_⟩ := qm31_from_cm31_raw z1
  simp only [SharedSlice.Insts.CoreIterTraitsCollectIntoIteratorSharedIter.into_iter,hz1,hz2,bind_ok]
  exact compress_loop_total25 values hv lambda hl {slice := values,i := 0} z2 lambda rfl (by simp)
    (hz2c.mpr (hz1c.mpr ht)) hl

/-- Compressed value of one endpoint tuple (model): `tag + sum_k lambda^(k+1) * limb_k`. -/
theorem side_compress_model25 (platform : I1.PlatformWord64) (trace : PoolV1PairForestTraceV1)
    (hs : I1.BankShape trace.stable.c1) (hl : I1.BankShape trace.late)
    (lambda : aspis_core.field.QM31) (hlam : CanonQM31 lambda) (tag : aspis_core.field.M31)
    (tagc : CanonM31 tag) (row start count : Usize) (tweak : Bool) (t : PoolV1PairCopyTupleV1)
    (hr : row.val < 1024) (hc : count.val ≤ 16) (h8 : tweak = false ∨ count = 8#usize)
    (hst : start.val + count.val ≤ 16)
    (h : aspis_statement.pool_v1.pair_forest_trace.tuple_cells row start count tweak = ok t) :
    ∃ q, linkCompressRes trace tag t lambda = ok q ∧ CanonQM31 q ∧
      absQM31 q = baseToQ (absM31 tag) + ∑ k ∈ Finset.range 16, (absQM31 lambda)^(k+1) *
        baseToQ (if k < count.val then
          absM31 (((bankByKind trace.stable.c1 trace.late (registryBankKind row.val))[start.val+k]!).val[row.val]!) +
            absM31 (tupleOffset9 tweak k) else 0) := by
  obtain ⟨a,ha,hak⟩ := tuple_value_abs25 platform trace hs hl row start count tweak t hr hc h8 hst h
  have hlen : a.val.length = 16 := by
    first
    | exact a.property
    | simpa using a.property
    | simpa [Array.length] using a.property
  have hsl : (Array.to_slice a).val = a.val := by simp [Array.to_slice]
  have hread : ∀ k, k < 16 → (Array.to_slice a).val[k]! = a[k]! := by
    intro k hk
    rw [hsl,Array.getElem!_Nat_eq]
  have hcan : ∀ y ∈ (Array.to_slice a).val, CanonM31 y := by
    intro y hy
    rw [hsl] at hy
    obtain ⟨i,hi,hyi⟩ := List.mem_iff_getElem.mp hy
    have ib : i < 16 := by omega
    have := (hak i ib).1
    rw [Array.getElem!_Nat_eq,List.getElem!_of_getElem? (List.getElem?_eq_getElem hi)] at this
    rw [← hyi]; exact this
  obtain ⟨q,hq⟩ := compress_total25 tag (Array.to_slice a) lambda tagc hcan hlam
  refine ⟨q,?_,compress_canon25 tag _ lambda q tagc hcan hlam hq,?_⟩
  · unfold linkCompressRes
    rw [ha]
    simp only [lift,bind_ok]
    exact hq
  · rw [compress_model25 tag (Array.to_slice a) lambda q tagc hcan hlam hq]
    have hl16 : (Array.to_slice a).val.length = 16 := by rw [hsl]; exact hlen
    rw [hl16]
    refine congrArg (fun z => baseToQ (absM31 tag) + z) (Finset.sum_congr rfl ?_)
    intro k hk
    have hk' := Finset.mem_range.mp hk
    rw [hread k hk',(hak k hk').2]

#print axioms slice_next_some25b
#print axioms compress_model25
#print axioms compress_total25
#print axioms tuple_value_abs25
#print axioms side_compress_model25
end I3
