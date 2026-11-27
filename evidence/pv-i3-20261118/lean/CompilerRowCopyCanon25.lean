import CompilerRowCopyRegistry25
import ClientEmbeddings
noncomputable section
namespace I3
open Aeneas Aeneas.Std Result ProverAspis PVQM31
open AspisV8R15.ExactTowerBase
open aspis_statement.pool_v1.pair_trace aspis_statement.pool_v1.pair_forest_trace
open I2
set_option maxRecDepth 4096
set_option backward.isDefEq.respectTransparency false
set_option linter.unusedSimpArgs false
local instance : Inhabited PoolV1PairTupleLimbV1 := ⟨.Zero⟩

theorem bank_cell_canon25 (b : Array (alloc.vec.Vec aspis_core.field.M31) 16#usize) (hb : I1.BankShape b)
    (c r : Nat) (hc : c < 16) (hr : r < 1024) : I1.CanonM ((b[c]!).val[r]!) := by
  have hlen16 : b.val.length = 16 := by
    first
    | exact b.property
    | simpa using b.property
    | simpa [Array.length] using b.property
  have cb : c < b.val.length := by omega
  have hm : b[c]! ∈ b.val := by
    rw [Array.getElem!_Nat_eq,List.getElem!_of_getElem? (List.getElem?_eq_getElem cb)]
    exact List.getElem_mem cb
  obtain ⟨hlen,hcan⟩ := hb _ hm
  have rb : r < (b[c]!).val.length := by omega
  apply hcan
  rw [List.getElem!_of_getElem? (List.getElem?_eq_getElem rb)]
  exact List.getElem_mem rb

theorem m31_add_total25 (x y : aspis_core.field.M31) : ∃ z, aspis_core.field.M31.add x y = ok z := by
  unfold aspis_core.field.M31.add
  simp only [lift,bind_ok]
  split_ifs <;> exact ⟨_,rfl⟩

theorem tuple_reads25 (platform : I1.PlatformWord64) (row start count : Usize) (tweak : Bool)
    (t : PoolV1PairCopyTupleV1) (hc : count.val ≤ 16) (h8 : tweak = false ∨ count = 8#usize)
    (h : aspis_statement.pool_v1.pair_forest_trace.tuple_cells row start count tweak = ok t) :
    ∀ lane : Usize, lane.val < 16 → t.limbs[lane.val]! =
      if lane.val < count.val then pathTupleLimb row start tweak (registryBankKind row.val) lane else .Zero := by
  rcases h8 with h8 | h8
  · subst h8
    exact tuple_cells_read12 platform row start count t hc h
  · subst h8
    intro lane hl
    have := tuple_cells8_read platform row start tweak t h lane hl
    simpa using this

/-- Every limb value of an endpoint tuple read from canonical banks is canonical. -/
theorem tuple_value_canon25 (platform : I1.PlatformWord64) (trace : PoolV1PairForestTraceV1)
    (hs : I1.BankShape trace.stable.c1) (hl : I1.BankShape trace.late)
    (row start count : Usize) (tweak : Bool) (t : PoolV1PairCopyTupleV1)
    (hr : row.val < 1024) (hc : count.val ≤ 16) (h8 : tweak = false ∨ count = 8#usize)
    (hst : start.val + count.val ≤ 16)
    (h : aspis_statement.pool_v1.pair_forest_trace.tuple_cells row start count tweak = ok t) :
    ∃ a, tuple_value trace t = ok a ∧ ∀ y ∈ a.val, CanonM31 y := by
  have hreads := tuple_reads25 platform row start count tweak t hc h8 h
  have shape : I1.BankShape (bankByKind trace.stable.c1 trace.late (registryBankKind row.val)) := by
    unfold registryBankKind
    cases intendedLate row.val <;> simp only [Bool.false_eq_true,↓reduceIte,bankByKind]
    · exact hs
    · exact hl
  have lane_ok : ∀ n : Nat, ∃ v, n < 16 → tuple_limb_value trace t.limbs[n]! = ok v ∧ CanonM31 v := by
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
        have offcan : I1.CanonM (if tweak = true ∧ (usizen9 n).val = 7 then 1051521018#u32 else aspis_core.field.M31.ZERO) := by
          split_ifs
          · unfold I1.CanonM; decide
          · unfold I1.CanonM aspis_core.field.M31.ZERO; decide
        obtain ⟨z,hz⟩ := m31_add_total25
          (((bankByKind trace.stable.c1 trace.late (registryBankKind row.val))[(Usize.wrapping_add start (usizen9 n)).val]!).val[row.val]!)
          (if tweak = true ∧ (usizen9 n).val = 7 then 1051521018#u32 else aspis_core.field.M31.ZERO)
        have zc := I1.field_add_canonical _ _ z ccan offcan hz
        refine ⟨z,fun _ => ⟨?_,zc⟩⟩
        rw [rd]
        simp only [pathTupleLimb]
        exact tuple_cell_return7 trace _ _ _ _ z shape (by rw [cc]; exact cb) (by rw [cr]; exact hr)
          (by rw [cc,cr]; exact hz)
      · simp only [hlt,↓reduceIte] at rd
        exact ⟨aspis_core.field.M31.ZERO,fun _ => ⟨by rw [rd]; simp [tuple_limb_value],m31_zero_canon⟩⟩
    · exact ⟨aspis_core.field.M31.ZERO,fun h => absurd h hn⟩
  choose value hvalue using lane_ok
  obtain ⟨out,hout,hvals⟩ := tuple_value_returns7 platform trace t value (fun i hi => (hvalue i.val hi).1)
  refine ⟨out,hout,?_⟩
  intro y hy
  obtain ⟨i,hi,hyi⟩ := List.mem_iff_getElem.mp hy
  have ib : i < 16 := by simpa [Array.length] using hi
  have hv := hvals i ib
  rw [Array.getElem!_Nat_eq,List.getElem!_of_getElem? (List.getElem?_eq_getElem hi)] at hv
  rw [← hyi,hv]
  exact (hvalue i ib).2

theorem slice_next_some25 (iter iter1 : core.slice.iter.Iter aspis_core.field.M31)
    (q : aspis_core.field.M31) (h : core.slice.iter.IteratorSliceIter.next iter = ok (some q,iter1)) :
    iter1.slice = iter.slice ∧ iter.i < iter.slice.length ∧ q = iter.slice.val[iter.i]! := by
  unfold core.slice.iter.IteratorSliceIter.next at h
  split at h
  · rename_i hi
    cases Result.ok_injective h
    refine ⟨rfl,hi,?_⟩
    change iter.slice.val[iter.i] = iter.slice.val[iter.i]!
    exact (getElem!_pos iter.slice.val iter.i (by simpa using hi)).symm
  · cases Result.ok_injective h

theorem compress_loop_canon25 (s : Slice aspis_core.field.M31) (hs : ∀ y ∈ s.val, CanonM31 y)
    (lambda : aspis_core.field.QM31) (hl : CanonQM31 lambda)
    (iter : core.slice.iter.Iter aspis_core.field.M31) (comp power : aspis_core.field.QM31)
    (hi : iter.slice = s) (hc : CanonQM31 comp) (hp : CanonQM31 power) (out : aspis_core.field.QM31)
    (h : aspis_statement.logup.compress_tagged_tuple_loop iter lambda comp power = ok out) : CanonQM31 out := by
  unfold aspis_statement.logup.compress_tagged_tuple_loop at h
  exact I1.loop_return_invariant
    (fun st => aspis_statement.logup.compress_tagged_tuple_loop.body lambda st.1 st.2.1 st.2.2)
    (fun st => st.1.slice = s ∧ CanonQM31 st.2.1 ∧ CanonQM31 st.2.2)
    (fun q => CanonQM31 q)
    (by
      rintro ⟨it,c,p⟩ ⟨his,hcc,hpc⟩ r hr
      dsimp only at his hcc hpc
      unfold aspis_statement.logup.compress_tagged_tuple_loop.body at hr
      obtain ⟨⟨o,it1⟩,hn,hr⟩ := I1.bind_returns _ _ _ hr
      cases o with
      | none =>
        cases Result.ok_injective hr
        exact hcc
      | some v =>
        obtain ⟨hs1,hlt,hv⟩ := slice_next_some25 it it1 v hn
        have vc : CanonM31 v := by
          have hlt' : it.i < it.slice.val.length := by simpa using hlt
          have hmem : v ∈ it.slice.val := by
            rw [hv,List.getElem!_of_getElem? (List.getElem?_eq_getElem hlt')]
            exact List.getElem_mem hlt'
          rw [his] at hmem
          exact hs v hmem
        obtain ⟨q,hq,hr⟩ := I1.bind_returns _ _ _ hr
        obtain ⟨c1,hc1,hr⟩ := I1.bind_returns _ _ _ hr
        obtain ⟨p1,hp1,hr⟩ := I1.bind_returns _ _ _ hr
        cases Result.ok_injective hr
        obtain ⟨z,hz,cz,_⟩ := qm31_mul_m31_refines p v hpc vc
        have eq1 : q = z := Result.ok_injective (hq.symm.trans hz)
        subst eq1
        obtain ⟨z2,hz2,cz2,_⟩ := qm31_add_refines c q hcc cz
        have eq2 : c1 = z2 := Result.ok_injective (hc1.symm.trans hz2)
        subst eq2
        obtain ⟨z3,hz3,cz3,_⟩ := qm31_mul_refines p lambda hpc hl
        have eq3 : p1 = z3 := Result.ok_injective (hp1.symm.trans hz3)
        subst eq3
        exact ⟨hs1.trans his,cz2,cz3⟩)
    (iter,comp,power) ⟨hi,hc,hp⟩ out h

theorem compress_canon25 (tag : aspis_core.field.M31) (values : Slice aspis_core.field.M31)
    (lambda q : aspis_core.field.QM31) (ht : CanonM31 tag) (hv : ∀ y ∈ values.val, CanonM31 y)
    (hl : CanonQM31 lambda)
    (h : aspis_statement.logup.compress_tagged_tuple tag values lambda = ok q) : CanonQM31 q := by
  unfold aspis_statement.logup.compress_tagged_tuple at h
  obtain ⟨c0,hc0,h⟩ := I1.bind_returns _ _ _ h
  obtain ⟨iter,hiter,h⟩ := I1.bind_returns _ _ _ h
  have eiter : iter = {slice := values,i := 0} := by
    simpa only [SharedSlice.Insts.CoreIterTraitsCollectIntoIteratorSharedIter.into_iter] using
      (Result.ok_injective hiter).symm
  rw [eiter] at h
  unfold aspis_statement.logup.lift at hc0
  obtain ⟨cm,hcm,hc0⟩ := I1.bind_returns _ _ _ hc0
  obtain ⟨z1,hz1,hz1c,_⟩ := cm31_from_m31_raw tag
  have eq1 : cm = z1 := Result.ok_injective (hcm.symm.trans hz1)
  subst eq1
  obtain ⟨z2,hz2,hz2c,_⟩ := qm31_from_cm31_raw cm
  have eq2 : c0 = z2 := Result.ok_injective (hc0.symm.trans hz2)
  subst eq2
  exact compress_loop_canon25 values hv lambda hl {slice := values,i := 0} c0 lambda rfl
    (hz2c.mpr (hz1c.mpr ht)) hl q h

#print axioms bank_cell_canon25
#print axioms m31_add_total25
#print axioms tuple_value_canon25
#print axioms compress_loop_canon25
#print axioms compress_canon25
end I3
