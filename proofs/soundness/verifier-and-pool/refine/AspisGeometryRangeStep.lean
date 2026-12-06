import AspisGeometryQueryValues
import AspisGeometryGroup

namespace AspisRefine
open Aeneas Aeneas.Std AspisX1

/-- One successful emitted iterator step. Bounds describe its internal accumulator domain. -/
theorem geometry_range_step (start : Usize) (it : core.slice.iter.Iter U32)
    (zs flat : alloc.vec.Vec aspis_core.field.M31)
    (hi : it.i < it.slice.val.length)
    (hq : (it.slice.val[it.i]).val < 262144)
    (hz : zs.val.length < 22) (hf : flat.val.length+5 ≤ 110) :
    ∃ (a : GeometryArray) (zs1 flat1 : alloc.vec.Vec aspis_core.field.M31),
      aspis_r1_cost_probe.verifier.QueryGeometry.for_range_loop.body start it zs flat =
        Result.ok (ControlFlow.cont ({it with i := it.i+1},zs1,flat1)) ∧
      zs1.val = zs.val ++ [a.val[4]] ∧ flat1.val = flat.val ++ a.val ∧
      ∀ k : Fin 5, CanonM31 (a.val[k.val]'(by simp [GeometryArray])) ∧
        absM31 (a.val[k.val]'(by simp [GeometryArray])) =
          modelGeometry ⟨(it.slice.val[it.i]).val,hq⟩ k ∧
        absM31 (a.val[k.val]'(by simp [GeometryArray])) ≠ 0 := by
  let query := it.slice.val[it.i]
  let u := UScalar.cast .Usize query
  have eu : u.val = query.val := U32.cast_Usize_val_eq query
  have hu : u.val < 262144 := by simpa [eu, query] using hq
  obtain ⟨p,lx,ly,lz,hp,hx,hy,hzz,ha⟩ := geometry_query_values_refines u hu
  let a : GeometryArray := Array.make 5#usize [p.x,p.y,lx,ly,lz]
  have ca (k : Fin 5) : CanonM31 (a.val[k.val]'(by simp [a])) ∧
      absM31 (a.val[k.val]'(by simp [a])) = modelGeometry ⟨query.val,by simpa [query] using hq⟩ k ∧
      absM31 (a.val[k.val]'(by simp [a])) ≠ 0 := by
    rcases k with ⟨k,hk⟩
    interval_cases k
    all_goals first
      | simpa [a,eu] using ha ⟨0,by decide⟩
      | simpa [a,eu] using ha ⟨1,by decide⟩
      | simpa [a,eu] using ha ⟨2,by decide⟩
      | simpa [a,eu] using ha ⟨3,by decide⟩
      | simpa [a,eu] using ha ⟨4,by decide⟩
  have nz (k : Fin 5) : a.val[k.val]'(by simp [a]) ≠ aspis_core.field.M31.ZERO := by
    intro he
    have hn := (ca k).2.2
    rw [he] at hn
    exact hn (by simp [absM31, aspis_core.field.M31.ZERO])
  let zs1 := alloc.vec.Vec.from (zs.val ++ [lz]) (by
    have : 110 ≤ Usize.max := by scalar_tac
    simp; omega)
  let flat1 := alloc.vec.Vec.from (flat.val ++ a.val) (by
    have : 110 ≤ Usize.max := by scalar_tac
    simp [a]; omega)
  have hzpush : alloc.vec.Vec.push zs lz = Result.ok zs1 := by
    unfold alloc.vec.Vec.push
    have hb : zs.val.length+1 ≤ Usize.max := by scalar_tac
    simp [hb, zs1, List.concat_eq_append]
  have hfext : alloc.vec.Vec.extend_from_slice aspis_core.field.M31.Insts.CoreCloneClone flat
      (Array.to_slice a) = Result.ok flat1 := by
    unfold alloc.vec.Vec.extend_from_slice
    have hb : flat.length + (Array.to_slice a).length ≤ Usize.max := by
      have : 110 ≤ Usize.max := by scalar_tac
      simpa [a] using (show flat.val.length+5 ≤ Usize.max by omega)
    have hb' : flat.val.length+5 ≤ Usize.max := by simpa [a] using hb
    rw [dif_pos hb]
    have eav : (Array.to_slice a).val = [p.x,p.y,lx,ly,lz] := by
      simp [a]
    have hclone : List.clone aspis_core.field.M31.Insts.CoreCloneClone.clone
        (Array.to_slice a).val = Result.ok ⟨(Array.to_slice a).val,rfl⟩ := by
      generalize hev : (Array.to_slice a).val = av
      rw [hev] at eav
      subst av
      simp [List.clone, List.mapM_with_length, aspis_core.field.M31.Insts.CoreCloneClone.clone, pure]
    simp only [hclone, Bind.bind, bind_ok]
    congr 1
  have hn0 := nz ⟨0,by decide⟩
  have hn1 := nz ⟨1,by decide⟩
  have hn2 := nz ⟨2,by decide⟩
  have hn3 := nz ⟨3,by decide⟩
  have hn4 := nz ⟨4,by decide⟩
  simp [a] at hn0 hn1 hn2 hn3 hn4
  refine ⟨a,zs1,flat1,?_,by simp [zs1,a],by simp [flat1],?_⟩
  · let div := Usize.ofNatCore (u.val/4) (by have := u.hBounds; omega)
    have hd : u / 4#usize = Result.ok div := by
      obtain ⟨d,hd,ed⟩ := UScalar.div_spec u (y := 4#usize) (by decide)
      have ed' : d = div := by apply UScalar.eq_of_val_eq; simpa [div] using ed
      simpa [ed'] using hd
    have hi4 := geometry_quad_index_no_wrap div (by simp [div]; omega)
    have elo : Usize.wrapping_mul div 4#usize =
        Usize.ofNatCore (4*(u.val/4)) (by have := geometry_word_size_lower; omega) := by
      apply UScalar.eq_of_val_eq
      simpa [div, Nat.mul_comm] using hi4.1
    have ehi : Usize.wrapping_add (Usize.wrapping_mul div 4#usize) 3#usize =
        Usize.ofNatCore (4*(u.val/4)+3) (by have := geometry_word_size_lower; omega) := by
      apply UScalar.eq_of_val_eq
      simpa [div, Nat.mul_comm] using hi4.2
    have fnew (v : Usize) (hv : v.val < 262144) :
        aspis_core.r0.domain.FibreIndex.new v = Result.ok (core.result.Result.Ok v) := by
      have hcount : aspis_core.r0.FIBRE_COUNT = Result.ok 262144#usize := by
        unfold aspis_core.r0.FIBRE_COUNT
        change UScalar.shiftLeft_IScalar 1#usize 18#i32 = _
        unfold UScalar.shiftLeft_IScalar UScalar.shiftLeft
        have hw : 18 < UScalarTy.Usize.numBits := by
          change 18 < System.Platform.numBits
          have := System.Platform.le_numBits
          omega
        simp only [IScalar.ofInt_val_eq, IScalar.toNat]
        change (if 18 < UScalarTy.Usize.numBits then _ else _) = _
        simp only [hw, ite_true]
        congr 1
        apply UScalar.eq_of_val_eq
        simp [UScalar.val, BitVec.toNat_shiftLeft, Nat.shiftLeft_eq,
          Nat.mod_eq_of_lt (lt_of_lt_of_le (show 262144 < 4294967296 by decide) geometry_word_size_lower)]
      simp [aspis_core.r0.domain.FibreIndex.new, hcount, hv]
    obtain ⟨sq,hsq,csq,esq⟩ := m31_mul_refines lx lx (by simpa [a] using (ca ⟨2,by decide⟩).1) (by simpa [a] using (ca ⟨2,by decide⟩).1)
    obtain ⟨db,hdb,cdb,edb⟩ := m31_double_refines sq csq
    obtain ⟨zz,hsub,czz,ezz⟩ := m31_sub_refines db aspis_core.field.M31.ONE cdb m31_one_canon
    have ez : zz = lz := by simpa [hsq,hdb,hsub] using hzz
    subst zz
    have hnxt : core.slice.iter.IteratorSliceIter.next it =
        Result.ok (some query,{it with i := it.i+1}) := by
      simp [core.slice.iter.IteratorSliceIter.next,hi,query]
      rfl
    unfold aspis_r1_cost_probe.verifier.QueryGeometry.for_range_loop.body
    rw [hnxt,bind_ok]
    try dsimp! only
    simp only [bind_lift,Bind.bind,bind_ok]
    rw [fnew (UScalar.cast .Usize query) hu]
    try dsimp! only
    simp! only [core.result.Result.map_err,
      core.result.Result.Insts.CoreOpsTry.branch, bind_ok,
      aspis_r1_cost_probe.verifier.QueryGeometry.for_range_loop.body.match_2]
    try dsimp! only
    simp only [u] at hp hd hx hy elo ehi
    simp only [hp,hd,elo,bind_ok]
    try dsimp! only

    have hlo : (Usize.ofNatCore (4*(u.val/4)) (by have := geometry_word_size_lower; omega)).val < 262144 := by simp; omega
    have hhi : (Usize.ofNatCore (4*(u.val/4)+3) (by have := geometry_word_size_lower; omega)).val < 262144 := by simp; omega
    rw [fnew _ hlo]
    simp! only [core.result.Result.map_err,
      core.result.Result.Insts.CoreOpsTry.branch, bind_ok, hx,
      aspis_r1_cost_probe.verifier.QueryGeometry.for_range_loop.body.match_2]
    try dsimp! only
    try simp only [← elo, ehi]
    try dsimp! only
    rw [fnew _ hhi]
    simp! only [core.result.Result.map_err,
      core.result.Result.Insts.CoreOpsTry.branch, bind_ok, hy, hsq,hdb,hsub]
    simp only [u,hx,hy,hsq,hdb,hsub,bind_ok]
    have n0 : p.x ≠ aspis_core.field.M31.ZERO := fun h => hn0 (congrArg UScalar.val h)
    have n1 : p.y ≠ aspis_core.field.M31.ZERO := fun h => hn1 (congrArg UScalar.val h)
    have n2 : lx ≠ aspis_core.field.M31.ZERO := fun h => hn2 (congrArg UScalar.val h)
    have n3 : ly ≠ aspis_core.field.M31.ZERO := fun h => hn3 (congrArg UScalar.val h)
    have n4 : lz ≠ aspis_core.field.M31.ZERO := fun h => hn4 (congrArg UScalar.val h)
    simp only [aspis_core.field.M31.Insts.CoreCmpPartialEqM31.eq, bind_ok]
    simp only [decide_eq_true_eq, n0,n1,n2,n3,n4, ite_false]
    dsimp only [a] at hfext
    simpa only [hfext,hzpush,bind_lift,bind_ok]
  · intro k; simpa [query] using ca k

#print axioms geometry_range_step
end AspisRefine
