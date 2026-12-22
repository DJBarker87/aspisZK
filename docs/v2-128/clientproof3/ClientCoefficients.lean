import ClientDecode
noncomputable section
namespace V2.ClientProof.Decoding
open Aeneas Aeneas.Std AspisV2Client f5w24_prover speed_kernels.m31_simd
open V2.ClientProof.Interval (inc number more ended)
open V2.ClientProof.Matrix (Range pick fromSpec)
set_option autoImplicit false
set_option maxRecDepth 4096
set_option maxHeartbeats 600000

abbrev Base := Array (Array aspis_core.field.M31 1024#usize) 27#usize
abbrev Q := Array aspis_core.field.quintic.Quintic 1024#usize
abbrev D := Slice aspis_core.field.decic.Decic

theorem pack {F : Type} (fn : core.ops.function.FnMut F Usize M31x4) (x : F)
    (h : ∀ j : Usize, j.val < 256 → ∃ y, fn.call_mut x j = .ok (y,x)) :
    ∃ a, core.array.from_fn 256#usize fn x = .ok a := by
  obtain ⟨a,e,_⟩ := fromSpec (core.array.from_fn.spec 256#usize fn x
    (fun _ u => u = x) (fun _ _ => True) rfl (by
      rintro j _ lt rfl
      obtain ⟨y,hy⟩ := h j lt
      rw [hy]
      exact (WP.spec_ok _).mpr ⟨trivial,rfl⟩))
  exact ⟨a,e⟩

theorem idx (j s : Usize) (hj : j.val < 256) (hs : s.val < 4) :
    (Usize.wrapping_add (Usize.wrapping_mul 4#usize j) s).val < 1024 := by
  have big : 1024 < UScalar.size .Usize := UScalar.hSize 1024#usize
  rw [Usize.wrapping_add_val_eq,Usize.wrapping_mul_val_eq,UScalar.ofNatCore_val_eq,
    Nat.mod_eq_of_lt (a := 4*j.val) (by omega),Nat.mod_eq_of_lt (by omega)]
  omega

theorem entry {T : Type} {n : Usize} (a : Array T n) (i : Usize) (h : i.val < n.val) :
    Array.index_usize a i = .ok (a.val.get ⟨i.val,by rw [a.property]; exact h⟩) :=
  Funds5P.InitState.array_index_usize_eq _ _ _ (List.getElem?_eq_getElem _)

theorem first (b : Base) (d : Q) (g s : Usize) (hs : s.val < 4) :
    ∃ a, pack_c1_channel_coeffs b d g s = .ok a := by
  simp only [pack_c1_channel_coeffs,lift,bind_ok]
  split
  · rename_i hg
    change g.val < 6 at hg
    let i := Usize.wrapping_mul g 4#usize
    have eq : i.val = g.val*4 := by
      have big : 1024 < UScalar.size .Usize := UScalar.hSize 1024#usize
      rw [Usize.wrapping_mul_val_eq,UScalar.ofNatCore_val_eq,Nat.mod_eq_of_lt (by omega)]
    have next (k : Usize) (hk : k.val < 4) : (Usize.wrapping_add i k).val < (27#usize).val := by
      rw [V2.ClientProof.Matrix.plus (by omega),UScalar.ofNatCore_val_eq]
      omega
    rw [entry b i (by change i.val < 27; omega),bind_ok,
      entry b _ (next 1#usize (by decide)),bind_ok,entry b _ (next 2#usize (by decide)),bind_ok,
      entry b _ (next 3#usize (by decide)),bind_ok]
    apply pack
    intro j hj
    simp only [pack_c1_channel_coeffs.closure.Insts.CoreOpsFunctionFnMutTupleUsizeM31x4.call_mut,
      uncurry,lift,bind_ok,M31x4.from_array]
    iterate 4
      rw [entry (n := 1024#usize) _ (Usize.wrapping_add (Usize.wrapping_mul 4#usize j) s) (idx j s hj hs),bind_ok]
    exact ⟨_,rfl⟩
  split
  · rw [entry b 24#usize (by decide),bind_ok,entry b 25#usize (by decide),bind_ok,
      entry b 26#usize (by decide),bind_ok]
    apply pack
    intro j hj
    simp only [pack_c1_channel_coeffs.closure_1.Insts.CoreOpsFunctionFnMutTupleUsizeM31x4.call_mut,
      uncurry,lift,bind_ok,M31x4.from_array]
    iterate 4
      rw [entry (n := 1024#usize) _ (Usize.wrapping_add (Usize.wrapping_mul 4#usize j) s) (idx j s hj hs),bind_ok]
    rw [entry _ _ (by decide),bind_ok]
    exact ⟨_,rfl⟩
  apply pack
  intro j hj
  simp only [pack_c1_channel_coeffs.closure_2.Insts.CoreOpsFunctionFnMutTupleUsizeM31x4.call_mut,
    uncurry,lift,bind_ok,M31x4.from_array]
  rw [entry (n := 1024#usize) _ (Usize.wrapping_add (Usize.wrapping_mul 4#usize j) s) (idx j s hj hs),bind_ok]
  iterate 4
    rw [entry _ _ (by decide),bind_ok]
  exact ⟨_,rfl⟩

theorem second (u v : Q) (g s : Usize) (hs : s.val < 4) :
    ∃ a, pack_c2_channel_coeffs u v g s = .ok a := by
  unfold pack_c2_channel_coeffs
  split
  · apply pack
    intro j hj
    simp only [pack_c2_channel_coeffs.closure.Insts.CoreOpsFunctionFnMutTupleUsizeM31x4.call_mut,uncurry,lift,bind_ok,M31x4.from_array]
    iterate 1
      rw [entry (n := 1024#usize) _ (Usize.wrapping_add (Usize.wrapping_mul 4#usize j) s) (idx j s hj hs),bind_ok]
    iterate 4
      rw [entry _ _ (by decide),bind_ok]
    exact ⟨_,rfl⟩
  split
  · apply pack
    intro j hj
    simp only [pack_c2_channel_coeffs.closure_1.Insts.CoreOpsFunctionFnMutTupleUsizeM31x4.call_mut,uncurry,lift,bind_ok,M31x4.from_array]
    iterate 2
      rw [entry (n := 1024#usize) _ (Usize.wrapping_add (Usize.wrapping_mul 4#usize j) s) (idx j s hj hs),bind_ok]
    iterate 4
      rw [entry _ _ (by decide),bind_ok]
    exact ⟨_,rfl⟩
  · apply pack
    intro j hj
    simp only [pack_c2_channel_coeffs.closure_2.Insts.CoreOpsFunctionFnMutTupleUsizeM31x4.call_mut,uncurry,lift,bind_ok,M31x4.from_array]
    iterate 1
      rw [entry (n := 1024#usize) _ (Usize.wrapping_add (Usize.wrapping_mul 4#usize j) s) (idx j s hj hs),bind_ok]
    iterate 2
      rw [entry _ _ (by decide),bind_ok]
    exact ⟨_,rfl⟩

theorem folded (q : D) (hq : 256 ≤ q.val.length) :
    ∃ a, pack_q1_g_coeffs q = .ok a := by
  have get (j : Usize) (hj : j.val < 256) :
      Slice.index_usize q j = .ok (q.val.get ⟨j.val,by omega⟩) := by
    simp [Slice.index_usize,List.getElem?_eq_getElem (show j.val < q.val.length by omega)]
  obtain ⟨_,h0⟩ := pack pack_q1_g_coeffs.closure.Insts.CoreOpsFunctionFnMutTupleUsizeM31x4 q (by
    intro j hj
    simp only [pack_q1_g_coeffs.closure.Insts.CoreOpsFunctionFnMutTupleUsizeM31x4.call_mut,get j hj,bind_ok,M31x4.from_array]
    iterate 4
      rw [entry _ _ (by decide),bind_ok]
    exact ⟨_,rfl⟩)
  obtain ⟨_,h1⟩ := pack pack_q1_g_coeffs.closure_1.Insts.CoreOpsFunctionFnMutTupleUsizeM31x4 q (by
    intro j hj
    simp only [pack_q1_g_coeffs.closure_1.Insts.CoreOpsFunctionFnMutTupleUsizeM31x4.call_mut,get j hj,bind_ok,M31x4.from_array]
    iterate 4
      rw [entry _ _ (by decide),bind_ok]
    exact ⟨_,rfl⟩)
  obtain ⟨_,h2⟩ := pack pack_q1_g_coeffs.closure_2.Insts.CoreOpsFunctionFnMutTupleUsizeM31x4 q (by
    intro j hj
    simp only [pack_q1_g_coeffs.closure_2.Insts.CoreOpsFunctionFnMutTupleUsizeM31x4.call_mut,get j hj,bind_ok,M31x4.from_array]
    iterate 2
      rw [entry _ _ (by decide),bind_ok]
    exact ⟨_,rfl⟩)
  simp only [pack_q1_g_coeffs,h0,h1,h2,bind_ok]
  exact ⟨_,rfl⟩
#print axioms first
#print axioms second
#print axioms folded
end V2.ClientProof.Decoding
