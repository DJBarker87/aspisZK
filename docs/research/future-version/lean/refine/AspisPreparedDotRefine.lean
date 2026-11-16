import AspisPreparedChannelRefine

namespace AspisRefine
open Aeneas Aeneas.Std AspisX1 AspisV8R15.ExactTowerBase

/-- Source-only factorization of one prepared dot iteration. -/
def preparedDotAccumulate (left : Array aspis_core.field.PreparedQm31Multiplier 3#usize)
    (index : Usize) (sums : Array (Array U64 3#usize) 3#usize)
    (y : aspis_core.field.QM31) : Result (Array (Array U64 3#usize) 3#usize) := do
  let right_sum ← aspis_core.field.CM31.add y.c0 y.c1
  let m ← aspis_core.field.M31.add y.c0.a y.c0.b
  let m1 ← aspis_core.field.M31.add y.c1.a y.c1.b
  let m2 ← aspis_core.field.M31.add right_sum.a right_sum.b
  aspis_core.field.qm31_sum_products3_prepared_loop0_loop0
    {start := 0#usize, «end» := 3#usize} left sums index
    (Array.make 3#usize [Array.make 3#usize [y.c0.a,y.c0.b,m],
      Array.make 3#usize [y.c1.a,y.c1.b,m1],Array.make 3#usize [right_sum.a,right_sum.b,m2]])

/-- Under the explicit invariant, a prepared iteration is exactly its
unprepared counterpart. No result of multiplication is part of the invariant. -/
theorem prepared_dot_accumulate_eq
    (left : Array aspis_core.field.PreparedQm31Multiplier 3#usize) (index : Usize)
    (p : aspis_core.field.PreparedQm31Multiplier) (hi : Array.index_usize left index = Result.ok p)
    (x y : aspis_core.field.QM31) (hp : PreparedInv p x)
    (sums : Array (Array U64 3#usize) 3#usize) :
    preparedDotAccumulate left index sums y =
      aspis_core.field.qm31_accumulate_product_channels sums x y := by
  have hx := hp.1
  obtain ⟨s0,hs0,cs0,es0⟩ := m31_add_refines x.c0.a x.c0.b hx.1.1 hx.1.2
  obtain ⟨s1,hs1,cs1,es1⟩ := m31_add_refines x.c1.a x.c1.b hx.2.1 hx.2.2
  obtain ⟨a,ha,ca,ea⟩ := m31_add_refines x.c0.a x.c1.a hx.1.1 hx.2.1
  obtain ⟨b,hb,cb,eb⟩ := m31_add_refines x.c0.b x.c1.b hx.1.2 hx.2.2
  obtain ⟨s2,hs2,cs2,es2⟩ := m31_add_refines a b ca cb
  have he : p.components = matrix3 x.c0.a x.c0.b s0 x.c1.a x.c1.b s1 a b s2 := by
    let q : aspis_core.field.PreparedQm31Multiplier :=
      ⟨matrix3 x.c0.a x.c0.b s0 x.c1.a x.c1.b s1 a b s2⟩
    have hq : PreparedInv q x :=
      ⟨hx,s0,s1,a,b,s2,cs0,cs1,ca,cb,cs2,es0,es1,ea,eb,es2,rfl⟩
    exact congrArg aspis_core.field.PreparedQm31Multiplier.components (prepared_invariant_unique p q x hp hq)
  simp [preparedDotAccumulate, aspis_core.field.qm31_accumulate_product_channels,
    prepared_channel_sweep_eq left index p hi, he, matrix3,
    aspis_core.field.CM31.add,hs0,hs1,ha,hb,hs2]

theorem qm31_sum_products3_prepared_refines
    (p0 p1 p2 : aspis_core.field.PreparedQm31Multiplier)
    (x0 x1 x2 y0 y1 y2 : aspis_core.field.QM31)
    (hp0 : PreparedInv p0 x0) (hp1 : PreparedInv p1 x1) (hp2 : PreparedInv p2 x2)
    (hy : ∀ y ∈ [y0,y1,y2], CanonQM31 y) :
    ∃ z, aspis_core.field.qm31_sum_products3_prepared (Array.make 3#usize [p0,p1,p2])
      (Array.make 3#usize [y0,y1,y2]) = Result.ok z ∧ CanonQM31 z ∧
      absQM31 z = absQM31 x0 * absQM31 y0 + absQM31 x1 * absQM31 y1 + absQM31 x2 * absQM31 y2 := by
  obtain ⟨s0_0,s0_1,s0_2,s0_3,s0_4,s0_5,s0_6,s0_7,s0_8,h0,b0,e0⟩ := qm31_accumulate_channels_refines 0#u64 0#u64 0#u64 0#u64 0#u64 0#u64 0#u64 0#u64 0#u64 0 (by decide) (by simp) x0 y0 hp0.1 (hy y0 (by simp))
  have hpstep0 : preparedDotAccumulate (Array.make 3#usize [p0,p1,p2]) 0#usize (matrix3 0#u64 0#u64 0#u64 0#u64 0#u64 0#u64 0#u64 0#u64 0#u64) y0 = Result.ok (matrix3 s0_0 s0_1 s0_2 s0_3 s0_4 s0_5 s0_6 s0_7 s0_8) := by
    rw [prepared_dot_accumulate_eq (Array.make 3#usize [p0,p1,p2]) 0#usize p0 (by simp [Array.index_usize]) x0 y0 hp0]
    exact h0
  have body0 : aspis_core.field.qm31_sum_products3_prepared_loop0.body (Array.make 3#usize [p0,p1,p2]) (Array.make 3#usize [y0,y1,y2])
    {start := 0#usize, «end» := 3#usize} (matrix3 0#u64 0#u64 0#u64 0#u64 0#u64 0#u64 0#u64 0#u64 0#u64) = Result.ok (ControlFlow.cont ({start := 1#usize, «end» := 3#usize},matrix3 s0_0 s0_1 s0_2 s0_3 s0_4 s0_5 s0_6 s0_7 s0_8)) := by
    have hh := congrArg (fun r => do
      let sums ← r
      Result.ok (ControlFlow.cont (β := Array (Array U64 3#usize) 3#usize) (({start := 1#usize, «end» := 3#usize} : core.ops.range.Range Usize),sums))) hpstep0
    simpa [aspis_core.field.qm31_sum_products3_prepared_loop0.body,range_three_next0,
      Array.index_usize,preparedDotAccumulate,bind_tc_eq,Std.bind_assoc] using hh
  obtain ⟨s1_0,s1_1,s1_2,s1_3,s1_4,s1_5,s1_6,s1_7,s1_8,h1,b1,e1⟩ := qm31_accumulate_channels_refines s0_0 s0_1 s0_2 s0_3 s0_4 s0_5 s0_6 s0_7 s0_8 1 (by decide) b0 x1 y1 hp1.1 (hy y1 (by simp))
  have hpstep1 : preparedDotAccumulate (Array.make 3#usize [p0,p1,p2]) 1#usize (matrix3 s0_0 s0_1 s0_2 s0_3 s0_4 s0_5 s0_6 s0_7 s0_8) y1 = Result.ok (matrix3 s1_0 s1_1 s1_2 s1_3 s1_4 s1_5 s1_6 s1_7 s1_8) := by
    rw [prepared_dot_accumulate_eq (Array.make 3#usize [p0,p1,p2]) 1#usize p1 (by simp [Array.index_usize]) x1 y1 hp1]
    exact h1
  have body1 : aspis_core.field.qm31_sum_products3_prepared_loop0.body (Array.make 3#usize [p0,p1,p2]) (Array.make 3#usize [y0,y1,y2])
    {start := 1#usize, «end» := 3#usize} (matrix3 s0_0 s0_1 s0_2 s0_3 s0_4 s0_5 s0_6 s0_7 s0_8) = Result.ok (ControlFlow.cont ({start := 2#usize, «end» := 3#usize},matrix3 s1_0 s1_1 s1_2 s1_3 s1_4 s1_5 s1_6 s1_7 s1_8)) := by
    have hh := congrArg (fun r => do
      let sums ← r
      Result.ok (ControlFlow.cont (β := Array (Array U64 3#usize) 3#usize) (({start := 2#usize, «end» := 3#usize} : core.ops.range.Range Usize),sums))) hpstep1
    simpa [aspis_core.field.qm31_sum_products3_prepared_loop0.body,range_three_next1,
      Array.index_usize,preparedDotAccumulate,bind_tc_eq,Std.bind_assoc] using hh
  obtain ⟨s2_0,s2_1,s2_2,s2_3,s2_4,s2_5,s2_6,s2_7,s2_8,h2,b2,e2⟩ := qm31_accumulate_channels_refines s1_0 s1_1 s1_2 s1_3 s1_4 s1_5 s1_6 s1_7 s1_8 2 (by decide) b1 x2 y2 hp2.1 (hy y2 (by simp))
  have hpstep2 : preparedDotAccumulate (Array.make 3#usize [p0,p1,p2]) 2#usize (matrix3 s1_0 s1_1 s1_2 s1_3 s1_4 s1_5 s1_6 s1_7 s1_8) y2 = Result.ok (matrix3 s2_0 s2_1 s2_2 s2_3 s2_4 s2_5 s2_6 s2_7 s2_8) := by
    rw [prepared_dot_accumulate_eq (Array.make 3#usize [p0,p1,p2]) 2#usize p2 (by simp [Array.index_usize]) x2 y2 hp2]
    exact h2
  have body2 : aspis_core.field.qm31_sum_products3_prepared_loop0.body (Array.make 3#usize [p0,p1,p2]) (Array.make 3#usize [y0,y1,y2])
    {start := 2#usize, «end» := 3#usize} (matrix3 s1_0 s1_1 s1_2 s1_3 s1_4 s1_5 s1_6 s1_7 s1_8) = Result.ok (ControlFlow.cont ({start := 3#usize, «end» := 3#usize},matrix3 s2_0 s2_1 s2_2 s2_3 s2_4 s2_5 s2_6 s2_7 s2_8)) := by
    have hh := congrArg (fun r => do
      let sums ← r
      Result.ok (ControlFlow.cont (β := Array (Array U64 3#usize) 3#usize) (({start := 3#usize, «end» := 3#usize} : core.ops.range.Range Usize),sums))) hpstep2
    simpa [aspis_core.field.qm31_sum_products3_prepared_loop0.body,range_three_next2,
      Array.index_usize,preparedDotAccumulate,bind_tc_eq,Std.bind_assoc] using hh
  have done3 : aspis_core.field.qm31_sum_products3_prepared_loop0 {start := 3#usize, «end» := 3#usize} (Array.make 3#usize [p0,p1,p2]) (Array.make 3#usize [y0,y1,y2]) (matrix3 s2_0 s2_1 s2_2 s2_3 s2_4 s2_5 s2_6 s2_7 s2_8) = Result.ok (matrix3 s2_0 s2_1 s2_2 s2_3 s2_4 s2_5 s2_6 s2_7 s2_8) := by
    unfold aspis_core.field.qm31_sum_products3_prepared_loop0
    rw [loop]
    simp [aspis_core.field.qm31_sum_products3_prepared_loop0.body,range_three_next3]
  have done2 : aspis_core.field.qm31_sum_products3_prepared_loop0 {start := 2#usize, «end» := 3#usize} (Array.make 3#usize [p0,p1,p2]) (Array.make 3#usize [y0,y1,y2])
    (matrix3 s1_0 s1_1 s1_2 s1_3 s1_4 s1_5 s1_6 s1_7 s1_8) = Result.ok (matrix3 s2_0 s2_1 s2_2 s2_3 s2_4 s2_5 s2_6 s2_7 s2_8) := by
    unfold aspis_core.field.qm31_sum_products3_prepared_loop0 at done3 ⊢
    rw [loop]
    simpa only [body2,bind_ok,bind_tc_ok] using done3
  have done1 : aspis_core.field.qm31_sum_products3_prepared_loop0 {start := 1#usize, «end» := 3#usize} (Array.make 3#usize [p0,p1,p2]) (Array.make 3#usize [y0,y1,y2])
    (matrix3 s0_0 s0_1 s0_2 s0_3 s0_4 s0_5 s0_6 s0_7 s0_8) = Result.ok (matrix3 s2_0 s2_1 s2_2 s2_3 s2_4 s2_5 s2_6 s2_7 s2_8) := by
    unfold aspis_core.field.qm31_sum_products3_prepared_loop0 at done2 ⊢
    rw [loop]
    simpa only [body1,bind_ok,bind_tc_ok] using done2
  have done0 : aspis_core.field.qm31_sum_products3_prepared_loop0 {start := 0#usize, «end» := 3#usize} (Array.make 3#usize [p0,p1,p2]) (Array.make 3#usize [y0,y1,y2])
    (matrix3 0#u64 0#u64 0#u64 0#u64 0#u64 0#u64 0#u64 0#u64 0#u64) = Result.ok (matrix3 s2_0 s2_1 s2_2 s2_3 s2_4 s2_5 s2_6 s2_7 s2_8) := by
    unfold aspis_core.field.qm31_sum_products3_prepared_loop0 at done1 ⊢
    rw [loop]
    simpa only [body0,bind_ok,bind_tc_ok] using done1
  obtain ⟨z,hz,cz,ez⟩ := channel_qm_reconstruct_refines s2_0 s2_1 s2_2 s2_3 s2_4 s2_5 s2_6 s2_7 s2_8
  refine ⟨z, ?_, cz, ?_⟩
  · simp only [aspis_core.field.qm31_sum_products3_prepared]
    change (do
      let sums ← aspis_core.field.qm31_sum_products3_prepared_loop0
        {start := 0#usize, «end» := 3#usize} (Array.make 3#usize [p0,p1,p2]) (Array.make 3#usize [y0,y1,y2])
        (matrix3 0#u64 0#u64 0#u64 0#u64 0#u64 0#u64 0#u64 0#u64 0#u64)
      aspis_core.field.qm31_from_karatsuba_channel_sums sums) = _
    rw [done0]
    simpa only [bind_tc_ok,matrix3] using hz
  · change absQM31 z = channelQM s2_0 s2_1 s2_2 s2_3 s2_4 s2_5 s2_6 s2_7 s2_8 at ez
    rw [e2,e1,e0] at ez
    simpa [channelQM,channelCM] using ez

#print axioms prepared_dot_accumulate_eq
#print axioms qm31_sum_products3_prepared_refines
end AspisRefine
