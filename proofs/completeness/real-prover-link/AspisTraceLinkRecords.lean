import AspisTraceLinkParts

/-! Emitted `pair_forest_copy_builder.raw`, `records_loop`, `records`, and
`CopyRecords.new` specifications for the pinned `ProverAspis` extraction. -/
set_option autoImplicit false

namespace AspisRefine.TraceLink
open Aeneas Aeneas.Std Result ProverAspis.aspis_statement.pool_v1.pair_forest_copy_builder
open ProverAspis.aspis_statement.pool_v1.pair_forest_trace
open ProverAspis.aspis_statement.pool_v1.payment_relation
open ProverAspis.aspis_statement.pool_v1.pair_tree_profile

private local instance : Inhabited ProverAspis.aspis_core.field.M31 := ⟨(0#u32 : U32)⟩

theorem raw_spec (d : Array ProverAspis.aspis_core.field.M31 8#usize) :
    ∃ out : Array U32 8#usize, raw d = ok out ∧ ∀ i < 8, out.val[i]! = d.val[i]! := by
  unfold raw
  have h := core.array.from_fn.spec_stateless 8#usize
    raw.closure.Insts.CoreOpsFunctionFnMutTupleUsizeU32 d
    (post := fun j v => v.1 = d.val[j]! ∧ v.2 = d)
    (by
      intro i hi
      have hi8 : i.val < 8 := by simpa using hi
      change WP.spec (raw.closure.Insts.CoreOpsFunctionFnMutTupleUsizeU32.call_mut d i) _
      unfold raw.closure.Insts.CoreOpsFunctionFnMutTupleUsizeU32.call_mut
      rw [index_ok_gen d i (by simpa using hi8)]
      simp only [bind_ok]
      exact (WP.spec_ok _).mpr ⟨rfl, rfl⟩)
    (by intro i v hv; exact hv.2)
  obtain ⟨out, hout, hpost⟩ := result_of_spec _ _ h
  refine ⟨out, hout, fun i hi => ?_⟩
  have hpi := hpost i (by simpa using hi)
  have hlt : i < out.val.length := by simp [hi]
  rw [getElem!_pos out.val i hlt]
  exact hpi.1

def recBitSpec (a1 : Array Bool 3#usize) (b : Bool) (pvmwv : PoolV1MembershipWitnessV1) (lvl : Nat) : U32 :=
  if lvl = 0 then (if b then 1#u32 else 0#u32)
  else if lvl ≤ 20 then (if (pvmwv.index.val / 2 ^ (lvl - 1)) % 2 = 1 then 1#u32 else 0#u32)
  else if a1.val[lvl - 21]! then 1#u32 else 0#u32

def recSibSpec (a : Array (Array ProverAspis.aspis_core.field.M31 8#usize) 3#usize)
    (other : Array ProverAspis.aspis_core.field.M31 8#usize) (pvmwv : PoolV1MembershipWitnessV1)
    (lvl : Nat) : Array ProverAspis.aspis_core.field.M31 8#usize :=
  if lvl = 0 then other
  else if lvl ≤ 20 then pvmwv.siblings.val[lvl - 1]!
  else a.val[lvl - 21]!

private theorem range_next_u32_lt (s e : U32) (h : s.val < e.val) :
    ∃ t : U32, t.val = s.val + 1 ∧
      core.iter.range.IteratorRange.next core.iter.range.StepU32 { start := s, «end» := e } =
        ok (some s, { start := t, «end» := e }) := by
  have hb : s.val + 1 < 2 ^ UScalarTy.U32.numBits := by have := e.hBounds; omega
  let t : U32 := U32.ofNatCore (s.val + 1) hb
  refine ⟨t, by simp [t], ?_⟩
  have hm' : s.val < U32.max := by
    have := e.hBounds; simp [U32.max, U32.numBits, UScalarTy.numBits] at this ⊢; omega
  simp [core.iter.range.IteratorRange.next, core.iter.range.StepU32,
    core.iter.range.UScalarStep, core.cmp.PartialOrdU32,
    core.cmp.impls.PartialOrdU32.lt, core.clone.CloneU32,
    core.clone.impls.CloneU32.clone,
    core.iter.range.UScalarStep.forward_checked, h, hm', t, U32.ofNatCore]

private theorem range_next_u32_ge (s e : U32) (h : e.val ≤ s.val) :
    core.iter.range.IteratorRange.next core.iter.range.StepU32 { start := s, «end» := e } =
      ok (none, { start := s, «end» := e }) := by
  simp [core.iter.range.IteratorRange.next, core.iter.range.StepU32,
    core.iter.range.UScalarStep, core.cmp.PartialOrdU32,
    core.cmp.impls.PartialOrdU32.lt, Nat.not_lt.mpr h]

theorem records_loop_spec
    (a : Array (Array ProverAspis.aspis_core.field.M31 8#usize) 3#usize)
    (a1 : Array Bool 3#usize) (b : Bool) (pvmwv : PoolV1MembershipWitnessV1)
    (other : Array ProverAspis.aspis_core.field.M31 8#usize) :
    ∀ (n : Nat) (s : U32) (bits : Array U32 24#usize) (sibs : Array (Array U32 8#usize) 24#usize),
      s.val + n = 24 →
      ∃ bits' sibs',
        records_loop { start := s, «end» := 24#u32 } a a1 b pvmwv other bits sibs = ok (bits', sibs') ∧
        ∀ k < 24,
          bits'.val[k]! = (if s.val ≤ k then recBitSpec a1 b pvmwv k else bits.val[k]!) ∧
          (∀ j < 8, (sibs'.val[k]!).val[j]! =
            if s.val ≤ k then (recSibSpec a other pvmwv k).val[j]! else (sibs.val[k]!).val[j]!)
  | 0, s, bits, sibs, hs => by
      refine ⟨bits, sibs, ?_, fun k hk => ⟨by rw [if_neg (by omega)], fun j _ => by rw [if_neg (by omega)]⟩⟩
      rw [records_loop, loop]
      have hge := range_next_u32_ge s 24#u32 (by simp; omega)
      simp [records_loop.body, hge]
  | n + 1, s, bits, sibs, hs => by
      have hslt : s.val < (24#u32).val := by simp; omega
      obtain ⟨t, ht, hnext⟩ := range_next_u32_lt s 24#u32 hslt
      set lvl : Usize := UScalar.cast .Usize s
      have hlvl : lvl.val = s.val := by
        rw [UScalar.cast_val_eq]
        have hlt : s.val < 2 ^ UScalarTy.Usize.numBits := by
          have h := System.Platform.numBits_eq
          rcases h with h | h <;> simp [UScalarTy.numBits, h] <;> omega
        exact Nat.mod_eq_of_lt hlt
      have hlvl24 : lvl.val < 24 := by omega
      have hstep :
          (if lvl = 0#usize then do
            let i ← lift (core.convert.num.FromU32Bool.from b)
            ok (pvmwv, ({ start := t, «end» := 24#u32 } : core.ops.range.Range U32), i, other)
          else do
            let (pvmwv2, i, a2) ←
              if lvl <= 20#usize then do
                let i1 ← lift (U32.wrapping_sub s 1#u32)
                let i2 ← lift (U32.wrapping_shr pvmwv.index i1)
                let i3 ← lift (i2 &&& 1#u32)
                let i4 ← lift (Usize.wrapping_sub lvl 1#usize)
                let a3 ← Array.index_usize pvmwv.siblings i4
                ok (pvmwv, i3, a3)
              else do
                let i1 ← lift (Usize.wrapping_sub lvl 21#usize)
                let b1 ← Array.index_usize a1 i1
                let i2 ← lift (core.convert.num.FromU32Bool.from b1)
                let i3 ← lift (Usize.wrapping_sub lvl 21#usize)
                let a3 ← Array.index_usize a i3
                ok (pvmwv, i2, a3)
            ok (pvmwv2, ({ start := t, «end» := 24#u32 } : core.ops.range.Range U32), i, a2)) =
          ok (pvmwv, { start := t, «end» := 24#u32 }, recBitSpec a1 b pvmwv s.val, recSibSpec a other pvmwv s.val) := by
        by_cases h0 : s.val = 0
        · have hl0 : lvl = 0#usize := UScalar.eq_of_val_eq (by simp [hlvl, h0])
          rw [if_pos hl0]; simp only [lift, bind_ok]
          unfold recBitSpec recSibSpec
          cases b <;> simp [h0, core.convert.num.FromU32Bool.from]
        · have hl0 : lvl ≠ 0#usize := by intro h; have := congrArg UScalar.val h; simp [hlvl] at this; omega
          rw [if_neg hl0]
          by_cases h20 : s.val ≤ 20
          · have hl20 : lvl <= 20#usize := by
              change lvl ≤ 20#usize; rw [UScalar.le_equiv]; simp [hlvl, h20]
            rw [if_pos hl20]; simp only [lift, bind_ok]
            have hsub32 : (U32.wrapping_sub s 1#u32).val = s.val - 1 := by
              rw [U32.wrapping_sub_val_eq]; simp [U32.size, U32.numBits]; omega
            have hbit_eq : ((U32.wrapping_shr pvmwv.index (U32.wrapping_sub s 1#u32)) &&& 1#u32) =
                (if (pvmwv.index.val / 2 ^ (s.val - 1)) % 2 = 1 then 1#u32 else 0#u32) := by
              have hbv := bit_val pvmwv.index (U32.wrapping_sub s 1#u32) (by omega)
              rw [hsub32] at hbv
              apply UScalar.eq_of_val_eq
              rw [hbv]
              by_cases h1 : (pvmwv.index.val / 2 ^ (s.val - 1)) % 2 = 1
              · simp [h1]
              · have h0' : (pvmwv.index.val / 2 ^ (s.val - 1)) % 2 = 0 := by omega
                simp [h0']
            have hsubu : (Usize.wrapping_sub lvl 1#usize).val = s.val - 1 := by
              rw [Usize.wrapping_sub_val_eq, hlvl]
              rcases System.Platform.numBits_eq with h | h <;> simp [Usize.size, Usize.numBits, h] <;> omega
            rw [index_ok_gen pvmwv.siblings (Usize.wrapping_sub lvl 1#usize) (by simp [hsubu]; omega)]
            simp only [bind_ok, hbit_eq, hsubu]
            unfold recBitSpec recSibSpec
            simp [h0, h20]
          · have hl20 : ¬ lvl <= 20#usize := by
              intro h; have : lvl ≤ 20#usize := h; rw [UScalar.le_equiv] at this; simp [hlvl] at this; omega
            rw [if_neg hl20]; simp only [lift, bind_ok]
            have hsubu : (Usize.wrapping_sub lvl 21#usize).val = s.val - 21 := by
              rw [Usize.wrapping_sub_val_eq, hlvl]
              rcases System.Platform.numBits_eq with h | h <;> simp [Usize.size, Usize.numBits, h] <;> omega
            rw [index_ok_gen a1 (Usize.wrapping_sub lvl 21#usize) (by simp [hsubu]; omega)]
            simp only [lift, bind_ok]
            rw [index_ok_gen a (Usize.wrapping_sub lvl 21#usize) (by simp [hsubu]; omega)]
            simp only [bind_ok, hsubu]
            unfold recBitSpec recSibSpec
            cases hbool : a1.val[s.val - 21]! <;> simp [h0, h20, hbool, core.convert.num.FromU32Bool.from]
      obtain ⟨sibRaw, hsibRaw, hsibRaw_spec⟩ := raw_spec (recSibSpec a other pvmwv s.val)
      let bits1 := bits.set lvl (recBitSpec a1 b pvmwv s.val)
      let sibs1 := sibs.set lvl sibRaw
      obtain ⟨bits', sibs', hrest, hspec⟩ := records_loop_spec a a1 b pvmwv other n t bits1 sibs1 (by omega)
      refine ⟨bits', sibs', ?_, fun k hk => ?_⟩
      · rw [records_loop, loop]
        have hb : records_loop.body a a1 b other { start := s, «end» := 24#u32 } pvmwv bits sibs =
            ok (ControlFlow.cont ({ start := t, «end» := 24#u32 }, pvmwv, bits1, sibs1)) := by
          unfold records_loop.body
          have hu1 := update_ok bits lvl (recBitSpec a1 b pvmwv s.val) (by simpa using hlvl24)
          have hu2 : Array.update sibs lvl sibRaw = ok (sibs.set lvl sibRaw) := by
            obtain ⟨x, hx, hxv⟩ := result_of_spec _ _ (Array.update_spec sibs lvl sibRaw (by simpa using hlvl24))
            rwa [hxv] at hx
          rw [hnext]; simp only [bind_ok]
          show (do
            let level ← lift (UScalar.cast .Usize s)
            let (pvmwv1, iter2, bit, sib) ←
              if level = 0#usize then do
                let i ← lift (core.convert.num.FromU32Bool.from b)
                ok (pvmwv, ({ start := t, «end» := 24#u32 } : core.ops.range.Range U32), i, other)
              else do
                let (pvmwv2, i, a2) ←
                  if level <= 20#usize then do
                    let i1 ← lift (U32.wrapping_sub s 1#u32)
                    let i2 ← lift (U32.wrapping_shr pvmwv.index i1)
                    let i3 ← lift (i2 &&& 1#u32)
                    let i4 ← lift (Usize.wrapping_sub level 1#usize)
                    let a3 ← Array.index_usize pvmwv.siblings i4
                    ok (pvmwv, i3, a3)
                  else do
                    let i1 ← lift (Usize.wrapping_sub level 21#usize)
                    let b1 ← Array.index_usize a1 i1
                    let i2 ← lift (core.convert.num.FromU32Bool.from b1)
                    let i3 ← lift (Usize.wrapping_sub level 21#usize)
                    let a3 ← Array.index_usize a i3
                    ok (pvmwv, i2, a3)
                ok (pvmwv2, ({ start := t, «end» := 24#u32 } : core.ops.range.Range U32), i, a2)
            let a2 ← Array.update bits level bit
            let a3 ← raw sib
            let a4 ← Array.update sibs level a3
            ok (ControlFlow.cont (iter2, pvmwv1, a2, a4))) =
            ok (ControlFlow.cont ({ start := t, «end» := 24#u32 }, pvmwv, bits1, sibs1))
          simp only [lift, bind_ok] at hstep ⊢
          rw [hstep]; simp [hu1, hsibRaw, hu2, bits1, sibs1, lvl]
        simp only [hb, bind_ok]
        exact hrest
      · obtain ⟨hb', hs'⟩ := hspec k hk
        constructor
        · rw [hb', ht]
          by_cases hkt : s.val + 1 ≤ k
          · rw [if_pos hkt, if_pos (by omega)]
          · rw [if_neg hkt]
            have hset : bits1.val[k]! = if k = lvl.val then recBitSpec a1 b pvmwv s.val else bits.val[k]! := by
              rw [Array.set_val_eq]
              exact getElem!_set_list bits.val lvl.val k _ (by rw [bits.property]; simpa using hlvl24)
            rw [hset, hlvl]
            by_cases hks : k = s.val
            · subst hks; simp
            · rw [if_neg hks, if_neg (by omega)]
        · intro j hj
          have hsj := hs' j hj
          rw [ht] at hsj
          rw [hsj]
          by_cases hkt : s.val + 1 ≤ k
          · rw [if_pos hkt, if_pos (by omega)]
          · rw [if_neg hkt]
            have hset : sibs1.val[k]! = if k = lvl.val then sibRaw else sibs.val[k]! := by
              rw [Array.set_val_eq]
              exact getElem!_set_list_gen sibs.val lvl.val k sibRaw (by rw [sibs.property]; simpa using hlvl24)
            rw [hset, hlvl]
            by_cases hks : k = s.val
            · subst hks; simp [hsibRaw_spec j hj]
            · rw [if_neg hks, if_neg (by omega)]

theorem copy_records_new_spec
    (input : PoolV1PairForestInputNoteWitnessV1) (out_value : U32)
    (recipient : Option PoolV1OutputNoteWitnessV1) (change : PoolV1OutputNoteWitnessV1)
    (snapshot : PoolV1PairLiveSnapshotV1) (asset : ProverAspis.aspis_core.field.M31)
    (empty : Array (Array ProverAspis.aspis_core.field.M31 8#usize) 21#usize)
    (hempty : ProverAspis.aspis_statement.pool_v1.pair_trace.pair_empty_roots = ok empty) :
    ∃ cr : CopyRecords,
      CopyRecords.new input out_value recipient change snapshot asset = ok cr ∧
      cr.w.input_value = input.pair.value ∧
      cr.w.output_value = out_value ∧
      cr.w.change_value = change.value ∧
      cr.w.pair_occupied = input.pair.pair_leaf.second_occupied ∧
      cr.w.pair_inverse = input.pair.pair_leaf.second_occupancy_inverse ∧
      cr.p.transfer = recipient.isSome ∧
      cr.p.asset = asset ∧
      cr.p.next_pair_index = snapshot.next_pair_index ∧
      (∀ k < 24, cr.w.bits.val[k]! = recBitSpec input.super_root_directions input.pair.selected_second input.pair.membership k) ∧
      (∀ k < 24, ∀ j < 8, (cr.w.sibs.val[k]!).val[j]! =
        (recSibSpec input.super_root_siblings
          (if input.pair.selected_second then input.pair.pair_leaf.first_commitment else input.pair.pair_leaf.second_commitment)
          input.pair.membership k).val[j]!) ∧
      (∀ i < 20, ∀ j < 8, (cr.p.frontier.val[i]!).val[j]! = (snapshot.frontier.val[i]!).val[j]!) ∧
      (∀ i < 20, ∀ j < 8, (cr.p.empty.val[i]!).val[j]! = (empty.val[i]!).val[j]!) := by
  unfold CopyRecords.new records
  let other := if input.pair.selected_second then input.pair.pair_leaf.first_commitment else input.pair.pair_leaf.second_commitment
  have hother : (if input.pair.selected_second then ok input.pair.pair_leaf.first_commitment
      else ok input.pair.pair_leaf.second_commitment) = ok other := by
    cases h : input.pair.selected_second <;> simp [other, h]
  obtain ⟨bits1, sibs1, hloop, hloop_spec⟩ := records_loop_spec
    input.super_root_siblings input.super_root_directions input.pair.selected_second
    input.pair.membership other 24 0#u32
    (Array.repeat 24#usize 0#u32) (Array.repeat 24#usize (Array.repeat 8#usize 0#u32)) (by simp)
  obtain ⟨a1, ha1, _⟩ := raw_spec input.pair.nullifier_key
  obtain ⟨a2, ha2, _⟩ := raw_spec input.pair.salt
  obtain ⟨a3, ha3, _⟩ := raw_spec input.pair.pair_leaf.first_commitment
  obtain ⟨a4, ha4, _⟩ := raw_spec input.pair.pair_leaf.second_commitment
  obtain ⟨o, ho⟩ : ∃ o, core.option.Option.map
      records.closure.Insts.CoreOpsFunctionFnOnceTupleShared0PoolV1OutputNoteWitnessV1ArrayU328 recipient () = ok o := by
    cases recipient with
    | none => exact ⟨none, by simp [core.option.Option.map]⟩
    | some r =>
      obtain ⟨rr, hrr, _⟩ := raw_spec r.owner_key
      exact ⟨some rr, by
        simp [core.option.Option.map,
          records.closure.Insts.CoreOpsFunctionFnOnceTupleShared0PoolV1OutputNoteWitnessV1ArrayU328,
          records.closure.Insts.CoreOpsFunctionFnOnceTupleShared0PoolV1OutputNoteWitnessV1ArrayU328.call_once, hrr]⟩
  obtain ⟨o1, ho1⟩ : ∃ o1, core.option.Option.map
      records.closure_1.Insts.CoreOpsFunctionFnOnceTupleShared0PoolV1OutputNoteWitnessV1ArrayU328 recipient () = ok o1 := by
    cases recipient with
    | none => exact ⟨none, by simp [core.option.Option.map]⟩
    | some r =>
      obtain ⟨rr, hrr, _⟩ := raw_spec r.salt
      exact ⟨some rr, by
        simp [core.option.Option.map,
          records.closure_1.Insts.CoreOpsFunctionFnOnceTupleShared0PoolV1OutputNoteWitnessV1ArrayU328,
          records.closure_1.Insts.CoreOpsFunctionFnOnceTupleShared0PoolV1OutputNoteWitnessV1ArrayU328.call_once, hrr]⟩
  obtain ⟨a7, ha7, _⟩ := raw_spec change.owner_key
  obtain ⟨a8, ha8, _⟩ := raw_spec change.salt
  have hfr_spec := core.array.from_fn.spec_stateless 20#usize
    records.closure_2.Insts.CoreOpsFunctionFnMutTupleUsizeArrayU328 snapshot
    (post := fun i v => (∀ j < 8, v.1.val[j]! = (snapshot.frontier.val[i]!).val[j]!) ∧ v.2 = snapshot)
    (by
      intro i hi
      have hi20 : i.val < 20 := by simpa using hi
      change WP.spec (records.closure_2.Insts.CoreOpsFunctionFnMutTupleUsizeArrayU328.call_mut snapshot i) _
      unfold records.closure_2.Insts.CoreOpsFunctionFnMutTupleUsizeArrayU328.call_mut
      rw [index_ok_gen snapshot.frontier i (by simpa using hi20)]; simp only [bind_ok]
      obtain ⟨r, hr, hrs⟩ := raw_spec (snapshot.frontier.val[i.val]!)
      rw [hr]; simp only [bind_ok]
      exact (WP.spec_ok _).mpr ⟨hrs, rfl⟩)
    (by intro i v hv; exact hv.2)
  obtain ⟨a9, ha9, ha9_spec⟩ := result_of_spec _ _ hfr_spec
  have hemp_spec := core.array.from_fn.spec_stateless 20#usize
    records.closure_3.Insts.CoreOpsFunctionFnMutTupleUsizeArrayU328 empty
    (post := fun i v => (∀ j < 8, v.1.val[j]! = (empty.val[i]!).val[j]!) ∧ v.2 = empty)
    (by
      intro i hi
      have hi20 : i.val < 20 := by simpa using hi
      change WP.spec (records.closure_3.Insts.CoreOpsFunctionFnMutTupleUsizeArrayU328.call_mut empty i) _
      unfold records.closure_3.Insts.CoreOpsFunctionFnMutTupleUsizeArrayU328.call_mut
      rw [index_ok_gen empty i (by simp; omega)]; simp only [bind_ok]
      obtain ⟨r, hr, hrs⟩ := raw_spec (empty.val[i.val]!)
      rw [hr]; simp only [bind_ok]
      exact (WP.spec_ok _).mpr ⟨hrs, rfl⟩)
    (by intro i v hv; exact hv.2)
  obtain ⟨a10, ha10, ha10_spec⟩ := result_of_spec _ _ hemp_spec
  refine ⟨{
    w := {
      input_value := input.pair.value,
      output_value := out_value,
      change_value := change.value,
      sk := a1, salt := a2, bits := bits1, sibs := sibs1,
      pair_first := a3,
      pair_occupied := input.pair.pair_leaf.second_occupied,
      pair_second := a4,
      pair_inverse := input.pair.pair_leaf.second_occupancy_inverse,
      recipient_owner := core.option.Option.unwrap_or o ZERO8,
      recipient_salt := core.option.Option.unwrap_or o1 ZERO8,
      change_owner := a7, change_salt := a8
    },
    p := {
      transfer := core.option.Option.is_some recipient,
      asset := asset,
      next_pair_index := snapshot.next_pair_index,
      frontier := a9, empty := a10
    }
  }, ?_, rfl, rfl, rfl, rfl, rfl, ?_, rfl, rfl, ?_, ?_, ?_, ?_⟩
  · simp [hother, hloop, hempty, ha1, ha2, ha3, ha4, ho, ho1, ha7, ha8, ha9, ha10, lift]
  · cases recipient <;> rfl
  · intro k hk; simpa using (hloop_spec k hk).1
  · intro k hk j hj; simpa [other] using (hloop_spec k hk).2 j hj
  · intro i hi j hj
    have hpi := ha9_spec i (by simpa using hi)
    have hlt : i < a9.val.length := by simp [hi]
    rw [getElem!_pos a9.val i hlt]
    exact hpi.1 j hj
  · intro i hi j hj
    have hpi := ha10_spec i (by simpa using hi)
    have hlt : i < a10.val.length := by simp [hi]
    rw [getElem!_pos a10.val i hlt]
    exact hpi.1 j hj

#print axioms raw_spec
#print axioms records_loop_spec
#print axioms copy_records_new_spec
end AspisRefine.TraceLink
