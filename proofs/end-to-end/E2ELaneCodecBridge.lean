import AspisPaymentCodecDomain
import AspisPoolRequestRoundtrip

/-!
# E2ELaneCodecBridge — lane account decode: Pool (`AspisX2`) versus verifier (`AspisX1`)

Fifth pass, AppendLinks part (a).  If the Pool's lane account decoder
(`decode_lane_account_from_program_invariant_v1`, reached from `load_terminal_inputs_v1`) read the bytes
`data`, and the verifier's `decode_lane_from_pool_release` (reached from `authenticate_asq8_accounts`)
succeeds on the same bytes, the decoded trees agree on `next_leaf_index`, `root` and `frontier`
(`pool_verifier_lane_tree_eq`).  Zero contract hypotheses; the decoders are related through the shared
byte image (`TreeFacts`): both are proved to read every field from the same offsets, with the digest
decoder of `AspisX1` identified with the one of `AspisX2`.  The only hypothesis of the composite
`lane_links_of_shared_bytes` that is not a codec fact is `LaneBytesShared`: the Pool's borrow guard
and the verifier's owned snapshot expose the same bytes (a runtime/Rc-RefCell identity).
Current pin only.
-/

set_option autoImplicit false
noncomputable section
namespace AspisE2E.LaneCodec
open Aeneas Aeneas.Std AspisRefine.Pool

theorem fle_eq (b : Array U8 4#usize) :
    AspisX1.aspis_core.field.M31.from_le_bytes b = AspisX2.aspis_core.field.M31.from_le_bytes b := by
  unfold AspisX1.aspis_core.field.M31.from_le_bytes AspisX2.aspis_core.field.M31.from_le_bytes
    AspisX1.aspis_core.field.P AspisX2.aspis_core.field.P
  rfl

theorem digest_dec_ok (a : Array U8 32#usize) (d : Array U32 8#usize)
    (h : AspisX1.aspis_statement.atomic_statement.decode_digest_canonical a = .ok (.Ok d)) :
    AspisX2.aspis_statement.atomic_statement.decode_digest_canonical a = .ok (.Ok d) := by
  unfold AspisX1.aspis_statement.atomic_statement.decode_digest_canonical at h
  unfold AspisX2.aspis_statement.atomic_statement.decode_digest_canonical
  simp only [fle_eq] at h
  obtain ⟨x0_0, hx0_0, h⟩ := bind_ok_inv _ _ _ h
  rw [hx0_0]; simp only [bind_ok]
  obtain ⟨x0_1, hx0_1, h⟩ := bind_ok_inv _ _ _ h
  rw [hx0_1]; simp only [bind_ok]
  obtain ⟨x0_2, hx0_2, h⟩ := bind_ok_inv _ _ _ h
  rw [hx0_2]; simp only [bind_ok]
  obtain ⟨x0_3, hx0_3, h⟩ := bind_ok_inv _ _ _ h
  rw [hx0_3]; simp only [bind_ok]
  obtain ⟨o0, ho0, h⟩ := bind_ok_inv _ _ _ h
  rw [ho0]; simp only [bind_ok]
  cases o0 with
  | none => simp at h
  | some v0 =>
    obtain ⟨x1_0, hx1_0, h⟩ := bind_ok_inv _ _ _ h
    rw [hx1_0]; simp only [bind_ok]
    obtain ⟨x1_1, hx1_1, h⟩ := bind_ok_inv _ _ _ h
    rw [hx1_1]; simp only [bind_ok]
    obtain ⟨x1_2, hx1_2, h⟩ := bind_ok_inv _ _ _ h
    rw [hx1_2]; simp only [bind_ok]
    obtain ⟨x1_3, hx1_3, h⟩ := bind_ok_inv _ _ _ h
    rw [hx1_3]; simp only [bind_ok]
    obtain ⟨o1, ho1, h⟩ := bind_ok_inv _ _ _ h
    rw [ho1]; simp only [bind_ok]
    cases o1 with
    | none => simp at h
    | some v1 =>
      obtain ⟨x2_0, hx2_0, h⟩ := bind_ok_inv _ _ _ h
      rw [hx2_0]; simp only [bind_ok]
      obtain ⟨x2_1, hx2_1, h⟩ := bind_ok_inv _ _ _ h
      rw [hx2_1]; simp only [bind_ok]
      obtain ⟨x2_2, hx2_2, h⟩ := bind_ok_inv _ _ _ h
      rw [hx2_2]; simp only [bind_ok]
      obtain ⟨x2_3, hx2_3, h⟩ := bind_ok_inv _ _ _ h
      rw [hx2_3]; simp only [bind_ok]
      obtain ⟨o2, ho2, h⟩ := bind_ok_inv _ _ _ h
      rw [ho2]; simp only [bind_ok]
      cases o2 with
      | none => simp at h
      | some v2 =>
        obtain ⟨x3_0, hx3_0, h⟩ := bind_ok_inv _ _ _ h
        rw [hx3_0]; simp only [bind_ok]
        obtain ⟨x3_1, hx3_1, h⟩ := bind_ok_inv _ _ _ h
        rw [hx3_1]; simp only [bind_ok]
        obtain ⟨x3_2, hx3_2, h⟩ := bind_ok_inv _ _ _ h
        rw [hx3_2]; simp only [bind_ok]
        obtain ⟨x3_3, hx3_3, h⟩ := bind_ok_inv _ _ _ h
        rw [hx3_3]; simp only [bind_ok]
        obtain ⟨o3, ho3, h⟩ := bind_ok_inv _ _ _ h
        rw [ho3]; simp only [bind_ok]
        cases o3 with
        | none => simp at h
        | some v3 =>
          obtain ⟨x4_0, hx4_0, h⟩ := bind_ok_inv _ _ _ h
          rw [hx4_0]; simp only [bind_ok]
          obtain ⟨x4_1, hx4_1, h⟩ := bind_ok_inv _ _ _ h
          rw [hx4_1]; simp only [bind_ok]
          obtain ⟨x4_2, hx4_2, h⟩ := bind_ok_inv _ _ _ h
          rw [hx4_2]; simp only [bind_ok]
          obtain ⟨x4_3, hx4_3, h⟩ := bind_ok_inv _ _ _ h
          rw [hx4_3]; simp only [bind_ok]
          obtain ⟨o4, ho4, h⟩ := bind_ok_inv _ _ _ h
          rw [ho4]; simp only [bind_ok]
          cases o4 with
          | none => simp at h
          | some v4 =>
            obtain ⟨x5_0, hx5_0, h⟩ := bind_ok_inv _ _ _ h
            rw [hx5_0]; simp only [bind_ok]
            obtain ⟨x5_1, hx5_1, h⟩ := bind_ok_inv _ _ _ h
            rw [hx5_1]; simp only [bind_ok]
            obtain ⟨x5_2, hx5_2, h⟩ := bind_ok_inv _ _ _ h
            rw [hx5_2]; simp only [bind_ok]
            obtain ⟨x5_3, hx5_3, h⟩ := bind_ok_inv _ _ _ h
            rw [hx5_3]; simp only [bind_ok]
            obtain ⟨o5, ho5, h⟩ := bind_ok_inv _ _ _ h
            rw [ho5]; simp only [bind_ok]
            cases o5 with
            | none => simp at h
            | some v5 =>
              obtain ⟨x6_0, hx6_0, h⟩ := bind_ok_inv _ _ _ h
              rw [hx6_0]; simp only [bind_ok]
              obtain ⟨x6_1, hx6_1, h⟩ := bind_ok_inv _ _ _ h
              rw [hx6_1]; simp only [bind_ok]
              obtain ⟨x6_2, hx6_2, h⟩ := bind_ok_inv _ _ _ h
              rw [hx6_2]; simp only [bind_ok]
              obtain ⟨x6_3, hx6_3, h⟩ := bind_ok_inv _ _ _ h
              rw [hx6_3]; simp only [bind_ok]
              obtain ⟨o6, ho6, h⟩ := bind_ok_inv _ _ _ h
              rw [ho6]; simp only [bind_ok]
              cases o6 with
              | none => simp at h
              | some v6 =>
                obtain ⟨x7_0, hx7_0, h⟩ := bind_ok_inv _ _ _ h
                rw [hx7_0]; simp only [bind_ok]
                obtain ⟨x7_1, hx7_1, h⟩ := bind_ok_inv _ _ _ h
                rw [hx7_1]; simp only [bind_ok]
                obtain ⟨x7_2, hx7_2, h⟩ := bind_ok_inv _ _ _ h
                rw [hx7_2]; simp only [bind_ok]
                obtain ⟨x7_3, hx7_3, h⟩ := bind_ok_inv _ _ _ h
                rw [hx7_3]; simp only [bind_ok]
                obtain ⟨o7, ho7, h⟩ := bind_ok_inv _ _ _ h
                rw [ho7]; simp only [bind_ok]
                cases o7 with
                | none => simp at h
                | some v7 =>
                  simpa using h


/-! ## Node facts for the frontier loops -/

def nodeAt (tree : Slice U8) (i : Usize) (d : Array U32 8#usize) : Prop :=
  ∃ (s : Slice U8) (a : Array U8 32#usize),
    core.slice.index.Slice.index (core.slice.index.SliceIndexRangeUsizeSlice U8) tree
      { start := Usize.wrapping_add 48#usize (Usize.wrapping_mul 32#usize i),
        «end» := Usize.wrapping_add (Usize.wrapping_add 48#usize (Usize.wrapping_mul 32#usize i)) 32#usize } = .ok s ∧
    core.array.TryFromSharedArraySlice.try_from 32#usize s = .ok (.Ok a) ∧
    AspisX2.aspis_statement.atomic_statement.decode_digest_canonical a = .ok (.Ok d)

theorem usize_size_gt_96 : 96 < UScalar.size UScalarTy.Usize := by
  rw [UScalar.size_def]
  change 96 < 2 ^ System.Platform.numBits
  rcases System.Platform.numBits_eq with h | h <;> rw [h] <;> decide

theorem wrapping_add_one_val (k : Usize) (hk : k.val < 20) :
    (Usize.wrapping_add k 1#usize).val = k.val + 1 := by
  have hw := usize_size_gt_96
  rw [Usize.wrapping_add_val_eq]
  simp only [show (1#usize).val = 1 from by scalar_tac]
  exact Nat.mod_eq_of_lt (by omega)

theorem depth_x2 : AspisX2.aspis_statement.pool_v1.pair_tree_profile.POOL_V1_PAIR_TREE_DEPTH = 20#usize := by
  unfold AspisX2.aspis_statement.pool_v1.pair_tree_profile.POOL_V1_PAIR_TREE_DEPTH; rfl

theorem l2_loop :
    ∀ (n : Nat) (lvl : Usize) (tree : Slice U8) (nli : U64)
      (f : Array (Array U32 8#usize) 20#usize) (fail : U8) (f' : Array (Array U32 8#usize) 20#usize),
      20 - lvl.val = n → lvl.val ≤ 20 →
      AspisX2.pair_forest.decode_lane_bytes_from_program_invariant_v1_loop tree nli f fail lvl = .ok (f', 0#u8) →
      fail = 0#u8 ∧
      (∀ i : Usize, lvl.val ≤ i.val → i.val < 20 → ∃ d, nodeAt tree i d ∧ f'.val[i.val]? = some d) ∧
      (∀ i : Nat, i < lvl.val → f'.val[i]? = f.val[i]?) := by
  intro n
  induction n with
  | zero =>
    intro lvl tree nli f fail f' hn hl h
    have h20 : lvl.val = 20 := by omega
    unfold AspisX2.pair_forest.decode_lane_bytes_from_program_invariant_v1_loop at h
    rw [loop.eq_1] at h
    unfold AspisX2.pair_forest.decode_lane_bytes_from_program_invariant_v1_loop.body at h
    rw [depth_x2] at h
    have hnot : ¬ lvl < 20#usize := by
      rw [UScalar.lt_equiv]; simp [h20]
    by_cases hf : fail = 0#u8
    · simp only [hf, ite_true, hnot, ite_false, bind_ok, ↓reduceIte] at h
      have := Result.ok_injective h
      simp only [Prod.mk.injEq] at this
      obtain ⟨rfl, _⟩ := this
      refine ⟨hf, ?_, fun i _ => rfl⟩
      intro i h1 h2; omega
    · simp only [hf, ite_false, bind_ok] at h
      have := Result.ok_injective h
      simp only [Prod.mk.injEq] at this
      exact absurd this.2 (by simpa using hf)
  | succ n ih =>
    intro lvl tree nli f fail f' hn hl h
    have hlt : lvl.val < 20 := by omega
    have hlt' : lvl < 20#usize := by rw [UScalar.lt_equiv]; simpa using hlt
    unfold AspisX2.pair_forest.decode_lane_bytes_from_program_invariant_v1_loop at h
    rw [loop.eq_1] at h
    obtain ⟨r, hbody, h⟩ := bind_ok_inv _ _ _ h
    unfold AspisX2.pair_forest.decode_lane_bytes_from_program_invariant_v1_loop.body at hbody
    rw [depth_x2] at hbody
    by_cases hf : fail = 0#u8
    · simp only [hf, ↓reduceIte, hlt', lift, bind_ok, bind_assoc] at hbody
      obtain ⟨s, hs, hbody⟩ := bind_ok_inv _ _ _ hbody
      obtain ⟨r0, hr0, hbody⟩ := bind_ok_inv _ _ _ hbody
      obtain ⟨a, ha, hbody⟩ := bind_ok_inv _ _ _ hbody
      obtain ⟨r1, hr1, hbody⟩ := bind_ok_inv _ _ _ hbody
      have hr0ok : r0 = .Ok a := by
        cases r0 with
        | Ok x =>
          simp only [core.result.Result.unwrap, Result.ok.injEq, core.result.Result.Ok.injEq] at ha
          rw [ha]
        | Err e => simp [core.result.Result.unwrap] at ha
      subst hr0ok
      cases r1 with
      | Ok node =>
        simp only [bind_ok] at hbody
        obtain ⟨⟨f1, fail1⟩, hp, hbody⟩ := bind_ok_inv _ _ _ hbody
        obtain ⟨a1, ha1, hp⟩ := bind_ok_inv _ _ _ hp
        obtain ⟨i5, hi5, hp⟩ := bind_ok_inv _ _ _ hp
        have hp2 := Result.ok_injective hp
        simp only [Prod.mk.injEq] at hp2
        obtain ⟨rfl, rfl⟩ := hp2
        have hr := Result.ok_injective hbody
        subst hr
        simp only [lift, bind_ok, Aeneas.Std.uncurry] at h
        have hw := wrapping_add_one_val lvl hlt
        obtain ⟨hi5z, hnodes, hprev⟩ := ih (Usize.wrapping_add lvl 1#usize) tree nli a1 i5 f' (by omega) (by omega) h
        have hnd : nodeAt tree lvl node := ⟨s, a, hs, hr0, hr1⟩
        have hupd0 : Array.update f lvl node = .ok (Aeneas.Std.Array.set f lvl node) := by
          simp [Array.update, hlt]; rfl
        have hupd : a1 = Aeneas.Std.Array.set f lvl node :=
          Result.ok_injective (ha1.symm.trans hupd0)
        refine ⟨hf, ?_, ?_⟩
        · intro i hi1 hi2
          by_cases hie : i.val = lvl.val
          · have hfi : f'.val[i.val]? = a1.val[i.val]? := hprev i.val (by omega)
            refine ⟨node, ?_, ?_⟩
            · have : i = lvl := UScalar.eq_of_val_eq hie
              rw [this]; exact hnd
            · rw [hfi, hupd, Aeneas.Std.Array.set_val_eq, hie]
              simp [List.getElem?_set, show lvl.val < f.val.length from by have := f.property; scalar_tac, hlt]
          · exact hnodes i (by omega) hi2
        · intro i hi
          have hfi : f'.val[i]? = a1.val[i]? := hprev i (by omega)
          rw [hfi, hupd, Aeneas.Std.Array.set_val_eq]
          rw [List.getElem?_set_ne (by omega)]
      | Err e =>
        simp only [bind_ok] at hbody
        have hr := Result.ok_injective hbody
        subst hr
        simp only [lift, bind_ok, Aeneas.Std.uncurry] at h
        have hw := wrapping_add_one_val lvl hlt
        obtain ⟨hz, _, _⟩ := ih (Usize.wrapping_add lvl 1#usize) tree nli f 1#u8 f' (by omega) (by omega) h
        exact absurd hz (by decide)
    · simp only [hf, ↓reduceIte, bind_ok] at hbody
      have hr := Result.ok_injective hbody
      subst hr
      simp only [] at h
      have := Result.ok_injective h
      simp only [Prod.mk.injEq] at this
      exact absurd this.2 hf


/-! ## Verifier side: `lane_frontier_node` and the loop -/

theorem l1_node_ok (tree : Slice U8) (lvl : Usize) (nli : U64) (node : Array U32 8#usize)
    (h : AspisX1.r1_pool_adapter.lane_frontier_node tree lvl nli = .ok (.Ok node)) :
    nodeAt tree lvl node := by
  unfold AspisX1.r1_pool_adapter.lane_frontier_node at h
  simp only [lift, bind_ok] at h
  obtain ⟨s, hs, h⟩ := bind_ok_inv _ _ _ h
  obtain ⟨r, hr, h⟩ := bind_ok_inv _ _ _ h
  cases r with
  | Err e =>
    simp [core.result.Result.map_err, core.result.Result.Insts.CoreOpsTry.branch,
      core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
      AspisX1.r1_pool_adapter.lane_frontier_node.closure.Insts.CoreOpsFunctionFnOnceTupleTryFromSliceErrorProgramError.call_once] at h
  | Ok a =>
    simp only [core.result.Result.map_err, bind_ok, core.result.Result.Insts.CoreOpsTry.branch] at h
    obtain ⟨r2, hr2, h⟩ := bind_ok_inv _ _ _ h
    cases r2 with
    | Err e =>
      simp [core.result.Result.map_err, core.result.Result.Insts.CoreOpsTry.branch,
        core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
        AspisX1.r1_pool_adapter.lane_frontier_node.closure_1.Insts.CoreOpsFunctionFnOnceTupleAtomicStatementErrorProgramError.call_once] at h
    | Ok node' =>
      simp only [core.result.Result.map_err, bind_ok, core.result.Result.Insts.CoreOpsTry.branch] at h
      have hn : node' = node := by
        split at h
        · obtain ⟨a', _, h⟩ := bind_ok_inv _ _ _ h
          obtain ⟨b, _, h⟩ := bind_ok_inv _ _ _ h
          split at h
          · simp at h
          · have := core.result.Result.Ok.inj (Result.ok_injective h)
            exact this
        · have := core.result.Result.Ok.inj (Result.ok_injective h)
          exact this
      subst hn
      exact ⟨s, a, hs, hr, digest_dec_ok a node' hr2⟩


theorem depth_x1 : AspisX1.aspis_statement.pool_v1.pair_tree_profile.POOL_V1_PAIR_TREE_DEPTH = 20#usize := by
  unfold AspisX1.aspis_statement.pool_v1.pair_tree_profile.POOL_V1_PAIR_TREE_DEPTH; rfl

theorem array_update_ok (f : Array (Array U32 8#usize) 20#usize) (lvl : Usize) (hlt : lvl.val < 20)
    (node : Array U32 8#usize) :
    Array.update f lvl node = .ok (Aeneas.Std.Array.set f lvl node) := by
  simp [Array.update, hlt]; rfl

theorem l1_loop :
    ∀ (n : Nat) (lvl : Usize) (tree : Slice U8) (nli : U64)
      (f : Array (Array U32 8#usize) 20#usize) (okf : Bool) (f' : Array (Array U32 8#usize) 20#usize),
      20 - lvl.val = n → lvl.val ≤ 20 →
      AspisX1.r1_pool_adapter.lane_frontier_loop tree nli f okf lvl = .ok (f', true) →
      okf = true ∧
      (∀ i : Usize, lvl.val ≤ i.val → i.val < 20 → ∃ d, nodeAt tree i d ∧ f'.val[i.val]? = some d) ∧
      (∀ i : Nat, i < lvl.val → f'.val[i]? = f.val[i]?) := by
  intro n
  induction n with
  | zero =>
    intro lvl tree nli f okf f' hn hl h
    have h20 : lvl.val = 20 := by omega
    unfold AspisX1.r1_pool_adapter.lane_frontier_loop at h
    rw [loop.eq_1] at h
    obtain ⟨r, hbody, h⟩ := bind_ok_inv _ _ _ h
    unfold AspisX1.r1_pool_adapter.lane_frontier_loop.body at hbody
    rw [depth_x1] at hbody
    have hnot : ¬ lvl < 20#usize := by
      rw [UScalar.lt_equiv]; simp [h20]
    simp only [hnot, ↓reduceIte] at hbody
    have hr := Result.ok_injective hbody
    subst hr
    simp only [] at h
    have := Result.ok_injective h
    simp only [Prod.mk.injEq] at this
    obtain ⟨rfl, hb⟩ := this
    refine ⟨hb, ?_, fun i _ => rfl⟩
    intro i h1 h2; omega
  | succ n ih =>
    intro lvl tree nli f okf f' hn hl h
    have hlt : lvl.val < 20 := by omega
    have hlt' : lvl < 20#usize := by rw [UScalar.lt_equiv]; simpa using hlt
    unfold AspisX1.r1_pool_adapter.lane_frontier_loop at h
    rw [loop.eq_1] at h
    obtain ⟨r, hbody, h⟩ := bind_ok_inv _ _ _ h
    unfold AspisX1.r1_pool_adapter.lane_frontier_loop.body at hbody
    rw [depth_x1] at hbody
    simp only [hlt', ↓reduceIte, lift, bind_ok, bind_assoc] at hbody
    obtain ⟨r1, hr1, hbody⟩ := bind_ok_inv _ _ _ hbody
    have hw := wrapping_add_one_val lvl hlt
    cases r1 with
    | Ok node =>
      simp only [bind_ok] at hbody
      obtain ⟨⟨f1, ok1⟩, hp, hbody⟩ := bind_ok_inv _ _ _ hbody
      obtain ⟨a1, ha1, hp⟩ := bind_ok_inv _ _ _ hp
      have hp2 := Result.ok_injective hp
      simp only [Prod.mk.injEq] at hp2
      obtain ⟨rfl, rfl⟩ := hp2
      have hr := Result.ok_injective hbody
      subst hr
      simp only [lift, bind_ok, Aeneas.Std.uncurry] at h
      obtain ⟨hz, hnodes, hprev⟩ := ih (Usize.wrapping_add lvl 1#usize) tree nli a1 okf f' (by omega) (by omega) h
      have hnd : nodeAt tree lvl node := l1_node_ok tree lvl nli node hr1
      have hupd : a1 = Aeneas.Std.Array.set f lvl node :=
        Result.ok_injective (ha1.symm.trans (array_update_ok f lvl hlt node))
      refine ⟨hz, ?_, ?_⟩
      · intro i hi1 hi2
        by_cases hie : i.val = lvl.val
        · have hfi : f'.val[i.val]? = a1.val[i.val]? := hprev i.val (by omega)
          refine ⟨node, ?_, ?_⟩
          · have : i = lvl := UScalar.eq_of_val_eq hie
            rw [this]; exact hnd
          · rw [hfi, hupd, Aeneas.Std.Array.set_val_eq, hie]
            simp [List.getElem?_set, show lvl.val < f.val.length from by have := f.property; scalar_tac, hlt]
        · exact hnodes i (by omega) hi2
      · intro i hi
        have hfi : f'.val[i]? = a1.val[i]? := hprev i (by omega)
        rw [hfi, hupd, Aeneas.Std.Array.set_val_eq]
        rw [List.getElem?_set_ne (by omega)]
    | Err e =>
      simp only [bind_ok] at hbody
      have hr := Result.ok_injective hbody
      subst hr
      simp only [lift, bind_ok, Aeneas.Std.uncurry] at h
      obtain ⟨hz, _, _⟩ := ih (Usize.wrapping_add lvl 1#usize) tree nli f false f' (by omega) (by omega) h
      exact absurd hz (by decide)


/-! ## Tree facts -/

def TreeFacts (tree : Slice U8) (nli : U64) (root : Array U32 8#usize)
    (fr : Array (Array U32 8#usize) 20#usize) : Prop :=
  (∃ (s : Slice U8) (a : Array U8 8#usize),
     core.slice.index.Slice.index (core.slice.index.SliceIndexRangeUsizeSlice U8) tree
       { start := 8#usize, «end» := 16#usize } = .ok s ∧
     core.array.TryFromArrayCopySlice.try_from 8#usize core.marker.CopyU8 s = .ok (.Ok a) ∧
     nli = core.num.U64.from_le_bytes a) ∧
  (∃ (s : Slice U8) (a : Array U8 32#usize),
     core.slice.index.Slice.index (core.slice.index.SliceIndexRangeUsizeSlice U8) tree
       { start := 16#usize, «end» := 48#usize } = .ok s ∧
     core.array.TryFromSharedArraySlice.try_from 32#usize s = .ok (.Ok a) ∧
     AspisX2.aspis_statement.atomic_statement.decode_digest_canonical a = .ok (.Ok root)) ∧
  (∀ i : Usize, i.val < 20 → ∃ d, nodeAt tree i d ∧ fr.val[i.val]? = some d)

theorem treeFacts_unique {tree : Slice U8} {n1 n2 : U64} {r1 r2 : Array U32 8#usize}
    {f1 f2 : Array (Array U32 8#usize) 20#usize}
    (h1 : TreeFacts tree n1 r1 f1) (h2 : TreeFacts tree n2 r2 f2) :
    n1 = n2 ∧ r1 = r2 ∧ f1 = f2 := by
  obtain ⟨⟨s1, a1, hs1, ha1, hn1⟩, ⟨t1, b1, ht1, hb1, hr1⟩, hf1⟩ := h1
  obtain ⟨⟨s2, a2, hs2, ha2, hn2⟩, ⟨t2, b2, ht2, hb2, hr2⟩, hf2⟩ := h2
  have e1 : s1 = s2 := Result.ok_injective (hs1.symm.trans hs2)
  subst e1
  have e2 : a1 = a2 := core.result.Result.Ok.inj (Result.ok_injective (ha1.symm.trans ha2))
  subst e2
  have e3 : t1 = t2 := Result.ok_injective (ht1.symm.trans ht2)
  subst e3
  have e4 : b1 = b2 := core.result.Result.Ok.inj (Result.ok_injective (hb1.symm.trans hb2))
  subst e4
  refine ⟨by rw [hn1, hn2], core.result.Result.Ok.inj (Result.ok_injective (hr1.symm.trans hr2)), ?_⟩
  apply Aeneas.Std.Array.ext
  apply List.ext_getElem?
  intro k
  by_cases hk : k < 20
  · have hv : (Usize.ofNatCore k (by scalar_tac)).val = k := by simp
    obtain ⟨d1, ⟨u1, c1, hu1, hc1, hd1⟩, hk1⟩ := hf1 (Usize.ofNatCore k (by scalar_tac)) (by rw [hv]; exact hk)
    obtain ⟨d2, ⟨u2, c2, hu2, hc2, hd2⟩, hk2⟩ := hf2 (Usize.ofNatCore k (by scalar_tac)) (by rw [hv]; exact hk)
    have g1 : u1 = u2 := Result.ok_injective (hu1.symm.trans hu2)
    subst g1
    have g2 : c1 = c2 := core.result.Result.Ok.inj (Result.ok_injective (hc1.symm.trans hc2))
    subst g2
    have g3 : d1 = d2 := core.result.Result.Ok.inj (Result.ok_injective (hd1.symm.trans hd2))
    subst g3
    rw [hv] at hk1 hk2
    rw [hk1, hk2]
  · have l1 := f1.property
    have l2 := f2.property
    rw [List.getElem?_eq_none (by scalar_tac), List.getElem?_eq_none (by scalar_tac)]

/-- `lane_frontier` success gives node facts for all 20 levels. -/
theorem lane_frontier_facts (tree : Slice U8) (nli : U64) (f' : Array (Array U32 8#usize) 20#usize)
    (h : AspisX1.r1_pool_adapter.lane_frontier tree nli = .ok (.Ok f')) :
    ∀ i : Usize, i.val < 20 → ∃ d, nodeAt tree i d ∧ f'.val[i.val]? = some d := by
  unfold AspisX1.r1_pool_adapter.lane_frontier at h
  obtain ⟨⟨f1, okf⟩, hl, h⟩ := bind_ok_inv _ _ _ h
  cases okf with
  | false => simp at h
  | true =>
    have := core.result.Result.Ok.inj (Result.ok_injective h)
    subst this
    obtain ⟨_, hn, _⟩ := l1_loop 20 0#usize tree nli _ true f1 (by simp) (by simp) hl
    intro i hi
    exact hn i (by simp) hi


/-! ## Generic `?`-operator plumbing -/

theorem ite_ok_err_inv {c : Prop} [Decidable c] {α : Type} (e : α) (B : Result α) (y : α)
    (hne : e ≠ y) (h : (if c then Result.ok e else B) = Result.ok y) : ¬ c ∧ B = Result.ok y := by
  by_cases hc : c
  · rw [if_pos hc] at h
    exact absurd (Result.ok_injective h) hne
  · rw [if_neg hc] at h
    exact ⟨hc, h⟩

set_option hygiene false in
macro "iferr" : tactic => `(tactic| (obtain ⟨_, h⟩ := ite_ok_err_inv _ _ _ (by intro hh; cases hh) h))

theorem break_absurd {T E F : Type} (convertFromInst : core.convert.From F E)
    (res : core.result.Result Never E) (lane : T)
    (h : core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual
      T convertFromInst res = .ok (.Ok lane)) : False := by
  cases res with
  | Ok x => cases x
  | Err e =>
    unfold core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual at h
    obtain ⟨v, _, h⟩ := bind_ok_inv _ _ _ h
    simp at h

theorem branch_cont {T E : Type} (x : core.result.Result T E) (v : T)
    (cf : core.ops.control_flow.ControlFlow (core.result.Result Never E) T)
    (h : core.result.Result.Insts.CoreOpsTry.branch x = .ok cf)
    (hc : cf = core.ops.control_flow.ControlFlow.Continue v) : x = .Ok v := by
  subst hc
  cases x with
  | Ok a =>
    simp only [core.result.Result.Insts.CoreOpsTry.branch, Result.ok.injEq,
      core.ops.control_flow.ControlFlow.Continue.injEq] at h
    rw [h]
  | Err e => simp [core.result.Result.Insts.CoreOpsTry.branch] at h

theorem map_branch {T E F O : Type} (inst : core.ops.function.FnOnce O E F) (x : core.result.Result T E)
    (f : O) (r1 : core.result.Result T F)
    (cf : core.ops.control_flow.ControlFlow (core.result.Result Never F) T) (v : T)
    (h1 : core.result.Result.map_err inst x f = .ok r1)
    (h2 : core.result.Result.Insts.CoreOpsTry.branch r1 = .ok cf)
    (hv : cf = core.ops.control_flow.ControlFlow.Continue v) : x = .Ok v := by
  cases x with
  | Ok a =>
    simp only [core.result.Result.map_err_ok, Result.ok.injEq] at h1
    subst h1
    have := branch_cont _ _ _ h2 hv
    rw [core.result.Result.Ok.injEq] at this
    rw [this]
  | Err e =>
    simp only [core.result.Result.map_err] at h1
    obtain ⟨m, _, h1⟩ := bind_ok_inv _ _ _ h1
    have := Result.ok_injective h1
    subst this
    subst hv
    simp [core.result.Result.Insts.CoreOpsTry.branch] at h2


/-! ## Verifier lane decoder: success gives tree facts -/

theorem d1_lane_facts (bytes : Slice U8)
    (lane : AspisX1.aspis_statement.pool_v1.pair_forest_accounts.PoolV1PairForestLaneStateV1)
    (h : AspisX1.r1_pool_adapter.decode_lane_from_pool_release bytes = .ok (.Ok lane)) :
    ∃ tree, core.slice.index.Slice.index (core.slice.index.SliceIndexRangeFromUsizeSlice U8) bytes
        { start := 80#usize } = .ok tree ∧
      TreeFacts tree lane.tree.next_leaf_index lane.tree.root lane.tree.frontier := by
  unfold AspisX1.r1_pool_adapter.decode_lane_from_pool_release at h
  obtain ⟨i1, _, h⟩ := bind_ok_inv _ _ _ h
  iferr
  obtain ⟨s, _, h⟩ := bind_ok_inv _ _ _ h
  obtain ⟨s1, _, h⟩ := bind_ok_inv _ _ _ h
  obtain ⟨b, _, h⟩ := bind_ok_inv _ _ _ h
  iferr
  obtain ⟨i2, _, h⟩ := bind_ok_inv _ _ _ h
  iferr
  obtain ⟨i3, _, h⟩ := bind_ok_inv _ _ _ h
  obtain ⟨i4, _, h⟩ := bind_ok_inv _ _ _ h
  iferr
  obtain ⟨i5, _, h⟩ := bind_ok_inv _ _ _ h
  obtain ⟨i6, _, h⟩ := bind_ok_inv _ _ _ h
  iferr
  obtain ⟨i7, _, h⟩ := bind_ok_inv _ _ _ h
  obtain ⟨i8, _, h⟩ := bind_ok_inv _ _ _ h
  iferr
  obtain ⟨s2, _, h⟩ := bind_ok_inv _ _ _ h
  obtain ⟨a, _, h⟩ := bind_ok_inv _ _ _ h
  obtain ⟨s3, _, h⟩ := bind_ok_inv _ _ _ h
  obtain ⟨b1, _, h⟩ := bind_ok_inv _ _ _ h
  iferr
  obtain ⟨s4, _, h⟩ := bind_ok_inv _ _ _ h
  obtain ⟨s5, _, h⟩ := bind_ok_inv _ _ _ h
  obtain ⟨b2, _, h⟩ := bind_ok_inv _ _ _ h
  iferr
  obtain ⟨s6, _, h⟩ := bind_ok_inv _ _ _ h
  obtain ⟨r, _, h⟩ := bind_ok_inv _ _ _ h
  obtain ⟨r1, _, h⟩ := bind_ok_inv _ _ _ h
  obtain ⟨cf, _, h⟩ := bind_ok_inv _ _ _ h
  cases cf with
  | Break res => exact (break_absurd _ res _ h).elim
  | Continue val =>
  obtain ⟨b3, _, h⟩ := bind_ok_inv _ _ _ h
  iferr
  obtain ⟨tree, htree, h⟩ := bind_ok_inv _ _ _ h
  obtain ⟨s7, _, h⟩ := bind_ok_inv _ _ _ h
  obtain ⟨s8, _, h⟩ := bind_ok_inv _ _ _ h
  obtain ⟨b4, _, h⟩ := bind_ok_inv _ _ _ h
  iferr
  obtain ⟨i9, _, h⟩ := bind_ok_inv _ _ _ h
  iferr
  obtain ⟨i10, _, h⟩ := bind_ok_inv _ _ _ h
  obtain ⟨i11, _, h⟩ := bind_ok_inv _ _ _ h
  iferr
  obtain ⟨i12, _, h⟩ := bind_ok_inv _ _ _ h
  iferr
  obtain ⟨i13, _, h⟩ := bind_ok_inv _ _ _ h
  iferr
  obtain ⟨s9, hs9, h⟩ := bind_ok_inv _ _ _ h
  obtain ⟨r2, hr2, h⟩ := bind_ok_inv _ _ _ h
  obtain ⟨r3, hr3, h⟩ := bind_ok_inv _ _ _ h
  obtain ⟨cf1, hcf1, h⟩ := bind_ok_inv _ _ _ h
  cases cf1 with
  | Break res => exact (break_absurd _ res _ h).elim
  | Continue val1 =>
  have hr2' := map_branch _ r2 _ r3 _ val1 hr3 hcf1 rfl
  obtain ⟨nli, hnli, h⟩ := bind_ok_inv _ _ _ h
  obtain ⟨i14, _, h⟩ := bind_ok_inv _ _ _ h
  iferr
  obtain ⟨s10, hs10, h⟩ := bind_ok_inv _ _ _ h
  obtain ⟨r4, hr4, h⟩ := bind_ok_inv _ _ _ h
  obtain ⟨r5, hr5, h⟩ := bind_ok_inv _ _ _ h
  obtain ⟨cf2, hcf2, h⟩ := bind_ok_inv _ _ _ h
  cases cf2 with
  | Break res => exact (break_absurd _ res _ h).elim
  | Continue val2 =>
  have hr4' := map_branch _ r4 _ r5 _ val2 hr5 hcf2 rfl
  obtain ⟨r6, hr6, h⟩ := bind_ok_inv _ _ _ h
  obtain ⟨r7, hr7, h⟩ := bind_ok_inv _ _ _ h
  obtain ⟨cf3, hcf3, h⟩ := bind_ok_inv _ _ _ h
  cases cf3 with
  | Break res => exact (break_absurd _ res _ h).elim
  | Continue val3 =>
  have hr6' := map_branch _ r6 _ r7 _ val3 hr7 hcf3 rfl
  obtain ⟨r8, hr8, h⟩ := bind_ok_inv _ _ _ h
  obtain ⟨cf4, hcf4, h⟩ := bind_ok_inv _ _ _ h
  cases cf4 with
  | Break res => exact (break_absurd _ res _ h).elim
  | Continue val4 =>
  have hr8' := branch_cont _ _ _ hcf4 rfl
  have hfr := lane_frontier_facts tree nli val4 (by rw [← hr8']; exact hr8)
  have hmain : TreeFacts tree nli val3 val4 := by
    refine ⟨⟨s9, val1, hs9, ?_, ?_⟩, ⟨s10, val2, hs10, ?_, ?_⟩, hfr⟩
    · rw [← hr2']; exact hr2
    · exact Result.ok_injective hnli |>.symm
    · rw [← hr4']; exact hr4
    · rw [hr6'] at hr6; exact digest_dec_ok _ _ hr6
  have hhdr : AspisX1.aspis_statement.pool_v1.pair_forest_accounts.POOL_V1_PAIR_FOREST_LANE_HEADER_BYTES = 80#usize := by
    unfold AspisX1.aspis_statement.pool_v1.pair_forest_accounts.POOL_V1_PAIR_FOREST_LANE_HEADER_BYTES; rfl
  rw [hhdr] at htree
  refine ⟨tree, htree, ?_⟩
  dsimp only at h
  by_cases hz : nli = 0#u64
  · rw [if_pos hz] at h
    obtain ⟨a3, _, h⟩ := bind_ok_inv _ _ _ h
    obtain ⟨b5, _, h⟩ := bind_ok_inv _ _ _ h
    iferr
    obtain ⟨i15, _, h⟩ := bind_ok_inv _ _ _ h
    have := core.result.Result.Ok.inj (Result.ok_injective h)
    subst this
    exact hmain
  · rw [if_neg hz] at h
    obtain ⟨i15, _, h⟩ := bind_ok_inv _ _ _ h
    have := core.result.Result.Ok.inj (Result.ok_injective h)
    subst this
    exact hmain


/-! ## Pool lane decoder (`decode_lane_bytes_from_program_invariant_v1`) -/

theorem l2_range :
    ∀ (n : Nat) (lvl : Usize) (tree : Slice U8) (nli : U64)
      (f : Array (Array U32 8#usize) 20#usize) (fail : U8) (f' : Array (Array U32 8#usize) 20#usize) (fl : U8),
      20 - lvl.val = n → lvl.val ≤ 20 → fail.val ≤ 2 →
      AspisX2.pair_forest.decode_lane_bytes_from_program_invariant_v1_loop tree nli f fail lvl = .ok (f', fl) →
      fl.val ≤ 2 := by
  intro n
  induction n with
  | zero =>
    intro lvl tree nli f fail f' fl hn hl hf h
    have h20 : lvl.val = 20 := by omega
    unfold AspisX2.pair_forest.decode_lane_bytes_from_program_invariant_v1_loop at h
    rw [loop.eq_1] at h
    obtain ⟨r, hbody, h⟩ := bind_ok_inv _ _ _ h
    unfold AspisX2.pair_forest.decode_lane_bytes_from_program_invariant_v1_loop.body at hbody
    rw [depth_x2] at hbody
    have hnot : ¬ lvl < 20#usize := by
      rw [UScalar.lt_equiv]; simp [h20]
    by_cases hf0 : fail = 0#u8
    · simp only [hf0, hnot, ↓reduceIte, bind_ok] at hbody
      have hr := Result.ok_injective hbody
      subst hr
      simp only [] at h
      have := Result.ok_injective h
      simp only [Prod.mk.injEq] at this
      obtain ⟨_, rfl⟩ := this
      simpa using hf
    · simp only [hf0, ↓reduceIte, bind_ok] at hbody
      have hr := Result.ok_injective hbody
      subst hr
      simp only [] at h
      have := Result.ok_injective h
      simp only [Prod.mk.injEq] at this
      obtain ⟨_, rfl⟩ := this
      exact hf
  | succ n ih =>
    intro lvl tree nli f fail f' fl hn hl hf h
    have hlt : lvl.val < 20 := by omega
    have hlt' : lvl < 20#usize := by rw [UScalar.lt_equiv]; simpa using hlt
    unfold AspisX2.pair_forest.decode_lane_bytes_from_program_invariant_v1_loop at h
    rw [loop.eq_1] at h
    obtain ⟨r, hbody, h⟩ := bind_ok_inv _ _ _ h
    unfold AspisX2.pair_forest.decode_lane_bytes_from_program_invariant_v1_loop.body at hbody
    rw [depth_x2] at hbody
    have hw := wrapping_add_one_val lvl hlt
    by_cases hf0 : fail = 0#u8
    · simp only [hf0, ↓reduceIte, hlt', lift, bind_ok, bind_assoc] at hbody
      obtain ⟨s, hs, hbody⟩ := bind_ok_inv _ _ _ hbody
      obtain ⟨r0, hr0, hbody⟩ := bind_ok_inv _ _ _ hbody
      obtain ⟨a, ha, hbody⟩ := bind_ok_inv _ _ _ hbody
      obtain ⟨r1, hr1, hbody⟩ := bind_ok_inv _ _ _ hbody
      cases r1 with
      | Ok node =>
        simp only [bind_ok] at hbody
        obtain ⟨⟨f1, fail1⟩, hp, hbody⟩ := bind_ok_inv _ _ _ hbody
        obtain ⟨a1, ha1, hp⟩ := bind_ok_inv _ _ _ hp
        obtain ⟨i5, hi5, hp⟩ := bind_ok_inv _ _ _ hp
        have hp2 := Result.ok_injective hp
        simp only [Prod.mk.injEq] at hp2
        obtain ⟨rfl, rfl⟩ := hp2
        have hr := Result.ok_injective hbody
        subst hr
        simp only [lift, bind_ok, Aeneas.Std.uncurry] at h
        have hi5le : i5.val ≤ 2 := by
          split at hi5
          · obtain ⟨a2, _, hi5⟩ := bind_ok_inv _ _ _ hi5
            obtain ⟨a3, _, hi5⟩ := bind_ok_inv _ _ _ hi5
            obtain ⟨b, _, hi5⟩ := bind_ok_inv _ _ _ hi5
            split at hi5
            · have := Result.ok_injective hi5; subst this; decide
            · have := Result.ok_injective hi5; subst this; decide
          · have := Result.ok_injective hi5; subst this; decide
        exact ih (Usize.wrapping_add lvl 1#usize) tree nli _ i5 f' fl (by omega) (by omega) hi5le h
      | Err e =>
        simp only [bind_ok] at hbody
        have hr := Result.ok_injective hbody
        subst hr
        simp only [lift, bind_ok, Aeneas.Std.uncurry] at h
        exact ih (Usize.wrapping_add lvl 1#usize) tree nli f 1#u8 f' fl (by omega) (by omega) (by decide) h
    · simp only [hf0, ↓reduceIte, bind_ok] at hbody
      have hr := Result.ok_injective hbody
      subst hr
      simp only [] at h
      have := Result.ok_injective h
      simp only [Prod.mk.injEq] at this
      obtain ⟨_, rfl⟩ := this
      exact hf


theorem ite_err_inv {c : Prop} [Decidable c] {α : Type} (M B : Result α) (y : α)
    (hM : ∀ r, M = Result.ok r → r ≠ y) (h : (if c then M else B) = Result.ok y) :
    ¬ c ∧ B = Result.ok y := by
  by_cases hc : c
  · rw [if_pos hc] at h
    exact absurd rfl (hM y h)
  · rw [if_neg hc] at h
    exact ⟨hc, h⟩

theorem ite_err_inv' {c : Prop} [Decidable c] {α : Type} (M B : Result α) (y : α)
    (hM : ∀ r, M = Result.ok r → r ≠ y) (h : (if c then B else M) = Result.ok y) :
    c ∧ B = Result.ok y := by
  by_cases hc : c
  · rw [if_pos hc] at h
    exact ⟨hc, h⟩
  · rw [if_neg hc] at h
    exact absurd rfl (hM y h)

set_option hygiene false in
macro "ifer" : tactic => `(tactic| (obtain ⟨hc, h⟩ := ite_err_inv _ _ _ (by intro r hr; first | (obtain ⟨pe, _, hr⟩ := bind_ok_inv _ _ _ hr; have hh := Result.ok_injective hr; subst hh; intro hh; cases hh) | (have hh := Result.ok_injective hr; subst hh; intro hh; cases hh) | (dsimp only at hr; split at hr <;> (have hh := Result.ok_injective hr; subst hh; intro hh; cases hh))) h))

set_option hygiene false in
macro "ifer'" : tactic => `(tactic| (obtain ⟨hc, h⟩ := ite_err_inv' _ _ _ (by intro r hr; first | (obtain ⟨pe, _, hr⟩ := bind_ok_inv _ _ _ hr; have hh := Result.ok_injective hr; subst hh; intro hh; cases hh) | (have hh := Result.ok_injective hr; subst hh; intro hh; cases hh)) h))

theorem d2_lane_facts (data : Slice U8) (master : solana_pubkey.Pubkey) (lane_id bump : U8)
    (lane : AspisX2.aspis_statement.pool_v1.pair_forest_accounts.PoolV1PairForestLaneStateV1)
    (h : AspisX2.pair_forest.decode_lane_bytes_from_program_invariant_v1 data master lane_id bump =
      .ok (.Ok lane)) :
    ∃ tree, core.slice.index.Slice.index (core.slice.index.SliceIndexRangeFromUsizeSlice U8) data
        { start := 80#usize } = .ok tree ∧
      TreeFacts tree lane.tree.next_leaf_index lane.tree.root lane.tree.frontier := by
  unfold AspisX2.pair_forest.decode_lane_bytes_from_program_invariant_v1 at h
  obtain ⟨i1, _, h⟩ := bind_ok_inv _ _ _ h
  ifer
  obtain ⟨s, _, h⟩ := bind_ok_inv _ _ _ h
  obtain ⟨s1, _, h⟩ := bind_ok_inv _ _ _ h
  obtain ⟨b, _, h⟩ := bind_ok_inv _ _ _ h
  ifer
  obtain ⟨i2, _, h⟩ := bind_ok_inv _ _ _ h
  ifer
  obtain ⟨i3, _, h⟩ := bind_ok_inv _ _ _ h
  obtain ⟨i4, _, h⟩ := bind_ok_inv _ _ _ h
  ifer
  obtain ⟨i5, _, h⟩ := bind_ok_inv _ _ _ h
  obtain ⟨i6, _, h⟩ := bind_ok_inv _ _ _ h
  ifer
  obtain ⟨i7, _, h⟩ := bind_ok_inv _ _ _ h
  obtain ⟨i8, _, h⟩ := bind_ok_inv _ _ _ h
  ifer
  obtain ⟨s2, _, h⟩ := bind_ok_inv _ _ _ h
  obtain ⟨a, _, h⟩ := bind_ok_inv _ _ _ h
  obtain ⟨s3, _, h⟩ := bind_ok_inv _ _ _ h
  obtain ⟨b1, _, h⟩ := bind_ok_inv _ _ _ h
  ifer
  obtain ⟨s4, _, h⟩ := bind_ok_inv _ _ _ h
  obtain ⟨b2, _, h⟩ := bind_ok_inv _ _ _ h
  ifer'
  obtain ⟨s5, _, h⟩ := bind_ok_inv _ _ _ h
  obtain ⟨r, _, h⟩ := bind_ok_inv _ _ _ h
  obtain ⟨em, _, h⟩ := bind_ok_inv _ _ _ h
  obtain ⟨b3, _, h⟩ := bind_ok_inv _ _ _ h
  ifer
  obtain ⟨a2, _, h⟩ := bind_ok_inv _ _ _ h
  obtain ⟨b4, _, h⟩ := bind_ok_inv _ _ _ h
  ifer
  ifer
  obtain ⟨i9, _, h⟩ := bind_ok_inv _ _ _ h
  ifer
  obtain ⟨tree, htree, h⟩ := bind_ok_inv _ _ _ h
  obtain ⟨s6, _, h⟩ := bind_ok_inv _ _ _ h
  obtain ⟨s7, _, h⟩ := bind_ok_inv _ _ _ h
  obtain ⟨b5, _, h⟩ := bind_ok_inv _ _ _ h
  ifer
  obtain ⟨i10, _, h⟩ := bind_ok_inv _ _ _ h
  ifer
  obtain ⟨i11, _, h⟩ := bind_ok_inv _ _ _ h
  obtain ⟨i12, _, h⟩ := bind_ok_inv _ _ _ h
  ifer
  obtain ⟨i13, _, h⟩ := bind_ok_inv _ _ _ h
  ifer
  obtain ⟨i14, _, h⟩ := bind_ok_inv _ _ _ h
  ifer
  obtain ⟨s8, hs8, h⟩ := bind_ok_inv _ _ _ h
  obtain ⟨r1, hr1, h⟩ := bind_ok_inv _ _ _ h
  obtain ⟨a3, ha3, h⟩ := bind_ok_inv _ _ _ h
  obtain ⟨nli, hnli, h⟩ := bind_ok_inv _ _ _ h
  obtain ⟨i15, _, h⟩ := bind_ok_inv _ _ _ h
  ifer
  obtain ⟨s9, hs9, h⟩ := bind_ok_inv _ _ _ h
  obtain ⟨r2, hr2, h⟩ := bind_ok_inv _ _ _ h
  obtain ⟨a4, ha4, h⟩ := bind_ok_inv _ _ _ h
  obtain ⟨r3, hr3, h⟩ := bind_ok_inv _ _ _ h
  have hr1ok : r1 = .Ok a3 := by
    cases r1 with
    | Ok x =>
      simp only [core.result.Result.unwrap, Result.ok.injEq, core.result.Result.Ok.injEq] at ha3
      rw [ha3]
    | Err e => simp [core.result.Result.unwrap] at ha3
  have hr2ok : r2 = .Ok a4 := by
    cases r2 with
    | Ok x =>
      simp only [core.result.Result.unwrap, Result.ok.injEq, core.result.Result.Ok.injEq] at ha4
      rw [ha4]
    | Err e => simp [core.result.Result.unwrap] at ha4
  subst hr1ok
  subst hr2ok
  cases r3 with
  | Err e =>
    obtain ⟨pe, _, h⟩ := bind_ok_inv _ _ _ h
    simp at h
  | Ok root =>
  dsimp only at h
  obtain ⟨⟨f1, fail⟩, hloop, h⟩ := bind_ok_inv _ _ _ h
  have hrange := l2_range 20 0#usize tree nli _ 0#u8 f1 fail (by simp) (by simp) (by decide) hloop
  ifer
  have hc1 := hc
  ifer
  have hc2 := hc
  have hfail : fail = 0#u8 := by
    apply UScalar.eq_of_val_eq
    have e1 : ¬ fail.val = 1 := fun hh => hc1 (UScalar.eq_of_val_eq hh)
    have e2 : ¬ fail.val = 2 := fun hh => hc2 (UScalar.eq_of_val_eq hh)
    have : (0#u8).val = 0 := by decide
    omega
  subst hfail
  obtain ⟨_, hnodes, _⟩ := l2_loop 20 0#usize tree nli _ 0#u8 f1 (by simp) (by simp) hloop
  have hhdr : AspisX2.aspis_statement.pool_v1.pair_forest_accounts.POOL_V1_PAIR_FOREST_LANE_HEADER_BYTES = 80#usize := by
    unfold AspisX2.aspis_statement.pool_v1.pair_forest_accounts.POOL_V1_PAIR_FOREST_LANE_HEADER_BYTES; rfl
  rw [hhdr] at htree
  have hmain : TreeFacts tree nli root f1 := by
    refine ⟨⟨s8, a3, hs8, ?_, ?_⟩, ⟨s9, a4, hs9, ?_, ?_⟩, ?_⟩
    · exact hr1
    · exact (Result.ok_injective hnli).symm
    · exact hr2
    · exact hr3
    · exact fun i hi => hnodes i (by simp) hi
  refine ⟨tree, htree, ?_⟩
  by_cases hz : nli = 0#u64
  · rw [if_pos hz] at h
    obtain ⟨a6, _, h⟩ := bind_ok_inv _ _ _ h
    obtain ⟨a7, _, h⟩ := bind_ok_inv _ _ _ h
    obtain ⟨b6, _, h⟩ := bind_ok_inv _ _ _ h
    ifer
    obtain ⟨i16, _, h⟩ := bind_ok_inv _ _ _ h
    have := core.result.Result.Ok.inj (Result.ok_injective h)
    subst this
    exact hmain
  · rw [if_neg hz] at h
    obtain ⟨i16, _, h⟩ := bind_ok_inv _ _ _ h
    have := core.result.Result.Ok.inj (Result.ok_injective h)
    subst this
    exact hmain


/-! ## Pool lane account decoder: the bytes it read -/

def PoolLaneReadAt (account : AspisX2.solana_account_info.AccountInfo)
    (lane : AspisX2.aspis_statement.pool_v1.pair_forest_accounts.PoolV1PairForestLaneStateV1)
    (data : Slice U8) : Prop :=
  ∃ p, AspisX2.solana_account_info.AccountInfo.try_borrow_data account = .ok p ∧
    ∃ g, p.1 = .Ok g ∧
    AspisX2.core.cell.Ref.Insts.CoreOpsDerefDeref.deref g = .ok data ∧
    ∃ tree, core.slice.index.Slice.index (core.slice.index.SliceIndexRangeFromUsizeSlice U8) data
        { start := 80#usize } = .ok tree ∧
      TreeFacts tree lane.tree.next_leaf_index lane.tree.root lane.tree.frontier

theorem d4_lane_account (program_id master : solana_pubkey.Pubkey) (lane_id : U8)
    (account : AspisX2.solana_account_info.AccountInfo) (writable : Bool)
    (lane : AspisX2.aspis_statement.pool_v1.pair_forest_accounts.PoolV1PairForestLaneStateV1)
    (h : AspisX2.pair_forest.decode_lane_account_from_program_invariant_v1 program_id master lane_id account
      writable = .ok (.Ok lane)) : ∃ data, PoolLaneReadAt account lane data := by
  unfold AspisX2.pair_forest.decode_lane_account_from_program_invariant_v1 at h
  obtain ⟨r, _, h⟩ := bind_ok_inv _ _ _ h
  obtain ⟨cf, hcf, h⟩ := bind_ok_inv _ _ _ h
  cases cf with
  | Break res => exact (break_absurd _ res _ h).elim
  | Continue _ =>
  obtain ⟨r1, _, h⟩ := bind_ok_inv _ _ _ h
  obtain ⟨cf1, hcf1, h⟩ := bind_ok_inv _ _ _ h
  cases cf1 with
  | Break res => exact (break_absurd _ res _ h).elim
  | Continue val =>
  try dsimp only at h
  cases val with
  | none =>
    obtain ⟨r2, _, h⟩ := bind_ok_inv _ _ _ h
    obtain ⟨cf2, hcf2, h⟩ := bind_ok_inv _ _ _ h
    cases cf2 with
    | Break res => exact (break_absurd _ res _ h).elim
    | Continue val1 =>
    obtain ⟨expected, bump⟩ := val1
    try dsimp only at h
    ifer
    obtain ⟨b, _, h⟩ := bind_ok_inv _ _ _ h
    ifer
    obtain ⟨⟨r3, rel⟩, hp, h⟩ := bind_ok_inv _ _ _ h
    cases r3 with
    | Err err => simp at h
    | Ok g =>
      try dsimp only at h
      obtain ⟨dat, hdat, h⟩ := bind_ok_inv _ _ _ h
      obtain ⟨tree, htree, hf⟩ := d2_lane_facts dat master lane_id bump lane h
      exact ⟨dat, _, hp, g, rfl, hdat, tree, htree, hf⟩
  | some bump =>
    obtain ⟨r2, _, h⟩ := bind_ok_inv _ _ _ h
    obtain ⟨cf2, hcf2, h⟩ := bind_ok_inv _ _ _ h
    cases cf2 with
    | Break res => exact (break_absurd _ res _ h).elim
    | Continue val1 =>
    try dsimp only at h
    by_cases hv : val1 = true
    · rw [if_pos hv] at h
      ifer
      obtain ⟨b, _, h⟩ := bind_ok_inv _ _ _ h
      ifer
      obtain ⟨⟨r3, rel⟩, hp, h⟩ := bind_ok_inv _ _ _ h
      cases r3 with
      | Err err => simp at h
      | Ok g =>
        try dsimp only at h
        obtain ⟨dat, hdat, h⟩ := bind_ok_inv _ _ _ h
        obtain ⟨tree, htree, hf⟩ := d2_lane_facts dat master lane_id bump lane h
        exact ⟨dat, _, hp, g, rfl, hdat, tree, htree, hf⟩
    · rw [if_neg hv] at h
      obtain ⟨r3, _, h⟩ := bind_ok_inv _ _ _ h
      obtain ⟨cf3, hcf3, h⟩ := bind_ok_inv _ _ _ h
      cases cf3 with
      | Break res => exact (break_absurd _ res _ h).elim
      | Continue val2 =>
      obtain ⟨expected, bump1⟩ := val2
      try dsimp only at h
      ifer
      obtain ⟨b, _, h⟩ := bind_ok_inv _ _ _ h
      ifer
      obtain ⟨⟨r4, rel⟩, hp, h⟩ := bind_ok_inv _ _ _ h
      cases r4 with
      | Err err => simp at h
      | Ok g =>
        try dsimp only at h
        obtain ⟨dat, hdat, h⟩ := bind_ok_inv _ _ _ h
        obtain ⟨tree, htree, hf⟩ := d2_lane_facts dat master lane_id bump1 lane h
        exact ⟨dat, _, hp, g, rfl, hdat, tree, htree, hf⟩


/-- **Lane decode equality (codec level).**  If the Pool's lane account decode read the bytes `data`
and the verifier's `decode_lane_from_pool_release` succeeds on the same bytes, the two lane trees
agree on index, root and frontier.  No contract hypothesis. -/
theorem pool_verifier_lane_tree_eq
    (account : AspisX2.solana_account_info.AccountInfo)
    (lane2 : AspisX2.aspis_statement.pool_v1.pair_forest_accounts.PoolV1PairForestLaneStateV1)
    (l1 : AspisX1.aspis_statement.pool_v1.pair_forest_accounts.PoolV1PairForestLaneStateV1)
    (data : Slice U8)
    (hP : PoolLaneReadAt account lane2 data)
    (hV : AspisX1.r1_pool_adapter.decode_lane_from_pool_release data = .ok (.Ok l1)) :
    lane2.tree.next_leaf_index = l1.tree.next_leaf_index ∧
    lane2.tree.root = l1.tree.root ∧ lane2.tree.frontier = l1.tree.frontier := by
  obtain ⟨_, _, _, _, _, tree2, ht2, hf2⟩ := hP
  obtain ⟨tree1, ht1, hf1⟩ := d1_lane_facts data l1 hV
  have : tree1 = tree2 := Result.ok_injective (ht1.symm.trans ht2)
  subst this
  exact treeFacts_unique hf2 hf1


/-! ## From `load_terminal_inputs_v1` to the lane account read -/

theorem box_to_invariant (program master : solana_pubkey.Pubkey) (lane_id : U8)
    (account : AspisX2.solana_account_info.AccountInfo)
    (lane : AspisX2.aspis_statement.pool_v1.pair_forest_accounts.PoolV1PairForestLaneStateV1)
    (h : AspisX2.pair_forest.decode_terminal_lane_box_v1 program master lane_id account = .ok (.Ok lane)) :
    ∃ data, PoolLaneReadAt account lane data := by
  unfold AspisX2.pair_forest.decode_terminal_lane_box_v1 at h
  obtain ⟨r, hr, h⟩ := bind_ok_inv _ _ _ h
  obtain ⟨cf, hcf, h⟩ := bind_ok_inv _ _ _ h
  cases cf with
  | Break res => exact (break_absurd _ res _ h).elim
  | Continue v =>
    have hv := core.result.Result.Ok.inj (Result.ok_injective h)
    subst hv
    have hr' := branch_cont _ _ _ hcf rfl
    rw [hr'] at hr
    exact d4_lane_account _ _ _ _ _ _ hr

theorem load_inputs_lane_read (program : solana_pubkey.Pubkey)
    (accounts : Slice AspisX2.solana_account_info.AccountInfo) (idata : Slice U8)
    (inputs : AspisX2.pair_forest.TerminalInputsV1)
    (h : AspisX2.pair_forest.load_terminal_inputs_v1 program accounts idata = .ok (.Ok inputs)) :
    ∃ ai2, Slice.index_usize accounts 2#usize = .ok ai2 ∧ ∃ data, PoolLaneReadAt ai2 inputs.lane data := by
  unfold AspisX2.pair_forest.load_terminal_inputs_v1 at h
  obtain ⟨r, _, h⟩ := bind_ok_inv _ _ _ h
  obtain ⟨cf, hcf, h⟩ := bind_ok_inv _ _ _ h
  cases cf with
  | Break res => exact (break_absurd _ res _ h).elim
  | Continue p =>
  obtain ⟨request_bytes, hints⟩ := p
  try dsimp only at h
  obtain ⟨r1, _, h⟩ := bind_ok_inv _ _ _ h
  obtain ⟨cf1, hcf1, h⟩ := bind_ok_inv _ _ _ h
  cases cf1 with
  | Break res => exact (break_absurd _ res _ h).elim
  | Continue val =>
  obtain ⟨b, _, h⟩ := bind_ok_inv _ _ _ h
  ifer
  obtain ⟨ai, _, h⟩ := bind_ok_inv _ _ _ h
  ifer
  obtain ⟨ai1, _, h⟩ := bind_ok_inv _ _ _ h
  ifer
  obtain ⟨ai2, hai2, h⟩ := bind_ok_inv _ _ _ h
  obtain ⟨r2, _, h⟩ := bind_ok_inv _ _ _ h
  obtain ⟨cf2, hcf2, h⟩ := bind_ok_inv _ _ _ h
  cases cf2 with
  | Break res => exact (break_absurd _ res _ h).elim
  | Continue val1 =>
  obtain ⟨r3, _, h⟩ := bind_ok_inv _ _ _ h
  obtain ⟨cf3, hcf3, h⟩ := bind_ok_inv _ _ _ h
  cases cf3 with
  | Break res => exact (break_absurd _ res _ h).elim
  | Continue val2 =>
  obtain ⟨nul, _, h⟩ := bind_ok_inv _ _ _ h
  obtain ⟨r4, _, h⟩ := bind_ok_inv _ _ _ h
  obtain ⟨r5, _, h⟩ := bind_ok_inv _ _ _ h
  obtain ⟨cf4, hcf4, h⟩ := bind_ok_inv _ _ _ h
  cases cf4 with
  | Break res => exact (break_absurd _ res _ h).elim
  | Continue val3 =>
  obtain ⟨r6, hr6, h⟩ := bind_ok_inv _ _ _ h
  obtain ⟨cf5, hcf5, h⟩ := bind_ok_inv _ _ _ h
  cases cf5 with
  | Break res => exact (break_absurd _ res _ h).elim
  | Continue val4 =>
  have hr6' := branch_cont _ _ _ hcf5 rfl
  rw [hr6'] at hr6
  obtain ⟨data, hdata⟩ := box_to_invariant _ _ _ _ _ hr6
  refine ⟨ai2, hai2, ?_⟩
  obtain ⟨r7, _, h⟩ := bind_ok_inv _ _ _ h
  obtain ⟨cf6, hcf6, h⟩ := bind_ok_inv _ _ _ h
  cases cf6 with
  | Break res => exact (break_absurd _ res _ h).elim
  | Continue _ =>
  cases hq : val.public with
  | PrivateTransfer q =>
    rw [hq] at h
    obtain ⟨⟨fee, _⟩, _, h⟩ := bind_ok_inv _ _ _ h
    obtain ⟨i2, _, h⟩ := bind_ok_inv _ _ _ h
    ifer
    by_cases hfz : (fee != 0#u32) = true
    · rw [if_pos hfz] at h
      have := core.result.Result.Ok.inj (Result.ok_injective h)
      subst this
      exact ⟨data, hdata⟩
    · rw [if_neg hfz] at h
      ifer
      ifer
      have := core.result.Result.Ok.inj (Result.ok_injective h)
      subst this
      exact ⟨data, hdata⟩
  | Withdrawal q =>
    rw [hq] at h
    obtain ⟨⟨fee, _⟩, _, h⟩ := bind_ok_inv _ _ _ h
    obtain ⟨i2, _, h⟩ := bind_ok_inv _ _ _ h
    ifer
    have := core.result.Result.Ok.inj (Result.ok_injective h)
    subst this
    exact ⟨data, hdata⟩


/-! ## Verifier: the lane bytes behind `authenticate_asq8_accounts` -/

set_option hygiene false in
macro "tryb" : tactic => `(tactic| (obtain ⟨_, _, h⟩ := bind_ok_inv _ _ _ h; obtain ⟨cf, hcf, h⟩ := bind_ok_inv _ _ _ h; cases cf; case Break res => exact (break_absurd _ res _ h).elim))

set_option hygiene false in
macro "tryb3" : tactic => `(tactic| (obtain ⟨_, _, h⟩ := bind_ok_inv _ _ _ h; obtain ⟨_, _, h⟩ := bind_ok_inv _ _ _ h; obtain ⟨cf, hcf, h⟩ := bind_ok_inv _ _ _ h; cases cf; case Break res => exact (break_absurd _ res _ h).elim))

theorem auth_lane_bytes (vp : solana_pubkey.Pubkey) (accounts : Slice AspisX1.r1_pool_adapter.owned.OwnedAccount)
    (pool : solana_pubkey.Pubkey) (out_lane : U8) (slot : U64)
    (auth : AspisX1.r1_pool_adapter.AuthenticatedAsq8Accounts)
    (h : AspisX1.r1_pool_adapter.owned.authenticate_asq8_accounts vp accounts pool out_lane slot =
      .ok (.Ok auth)) :
    ∃ (la : AspisX1.r1_pool_adapter.owned.OwnedAccount) (bytes : Slice U8),
      Slice.index_usize accounts 3#usize = .ok la ∧
      AspisX1.r1_pool_adapter.owned.OwnedAccount.data la = .ok (.Ok bytes) ∧
      AspisX1.r1_pool_adapter.decode_lane_from_pool_release bytes = .ok (.Ok auth.selected_lane) ∧
      auth.live_snapshot.next_pair_index = auth.selected_lane.tree.next_leaf_index ∧
      auth.live_snapshot.frontier = auth.selected_lane.tree.frontier := by
  unfold AspisX1.r1_pool_adapter.owned.authenticate_asq8_accounts at h
  ifer
  obtain ⟨pa, _, h⟩ := bind_ok_inv _ _ _ h
  obtain ⟨ma, _, h⟩ := bind_ok_inv _ _ _ h
  obtain ⟨ca, _, h⟩ := bind_ok_inv _ _ _ h
  obtain ⟨la, hla, h⟩ := bind_ok_inv _ _ _ h
  obtain ⟨ra, _, h⟩ := bind_ok_inv _ _ _ h
  obtain ⟨ea, _, h⟩ := bind_ok_inv _ _ _ h
  obtain ⟨vc, _, h⟩ := bind_ok_inv _ _ _ h
  tryb
  tryb
  tryb
  tryb
  tryb
  tryb
  obtain ⟨_, _, h⟩ := bind_ok_inv _ _ _ h
  obtain ⟨cf6, hcf6, h⟩ := bind_ok_inv _ _ _ h
  cases cf6 with
  | Break res => exact (break_absurd _ res _ h).elim
  | Continue val =>
  tryb
  obtain ⟨p, _, h⟩ := bind_ok_inv _ _ _ h
  obtain ⟨a, _, h⟩ := bind_ok_inv _ _ _ h
  obtain ⟨b, _, h⟩ := bind_ok_inv _ _ _ h
  ifer
  ifer
  obtain ⟨p1, _, h⟩ := bind_ok_inv _ _ _ h
  obtain ⟨s, _, h⟩ := bind_ok_inv _ _ _ h
  obtain ⟨s1, _, h⟩ := bind_ok_inv _ _ _ h
  obtain ⟨s2, _, h⟩ := bind_ok_inv _ _ _ h
  tryb3
  obtain ⟨b1, _, h⟩ := bind_ok_inv _ _ _ h
  ifer
  tryb
  tryb
  tryb
  obtain ⟨a1, _, h⟩ := bind_ok_inv _ _ _ h
  obtain ⟨b2, _, h⟩ := bind_ok_inv _ _ _ h
  ifer
  obtain ⟨b3, _, h⟩ := bind_ok_inv _ _ _ h
  ifer
  obtain ⟨s3, _, h⟩ := bind_ok_inv _ _ _ h
  obtain ⟨a2, _, h⟩ := bind_ok_inv _ _ _ h
  obtain ⟨s4, _, h⟩ := bind_ok_inv _ _ _ h
  obtain ⟨s5, _, h⟩ := bind_ok_inv _ _ _ h
  obtain ⟨s6, _, h⟩ := bind_ok_inv _ _ _ h
  tryb3
  obtain ⟨p2, _, h⟩ := bind_ok_inv _ _ _ h
  obtain ⟨b4, _, h⟩ := bind_ok_inv _ _ _ h
  ifer
  obtain ⟨r15, hr15, h⟩ := bind_ok_inv _ _ _ h
  obtain ⟨cf13, hcf13, h⟩ := bind_ok_inv _ _ _ h
  cases cf13 with
  | Break res => exact (break_absurd _ res _ h).elim
  | Continue val6 =>
  have hr15' := branch_cont _ _ _ hcf13 rfl
  rw [hr15'] at hr15
  obtain ⟨r16, hr16, h⟩ := bind_ok_inv _ _ _ h
  obtain ⟨cf14, hcf14, h⟩ := bind_ok_inv _ _ _ h
  cases cf14 with
  | Break res => exact (break_absurd _ res _ h).elim
  | Continue val7 =>
  have hr16' := branch_cont _ _ _ hcf14 rfl
  rw [hr16'] at hr16
  obtain ⟨a3, _, h⟩ := bind_ok_inv _ _ _ h
  obtain ⟨b5, _, h⟩ := bind_ok_inv _ _ _ h
  ifer
  ifer
  obtain ⟨s7, _, h⟩ := bind_ok_inv _ _ _ h
  obtain ⟨s8, _, h⟩ := bind_ok_inv _ _ _ h
  obtain ⟨s9, _, h⟩ := bind_ok_inv _ _ _ h
  obtain ⟨s10, _, h⟩ := bind_ok_inv _ _ _ h
  tryb3
  obtain ⟨p3, _, h⟩ := bind_ok_inv _ _ _ h
  obtain ⟨b6, _, h⟩ := bind_ok_inv _ _ _ h
  ifer
  obtain ⟨a4, _, h⟩ := bind_ok_inv _ _ _ h
  obtain ⟨a5, _, h⟩ := bind_ok_inv _ _ _ h
  obtain ⟨a6, _, h⟩ := bind_ok_inv _ _ _ h
  obtain ⟨a7, _, h⟩ := bind_ok_inv _ _ _ h
  have hh := core.result.Result.Ok.inj (Result.ok_injective h)
  subst hh
  exact ⟨la, val6, hla, hr15, hr16, rfl, rfl⟩


/-- The one runtime fact that the codec theorems cannot supply: the bytes the Pool's borrow guard
exposes for its lane account are the bytes the verifier snapshotted for its lane account (`owned[3]`).
It is a statement about the Rc/RefCell identity of the account data across the CPI, not about codecs. -/
def LaneBytesShared (ai2 : AspisX2.solana_account_info.AccountInfo)
    (la : AspisX1.r1_pool_adapter.owned.OwnedAccount) : Prop :=
  ∀ (p : _) (g : _) (data : Slice U8),
    AspisX2.solana_account_info.AccountInfo.try_borrow_data ai2 = .ok p → p.1 = .Ok g →
    AspisX2.core.cell.Ref.Insts.CoreOpsDerefDeref.deref g = .ok data →
    AspisX1.r1_pool_adapter.owned.OwnedAccount.data la = .ok (.Ok data)

/-- **AppendLinks, part (a).**  Pool `load_terminal_inputs_v1` lane versus verifier authenticated live
snapshot, for the same lane account bytes (premise `LaneBytesShared`, a runtime fact). -/
theorem lane_links_of_shared_bytes
    (program : solana_pubkey.Pubkey) (accounts : Slice AspisX2.solana_account_info.AccountInfo)
    (idata : Slice U8) (inputs : AspisX2.pair_forest.TerminalInputsV1)
    (vp pool : solana_pubkey.Pubkey) (owned : Slice AspisX1.r1_pool_adapter.owned.OwnedAccount)
    (out_lane : U8) (slot : U64) (auth : AspisX1.r1_pool_adapter.AuthenticatedAsq8Accounts)
    (hload : AspisX2.pair_forest.load_terminal_inputs_v1 program accounts idata = .ok (.Ok inputs))
    (hauth : AspisX1.r1_pool_adapter.owned.authenticate_asq8_accounts vp owned pool out_lane slot =
      .ok (.Ok auth))
    (hshared : ∀ ai2 la, Slice.index_usize accounts 2#usize = .ok ai2 →
      Slice.index_usize owned 3#usize = .ok la → LaneBytesShared ai2 la) :
    inputs.lane.tree.next_leaf_index.val = auth.live_snapshot.next_pair_index.val ∧
    inputs.lane.tree.frontier = auth.live_snapshot.frontier := by
  obtain ⟨ai2, hai2, data, hP⟩ := load_inputs_lane_read program accounts idata inputs hload
  obtain ⟨la, bytes, hla, hdata, hdec, hnpi, hfr⟩ := auth_lane_bytes vp owned pool out_lane slot auth hauth
  obtain ⟨p, hp, g, hg, hd, _⟩ := hP
  have hsh := hshared ai2 la hai2 hla p g data hp hg hd
  have hb : bytes = data := core.result.Result.Ok.inj (Result.ok_injective (hdata.symm.trans hsh))
  subst hb
  obtain ⟨hn, _, hf⟩ := pool_verifier_lane_tree_eq ai2 inputs.lane auth.selected_lane bytes
    ⟨p, hp, g, hg, hd, ‹_›⟩ hdec
  refine ⟨?_, ?_⟩
  · rw [hn, ← hnpi]
  · rw [hf, ← hfr]

#print axioms lane_links_of_shared_bytes

end AspisE2E.LaneCodec
end
