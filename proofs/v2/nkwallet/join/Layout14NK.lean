import nkwallet.join.RunningC15NK
import ExecutionTotal
open Aeneas Aeneas.Std AspisV2Prover AspisV2ProverPin8 AspisV2ProverPin8.f5w24_format
noncomputable section
set_option maxHeartbeats 1200000
set_option maxRecDepth 4096
namespace V2.Prover8.Term.NK
theorem bind_result {α β : Type} {x : Result α} {f : α → Result β} {z : β}
    (h : Std.bind x f = .ok z) : ∃ a, x = .ok a ∧ f a = .ok z := by
  rcases Refine.outcome x with rfl|⟨e,rfl⟩|⟨a,rfl⟩
  · simp at h
  · simp at h
  · exact ⟨a,rfl,by simpa only [bind_ok] using h⟩
end V2.Prover8.Term.NK
namespace V2.ProverRefine4.NK
private theorem rbind_ok {α β : Type} (x : α) (f : α → Result β) :
    (Result.ok x >>= f) = f x := bind_ok x f

theorem prod_bind_ok {α β γ : Type} (x : α) (y : β) (f : α → β → Result γ) :
    (do let (a, b) ← Result.ok (x, y); f a b) = f x y := by
  simp only [bind_ok]; rfl

theorem usize_lt_pow_big (n : ℕ) (hn : n ≤ 2 ^ 30) : n < 2 ^ UScalarTy.Usize.numBits := by
  cases System.Platform.numBits_eq with
  | inl h => rw [UScalarTy.numBits, h]; omega
  | inr h => rw [UScalarTy.numBits, h]; omega

theorem usize_max_ge_big (n : ℕ) (hn : n ≤ 2 ^ 30) : n ≤ Usize.max := by
  cases System.Platform.numBits_eq with
  | inl h => simp [Usize.max, Usize.numBits, UScalarTy.numBits, h]; omega
  | inr h => simp [Usize.max, Usize.numBits, UScalarTy.numBits, h]; omega

theorem vec_extend_u8 (buf : alloc.vec.Vec U8) (s : Slice U8)
    (h : buf.val.length + s.val.length ≤ 2 ^ 30) :
    ∃ buf1 : alloc.vec.Vec U8,
      alloc.vec.Vec.extend_from_slice core.clone.CloneU8 buf s = Result.ok buf1 ∧
      buf1.val = buf.val ++ s.val := by
  have hle : buf.length + s.length ≤ Usize.max := by
    change buf.val.length + s.val.length ≤ Usize.max
    exact h.trans (usize_max_ge_big (2 ^ 30) le_rfl)
  have hcl : List.clone core.clone.CloneU8.clone s.val = Result.ok ⟨s.val, rfl⟩ := by
    unfold List.clone
    induction s.val with
    | nil => rfl
    | cons x xs ih =>
      unfold List.mapM_with_length; rw [ih, rbind_ok]; dsimp only
      rw [show liftFun1 core.clone.impls.CloneU8.clone x = Result.ok x from rfl, rbind_ok]; rfl
  refine ⟨alloc.vec.Vec.from (buf.val ++ s.val) (by simp only [List.length_append]; exact hle), ?_, ?_⟩
  · unfold alloc.vec.Vec.extend_from_slice
    rw [dite_eq_left hle, hcl, rbind_ok]
  · simp only [alloc.vec.Vec.from_val]

theorem spec_elim_hr {α : Type} {x : Result α} {P : α → Prop}
    (h : Aeneas.Std.WP.spec x P) : ∃ a, x = Result.ok a ∧ P a := by
  cases x with
  | ret a => exact ⟨a, rfl, (Aeneas.Std.WP.spec_ok a).mp h⟩
  | vis _ _ => exact absurd h (by simp [Aeneas.Std.WP.spec_vis])
  | div => exact absurd h (by simp [Aeneas.Std.WP.spec_div])

private theorem usize_add_checked_ok (a b : Usize) (h : a.val + b.val ≤ 2 ^ 30) :
    a + b = Result.ok (UScalar.ofNatCore (a.val + b.val) (usize_lt_pow_big _ h)) := by
  have hm : a.val + b.val ≤ UScalar.max .Usize := by
    rcases System.Platform.numBits_eq with hb | hb <;>
      simp [UScalar.max, UScalarTy.numBits, hb] <;> omega
  obtain ⟨z, hz, hv⟩ := spec_elim_hr (UScalar.add_spec (x := a) (y := b) hm)
  rw [hz]; exact congrArg Result.ok (UScalar.val_eq_imp z _ hv)

private theorem usize_mul_checked_ok (a b : Usize) (h : a.val * b.val ≤ 2 ^ 30) :
    a * b = Result.ok (UScalar.ofNatCore (a.val * b.val) (usize_lt_pow_big _ h)) := by
  have hm : a.val * b.val ≤ UScalar.max .Usize := by
    rcases System.Platform.numBits_eq with hb | hb <;>
      simp [UScalar.max, UScalarTy.numBits, hb] <;> omega
  obtain ⟨z, hz, hv⟩ := spec_elim_hr (UScalar.mul_spec (x := a) (y := b) hm)
  rw [hz]; exact congrArg Result.ok (UScalar.val_eq_imp z _ hv)

theorem usize_add_wrap_eq (a b : Usize) (h : a.val + b.val ≤ 2 ^ 30) :
    (Usize.wrapping_add a b).val = a.val + b.val := by
  rw [Usize.wrapping_add_val_eq, UScalar.size_def]
  exact Nat.mod_eq_of_lt (usize_lt_pow_big _ h)

theorem usize_mul_wrap_eq (a b : Usize) (h : a.val * b.val ≤ 2 ^ 30) :
    (Usize.wrapping_mul a b).val = a.val * b.val := by
  rw [Usize.wrapping_mul_val_eq, UScalar.size_def]
  exact Nat.mod_eq_of_lt (usize_lt_pow_big _ h)

private theorem usize_sub_wrap_eq (a b : Usize) (h : b.val ≤ a.val) :
    (Usize.wrapping_sub a b).val = a.val - b.val := by
  rw [Usize.wrapping_sub_val_eq]
  have ha : a.val < UScalar.size .Usize := by rw [UScalar.size_def]; exact a.hBounds
  have hrew : a.val + (UScalar.size .Usize - b.val) = (a.val - b.val) + UScalar.size .Usize := by omega
  rw [hrew, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]

private theorem usize_eq_ok {a b : Usize} (h : a.val = b.val) :
    Result.ok a = Result.ok b := congrArg Result.ok (UScalar.val_eq_imp a b h)

theorem fmt_ood_endpoints_bytes :
    OOD_ENDPOINTS_BYTES = Result.ok (UScalar.ofNatCore 1800 (usize_lt_pow_big _ (by decide))) := by
  unfold OOD_ENDPOINTS_BYTES OOD_POINTS COLS F_BYTES
  rw [usize_mul_checked_ok _ _ (by decide), bind_ok, usize_mul_checked_ok _ _ (by decide)]
  exact usize_eq_ok (by simp)

private theorem fmt_round_bytes :
    ROUND_BYTES = Result.ok (UScalar.ofNatCore 240 (usize_lt_pow_big _ (by decide))) := by
  unfold ROUND_BYTES FOLD_ROUND_COEFFS G_BYTES
  rw [usize_mul_checked_ok _ _ (by decide)]; exact usize_eq_ok (by simp)

private theorem fmt_final_bytes :
    FINAL_BYTES = Result.ok (UScalar.ofNatCore 2560 (usize_lt_pow_big _ (by decide))) := by
  unfold FINAL_BYTES G_BYTES
  rw [usize_mul_checked_ok _ _ (by decide)]; exact usize_eq_ok (by simp)

private theorem fmt_c1_leaf_bytes :
    C1_LEAF_BYTES = Result.ok (UScalar.ofNatCore 512 (usize_lt_pow_big _ (by decide))) := by
  unfold C1_LEAF_BYTES C1_POINT_BYTES BASE_COLS F_BYTES
  rw [usize_mul_checked_ok _ _ (by decide), bind_ok,
      usize_add_checked_ok _ _ (by decide), bind_ok,
      usize_mul_checked_ok _ _ (by decide)]
  exact usize_eq_ok (by simp)

private theorem fmt_c2_leaf_bytes :
    C2_LEAF_BYTES = Result.ok (UScalar.ofNatCore 160 (usize_lt_pow_big _ (by decide))) := by
  unfold C2_LEAF_BYTES C2_POINT_BYTES F_BYTES
  rw [usize_mul_checked_ok _ _ (by decide), bind_ok,
      usize_mul_checked_ok _ _ (by decide)]
  exact usize_eq_ok (by simp)

private theorem fmt_folded_leaf_bytes :
    FOLDED_LEAF_BYTES = Result.ok (UScalar.ofNatCore 160 (usize_lt_pow_big _ (by decide))) := by
  unfold FOLDED_LEAF_BYTES G_BYTES
  rw [usize_mul_checked_ok _ _ (by decide)]; exact usize_eq_ok (by simp)

private theorem fmt_openings_bytes :
    OPENINGS_BYTES = Result.ok (UScalar.ofNatCore 19488 (usize_lt_pow_big _ (by decide))) := by
  unfold OPENINGS_BYTES OPENING_BYTES QUERIES
  rw [fmt_c1_leaf_bytes, bind_ok, fmt_c2_leaf_bytes, bind_ok,
      usize_add_checked_ok _ _ (by decide), bind_ok,
      usize_add_checked_ok _ _ (by decide), bind_ok,
      usize_add_checked_ok _ _ (by decide), bind_ok,
      fmt_folded_leaf_bytes, bind_ok,
      usize_add_checked_ok _ _ (by decide), bind_ok,
      usize_add_checked_ok _ _ (by decide), bind_ok,
      usize_mul_checked_ok _ _ (by decide)]
  exact usize_eq_ok (by simp)

private theorem fmt_nodes_bytes :
    NODES_BYTES = Result.ok (UScalar.ofNatCore 32032 (usize_lt_pow_big _ (by decide))) := by
  unfold NODES_BYTES SLOT_NODES
  have h0 : Array.index_usize (Array.make 3#usize [347#usize, 347#usize, 307#usize]) 0#usize = Result.ok 347#usize := rfl
  have h1 : Array.index_usize (Array.make 3#usize [347#usize, 347#usize, 307#usize]) 1#usize = Result.ok 347#usize := rfl
  have h2 : Array.index_usize (Array.make 3#usize [347#usize, 347#usize, 307#usize]) 2#usize = Result.ok 307#usize := rfl
  rw [h0, bind_ok, h1, bind_ok, usize_add_checked_ok _ _ (by decide), bind_ok,
      h2, bind_ok, usize_add_checked_ok _ _ (by decide), bind_ok,
      usize_mul_checked_ok _ _ (by decide)]
  exact usize_eq_ok (by simp)

theorem fmt_certificate_bytes :
    CERTIFICATE_BYTES = Result.ok (UScalar.ofNatCore 480 (usize_lt_pow_big _ (by decide))) := by
  unfold CERTIFICATE_BYTES G_BYTES
  rw [usize_mul_checked_ok _ _ (by decide), bind_ok, usize_mul_checked_ok _ _ (by decide)]
  exact usize_eq_ok (by simp)

private theorem fmt_geometry_bytes :
    GEOMETRY_BYTES = Result.ok (UScalar.ofNatCore 420 (usize_lt_pow_big _ (by decide))) := by
  unfold GEOMETRY_BYTES QUERIES
  rw [usize_mul_checked_ok _ _ (by decide)]; exact usize_eq_ok (by simp)

private theorem fmt_semantic_bytes :
    SEMANTIC_BYTES = Result.ok (UScalar.ofNatCore 8024 (usize_lt_pow_big _ (by decide))) := by
  unfold SEMANTIC_BYTES SEMANTIC_PREFIX_BYTES SEM_ROUND_COEFFS F_BYTES COLS
  rw [usize_mul_checked_ok _ _ (by decide), bind_ok,
      usize_add_checked_ok _ _ (by decide), bind_ok,
      usize_add_checked_ok _ _ (by decide), bind_ok,
      usize_add_checked_ok _ _ (by decide), bind_ok,
      usize_mul_checked_ok _ _ (by decide), bind_ok,
      usize_mul_checked_ok _ _ (by decide), bind_ok,
      usize_add_checked_ok _ _ (by decide), bind_ok,
      usize_mul_checked_ok _ _ (by decide), bind_ok,
      usize_mul_checked_ok _ _ (by decide), bind_ok,
      usize_add_checked_ok _ _ (by decide)]
  exact usize_eq_ok (by simp)

private theorem fmt_off_semantic :
    OFF_SEMANTIC = Result.ok (UScalar.ofNatCore 16 (usize_lt_pow_big _ (by decide))) := by
  unfold OFF_SEMANTIC OFF_HEADER HEADER_BYTES
  rw [usize_add_checked_ok _ _ (by decide)]; exact usize_eq_ok (by simp)

private theorem fmt_off_ood :
    OFF_OOD = Result.ok (UScalar.ofNatCore 8040 (usize_lt_pow_big _ (by decide))) := by
  unfold OFF_OOD; rw [fmt_off_semantic, bind_ok, fmt_semantic_bytes, bind_ok]
  rw [usize_add_checked_ok _ _ (by decide)]; exact usize_eq_ok (by simp)

private theorem fmt_off_inactive :
    OFF_INACTIVE = Result.ok (UScalar.ofNatCore 9840 (usize_lt_pow_big _ (by decide))) := by
  unfold OFF_INACTIVE; rw [fmt_off_ood, bind_ok, fmt_ood_endpoints_bytes, bind_ok]
  rw [usize_add_checked_ok _ _ (by decide)]; exact usize_eq_ok (by simp)

theorem fmt_off_round0 :
    OFF_ROUND0 = Result.ok (UScalar.ofNatCore 9880 (usize_lt_pow_big _ (by decide))) := by
  unfold OFF_ROUND0 INACTIVE_BYTES G_BYTES; rw [fmt_off_inactive, bind_ok]
  rw [usize_add_checked_ok _ _ (by decide)]; exact usize_eq_ok (by simp)

theorem fmt_off_folded_root :
    OFF_FOLDED_ROOT = Result.ok (UScalar.ofNatCore 10120 (usize_lt_pow_big _ (by decide))) := by
  unfold OFF_FOLDED_ROOT; rw [fmt_off_round0, bind_ok, fmt_round_bytes, bind_ok]
  rw [usize_add_checked_ok _ _ (by decide)]; exact usize_eq_ok (by simp)

theorem fmt_off_round1 :
    OFF_ROUND1 = Result.ok (UScalar.ofNatCore 10152 (usize_lt_pow_big _ (by decide))) := by
  unfold OFF_ROUND1 FOLDED_ROOT_BYTES; rw [fmt_off_folded_root, bind_ok]
  rw [usize_add_checked_ok _ _ (by decide)]; exact usize_eq_ok (by simp)

theorem fmt_off_final :
    OFF_FINAL = Result.ok (UScalar.ofNatCore 10392 (usize_lt_pow_big _ (by decide))) := by
  unfold OFF_FINAL; rw [fmt_off_round1, bind_ok, fmt_round_bytes, bind_ok]
  rw [usize_add_checked_ok _ _ (by decide)]; exact usize_eq_ok (by simp)

theorem fmt_off_openings :
    OFF_OPENINGS = Result.ok (UScalar.ofNatCore 12952 (usize_lt_pow_big _ (by decide))) := by
  unfold OFF_OPENINGS; rw [fmt_off_final, bind_ok, fmt_final_bytes, bind_ok]
  rw [usize_add_checked_ok _ _ (by decide)]; exact usize_eq_ok (by simp)

theorem fmt_off_nodes :
    OFF_NODES = Result.ok (UScalar.ofNatCore 32440 (usize_lt_pow_big _ (by decide))) := by
  unfold OFF_NODES; rw [fmt_off_openings, bind_ok, fmt_openings_bytes, bind_ok]
  rw [usize_add_checked_ok _ _ (by decide)]; exact usize_eq_ok (by simp)

theorem fmt_off_certificate :
    OFF_CERTIFICATE = Result.ok (UScalar.ofNatCore 64472 (usize_lt_pow_big _ (by decide))) := by
  unfold OFF_CERTIFICATE; rw [fmt_off_nodes, bind_ok, fmt_nodes_bytes, bind_ok]
  rw [usize_add_checked_ok _ _ (by decide)]; exact usize_eq_ok (by simp)

theorem fmt_off_geometry :
    OFF_GEOMETRY = Result.ok (UScalar.ofNatCore 64952 (usize_lt_pow_big _ (by decide))) := by
  unfold OFF_GEOMETRY; rw [fmt_off_certificate, bind_ok, fmt_certificate_bytes, bind_ok]
  rw [usize_add_checked_ok _ _ (by decide)]; exact usize_eq_ok (by simp)

theorem fmt_proof_bytes :
    PROOF_BYTES = Result.ok (UScalar.ofNatCore 65372 (usize_lt_pow_big _ (by decide))) := by
  unfold PROOF_BYTES; rw [fmt_off_geometry, bind_ok, fmt_geometry_bytes, bind_ok]
  rw [usize_add_checked_ok _ _ (by decide)]; exact usize_eq_ok (by simp)

theorem vec_resize_u8_ok (v : alloc.vec.Vec U8) (n : Usize) (x : U8)
    (hle : v.val.length ≤ n.val) (hn : n.val ≤ 2 ^ 30) :
    ∃ out : alloc.vec.Vec U8,
      alloc.vec.Vec.resize core.clone.CloneU8 v n x = Result.ok out ∧
      out.val = v.val ++ List.replicate (n.val - v.val.length) x := by
  have hlen : (v.val ++ List.replicate (n.val - v.val.length) x).length ≤ Usize.max := by
    rw [List.length_append, List.length_replicate, show v.val.length + (n.val - v.val.length) = n.val by omega]
    exact usize_max_ge_big _ hn
  refine ⟨alloc.vec.Vec.from (v.val ++ List.replicate (n.val - v.val.length) x) hlen, ?_, by simp⟩
  unfold alloc.vec.Vec.resize
  have hge : ¬ n.val < v.length := by change ¬ n.val < v.val.length; omega
  rw [ite_eq_right hge]
  change (do let value ← Result.ok x; Result.ok (alloc.vec.Vec.from (v.val.resize n.val value) _)) = _
  refine (bind_ok x _).trans (congrArg Result.ok ?_)
  cases v; dsimp only [alloc.vec.Vec.from]; congr 1
  simp [List.resize, List.take_of_length_le hle]

theorem vec_index_mut_range_u8_ok (v : alloc.vec.Vec U8) (a b : Usize)
    (hab : a.val ≤ b.val) (hb : b.val ≤ v.val.length) :
    ∃ (s : Slice U8) (back : Slice U8 → alloc.vec.Vec U8),
      alloc.vec.Vec.index_mut (core.slice.index.SliceIndexRangeUsizeSlice U8) v { start := a, «end» := b } =
        Result.ok (s, back) ∧
      s.val.length = b.val - a.val ∧
      ∀ s' : Slice U8, s'.val.length = b.val - a.val →
        (back s').val = v.val.take a.val ++ s'.val ++ v.val.drop b.val := by
  obtain ⟨⟨s, back⟩, hs, _, hl, hb'⟩ := spec_elim_hr
    (alloc.vec.Vec.index_mut_Range_spec v { start := a, «end» := b } hab hb)
  refine ⟨s, back, hs, hl, fun s' hs' => ?_⟩
  rw [hb' s']
  have hlen_s : s'.val.length = b.val - a.val := hs'
  have hlen_v : b.val ≤ v.val.length := hb
  have hmin : min s'.val.length (v.val.length - a.val) = s'.val.length := by omega
  have hadd : a.val + s'.val.length = b.val := by omega
  have hv_eq : (v.setSlice! a.val s'.val).val = v.val.setSlice! a.val s'.val := by
    cases v with | mk sl =>
      dsimp only [alloc.vec.Vec.setSlice!, Slice.setSlice!, alloc.vec.Vec.val, Slice.val, Slice.from]
      exact Data.ListN.ListN.from_to_inverse
  rw [hv_eq, List.setSlice!, hmin, List.take_of_length_le (le_refl _), hadd]

theorem vec_index_mut_range_from_u8_ok (v : alloc.vec.Vec U8) (a : Usize)
    (ha : a.val ≤ v.val.length) :
    ∃ (s : Slice U8) (back : Slice U8 → alloc.vec.Vec U8),
      alloc.vec.Vec.index_mut (core.slice.index.SliceIndexRangeFromUsizeSlice U8) v { start := a } =
        Result.ok (s, back) ∧
      s.val.length = v.val.length - a.val ∧
      ∀ s' : Slice U8, s'.val.length = v.val.length - a.val →
        (back s').val = v.val.take a.val ++ s'.val := by
  obtain ⟨⟨s, back⟩, hs, _, hl, hb'⟩ := spec_elim_hr
    (alloc.vec.Vec.index_mut_RangeFrom_spec v { start := a } ha)
  refine ⟨s, back, hs, hl, fun s' hs' => ?_⟩
  rw [hb' s']
  simp only [List.setSlice!, show min s'.val.length (v.val.length - a.val) = s'.val.length by omega,
    List.take_of_length_le (le_refl _), List.drop_eq_nil_of_le (by omega : v.val.length ≤ a.val + s'.val.length),
    List.append_nil]

end V2.ProverRefine4.NK
