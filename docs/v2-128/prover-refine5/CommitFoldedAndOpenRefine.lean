import CommitC1C2Refine
import FastDomainRefine

/-!
# Folded-G Commitment, Subtree-Leaves, `eval_q1_at_g`, and `open_fibre_f5` (Pass 4, Module 3b)

Refines against `AspisV2Prover/Funs.lean` (`4dced9af`), `V2.ZK3.Campaign.Seeded.Online`
(`Priv/P11/Leaves.lean`), and `TreeCommitted` (`MerkleTreeRefine.lean`):
1. `pack_q1_g_coeffs`, `commit_folded_g` (`fast_sha = true`), and `subtree_folded_leaves_g`
   (`fast_sha = true`), matching `Online.foldedAt` (active subtrees `sid < 2048`) and
   `Online.inactive` (inactive subtrees `2048 ≤ sid < 8192`).
2. `eval_q1_at_g` → exact `Decic` evaluation in the 256-point circle line basis `Concrete.line`.
3. `open_fibre_f5` → exact 512-byte C1 leaf (`c1LeafBytes`) and 160-byte C2 leaf (`c2LeafBytes`).
-/

set_option maxHeartbeats 800000
set_option maxRecDepth 4096

namespace V2.ProverRefine4

open Aeneas Aeneas.Std Aeneas.Std.WP
open AspisV2Prover V2.Sound V2.Sound.RO V2.Sound.RO.Exchange
open AspisV2Prover.aspis_core.field.quintic AspisV2Prover.aspis_core.field.decic
open V2.ProverRefine2 V2.ProverRefine3 V2.ZK3.Campaign.Seeded
open V2.ZK3.Honest.Trial
open scoped Classical V2.Sound.Concrete

noncomputable section

private abbrev M := V2.Sound.M
private abbrev M31 := aspis_core.field.M31
private abbrev M31x4 := speed_kernels.m31_simd.M31x4

private theorem sound_N_eq' : V2.Sound.N = 2097152 := rfl

private theorem rok_bind {α β : Type} (x : α) (f : α → Result β) :
    (do let y ← Result.ok x; f y) = f x := by simp only [bind_ok]

private theorem rlift_bind {α β : Type} (x : α) (f : α → Result β) :
    (do let y ← lift x; f y) = f x := by simp only [bind_lift]

private theorem lift_prod_bind {α β γ : Type} (x : α) (y : β) (f : α → β → Result γ) :
    (do let (a, b) ← lift (x, y); f a b) = f x y := by simp only [bind_lift]; rfl

private theorem vec_index_mut_range_u8_ok (v : alloc.vec.Vec U8) (a b : Usize)
    (hab : a.val ≤ b.val) (hb : b.val ≤ v.val.length) :
    ∃ sub : Slice U8, ∃ back : Slice U8 → alloc.vec.Vec U8,
      alloc.vec.Vec.index_mut (core.slice.index.SliceIndexRangeUsizeSlice U8) v
        { start := a, «end» := b } = Result.ok (sub, back) ∧
      sub.val = v.val.slice a.val b.val ∧
      ∀ s' : Slice U8, s'.val.length = b.val - a.val →
        (back s').val = v.val.take a.val ++ s'.val ++ v.val.drop b.val := by
  obtain ⟨sub, back_s, hsm, hsub_v, hback_s⟩ := slice_subslice_mut_ok v.slice a b hab hb
  refine ⟨sub, fun s' => { slice := back_s s' }, ?_, hsub_v, fun s' hs' => hback_s s' hs'⟩
  unfold alloc.vec.Vec.index_mut
  dsimp only [core.slice.index.SliceIndexRangeUsizeSlice]
  unfold core.slice.index.Slice.index_mut at hsm
  dsimp only [core.slice.index.SliceIndexRangeUsizeSlice] at hsm
  rw [hsm]; exact bind_ok _ _

private theorem array_index_mut_range_u8_ok {n : Usize} (arr : Array U8 n) (a b : Usize)
    (hab : a.val ≤ b.val) (hb : b.val ≤ arr.val.length) :
    ∃ sub : Slice U8, ∃ back : Slice U8 → Array U8 n,
      core.array.Array.index_mut
        (core.ops.index.IndexMutSlice (core.slice.index.SliceIndexRangeUsizeSlice U8))
        arr { start := a, «end» := b } = Result.ok (sub, back) ∧
      sub.val = arr.val.slice a.val b.val ∧
      ∀ s' : Slice U8, s'.val.length = b.val - a.val →
        (back s').val = arr.val.take a.val ++ s'.val ++ arr.val.drop b.val := by
  have hts : arr.to_slice.val = arr.val := Array.val_to_slice arr
  obtain ⟨sub, back_s, hsm, hsub_v, hback_s⟩ := slice_subslice_mut_ok arr.to_slice a b hab (by rw [hts]; exact hb)
  unfold core.slice.index.Slice.index_mut at hsm
  dsimp only [core.slice.index.SliceIndexRangeUsizeSlice] at hsm
  rw [hts] at hsub_v
  refine ⟨sub, fun s' => arr.from_slice (back_s s'), ?_, hsub_v, fun s' hs' => ?_⟩
  · unfold core.array.Array.index_mut core.ops.index.IndexMutSlice core.slice.index.Slice.index_mut
    dsimp only [core.slice.index.SliceIndexRangeUsizeSlice]
    rw [hsm]; exact bind_ok _ _
  · have hback' : (back_s s').val = arr.val.take a.val ++ s'.val ++ arr.val.drop b.val := by
      simpa only [hts] using hback_s s' hs'
    have hbl : (back_s s').val.length = arr.val.length := by
      rw [hback', List.length_append, List.length_append, List.length_take, List.length_drop, hs']
      omega
    have hfs : (arr.from_slice (back_s s')).val = (back_s s').val := by
      have hlen : (back_s s').val.length = n.val := by rw [hbl, arr.property]
      simp [Array.from_slice, hlen]
    rw [hfs, hback']

private theorem slice_copy_u8_full (dst src : Slice U8) (hlen : dst.val.length = src.val.length) :
    core.slice.Slice.copy_from_slice core.marker.CopyU8 dst src = Result.ok src := by
  simp [core.slice.Slice.copy_from_slice, hlen]

/-! ### 1. Folded-G Leaf Definitions and `pack_q1_g_coeffs` -/

/-- Mathematical 10 base-field folded polynomials of `q1 : Slice Decic` (length 256). -/
def foldedCol10 (q1 : Slice Decic) (hq1 : q1.val.length = 256) : Fin 10 → Online.Folded :=
  fun c j =>
    let d := q1.val[j.val]'(by rw [hq1]; exact j.isLt)
    if hc : c.val < 5 then
      absM31 (d.lo.val[c.val]'(by rw [d.lo.property]; exact hc))
    else
      absM31 (d.hi.val[c.val - 5]'(by rw [d.hi.property]; change c.val - 5 < 5; omega))

/-- 160-byte folded-G leaf payload for leaf index `u < 2^21` matching `Online.leafBytes` for `(i, 2)`. -/
def foldedLeafBytes (col10 : Fin 10 → Online.Folded) (u : ℕ) (hu : u < V2.Sound.N) : Bytes :=
  List.ofFn fun k : Fin 160 =>
    Online.octet (Online.foldedAt ⟨u, hu⟩ (col10 (Fin.ofNat 10 (k.val / 4))) (k.val / 40)) k.val

/-- Folded-G leaf digest at leaf `u` (private leaf tag `114`). -/
def foldedLeafDigest (O : Bytes → Block) (salt_seed : Block)
    (col10 : Fin 10 → Online.Folded) (u : ℕ) : Block :=
  if hu : u < V2.Sound.N then
    leafDigest O 114#u8 salt_seed u (foldedLeafBytes col10 u hu)
  else zeroBlock

/-- For inactive leaves `N/4 ≤ u < N`, `foldedLeafBytes` is 160 zero bytes (`Online.inactive`). -/
theorem foldedLeafBytes_inactive (col10 : Fin 10 → Online.Folded) (u : ℕ) (hu : u < V2.Sound.N)
    (hge : V2.Sound.N / 4 ≤ u) :
    foldedLeafBytes col10 u hu = List.replicate 160 0 := by
  apply List.ext_getElem (by simp [foldedLeafBytes])
  intro k hk1 _
  have hk : k < 160 := by simp [foldedLeafBytes] at hk1; exact hk1
  simp only [foldedLeafBytes, List.getElem_ofFn, List.getElem_replicate, Online.foldedAt,
    ite_eq_right (not_lt.mpr hge), Online.octet]
  simp

/-- Packed `q1` SIMD coefficient invariant: 3 arrays of 256 `M31x4` carrying the 10 `M31` limbs. -/
def Q1PackedInv (col10 : Fin 10 → Online.Folded)
    (q1_packed : Array (Array M31x4 256#usize) 3#usize) : Prop :=
  ∀ (group : Fin 3) (j : Fin 256),
    let v := (q1_packed.val[group.val]'(by rw [q1_packed.property]; exact group.isLt)).val[j.val]'(by
      rw [(q1_packed.val[group.val]'(by rw [q1_packed.property]; exact group.isLt)).property]; exact j.isLt)
    CanonM31x4 v ∧ ∀ l : Fin 4,
      absM31x4 v l =
        if hlt : 4 * group.val + l.val < 10 then
          col10 ⟨4 * group.val + l.val, hlt⟩ j
        else 0

theorem pack_q1_g_coeffs_refines (q1 : Slice Decic) (hq1 : q1.val.length = 256)
    (hcan : ∀ j : Fin 256, CanonG (q1.val[j.val]'(by rw [hq1]; exact j.isLt))) :
    ∃ packed : Array (Array M31x4 256#usize) 3#usize,
      f5w24_prover.pack_q1_g_coeffs q1 = Result.ok packed ∧
      Q1PackedInv (foldedCol10 q1 hq1) packed := by
  have hlo : ∀ (j : Fin 256) (k : Fin 5),
      CanonM31 ((q1.val[j.val]'(by rw [hq1]; exact j.isLt)).lo.val[k.val]'(by
        rw [(q1.val[j.val]'(by rw [hq1]; exact j.isLt)).lo.property]; exact k.isLt)) := by
    intro j k; have hc := (hcan j).1
    have hlimb : ∀ (a : Quintic) (i : ℕ) (hi : i < 5),
        a.val[i]'(by rw [a.property]; exact hi) = limb a i := by
      intro a i hi; unfold limb; rw [List.getElem?_eq_getElem (by rw [a.property]; exact hi)]; rfl
    rw [hlimb _ k.val k.isLt]
    fin_cases k
    · exact hc.1
    · exact hc.2.1
    · exact hc.2.2.1
    · exact hc.2.2.2.1
    · exact hc.2.2.2.2
  have hhi : ∀ (j : Fin 256) (k : Fin 5),
      CanonM31 ((q1.val[j.val]'(by rw [hq1]; exact j.isLt)).hi.val[k.val]'(by
        rw [(q1.val[j.val]'(by rw [hq1]; exact j.isLt)).hi.property]; exact k.isLt)) := by
    intro j k; have hc := (hcan j).2
    have hlimb : ∀ (a : Quintic) (i : ℕ) (hi : i < 5),
        a.val[i]'(by rw [a.property]; exact hi) = limb a i := by
      intro a i hi; unfold limb; rw [List.getElem?_eq_getElem (by rw [a.property]; exact hi)]; rfl
    rw [hlimb _ k.val k.isLt]
    fin_cases k
    · exact hc.1
    · exact hc.2.1
    · exact hc.2.2.1
    · exact hc.2.2.2.1
    · exact hc.2.2.2.2
  have hsp0 := core.array.from_fn.spec (T := M31x4) (F := f5w24_prover.pack_q1_g_coeffs.closure)
    256#usize f5w24_prover.pack_q1_g_coeffs.closure.Insts.CoreOpsFunctionFnMutTupleUsizeM31x4
    q1 (fun _ st => st = q1)
    (fun j v => ∀ hj : j < 256, CanonM31x4 v ∧ ∀ l : Fin 4,
      absM31x4 v l = foldedCol10 q1 hq1 ⟨l.val, by omega⟩ ⟨j, hj⟩)
    rfl (fun i st hi hst => by
      subst st; have hi' : i.val < 256 := hi
      have hd := slice_index_usize_eq q1 i (by rw [hq1]; exact hi')
      let d := q1.val[i.val]'(by rw [hq1]; exact hi')
      have h0 := array_index_usize_eq d.lo 0#usize (by rw [d.lo.property]; decide)
      have h1 := array_index_usize_eq d.lo 1#usize (by rw [d.lo.property]; decide)
      have h2 := array_index_usize_eq d.lo 2#usize (by rw [d.lo.property]; decide)
      have h3 := array_index_usize_eq d.lo 3#usize (by rw [d.lo.property]; decide)
      let m0 := d.lo.val[0]'(by rw [d.lo.property]; decide)
      let m1 := d.lo.val[1]'(by rw [d.lo.property]; decide)
      let m2 := d.lo.val[2]'(by rw [d.lo.property]; decide)
      let m3 := d.lo.val[3]'(by rw [d.lo.property]; decide)
      let mx : M31x4 := Array.make 4#usize [m0, m1, m2, m3]
      have hmc : ∀ l : Fin 4, CanonM31 (mx.val[l.val]'(by rw [mx.property]; exact l.isLt)) := by
        intro l; fin_cases l
        · exact hlo ⟨i.val, hi'⟩ 0
        · exact hlo ⟨i.val, hi'⟩ 1
        · exact hlo ⟨i.val, hi'⟩ 2
        · exact hlo ⟨i.val, hi'⟩ 3
      obtain ⟨hmx, hmx_c, hmx_a⟩ := m31x4_from_array_refines mx hmc
      have hcall : f5w24_prover.pack_q1_g_coeffs.closure.Insts.CoreOpsFunctionFnMutTupleUsizeM31x4.call_mut q1 i =
          Result.ok (mx, q1) := by
        unfold f5w24_prover.pack_q1_g_coeffs.closure.Insts.CoreOpsFunctionFnMutTupleUsizeM31x4.call_mut
        rw [hd]; refine Eq.trans (bind_ok _ _) ?_; dsimp +zetaHave only
        rw [h0]; refine Eq.trans (bind_ok _ _) ?_
        rw [h1]; refine Eq.trans (bind_ok _ _) ?_
        rw [h2]; refine Eq.trans (bind_ok _ _) ?_
        rw [h3]; refine Eq.trans (bind_ok _ _) ?_
        exact bind_ok mx _
      change Aeneas.Std.WP.spec (f5w24_prover.pack_q1_g_coeffs.closure.Insts.CoreOpsFunctionFnMutTupleUsizeM31x4.call_mut q1 i) _
      rw [hcall]; apply (Aeneas.Std.WP.spec_ok _).mpr
      refine ⟨fun _ => ⟨hmx_c, fun l => ?_⟩, rfl⟩
      rw [hmx_a l]; fin_cases l <;> simp [foldedCol10, mx, m0, m1, m2, m3, d])
  obtain ⟨c0, hc0_ok, hc0_i⟩ := spec_elim hsp0
  have hsp1 := core.array.from_fn.spec (T := M31x4) (F := f5w24_prover.pack_q1_g_coeffs.closure_1)
    256#usize f5w24_prover.pack_q1_g_coeffs.closure_1.Insts.CoreOpsFunctionFnMutTupleUsizeM31x4
    q1 (fun _ st => st = q1)
    (fun j v => ∀ hj : j < 256, CanonM31x4 v ∧ ∀ l : Fin 4,
      absM31x4 v l = foldedCol10 q1 hq1 ⟨4 + l.val, by omega⟩ ⟨j, hj⟩)
    rfl (fun i st hi hst => by
      subst st; have hi' : i.val < 256 := hi
      have hd := slice_index_usize_eq q1 i (by rw [hq1]; exact hi')
      let d := q1.val[i.val]'(by rw [hq1]; exact hi')
      have h0 := array_index_usize_eq d.lo 4#usize (by rw [d.lo.property]; decide)
      have h1 := array_index_usize_eq d.hi 0#usize (by rw [d.hi.property]; decide)
      have h2 := array_index_usize_eq d.hi 1#usize (by rw [d.hi.property]; decide)
      have h3 := array_index_usize_eq d.hi 2#usize (by rw [d.hi.property]; decide)
      let m0 := d.lo.val[4]'(by rw [d.lo.property]; decide)
      let m1 := d.hi.val[0]'(by rw [d.hi.property]; decide)
      let m2 := d.hi.val[1]'(by rw [d.hi.property]; decide)
      let m3 := d.hi.val[2]'(by rw [d.hi.property]; decide)
      let mx : M31x4 := Array.make 4#usize [m0, m1, m2, m3]
      have hmc : ∀ l : Fin 4, CanonM31 (mx.val[l.val]'(by rw [mx.property]; exact l.isLt)) := by
        intro l; fin_cases l
        · exact hlo ⟨i.val, hi'⟩ 4
        · exact hhi ⟨i.val, hi'⟩ 0
        · exact hhi ⟨i.val, hi'⟩ 1
        · exact hhi ⟨i.val, hi'⟩ 2
      obtain ⟨hmx, hmx_c, hmx_a⟩ := m31x4_from_array_refines mx hmc
      have hcall : f5w24_prover.pack_q1_g_coeffs.closure_1.Insts.CoreOpsFunctionFnMutTupleUsizeM31x4.call_mut q1 i =
          Result.ok (mx, q1) := by
        unfold f5w24_prover.pack_q1_g_coeffs.closure_1.Insts.CoreOpsFunctionFnMutTupleUsizeM31x4.call_mut
        rw [hd]; refine Eq.trans (bind_ok _ _) ?_; dsimp +zetaHave only
        rw [h0]; refine Eq.trans (bind_ok _ _) ?_
        rw [h1]; refine Eq.trans (bind_ok _ _) ?_
        rw [h2]; refine Eq.trans (bind_ok _ _) ?_
        rw [h3]; refine Eq.trans (bind_ok _ _) ?_
        exact bind_ok mx _
      change Aeneas.Std.WP.spec (f5w24_prover.pack_q1_g_coeffs.closure_1.Insts.CoreOpsFunctionFnMutTupleUsizeM31x4.call_mut q1 i) _
      rw [hcall]; apply (Aeneas.Std.WP.spec_ok _).mpr
      refine ⟨fun _ => ⟨hmx_c, fun l => ?_⟩, rfl⟩
      rw [hmx_a l]; fin_cases l <;> simp [foldedCol10, mx, m0, m1, m2, m3, d])
  obtain ⟨c1, hc1_ok, hc1_i⟩ := spec_elim hsp1
  have hsp2 := core.array.from_fn.spec (T := M31x4) (F := f5w24_prover.pack_q1_g_coeffs.closure_2)
    256#usize f5w24_prover.pack_q1_g_coeffs.closure_2.Insts.CoreOpsFunctionFnMutTupleUsizeM31x4
    q1 (fun _ st => st = q1)
    (fun j v => ∀ hj : j < 256, CanonM31x4 v ∧ ∀ l : Fin 4,
      absM31x4 v l = if hlt : 8 + l.val < 10 then foldedCol10 q1 hq1 ⟨8 + l.val, hlt⟩ ⟨j, hj⟩ else 0)
    rfl (fun i st hi hst => by
      subst st; have hi' : i.val < 256 := hi
      have hd := slice_index_usize_eq q1 i (by rw [hq1]; exact hi')
      let d := q1.val[i.val]'(by rw [hq1]; exact hi')
      have h0 := array_index_usize_eq d.hi 3#usize (by rw [d.hi.property]; decide)
      have h1 := array_index_usize_eq d.hi 4#usize (by rw [d.hi.property]; decide)
      let m0 := d.hi.val[3]'(by rw [d.hi.property]; decide)
      let m1 := d.hi.val[4]'(by rw [d.hi.property]; decide)
      let mx : M31x4 := Array.make 4#usize [m0, m1, 0#u32, 0#u32]
      have hmc : ∀ l : Fin 4, CanonM31 (mx.val[l.val]'(by rw [mx.property]; exact l.isLt)) := by
        intro l; fin_cases l
        · exact hhi ⟨i.val, hi'⟩ 3
        · exact hhi ⟨i.val, hi'⟩ 4
        · unfold CanonM31 p; simp [mx]
        · unfold CanonM31 p; simp [mx]
      obtain ⟨hmx, hmx_c, hmx_a⟩ := m31x4_from_array_refines mx hmc
      have hcall : f5w24_prover.pack_q1_g_coeffs.closure_2.Insts.CoreOpsFunctionFnMutTupleUsizeM31x4.call_mut q1 i =
          Result.ok (mx, q1) := by
        unfold f5w24_prover.pack_q1_g_coeffs.closure_2.Insts.CoreOpsFunctionFnMutTupleUsizeM31x4.call_mut
        rw [hd]; refine Eq.trans (bind_ok _ _) ?_; dsimp +zetaHave only
        rw [h0]; refine Eq.trans (bind_ok _ _) ?_
        rw [h1]; refine Eq.trans (bind_ok _ _) ?_
        exact bind_ok mx _
      change Aeneas.Std.WP.spec (f5w24_prover.pack_q1_g_coeffs.closure_2.Insts.CoreOpsFunctionFnMutTupleUsizeM31x4.call_mut q1 i) _
      rw [hcall]; apply (Aeneas.Std.WP.spec_ok _).mpr
      refine ⟨fun _ => ⟨hmx_c, fun l => ?_⟩, rfl⟩
      rw [hmx_a l]; fin_cases l <;> simp [foldedCol10, mx, m0, m1, d, absM31])
  obtain ⟨c2, hc2_ok, hc2_i⟩ := spec_elim hsp2
  refine ⟨Array.make 3#usize [c0, c1, c2], ?_, ?_⟩
  · unfold f5w24_prover.pack_q1_g_coeffs
    rw [hc0_ok, rok_bind, hc1_ok, rok_bind, hc2_ok, rok_bind]
  · intro g j
    fin_cases g
    · obtain ⟨hc, ha⟩ := hc0_i j.val (by rw [c0.property]; exact j.isLt) j.isLt
      exact ⟨hc, fun l => by simpa [show l.val < 10 by omega] using ha l⟩
    · obtain ⟨hc, ha⟩ := hc1_i j.val (by rw [c1.property]; exact j.isLt) j.isLt
      exact ⟨hc, fun l => by simpa [show 4 + l.val < 10 by omega] using ha l⟩
    · exact hc2_i j.val (by rw [c2.property]; exact j.isLt) j.isLt

/-! ### 2. Active-Subtree Folded-G Evaluation and Scatter Helpers -/

/-- One 40-byte word scatter step: returns the 6 monadic step witnesses and postconditions on `cur3`. -/
private theorem folded_point_scatter_step (col10 : Fin 10 → Online.Folded)
    (leaf_base : ℕ) (hactive : leaf_base + 256 ≤ 524288)
    (k s : ℕ) (hk : k < 256) (hs : s < 4)
    (mx0 mx1 mx2 : M31x4) (hc0 : CanonM31x4 mx0) (hc1 : CanonM31x4 mx1) (hc2 : CanonM31x4 mx2)
    (he0 : ∀ l : Fin 4, absM31x4 mx0 l =
      Online.foldedAt ⟨leaf_base + k, by have := sound_N_eq'; omega⟩ (col10 ⟨l.val, by omega⟩) s)
    (he1 : ∀ l : Fin 4, absM31x4 mx1 l =
      Online.foldedAt ⟨leaf_base + k, by have := sound_N_eq'; omega⟩ (col10 ⟨4 + l.val, by omega⟩) s)
    (he2 : ∀ l : Fin 2, absM31x4 mx2 ⟨l.val, by omega⟩ =
      Online.foldedAt ⟨leaf_base + k, by have := sound_N_eq'; omega⟩ (col10 ⟨8 + l.val, by omega⟩) s)
    (cur : alloc.vec.Vec U8) (hcur_l : cur.val.length = 256 * 160)
    (off : Usize) (hoff : off.val = k * 160 + 40 * s) :
    ∃ (s1 s2 : Slice U8) (b0 : Slice U8 → alloc.vec.Vec U8)
      (s3 s4 : Slice U8) (b1 : Slice U8 → alloc.vec.Vec U8)
      (s5 s6 : Slice U8) (b2 : Slice U8 → alloc.vec.Vec U8),
      alloc.vec.Vec.index_mut (core.slice.index.SliceIndexRangeUsizeSlice U8) cur
        { start := off, «end» := Usize.wrapping_add off 16#usize } = Result.ok (s1, b0) ∧
      speed_kernels.m31_simd.M31x4.store_le_16 mx0 s1 = Result.ok s2 ∧
      alloc.vec.Vec.index_mut (core.slice.index.SliceIndexRangeUsizeSlice U8) (b0 s2)
        { start := Usize.wrapping_add off 16#usize, «end» := Usize.wrapping_add off 32#usize } = Result.ok (s3, b1) ∧
      speed_kernels.m31_simd.M31x4.store_le_16 mx1 s3 = Result.ok s4 ∧
      alloc.vec.Vec.index_mut (core.slice.index.SliceIndexRangeUsizeSlice U8) (b1 s4)
        { start := Usize.wrapping_add off 32#usize, «end» := Usize.wrapping_add off 40#usize } = Result.ok (s5, b2) ∧
      speed_kernels.m31_simd.M31x4.store_le_8 mx2 s5 = Result.ok s6 ∧
      ∃ hcur3_l : (b2 s6).val.length = 256 * 160,
      (∀ (pos : ℕ) (hp : pos < 256 * 160), (pos < off.val ∨ off.val + 40 ≤ pos) →
        (b2 s6).val[pos]'(by omega) = cur.val[pos]'(by omega)) ∧
      (∀ (r : ℕ) (hr : r < 40),
        ((b2 s6).val[off.val + r]'(by omega)).val.toUInt8 =
          Online.octet (Online.foldedAt ⟨leaf_base + k, by have := sound_N_eq'; omega⟩
            (col10 (Fin.ofNat 10 ((40 * s + r) / 4))) s) (40 * s + r)) := by
  let e16 := Usize.wrapping_add off 16#usize
  let e32 := Usize.wrapping_add off 32#usize
  let e40 := Usize.wrapping_add off 40#usize
  have he16 : e16.val = off.val + 16 := by
    rw [Usize.wrapping_add_val_eq, UScalar.size_def]; exact Nat.mod_eq_of_lt (usize_lt_pow_w _ (by change off.val + 16 ≤ 2 ^ 31; omega))
  have he32 : e32.val = off.val + 32 := by
    rw [Usize.wrapping_add_val_eq, UScalar.size_def]; exact Nat.mod_eq_of_lt (usize_lt_pow_w _ (by change off.val + 32 ≤ 2 ^ 31; omega))
  have he40 : e40.val = off.val + 40 := by
    rw [Usize.wrapping_add_val_eq, UScalar.size_def]; exact Nat.mod_eq_of_lt (usize_lt_pow_w _ (by change off.val + 40 ≤ 2 ^ 31; omega))
  obtain ⟨s1, b0, hm0, hs1_v, hb0⟩ := vec_index_mut_range_u8_ok cur off e16 (by omega) (by omega)
  obtain ⟨s2, hst0, hs2_l, hs2_i⟩ := m31x4_store_le_16_refines mx0 hc0 s1
    (by rw [hs1_v, list_length_slice cur.val off.val e16.val (by omega) (by omega)]; omega)
  let cur1 := b0 s2
  have hcur1_v : cur1.val = cur.val.take off.val ++ s2.val ++ cur.val.drop e16.val := hb0 s2 (by omega)
  have hcur1_l : cur1.val.length = 256 * 160 := by
    rw [hcur1_v, length_splice _ _ _ _ (by omega) (by omega) (by omega), hcur_l]
  obtain ⟨s3, b1, hm1, hs3_v, hb1⟩ := vec_index_mut_range_u8_ok cur1 e16 e32 (by omega) (by omega)
  obtain ⟨s4, hst1, hs4_l, hs4_i⟩ := m31x4_store_le_16_refines mx1 hc1 s3
    (by rw [hs3_v, list_length_slice cur1.val e16.val e32.val (by omega) (by omega)]; omega)
  let cur2 := b1 s4
  have hcur2_v : cur2.val = cur1.val.take e16.val ++ s4.val ++ cur1.val.drop e32.val := hb1 s4 (by omega)
  have hcur2_l : cur2.val.length = 256 * 160 := by
    rw [hcur2_v, length_splice _ _ _ _ (by omega) (by omega) (by omega), hcur1_l]
  obtain ⟨s5, b2, hm2, hs5_v, hb2⟩ := vec_index_mut_range_u8_ok cur2 e32 e40 (by omega) (by omega)
  obtain ⟨s6, hst2, hs6_l, hs6_i⟩ := m31x4_store_le_8_refines mx2 hc2 s5
    (by rw [hs5_v, list_length_slice cur2.val e32.val e40.val (by omega) (by omega)]; omega)
  let cur3 := b2 s6
  have hcur3_v : cur3.val = cur2.val.take e32.val ++ s6.val ++ cur2.val.drop e40.val := hb2 s6 (by omega)
  have hcur3_l : cur3.val.length = 256 * 160 := by
    rw [hcur3_v, length_splice _ _ _ _ (by omega) (by omega) (by omega), hcur2_l]
  refine ⟨s1, s2, b0, s3, s4, b1, s5, s6, b2, hm0, hst0, hm1, hst1, hm2, hst2, hcur3_l, ?_, ?_⟩
  · intro pos hp hout
    have h32 : cur3.val[pos]'(by omega) = cur2.val[pos]'(by omega) := by
      simp only [hcur3_v]; exact getElem_splice_out _ _ _ _ pos (by omega) (by omega) (by omega) (by omega) (by omega)
    have h21 : cur2.val[pos]'(by omega) = cur1.val[pos]'(by omega) := by
      simp only [hcur2_v]; exact getElem_splice_out _ _ _ _ pos (by omega) (by omega) (by omega) (by omega) (by omega)
    have h10 : cur1.val[pos]'(by omega) = cur.val[pos]'(by omega) := by
      simp only [hcur1_v]; exact getElem_splice_out _ _ _ _ pos (by omega) (by omega) (by omega) (by omega) (by omega)
    rw [h32, h21, h10]
  · intro r hr
    let pos := off.val + r
    by_cases hr16 : r < 16
    · have h32 : cur3.val[pos]'(by omega) = cur2.val[pos]'(by omega) := by
        simp only [hcur3_v]; exact getElem_splice_out _ _ _ _ pos (by omega) (by omega) (by omega) (by omega) (Or.inl (by omega))
      have h21 : cur2.val[pos]'(by omega) = cur1.val[pos]'(by omega) := by
        simp only [hcur2_v]; exact getElem_splice_out _ _ _ _ pos (by omega) (by omega) (by omega) (by omega) (Or.inl (by omega))
      have h10 : cur1.val[pos]'(by omega) = s2.val[r]'(by omega) := by
        simp only [hcur1_v]
        have := getElem_splice_in cur.val s2.val off.val e16.val pos (by omega) (by omega) (by omega) (by omega) (by omega)
        simpa only [show pos - off.val = r by omega] using this
      have hcol : Fin.ofNat 10 ((40 * s + r) / 4) = ⟨r / 4, by omega⟩ := by
        apply Fin.ext; change ((40 * s + r) / 4) % 10 = r / 4; omega
      have hpos_eq : cur3.val[off.val + r]'(by omega) = cur3.val[pos]'(by omega) := rfl
      rw [hpos_eq, h32, h21, h10, hs2_i r hr16, he0 ⟨r / 4, by omega⟩, hcol]
      unfold Online.octet; rw [show r % 4 = (40 * s + r) % 4 by omega]
    · by_cases hr32 : r < 32
      · have h32 : cur3.val[pos]'(by omega) = cur2.val[pos]'(by omega) := by
          simp only [hcur3_v]; exact getElem_splice_out _ _ _ _ pos (by omega) (by omega) (by omega) (by omega) (Or.inl (by omega))
        have h21 : cur2.val[pos]'(by omega) = s4.val[r - 16]'(by omega) := by
          simp only [hcur2_v]
          have := getElem_splice_in cur1.val s4.val e16.val e32.val pos (by omega) (by omega) (by omega) (by omega) (by omega)
          simpa only [show pos - e16.val = r - 16 by omega] using this
        have hcol : Fin.ofNat 10 ((40 * s + r) / 4) = ⟨4 + (r - 16) / 4, by omega⟩ := by
          apply Fin.ext; change ((40 * s + r) / 4) % 10 = 4 + (r - 16) / 4; omega
        have hpos_eq : cur3.val[off.val + r]'(by omega) = cur3.val[pos]'(by omega) := rfl
        rw [hpos_eq, h32, h21, hs4_i (r - 16) (by omega), he1 ⟨(r - 16) / 4, by omega⟩, hcol]
        unfold Online.octet; rw [show (r - 16) % 4 = (40 * s + r) % 4 by omega]
      · have h32 : cur3.val[pos]'(by omega) = s6.val[r - 32]'(by omega) := by
          simp only [hcur3_v]
          have := getElem_splice_in cur2.val s6.val e32.val e40.val pos (by omega) (by omega) (by omega) (by omega) (by omega)
          simpa only [show pos - e32.val = r - 32 by omega] using this
        have hcol : Fin.ofNat 10 ((40 * s + r) / 4) = ⟨8 + (r - 32) / 4, by omega⟩ := by
          apply Fin.ext; change ((40 * s + r) / 4) % 10 = 8 + (r - 32) / 4; omega
        have hlt2 : (r - 32) / 4 < 2 := by omega
        have hpos_eq : cur3.val[off.val + r]'(by omega) = cur3.val[pos]'(by omega) := rfl
        rw [hpos_eq, h32, hs6_i (r - 32) (by omega),
            he2 ⟨(r - 32) / 4, hlt2⟩, hcol]
        unfold Online.octet; rw [show (r - 32) % 4 = (40 * s + r) % 4 by omega]

/-- Helper: evaluate `w0, w1, w2` for an active folded subtree (`sid < 2048`, `start = 1024 * sid`),
returning the individual step witnesses for clean rewriting in both `commit_folded_g` and `subtree_folded_leaves_g`. -/
private theorem eval_folded_w012_steps (hrev : U32ReverseBitsExactSpec) (hrev8 : U8ReverseBitsExactSpec)
    (shared : f5w24_prover.SharedLoPoints) (hsh : SharedLoPointsInv 1024 shared)
    (dom : f5w24_prover.BlockDomainF5) (hdom_sh : BlockDomainShape 1024 dom)
    (col10 : Fin 10 → Online.Folded)
    (q1_packed : Array (Array M31x4 256#usize) 3#usize) (hpack : Q1PackedInv col10 q1_packed)
    (sid : ℕ) (hsid : sid < 2048) (start : Usize) (hstart : start.val = 1024 * sid)
    (w0 w1 w2 scratch : alloc.vec.Vec M31x4)
    (hw0 : w0.val.length = 1024) (hw1 : w1.val.length = 1024)
    (hw2 : w2.val.length = 1024) (hscr : scratch.val.length = 1024) :
    ∃ (dom1 : f5w24_prover.BlockDomainF5)
      (sw0 ss0 o0 os1 : Slice M31x4) (bw0 bs0 : Slice M31x4 → alloc.vec.Vec M31x4)
      (sw1 ss1 o1 os2 : Slice M31x4) (bw1 bs1 : Slice M31x4 → alloc.vec.Vec M31x4)
      (sw2 ss2 o2 os3 : Slice M31x4) (bw2 bs2 : Slice M31x4 → alloc.vec.Vec M31x4),
      f5w24_prover.BlockDomainF5.fill_block dom shared start = Result.ok dom1 ∧
      BlockDomainShape 1024 dom1 ∧
      alloc.vec.Vec.deref_mut w0 = (sw0, bw0) ∧
      alloc.vec.Vec.deref_mut scratch = (ss0, bs0) ∧
      f5w24_prover.BlockDomainF5.eval_256_m31x4 dom1 (q1_packed.val[0]'(by rw [q1_packed.property]; decide)) sw0 ss0 = Result.ok (o0, os1) ∧
      alloc.vec.Vec.deref_mut w1 = (sw1, bw1) ∧
      alloc.vec.Vec.deref_mut (bs0 os1) = (ss1, bs1) ∧
      f5w24_prover.BlockDomainF5.eval_256_m31x4 dom1 (q1_packed.val[1]'(by rw [q1_packed.property]; decide)) sw1 ss1 = Result.ok (o1, os2) ∧
      alloc.vec.Vec.deref_mut w2 = (sw2, bw2) ∧
      alloc.vec.Vec.deref_mut (bs1 os2) = (ss2, bs2) ∧
      f5w24_prover.BlockDomainF5.eval_256_m31x4 dom1 (q1_packed.val[2]'(by rw [q1_packed.property]; decide)) sw2 ss2 = Result.ok (o2, os3) ∧
      ∃ (hw0' : (bw0 o0).val.length = 1024) (hw1' : (bw1 o1).val.length = 1024) (hw2' : (bw2 o2).val.length = 1024),
      (bs2 os3).val.length = 1024 ∧
      ∀ (k : ℕ) (hk : k < 256) (s : ℕ) (hs : s < 4),
        let idx := 4 * k + s
        let v0 := (bw0 o0).val[idx]'(by omega)
        let v1 := (bw1 o1).val[idx]'(by omega)
        let v2 := (bw2 o2).val[idx]'(by omega)
        CanonM31x4 v0 ∧ CanonM31x4 v1 ∧ CanonM31x4 v2 ∧
        (∀ l : Fin 4, absM31x4 v0 l = Online.foldedAt ⟨256 * sid + k, by have := sound_N_eq'; omega⟩ (col10 ⟨l.val, by omega⟩) s) ∧
        (∀ l : Fin 4, absM31x4 v1 l = Online.foldedAt ⟨256 * sid + k, by have := sound_N_eq'; omega⟩ (col10 ⟨4 + l.val, by omega⟩) s) ∧
        (∀ l : Fin 2, absM31x4 v2 ⟨l.val, by omega⟩ = Online.foldedAt ⟨256 * sid + k, by have := sound_N_eq'; omega⟩ (col10 ⟨8 + l.val, by omega⟩) s) := by
  have hN := sound_N_eq'
  obtain ⟨dom1, hfill, hdom1⟩ :=
    block_domain_fill_block_refines hrev 1024 (Or.inr rfl) dom hdom_sh shared hsh start ⟨sid, hstart⟩ (by omega)
  let a0 := q1_packed.val[0]'(by rw [q1_packed.property]; decide)
  let a1 := q1_packed.val[1]'(by rw [q1_packed.property]; decide)
  let a2 := q1_packed.val[2]'(by rw [q1_packed.property]; decide)
  obtain ⟨sw0, bw0, hdw0, hsw0_v, hbw0⟩ := vec_deref_mut_ok w0
  obtain ⟨ss0, bs0, hds0, hss0_v, hbs0⟩ := vec_deref_mut_ok scratch
  obtain ⟨o0, os1, hev0, ho0_l, hos1_l, ho0_i⟩ :=
    block_domain_eval_256_m31x4_refines hrev8 1024 start.val (Or.inr rfl) ⟨sid, hstart⟩ dom1 hdom1 a0
      (fun j => (hpack 0 j).1) sw0 ss0 (by rw [hsw0_v]; exact hw0) (by rw [hss0_v]; exact hscr)
  obtain ⟨sw1, bw1, hdw1, hsw1_v, hbw1⟩ := vec_deref_mut_ok w1
  obtain ⟨ss1, bs1, hds1, hss1_v, hbs1⟩ := vec_deref_mut_ok (bs0 os1)
  obtain ⟨o1, os2, hev1, ho1_l, hos2_l, ho1_i⟩ :=
    block_domain_eval_256_m31x4_refines hrev8 1024 start.val (Or.inr rfl) ⟨sid, hstart⟩ dom1 hdom1 a1
      (fun j => (hpack 1 j).1) sw1 ss1 (by rw [hsw1_v]; exact hw1) (by rw [hss1_v, hbs0]; exact hos1_l)
  obtain ⟨sw2, bw2, hdw2, hsw2_v, hbw2⟩ := vec_deref_mut_ok w2
  obtain ⟨ss2, bs2, hds2, hss2_v, hbs2⟩ := vec_deref_mut_ok (bs1 os2)
  obtain ⟨o2, os3, hev2, ho2_l, hos3_l, ho2_i⟩ :=
    block_domain_eval_256_m31x4_refines hrev8 1024 start.val (Or.inr rfl) ⟨sid, hstart⟩ dom1 hdom1 a2
      (fun j => (hpack 2 j).1) sw2 ss2 (by rw [hsw2_v]; exact hw2) (by rw [hss2_v, hbs1]; exact hos2_l)
  have hw0'_v : (bw0 o0).val = o0.val := hbw0 o0
  have hw1'_v : (bw1 o1).val = o1.val := hbw1 o1
  have hw2'_v : (bw2 o2).val = o2.val := hbw2 o2
  have hscr'_v : (bs2 os3).val = os3.val := hbs2 os3
  refine ⟨dom1, sw0, ss0, o0, os1, bw0, bs0, sw1, ss1, o1, os2, bw1, bs1, sw2, ss2, o2, os3, bw2, bs2,
    hfill, hdom1.shape, hdw0, hds0, hev0, hdw1, hds1, hev1, hdw2, hds2, hev2,
    by rw [hw0'_v]; exact ho0_l, by rw [hw1'_v]; exact ho1_l, by rw [hw2'_v]; exact ho2_l,
    by rw [hscr'_v]; exact hos3_l, ?_⟩
  intro k hk s hs
  have hidx : 4 * k + s < 1024 := by omega
  have hu_lt : 256 * sid + k < V2.Sound.N / 4 := by omega
  have hfib : start.val + (4 * k + s) = 4 * (256 * sid + k) + s := by omega
  obtain ⟨hc0, ha0_i⟩ := ho0_i (4 * k + s) hidx
  obtain ⟨hc1, ha1_i⟩ := ho1_i (4 * k + s) hidx
  obtain ⟨hc2, ha2_i⟩ := ho2_i (4 * k + s) hidx
  refine ⟨by simpa only [hw0'_v] using hc0, by simpa only [hw1'_v] using hc1, by simpa only [hw2'_v] using hc2,
    ?_, ?_, ?_⟩
  · intro l
    have h1 : absM31x4 ((bw0 o0).val[4 * k + s]'(by rw [hw0'_v]; omega)) l = absM31x4 (o0.val[4 * k + s]'(by omega)) l := by
      simp only [hw0'_v]
    rw [h1, ha0_i l, Online.foldedAt, ite_eq_left hu_lt]
    apply Finset.sum_congr rfl; intro j _
    have hp0 : absM31x4 (a0.val[j.val]'(by rw [a0.property]; exact j.isLt)) l =
        if hlt : 4 * (0 : Fin 3).val + l.val < 10 then col10 ⟨4 * (0 : Fin 3).val + l.val, hlt⟩ j else 0 := (hpack 0 j).2 l
    rw [hp0, dite_eq_left (by omega : 4 * (0 : Fin 3).val + l.val < 10)]
    have hci : (⟨4 * (0 : Fin 3).val + l.val, by omega⟩ : Fin 10) = ⟨l.val, by omega⟩ := Fin.ext (by simp)
    rw [hci]; simp only [fibreX0, sqMap, hfib]
  · intro l
    have h1 : absM31x4 ((bw1 o1).val[4 * k + s]'(by rw [hw1'_v]; omega)) l = absM31x4 (o1.val[4 * k + s]'(by omega)) l := by
      simp only [hw1'_v]
    rw [h1, ha1_i l, Online.foldedAt, ite_eq_left hu_lt]
    apply Finset.sum_congr rfl; intro j _
    have hp1 : absM31x4 (a1.val[j.val]'(by rw [a1.property]; exact j.isLt)) l =
        if hlt : 4 * (1 : Fin 3).val + l.val < 10 then col10 ⟨4 * (1 : Fin 3).val + l.val, hlt⟩ j else 0 := (hpack 1 j).2 l
    rw [hp1, dite_eq_left (by omega : 4 * (1 : Fin 3).val + l.val < 10)]
    have hci : (⟨4 * (1 : Fin 3).val + l.val, by omega⟩ : Fin 10) = ⟨4 + l.val, by omega⟩ := Fin.ext (by simp)
    rw [hci]; simp only [fibreX0, sqMap, hfib]
  · intro l
    have h1 : absM31x4 ((bw2 o2).val[4 * k + s]'(by rw [hw2'_v]; omega)) ⟨l.val, by omega⟩ =
        absM31x4 (o2.val[4 * k + s]'(by omega)) ⟨l.val, by omega⟩ := by
      simp only [hw2'_v]
    rw [h1, ha2_i ⟨l.val, by omega⟩, Online.foldedAt, ite_eq_left hu_lt]
    apply Finset.sum_congr rfl; intro j _
    have hp2 : absM31x4 (a2.val[j.val]'(by rw [a2.property]; exact j.isLt)) ⟨l.val, by omega⟩ =
        if hlt : 4 * (2 : Fin 3).val + l.val < 10 then col10 ⟨4 * (2 : Fin 3).val + l.val, hlt⟩ j else 0 := (hpack 2 j).2 ⟨l.val, by omega⟩
    rw [hp2, dite_eq_left (by omega : 4 * (2 : Fin 3).val + l.val < 10)]
    have hci : (⟨4 * (2 : Fin 3).val + l.val, by omega⟩ : Fin 10) = ⟨8 + l.val, by omega⟩ := Fin.ext (by simp)
    rw [hci]; simp only [fibreX0, sqMap, hfib]

/-- Helper: match hashed active folded leaf bytes to `foldedLeafDigest`. -/
private theorem active_folded_leaf_eq (O : Bytes → Block) (salt_seed : Block)
    (col10 : Fin 10 → Online.Folded) (sid : ℕ) (hsid : sid < 2048)
    (lb : alloc.vec.Vec U8) (hlb_l : lb.val.length = 256 * 160)
    (hlb_i : ∀ (k : ℕ) (hk : k < 256) (b : ℕ) (hb : b < 160),
      (lb.val[160 * k + b]'(by omega)).val.toUInt8 =
        Online.octet (Online.foldedAt ⟨256 * sid + k, by have := sound_N_eq'; omega⟩
          (col10 (Fin.ofNat 10 (b / 4))) (b / 40)) b)
    (u : ℕ) (hu : u < 256) :
    leafDigest O 114#u8 salt_seed (256 * sid + u) (ProverRefine2.bytes (lb.val.slice (160 * u) (160 * (u + 1)))) =
      foldedLeafDigest O salt_seed col10 (256 * sid + u) := by
  have hN := sound_N_eq'
  have hu_n : 256 * sid + u < V2.Sound.N := by omega
  simp only [foldedLeafDigest, hu_n, ↓reduceDIte]
  apply congrArg (leafDigest O 114#u8 salt_seed (256 * sid + u))
  apply List.ext_getElem
  · simp only [ProverRefine2.bytes, List.length_map,
      list_length_slice lb.val (160 * u) (160 * (u + 1)) (by omega) (by omega),
      foldedLeafBytes, List.length_ofFn]; omega
  · intro b hb1 hb2
    have hb : b < 160 := by simp only [foldedLeafBytes, List.length_ofFn] at hb2; exact hb2
    simp only [ProverRefine2.bytes, List.getElem_map, foldedLeafBytes, List.getElem_ofFn]
    have hget := list_getElem_slice lb.val (160 * u) (160 * (u + 1)) b (by omega) (by omega) (by omega)
    rw [hget]; exact hlb_i u hu b hb

/-! ### 3. `commit_folded_g` (`fast_sha = true`) and `subtree_folded_leaves_g` (`fast_sha = true`) -/

/-- **Headline folded-G commitment refinement**: `commit_folded_g` (`fast_sha = true`) produces
a `PrunedArityTree` satisfying `TreeCommitted O (foldedLeafDigest O salt_seed (foldedCol10 q1 hq1))`. -/
theorem commit_folded_g_refines {H : Type} (inst : aspis_core.digest.Digest32 H) (hash : H)
    (O : Bytes → Block) (hO : SingleOracle inst hash O)
    (htr : TryReserveExactSpec) (htrunc : VecTruncateSpec)
    (hrev : U32ReverseBitsExactSpec) (hrev8 : U8ReverseBitsExactSpec)
    (shared : f5w24_prover.SharedLoPoints) (hsh : SharedLoPointsInv 1024 shared)
    (q1 : Slice Decic) (hq1 : q1.val.length = 256)
    (hcan : ∀ j : Fin 256, CanonG (q1.val[j.val]'(by rw [hq1]; exact j.isLt)))
    (salt_seed : Block) :
    ∃ tree : f5w24_prover.PrunedArityTree,
      f5w24_prover.commit_folded_g inst hash true shared q1 salt_seed =
        Result.ok (core.result.Result.Ok tree) ∧
      TreeCommitted O (foldedLeafDigest O salt_seed (foldedCol10 q1 hq1)) tree := by
  have hN := sound_N_eq'
  let col10 := foldedCol10 q1 hq1
  let leaves := foldedLeafDigest O salt_seed col10
  obtain ⟨packed, hpack_ok, hpack_inv⟩ := pack_q1_g_coeffs_refines q1 hq1 hcan
  have hcl_blk : (Array.Insts.CoreMarkerCopy 32#usize core.marker.CopyU8).cloneInst.clone zeroBlock = Result.ok zeroBlock := by
    have hu : ∀ b : U8, core.clone.CloneU8.clone b = Result.ok b := fun _ => rfl
    change (core.clone.CloneArray 32#usize core.clone.CloneU8).clone zeroBlock = Result.ok zeroBlock
    unfold core.clone.CloneArray; dsimp only
    obtain ⟨a', ha', heq⟩ := spec_elim (core.array.CloneArray.clone_spec core.clone.CloneU8 zeroBlock (fun b _ => hu b))
    rw [ha', ← heq]
  obtain ⟨top0, htop0_ok, htop0_v⟩ := heap_filled_ok _ htr .block32 8192#usize (by decide) zeroBlock hcl_blk
  have htop0_l : top0.val.length = 8192 := by rw [htop0_v, List.length_replicate]; rfl
  obtain ⟨dom0, hdom0_ok, hdom0_sh⟩ := block_domain_new_refines htr shared.len (Or.inr hsh.len_eq)
  rw [hsh.len_eq] at hdom0_sh
  obtain ⟨mxz, hmxz, _⟩ := m31x4_zero_refines
  obtain ⟨w_init, hw_ok, hw_v⟩ := vec_from_elem_m31x4_ok mxz shared.len
  have hw_l : w_init.val.length = 1024 := by rw [hw_v, List.length_replicate, hsh.len_eq]
  obtain ⟨lb0, hlb0_ok, hlb0_v⟩ := vec_from_elem_u8_ok 0#u8 (Usize.wrapping_mul 256#usize 160#usize)
  have hlb0_l : lb0.val.length = 256 * 160 := by
    rw [hlb0_v, List.length_replicate, Usize.wrapping_mul_val_eq, UScalar.size_def]
    exact Nat.mod_eq_of_lt (usize_lt_pow_w _ (by decide))
  obtain ⟨sub0, hsub0_ok, hsub0_v⟩ := vec_from_elem_block_ok zeroBlock 256#usize
  have hsub0_l : sub0.val.length = 256 := by rw [hsub0_v, List.length_replicate]; rfl
  have hsb8 : (UScalar.cast .U32 f5w24_prover.SUBTREE_BITS).val = 8 := by
    unfold f5w24_prover.SUBTREE_BITS
    rw [UScalar.cast_val_mod_pow_of_inBounds_eq _ _ (by decide)]; rfl
  let active_subtrees := Usize.wrapping_shr (Usize.wrapping_shr 2097152#usize 2#u32) (UScalar.cast .U32 f5w24_prover.SUBTREE_BITS)
  have hact_val : active_subtrees.val = 2048 := by
    have h1 : (Usize.wrapping_shr 2097152#usize 2#u32).val = 524288 := by
      rw [usize_shr_val _ _ (by decide)]; decide
    rw [usize_shr_val _ _ (by omega), h1, hsb8]; decide
  -- Scatter loop for commit_folded_g_loop0_loop0
  have hscatter_cfg : ∀ (sid : ℕ) (hsid : sid < 2048)
      (w0 w1 w2 : alloc.vec.Vec M31x4)
      (hw0 : w0.val.length = 1024) (hw1 : w1.val.length = 1024) (hw2 : w2.val.length = 1024)
      (hw_i : ∀ (k : ℕ) (hk : k < 256) (s : ℕ) (hs : s < 4),
        let idx := 4 * k + s
        let v0 := w0.val[idx]'(by omega); let v1 := w1.val[idx]'(by omega); let v2 := w2.val[idx]'(by omega)
        CanonM31x4 v0 ∧ CanonM31x4 v1 ∧ CanonM31x4 v2 ∧
        (∀ l : Fin 4, absM31x4 v0 l = Online.foldedAt ⟨256 * sid + k, by omega⟩ (col10 ⟨l.val, by omega⟩) s) ∧
        (∀ l : Fin 4, absM31x4 v1 l = Online.foldedAt ⟨256 * sid + k, by omega⟩ (col10 ⟨4 + l.val, by omega⟩) s) ∧
        (∀ l : Fin 2, absM31x4 v2 ⟨l.val, by omega⟩ = Online.foldedAt ⟨256 * sid + k, by omega⟩ (col10 ⟨8 + l.val, by omega⟩) s))
      (lb_in : alloc.vec.Vec U8) (hlb_in : lb_in.val.length = 256 * 160),
      ∃ lb_out : alloc.vec.Vec U8,
        f5w24_prover.commit_folded_g_loop0_loop0 160#usize { start := 0#usize, «end» := 256#usize }
          w0 w1 w2 lb_in = Result.ok lb_out ∧
        ∃ hlb_out : lb_out.val.length = 256 * 160,
        ∀ (k : ℕ) (hk : k < 256) (b : ℕ) (hb : b < 160),
          (lb_out.val[160 * k + b]'(by omega)).val.toUInt8 =
            Online.octet (Online.foldedAt ⟨256 * sid + k, by omega⟩ (col10 (Fin.ofNat 10 (b / 4))) (b / 40)) b := by
    intro sid hsid w0 w1 w2 hw0 hw1 hw2 hw_i lb_in hlb_in
    have hinner : ∀ (k : Usize) (hk : k.val < 256) (base : Usize) (hbase : base.val = k.val * 160)
        (rem : ℕ) (s : Usize) (_ : s.val + rem = 4) (cur : alloc.vec.Vec U8) (hcur_l : cur.val.length = 256 * 160)
        (hprev : ∀ (k0 : ℕ) (hk0 : k0 < 256) (b : ℕ) (hb : b < 160),
          (k0 < k.val ∨ (k0 = k.val ∧ b < 40 * s.val)) →
          (cur.val[160 * k0 + b]'(by omega)).val.toUInt8 =
            Online.octet (Online.foldedAt ⟨256 * sid + k0, by omega⟩ (col10 (Fin.ofNat 10 (b / 4))) (b / 40)) b),
        ∃ out : alloc.vec.Vec U8,
          f5w24_prover.commit_folded_g_loop0_loop0_loop0 { start := s, «end» := 4#usize }
            w0 w1 w2 cur k base = Result.ok out ∧
          ∃ hout_l : out.val.length = 256 * 160,
          ∀ (k0 : ℕ) (hk0 : k0 < 256) (b : ℕ) (hb : b < 160),
            k0 ≤ k.val →
            (out.val[160 * k0 + b]'(by omega)).val.toUInt8 =
              Online.octet (Online.foldedAt ⟨256 * sid + k0, by omega⟩ (col10 (Fin.ofNat 10 (b / 4))) (b / 40)) b := by
      intro k hk base hbase rem; induction rem with
      | zero =>
        intro s hs cur hcur_l hprev
        have hseq : s = 4#usize := UScalar.val_eq_imp _ _ (by change s.val = 4; omega)
        refine ⟨cur, ?_, hcur_l, fun k0 hk0 b hb hle => hprev k0 hk0 b hb (by omega)⟩
        rw [hseq]
        conv_lhs => unfold f5w24_prover.commit_folded_g_loop0_loop0_loop0; rw [loop]
        have hbody : f5w24_prover.commit_folded_g_loop0_loop0_loop0.body w0 w1 w2 k base
            { start := 4#usize, «end» := 4#usize } cur = Result.ok (ControlFlow.done cur) := by
          unfold f5w24_prover.commit_folded_g_loop0_loop0_loop0.body; rw [usize_step_next_eq_w, prod_bind_ok]
        dsimp only; rw [hbody, rok_bind]
      | succ rem ih =>
        intro s hs cur hcur_l hprev
        have hs_lt : s.val < 4 := by omega
        let s1 : Usize := UScalar.ofNatCore (s.val + 1) (usize_lt_pow_w _ (by omega))
        have hs1 : s1.val = s.val + 1 := rfl
        have hnext := usize_step_next_lt_w s 4#usize (by change s.val < 4; exact hs_lt) (by decide)
        let idx := Usize.wrapping_add (Usize.wrapping_mul 4#usize k) s
        have hidx : idx.val = 4 * k.val + s.val := by
          have hm : (Usize.wrapping_mul 4#usize k).val = 4 * k.val := by
            rw [Usize.wrapping_mul_val_eq, UScalar.size_def]; exact Nat.mod_eq_of_lt (usize_lt_pow_w _ (by change 4 * k.val ≤ 2 ^ 31; omega))
          rw [Usize.wrapping_add_val_eq, UScalar.size_def, hm]; exact Nat.mod_eq_of_lt (usize_lt_pow_w _ (by omega))
        let off := Usize.wrapping_add base (Usize.wrapping_mul 40#usize s)
        have hoff : off.val = k.val * 160 + 40 * s.val := by
          have hm : (Usize.wrapping_mul 40#usize s).val = 40 * s.val := by
            rw [Usize.wrapping_mul_val_eq, UScalar.size_def]; exact Nat.mod_eq_of_lt (usize_lt_pow_w _ (by change 40 * s.val ≤ 2 ^ 31; omega))
          rw [Usize.wrapping_add_val_eq, UScalar.size_def, hbase, hm]; exact Nat.mod_eq_of_lt (usize_lt_pow_w _ (by omega))
        have hmx0 := vec_index_usize_eq w0 idx (by omega)
        have hmx1 := vec_index_usize_eq w1 idx (by omega)
        have hmx2 := vec_index_usize_eq w2 idx (by omega)
        obtain ⟨hc0, hc1, hc2, he0, he1, he2⟩ := hw_i k.val hk s.val hs_lt
        obtain ⟨ss1, ss2, b0, ss3, ss4, b1, ss5, ss6, b2,
          hm0, hst0, hm1, hst1, hm2, hst2, hcur3_l, hcur3_out, hcur3_in⟩ :=
          folded_point_scatter_step col10 (256 * sid) (by omega) k.val s.val hk hs_lt
            (w0.val[idx.val]'(by omega)) (w1.val[idx.val]'(by omega)) (w2.val[idx.val]'(by omega))
            (by simpa only [hidx] using hc0) (by simpa only [hidx] using hc1) (by simpa only [hidx] using hc2)
            (fun l => by simpa only [hidx] using he0 l)
            (fun l => by simpa only [hidx] using he1 l)
            (fun l => by simpa only [hidx] using he2 l)
            cur hcur_l off hoff
        let cur3 := b2 ss6
        have hcur3_l' : cur3.val.length = 256 * 160 := hcur3_l
        have hprev1 : ∀ (k0 : ℕ) (hk0 : k0 < 256) (b : ℕ) (hb : b < 160),
            (k0 < k.val ∨ (k0 = k.val ∧ b < 40 * s1.val)) →
            (cur3.val[160 * k0 + b]'(by omega)).val.toUInt8 =
              Online.octet (Online.foldedAt ⟨256 * sid + k0, by omega⟩ (col10 (Fin.ofNat 10 (b / 4))) (b / 40)) b := by
          intro k0 hk0 b hb hcond
          by_cases hme : k0 = k.val ∧ 40 * s.val ≤ b ∧ b < 40 * s.val + 40
          · rcases hme with ⟨rfl, hlo_b, hhi_b⟩
            have hdiv : b / 40 = s.val := by omega
            have hpos : 160 * k.val + b = off.val + (b - 40 * s.val) := by omega
            have h1 := hcur3_in (b - 40 * s.val) (by omega)
            rw [show 40 * s.val + (b - 40 * s.val) = b by omega] at h1
            have hel : cur3.val[160 * k.val + b]'(by omega) = cur3.val[off.val + (b - 40 * s.val)]'(by omega) := by
              simp only [hpos]
            rw [hel, h1, hdiv]
          · rw [hcur3_out (160 * k0 + b) (by omega) (by omega)]
            exact hprev k0 hk0 b hb (by omega)
        obtain ⟨out, hrest, h1, h2⟩ := ih s1 (by omega) cur3 hcur3_l hprev1
        refine ⟨out, ?_, h1, h2⟩
        have hbody : f5w24_prover.commit_folded_g_loop0_loop0_loop0.body w0 w1 w2 k base
            { start := s, «end» := 4#usize } cur =
            Result.ok (ControlFlow.cont ({ start := s1, «end» := 4#usize }, cur3)) := by
          unfold f5w24_prover.commit_folded_g_loop0_loop0_loop0.body
          rw [hnext, prod_bind_ok]; dsimp only
          rw [rlift_bind, rlift_bind, rlift_bind, rlift_bind,
              hmx0, rok_bind, rlift_bind, hm0, prod_bind_ok, hst0, rok_bind,
              hmx1, rok_bind, rlift_bind, rlift_bind, hm1, prod_bind_ok, hst1, rok_bind,
              hmx2, rok_bind, rlift_bind, rlift_bind, hm2, prod_bind_ok, hst2, rok_bind]
        conv_lhs => unfold f5w24_prover.commit_folded_g_loop0_loop0_loop0; rw [loop]
        dsimp only; rw [hbody, rok_bind]; exact hrest
    have houter : ∀ (rem : ℕ) (k : Usize) (_ : k.val + rem = 256) (cur : alloc.vec.Vec U8)
        (hcur_l : cur.val.length = 256 * 160)
        (hprev : ∀ (k0 : ℕ) (hk0 : k0 < k.val) (b : ℕ) (hb : b < 160),
          (cur.val[160 * k0 + b]'(by omega)).val.toUInt8 =
            Online.octet (Online.foldedAt ⟨256 * sid + k0, by omega⟩ (col10 (Fin.ofNat 10 (b / 4))) (b / 40)) b),
        ∃ out : alloc.vec.Vec U8,
          f5w24_prover.commit_folded_g_loop0_loop0 160#usize { start := k, «end» := 256#usize }
            w0 w1 w2 cur = Result.ok out ∧
          ∃ hout_l : out.val.length = 256 * 160,
          ∀ (k0 : ℕ) (hk0 : k0 < 256) (b : ℕ) (hb : b < 160),
            (out.val[160 * k0 + b]'(by omega)).val.toUInt8 =
              Online.octet (Online.foldedAt ⟨256 * sid + k0, by omega⟩ (col10 (Fin.ofNat 10 (b / 4))) (b / 40)) b := by
      intro rem; induction rem with
      | zero =>
        intro k hk cur hcur_l hprev
        have hkeq : k = 256#usize := UScalar.val_eq_imp _ _ (by change k.val = 256; omega)
        refine ⟨cur, ?_, hcur_l, fun k0 hk0 b hb => hprev k0 (by omega) b hb⟩
        rw [hkeq]
        conv_lhs => unfold f5w24_prover.commit_folded_g_loop0_loop0; rw [loop]
        have hbody : f5w24_prover.commit_folded_g_loop0_loop0.body 160#usize w0 w1 w2
            { start := 256#usize, «end» := 256#usize } cur = Result.ok (ControlFlow.done cur) := by
          unfold f5w24_prover.commit_folded_g_loop0_loop0.body; rw [usize_step_next_eq_w, prod_bind_ok]
        dsimp only; rw [hbody, rok_bind]
      | succ rem ih =>
        intro k hk cur hcur_l hprev
        have hk_lt : k.val < 256 := by omega
        let k1 : Usize := UScalar.ofNatCore (k.val + 1) (usize_lt_pow_w _ (by omega))
        have hk1 : k1.val = k.val + 1 := rfl
        have hnext := usize_step_next_lt_w k 256#usize (by change k.val < 256; exact hk_lt) (by decide)
        let base := Usize.wrapping_mul k 160#usize
        have hbase : base.val = k.val * 160 := by
          rw [Usize.wrapping_mul_val_eq, UScalar.size_def]; exact Nat.mod_eq_of_lt (usize_lt_pow_w _ (by change k.val * 160 ≤ 2 ^ 31; omega))
        obtain ⟨cur1, hin, hcur1_l, hcur1_i⟩ :=
          hinner k hk_lt base hbase 4 0#usize (by change 0 + 4 = 4; rfl) cur hcur_l
            (fun k0 hk0 b hb hcond => by
              rcases hcond with hlt | ⟨_, h0⟩
              · exact hprev k0 hlt b hb
              · change b < 40 * 0 at h0; omega)
        obtain ⟨out, hrest, h1, h2⟩ := ih k1 (by omega) cur1 hcur1_l (fun k0 hk0 b hb => hcur1_i k0 (by omega) b hb (by omega))
        refine ⟨out, ?_, h1, h2⟩
        have hbody : f5w24_prover.commit_folded_g_loop0_loop0.body 160#usize w0 w1 w2
            { start := k, «end» := 256#usize } cur =
            Result.ok (ControlFlow.cont ({ start := k1, «end» := 256#usize }, cur1)) := by
          unfold f5w24_prover.commit_folded_g_loop0_loop0.body
          rw [hnext, prod_bind_ok]; dsimp only
          rw [rlift_bind, hin, rok_bind]
        conv_lhs => unfold f5w24_prover.commit_folded_g_loop0_loop0; rw [loop]
        dsimp only; rw [hbody, rok_bind]; exact hrest
    exact houter 256 0#usize (by change 0 + 256 = 256; rfl) lb_in hlb_in (fun _ h => by change _ < 0 at h; omega)
  -- Outer loop over all 8192 subtrees (active < 2048, inactive ≥ 2048)
  let zero_buf : Array U8 160#usize := Array.repeat 160#usize 0#u8
  have hmain : ∀ (rem : ℕ) (sid : Usize) (_ : sid.val + rem = 8192)
      (tcur : alloc.vec.Vec Block) (dcur : f5w24_prover.BlockDomainF5)
      (w0 w1 w2 scr : alloc.vec.Vec M31x4) (lbcur : alloc.vec.Vec U8) (subcur : alloc.vec.Vec Block)
      (ht_l : tcur.val.length = 8192) (hd_sh : BlockDomainShape 1024 dcur)
      (hw0 : w0.val.length = 1024) (hw1 : w1.val.length = 1024) (hw2 : w2.val.length = 1024)
      (hscr : scr.val.length = 1024) (hlb_l : lbcur.val.length = 256 * 160) (hsub_l : subcur.val.length = 256)
      (ht_i : ∀ (j : ℕ) (hj : j < sid.val), tcur.val[j]'(by omega) = fullMerkleLayer O leaves 8 j),
      ∃ top_out : alloc.vec.Vec Block,
        f5w24_prover.commit_folded_g_loop0 inst 256#usize 160#usize { start := sid, «end» := 8192#usize }
          hash true shared.len shared.lo_pts salt_seed packed tcur active_subtrees
          dcur w0 w1 w2 scr lbcur subcur zero_buf = Result.ok top_out ∧
        ∃ hto_l : top_out.val.length = 8192,
        ∀ (j : ℕ) (hj : j < 8192), top_out.val[j]'(by omega) = fullMerkleLayer O leaves 8 j := by
    intro rem; induction rem with
    | zero =>
      intro sid hsid tcur dcur w0 w1 w2 scr lbcur subcur ht_l _ _ _ _ _ _ _ ht_i
      have hseq : sid = 8192#usize := UScalar.val_eq_imp _ _ (by change sid.val = 8192; omega)
      refine ⟨tcur, ?_, ht_l, fun j hj => ht_i j (by omega)⟩
      rw [hseq]
      conv_lhs => unfold f5w24_prover.commit_folded_g_loop0; rw [loop]
      have hbody : f5w24_prover.commit_folded_g_loop0.body inst 256#usize 160#usize hash true shared.len shared.lo_pts
          salt_seed packed active_subtrees zero_buf { start := 8192#usize, «end» := 8192#usize }
          tcur dcur w0 w1 w2 scr lbcur subcur = Result.ok (ControlFlow.done tcur) := by
        unfold f5w24_prover.commit_folded_g_loop0.body; rw [usize_step_next_eq_w, prod_bind_ok]
      dsimp only; rw [hbody, rok_bind]
    | succ rem ih =>
      intro sid hsid tcur dcur w0 w1 w2 scr lbcur subcur ht_l hd_sh hw0 hw1 hw2 hscr hlb_l hsub_l ht_i
      have hsid_lt : sid.val < 8192 := by omega
      let sid1 : Usize := UScalar.ofNatCore (sid.val + 1) (usize_lt_pow_w _ (by omega))
      have hsid1 : sid1.val = sid.val + 1 := rfl
      have hnext := usize_step_next_lt_w sid 8192#usize (by change sid.val < 8192; exact hsid_lt) (by decide)
      let leaf_base := Usize.wrapping_shl sid (UScalar.cast .U32 f5w24_prover.SUBTREE_BITS)
      have hlb_val : leaf_base.val = 256 * sid.val := by
        rw [usize_shl_val _ _ (by omega) (by rw [hsb8]; omega), hsb8]; ring
      by_cases hact : sid < active_subtrees
      · have hsid_act : sid.val < 2048 := by have : sid.val < active_subtrees.val := hact; omega
        let start := Usize.wrapping_mul leaf_base 4#usize
        have hstart : start.val = 1024 * sid.val := by
          rw [Usize.wrapping_mul_val_eq, UScalar.size_def, hlb_val]
          change (256 * sid.val * 4) % 2 ^ UScalarTy.Usize.numBits = _
          rw [show 256 * sid.val * 4 = 1024 * sid.val by ring]
          exact Nat.mod_eq_of_lt (usize_lt_pow_w _ (by omega))
        have hsh_eq : ({ len := shared.len, lo_pts := shared.lo_pts } : f5w24_prover.SharedLoPoints) = shared := by
          cases shared; rfl
        have ha0 : Array.index_usize packed 0#usize = Result.ok (packed.val[0]'(by rw [packed.property]; decide)) :=
          array_index_usize_eq packed 0#usize (by rw [packed.property]; decide)
        have ha1 : Array.index_usize packed 1#usize = Result.ok (packed.val[1]'(by rw [packed.property]; decide)) :=
          array_index_usize_eq packed 1#usize (by rw [packed.property]; decide)
        have ha2 : Array.index_usize packed 2#usize = Result.ok (packed.val[2]'(by rw [packed.property]; decide)) :=
          array_index_usize_eq packed 2#usize (by rw [packed.property]; decide)
        obtain ⟨dom1, sw0, ss0, o0, os1, bw0, bs0, sw1, ss1, o1, os2, bw1, bs1, sw2, ss2, o2, os3, bw2, bs2,
          hfill, hdom1_sh, hdw0, hds0, hev0, hdw1, hds1, hev1, hdw2, hds2, hev2,
          hw0', hw1', hw2', hscr', hw_i⟩ :=
          eval_folded_w012_steps hrev hrev8 shared hsh dcur hd_sh col10 packed hpack_inv sid.val hsid_act start hstart
            w0 w1 w2 scr hw0 hw1 hw2 hscr
        obtain ⟨lb1, hsc_ok, hlb1_l, hlb1_i⟩ :=
          hscatter_cfg sid.val hsid_act (bw0 o0) (bw1 o1) (bw2 o2) hw0' hw1' hw2' hw_i lbcur hlb_l
        obtain ⟨ssub, bsub0, hdsub0, hssub_v, hbsub0⟩ := vec_deref_mut_ok subcur
        obtain ⟨ssub_h, hhash, hssub_hl, hssub_hi⟩ :=
          hash_folded_active_g_batch_refines O hO.fast salt_seed leaf_base (alloc.vec.Vec.deref lb1) ssub
            (by rw [hssub_v, hsub_l, hlb_val]; omega)
            (by rw [vec_deref_val, hlb1_l, hssub_v, hsub_l])
        let sub1 := bsub0 ssub_h
        obtain ⟨ssub1, bsub1, hdsub1, hssub1_v, hbsub1⟩ := vec_deref_mut_ok sub1
        obtain ⟨ssub2, hred, hssub2_l⟩ := reduce_subtree_root_fast_fullLayer inst hash O hO.fast leaves sid.val ssub1
          (by rw [hssub1_v, hbsub0, hssub_hl, hssub_v, hsub_l])
          (fun u hu => by
            have h1 : ssub1.val[u]'(by rw [hssub1_v, hbsub0, hssub_hl, hssub_v, hsub_l]; exact hu) =
                ssub_h.val[u]'(by rw [hssub_hl, hssub_v, hsub_l]; exact hu) := by
              simp only [hssub1_v, sub1, hbsub0]
            rw [h1, hssub_hi u (by rw [hssub_v, hsub_l]; exact hu), hlb_val, vec_deref_val]
            exact active_folded_leaf_eq O salt_seed col10 sid.val hsid_act lb1 hlb1_l hlb1_i u hu)
        obtain ⟨_, btop, htop_mut, _, htop_back⟩ := vec_index_mut_usize_ok tcur sid (by omega)
        let tcur1 := btop (fullMerkleLayer O leaves 8 sid.val)
        let sub2 := bsub1 ssub2
        have htcur1_v : tcur1.val = tcur.val.set sid.val (fullMerkleLayer O leaves 8 sid.val) := htop_back _
        have htcur1_l : tcur1.val.length = 8192 := by rw [htcur1_v, List.length_set, ht_l]
        have hsub2_l : sub2.val.length = 256 := by rw [hbsub1, hssub2_l]
        have ht1_i : ∀ (j : ℕ) (hj : j < sid1.val), tcur1.val[j]'(by omega) = fullMerkleLayer O leaves 8 j := by
          intro j hj
          by_cases heq : j = sid.val
          · subst heq; simp only [htcur1_v]; exact list_getElem_set_eq tcur.val sid.val sid.val _ (by omega) rfl
          · simp only [htcur1_v]; rw [list_getElem_set_ne tcur.val sid.val j _ (by omega) (Ne.symm heq)]; exact ht_i j (by omega)
        obtain ⟨top_out, hrest, h1, h2⟩ :=
          ih sid1 (by omega) tcur1 dom1 (bw0 o0) (bw1 o1) (bw2 o2) (bs2 os3) lb1 sub2
            htcur1_l hdom1_sh hw0' hw1' hw2' hscr' hlb1_l hsub2_l ht1_i
        refine ⟨top_out, ?_, h1, h2⟩
        have hbody : f5w24_prover.commit_folded_g_loop0.body inst 256#usize 160#usize hash true shared.len shared.lo_pts
            salt_seed packed active_subtrees zero_buf { start := sid, «end» := 8192#usize }
            tcur dcur w0 w1 w2 scr lbcur subcur =
            Result.ok (ControlFlow.cont ({ start := sid1, «end» := 8192#usize }, tcur1, dom1,
              bw0 o0, bw1 o1, bw2 o2, bs2 os3, lb1, sub2)) := by
          unfold f5w24_prover.commit_folded_g_loop0.body
          rw [hnext, prod_bind_ok]; dsimp only
          rw [rlift_bind, rlift_bind, ite_eq_left hact, rlift_bind, hsh_eq, hfill, rok_bind,
              ha0, rok_bind, hdw0, lift_prod_bind, hds0, lift_prod_bind, hev0, prod_bind_ok,
              ha1, rok_bind, hdw1, lift_prod_bind, hds1, lift_prod_bind, hev1, prod_bind_ok,
              ha2, rok_bind, hdw2, lift_prod_bind, hds2, lift_prod_bind, hev2, prod_bind_ok,
              hsc_ok, rok_bind]
          simp only [↓reduceIte]
          rw [hdsub0, lift_prod_bind, hhash, rok_bind, hdsub1, lift_prod_bind, hred, prod_bind_ok, htop_mut, prod_bind_ok]
        conv_lhs => unfold f5w24_prover.commit_folded_g_loop0; rw [loop]
        dsimp only; rw [hbody, rok_bind]; exact hrest
      · -- Inactive subtree: sid ≥ 2048, leaf_base ≥ N/4 = 524288
        have hsid_inact : 2048 ≤ sid.val := by
          have : ¬ sid.val < active_subtrees.val := hact; omega
        obtain ⟨ssub, bsub0, hdsub0, hssub_v, hbsub0⟩ := vec_deref_mut_ok subcur
        obtain ⟨ssub_h, hhash, hssub_hl, hssub_hi⟩ :=
          hash_folded_inactive_g_batch_refines O hO.fast salt_seed leaf_base ssub
            (by rw [hssub_v, hsub_l, hlb_val]; omega)
        let sub1 := bsub0 ssub_h
        obtain ⟨ssub1, bsub1, hdsub1, hssub1_v, hbsub1⟩ := vec_deref_mut_ok sub1
        obtain ⟨ssub2, hred, hssub2_l⟩ := reduce_subtree_root_fast_fullLayer inst hash O hO.fast leaves sid.val ssub1
          (by rw [hssub1_v, hbsub0, hssub_hl, hssub_v, hsub_l])
          (fun u hu => by
            have h1 : ssub1.val[u]'(by rw [hssub1_v, hbsub0, hssub_hl, hssub_v, hsub_l]; exact hu) =
                ssub_h.val[u]'(by rw [hssub_hl, hssub_v, hsub_l]; exact hu) := by
              simp only [hssub1_v, sub1, hbsub0]
            rw [h1, hssub_hi u (by rw [hssub_v, hsub_l]; exact hu), hlb_val]
            have hu_n : 256 * sid.val + u < V2.Sound.N := by omega
            simp only [leaves, foldedLeafDigest, hu_n, ↓reduceDIte]
            rw [foldedLeafBytes_inactive col10 (256 * sid.val + u) hu_n (by omega)])
        obtain ⟨_, btop, htop_mut, _, htop_back⟩ := vec_index_mut_usize_ok tcur sid (by omega)
        let tcur1 := btop (fullMerkleLayer O leaves 8 sid.val)
        let sub2 := bsub1 ssub2
        have htcur1_v : tcur1.val = tcur.val.set sid.val (fullMerkleLayer O leaves 8 sid.val) := htop_back _
        have htcur1_l : tcur1.val.length = 8192 := by rw [htcur1_v, List.length_set, ht_l]
        have hsub2_l : sub2.val.length = 256 := by rw [hbsub1, hssub2_l]
        have ht1_i : ∀ (j : ℕ) (hj : j < sid1.val), tcur1.val[j]'(by omega) = fullMerkleLayer O leaves 8 j := by
          intro j hj
          by_cases heq : j = sid.val
          · subst heq; simp only [htcur1_v]; exact list_getElem_set_eq tcur.val sid.val sid.val _ (by omega) rfl
          · simp only [htcur1_v]; rw [list_getElem_set_ne tcur.val sid.val j _ (by omega) (Ne.symm heq)]; exact ht_i j (by omega)
        obtain ⟨top_out, hrest, h1, h2⟩ :=
          ih sid1 (by omega) tcur1 dcur w0 w1 w2 scr lbcur sub2
            htcur1_l hd_sh hw0 hw1 hw2 hscr hlb_l hsub2_l ht1_i
        refine ⟨top_out, ?_, h1, h2⟩
        have hbody : f5w24_prover.commit_folded_g_loop0.body inst 256#usize 160#usize hash true shared.len shared.lo_pts
            salt_seed packed active_subtrees zero_buf { start := sid, «end» := 8192#usize }
            tcur dcur w0 w1 w2 scr lbcur subcur =
            Result.ok (ControlFlow.cont ({ start := sid1, «end» := 8192#usize }, tcur1, dcur,
              w0, w1, w2, scr, lbcur, sub2)) := by
          unfold f5w24_prover.commit_folded_g_loop0.body
          rw [hnext, prod_bind_ok]; dsimp only
          rw [rlift_bind, rlift_bind, ite_eq_right hact]
          simp only [↓reduceIte]
          rw [hdsub0, lift_prod_bind, hhash, rok_bind, hdsub1, lift_prod_bind, hred, prod_bind_ok, htop_mut, prod_bind_ok]
        conv_lhs => unfold f5w24_prover.commit_folded_g_loop0; rw [loop]
        dsimp only; rw [hbody, rok_bind]; exact hrest
  obtain ⟨top_out, htop_loop, htop_l, htop_i⟩ :=
    hmain 8192 0#usize (by change 0 + 8192 = 8192; rfl)
      top0 dom0 w_init w_init w_init w_init lb0 sub0
      htop0_l hdom0_sh hw_l hw_l hw_l hw_l hlb0_l hsub0_l
      (fun _ h => by change _ < 0 at h; omega)
  have htop_row : top_out.val = fullMerkleRow O leaves 8 0 8192 := by
    apply List.ext_getElem (by rw [htop_l]; simp [fullMerkleRow])
    intro j hj _; rw [htop_i j (by omega)]; simp [fullMerkleRow]
  obtain ⟨tree, htree_ok, htree_inv⟩ := from_top_leaves_refines inst hash O hO htrunc leaves top_out true htop_row
  refine ⟨tree, ?_, htree_inv⟩
  have hme : ∀ {T C : Type} (finst : core.ops.function.FnOnce C aspis_core.r0.Error verifier.Error) (c : C) (x : T),
      core.result.Result.map_err finst (core.result.Result.Ok x) c = Result.ok (core.result.Result.Ok x) := fun _ _ _ => rfl
  have hbr : ∀ {T : Type} (x : T),
      core.result.Result.Insts.CoreOpsTry.branch (E := verifier.Error) (core.result.Result.Ok x) =
      Result.ok (core.ops.control_flow.ControlFlow.Continue x) := fun _ => rfl
  unfold f5w24_prover.commit_folded_g
  rw [hpack_ok, rok_bind, top_leaves_eq, rok_bind, htop0_ok, rok_bind, hme, rok_bind, hbr, rok_bind]
  dsimp only
  rw [fibre_count_eq, rok_bind, rlift_bind, rlift_bind, rlift_bind, hdom0_ok, rok_bind, hbr, rok_bind]
  dsimp only
  rw [hmxz, rok_bind, hw_ok, rok_bind, rok_bind, rok_bind, rok_bind,
      subtree_leaves_eq, rok_bind, folded_leaf_bytes_eq, rok_bind, rlift_bind,
      hlb0_ok, rok_bind, hsub0_ok, rok_bind, htop_loop, rok_bind, htree_ok, rok_bind]

/-- Refinement of `subtree_folded_leaves_g` (`fast_sha = true`): returns the exact 256 leaves of
folded-G subtree `sid < 8192`, covering both active (`sid < 2048`) and inactive (`2048 ≤ sid < 8192`). -/
theorem subtree_folded_leaves_g_refines {H : Type} (inst : aspis_core.digest.Digest32 H) (hash : H)
    (O : Bytes → Block) (hF : FastOracle O)
    (htr : TryReserveExactSpec) (hrev : U32ReverseBitsExactSpec) (hrev8 : U8ReverseBitsExactSpec)
    (shared1024 : f5w24_prover.SharedLoPoints) (hsh : SharedLoPointsInv 1024 shared1024)
    (q1 : Slice Decic) (hq1 : q1.val.length = 256)
    (hcan : ∀ j : Fin 256, CanonG (q1.val[j.val]'(by rw [hq1]; exact j.isLt)))
    (salt_seed : Block) (sid : U32) (hsid : sid.val < 8192) :
    ∃ leaves_vec : alloc.vec.Vec Block,
      f5w24_prover.subtree_folded_leaves_g inst hash true shared1024 q1 salt_seed sid =
        Result.ok (core.result.Result.Ok leaves_vec) ∧
      ∃ hlen : leaves_vec.val.length = 256,
      ∀ (u : ℕ) (hu : u < 256),
        leaves_vec.val[u]'(by omega) =
          foldedLeafDigest O salt_seed (foldedCol10 q1 hq1) (256 * sid.val + u) := by
  have hN := sound_N_eq'
  let col10 := foldedCol10 q1 hq1
  have hsid_u : (UScalar.cast .Usize sid).val = sid.val :=
    UScalar.cast_val_mod_pow_of_inBounds_eq _ _ (usize_lt_pow_w _ (by omega))
  have hsb8 : (UScalar.cast .U32 f5w24_prover.SUBTREE_BITS).val = 8 := by
    unfold f5w24_prover.SUBTREE_BITS
    rw [UScalar.cast_val_mod_pow_of_inBounds_eq _ _ (by decide)]; rfl
  let leaf_base := Usize.wrapping_shl (UScalar.cast .Usize sid) (UScalar.cast .U32 f5w24_prover.SUBTREE_BITS)
  have hlb_val : leaf_base.val = 256 * sid.val := by
    rw [usize_shl_val _ _ (by omega) (by rw [hsid_u, hsb8]; omega), hsid_u, hsb8]; ring
  obtain ⟨lv0, hlv0_ok, hlv0_v⟩ := vec_from_elem_block_ok zeroBlock 256#usize
  have hlv0_l : lv0.val.length = 256 := by rw [hlv0_v, List.length_replicate]; rfl
  let half := Usize.wrapping_shr 2097152#usize 2#u32
  have hhalf : half.val = 524288 := by rw [usize_shr_val _ _ (by decide)]; decide
  by_cases hinact : leaf_base ≥ half
  · have hsid_ge : 2048 ≤ sid.val := by have : half.val ≤ leaf_base.val := hinact; omega
    obtain ⟨s0, b0, hdm0, hs0_v, hb0⟩ := vec_deref_mut_ok lv0
    obtain ⟨s1, hhash, hs1_l, hs1_i⟩ :=
      hash_folded_inactive_g_batch_refines O hF salt_seed leaf_base s0 (by rw [hs0_v, hlv0_l, hlb_val]; omega)
    refine ⟨b0 s1, ?_, by rw [hb0, hs1_l, hs0_v, hlv0_l], fun u hu => by
      have h1 : (b0 s1).val[u]'(by rw [hb0, hs1_l, hs0_v, hlv0_l]; exact hu) =
          s1.val[u]'(by rw [hs1_l, hs0_v, hlv0_l]; exact hu) := by simp only [hb0]
      rw [h1, hs1_i u (by rw [hs0_v, hlv0_l]; exact hu), hlb_val]
      have hu_n : 256 * sid.val + u < V2.Sound.N := by omega
      simp only [foldedLeafDigest, hu_n, ↓reduceDIte]
      rw [foldedLeafBytes_inactive col10 (256 * sid.val + u) hu_n (by omega)]⟩
    unfold f5w24_prover.subtree_folded_leaves_g
    rw [rlift_bind, rlift_bind, rlift_bind, subtree_leaves_eq, rok_bind, hlv0_ok, rok_bind,
        fibre_count_eq, rok_bind, rlift_bind, ite_eq_left hinact]
    simp only [↓reduceIte]
    rw [hdm0, lift_prod_bind, hhash, rok_bind]
  · have hsid_act : sid.val < 2048 := by have : ¬ half.val ≤ leaf_base.val := hinact; omega
    let start := Usize.wrapping_mul leaf_base 4#usize
    have hstart : start.val = 1024 * sid.val := by
      rw [Usize.wrapping_mul_val_eq, UScalar.size_def, hlb_val]
      change (256 * sid.val * 4) % 2 ^ UScalarTy.Usize.numBits = _
      rw [show 256 * sid.val * 4 = 1024 * sid.val by ring]
      exact Nat.mod_eq_of_lt (usize_lt_pow_w _ (by omega))
    obtain ⟨packed, hpack_ok, hpack_inv⟩ := pack_q1_g_coeffs_refines q1 hq1 hcan
    obtain ⟨dom0, hdom0_ok, hdom0_sh⟩ := block_domain_new_refines htr shared1024.len (Or.inr hsh.len_eq)
    rw [hsh.len_eq] at hdom0_sh
    obtain ⟨mxz, hmxz, _⟩ := m31x4_zero_refines
    obtain ⟨w_init, hw_ok, hw_v⟩ := vec_from_elem_m31x4_ok mxz shared1024.len
    have hw_l : w_init.val.length = 1024 := by rw [hw_v, List.length_replicate, hsh.len_eq]
    have ha0 : Array.index_usize packed 0#usize = Result.ok (packed.val[0]'(by rw [packed.property]; decide)) :=
      array_index_usize_eq packed 0#usize (by rw [packed.property]; decide)
    have ha1 : Array.index_usize packed 1#usize = Result.ok (packed.val[1]'(by rw [packed.property]; decide)) :=
      array_index_usize_eq packed 1#usize (by rw [packed.property]; decide)
    have ha2 : Array.index_usize packed 2#usize = Result.ok (packed.val[2]'(by rw [packed.property]; decide)) :=
      array_index_usize_eq packed 2#usize (by rw [packed.property]; decide)
    obtain ⟨dom1, sw0, ss0, o0, os1, bw0, bs0, sw1, ss1, o1, os2, bw1, bs1, sw2, ss2, o2, os3, bw2, bs2,
      hfill, _, hdw0, hds0, hev0, hdw1, hds1, hev1, hdw2, hds2, hev2,
      hw0', hw1', hw2', _, hw_i⟩ :=
      eval_folded_w012_steps hrev hrev8 shared1024 hsh dom0 hdom0_sh col10 packed hpack_inv sid.val hsid_act start hstart
        w_init w_init w_init w_init hw_l hw_l hw_l hw_l
    obtain ⟨lb0, hlb0_ok, hlb0_v⟩ := vec_from_elem_u8_ok 0#u8 (Usize.wrapping_mul 256#usize 160#usize)
    have hlb0_l : lb0.val.length = 256 * 160 := by
      rw [hlb0_v, List.length_replicate, Usize.wrapping_mul_val_eq, UScalar.size_def]
      exact Nat.mod_eq_of_lt (usize_lt_pow_w _ (by decide))
    -- Scatter loop for subtree_folded_leaves_g_loop1
    let w0' := bw0 o0; let w1' := bw1 o1; let w2' := bw2 o2
    have hw0'_l : w0'.val.length = 1024 := hw0'
    have hw1'_l : w1'.val.length = 1024 := hw1'
    have hw2'_l : w2'.val.length = 1024 := hw2'
    have hinner : ∀ (k : Usize) (hk : k.val < 256) (base : Usize) (hbase : base.val = k.val * 160)
        (rem : ℕ) (s : Usize) (_ : s.val + rem = 4) (cur : alloc.vec.Vec U8) (hcur_l : cur.val.length = 256 * 160)
        (hprev : ∀ (k0 : ℕ) (hk0 : k0 < 256) (b : ℕ) (hb : b < 160),
          (k0 < k.val ∨ (k0 = k.val ∧ b < 40 * s.val)) →
          (cur.val[160 * k0 + b]'(by omega)).val.toUInt8 =
            Online.octet (Online.foldedAt ⟨256 * sid.val + k0, by omega⟩ (col10 (Fin.ofNat 10 (b / 4))) (b / 40)) b),
        ∃ out : alloc.vec.Vec U8,
          f5w24_prover.subtree_folded_leaves_g_loop1_loop0 { start := s, «end» := 4#usize }
            w0' w1' w2' cur k base = Result.ok out ∧
          ∃ hout_l : out.val.length = 256 * 160,
          ∀ (k0 : ℕ) (hk0 : k0 < 256) (b : ℕ) (hb : b < 160),
            k0 ≤ k.val →
            (out.val[160 * k0 + b]'(by omega)).val.toUInt8 =
              Online.octet (Online.foldedAt ⟨256 * sid.val + k0, by omega⟩ (col10 (Fin.ofNat 10 (b / 4))) (b / 40)) b := by
      intro k hk base hbase rem; induction rem with
      | zero =>
        intro s hs cur hcur_l hprev
        have hseq : s = 4#usize := UScalar.val_eq_imp _ _ (by change s.val = 4; omega)
        refine ⟨cur, ?_, hcur_l, fun k0 hk0 b hb hle => hprev k0 hk0 b hb (by omega)⟩
        rw [hseq]
        conv_lhs => unfold f5w24_prover.subtree_folded_leaves_g_loop1_loop0; rw [loop]
        have hbody : f5w24_prover.subtree_folded_leaves_g_loop1_loop0.body w0' w1' w2' k base
            { start := 4#usize, «end» := 4#usize } cur = Result.ok (ControlFlow.done cur) := by
          unfold f5w24_prover.subtree_folded_leaves_g_loop1_loop0.body; rw [usize_step_next_eq_w, prod_bind_ok]
        dsimp only; rw [hbody, rok_bind]
      | succ rem ih =>
        intro s hs cur hcur_l hprev
        have hs_lt : s.val < 4 := by omega
        let s1 : Usize := UScalar.ofNatCore (s.val + 1) (usize_lt_pow_w _ (by omega))
        have hs1 : s1.val = s.val + 1 := rfl
        have hnext := usize_step_next_lt_w s 4#usize (by change s.val < 4; exact hs_lt) (by decide)
        let idx := Usize.wrapping_add (Usize.wrapping_mul 4#usize k) s
        have hidx : idx.val = 4 * k.val + s.val := by
          have hm : (Usize.wrapping_mul 4#usize k).val = 4 * k.val := by
            rw [Usize.wrapping_mul_val_eq, UScalar.size_def]; exact Nat.mod_eq_of_lt (usize_lt_pow_w _ (by change 4 * k.val ≤ 2 ^ 31; omega))
          rw [Usize.wrapping_add_val_eq, UScalar.size_def, hm]; exact Nat.mod_eq_of_lt (usize_lt_pow_w _ (by omega))
        let off := Usize.wrapping_add base (Usize.wrapping_mul 40#usize s)
        have hoff : off.val = k.val * 160 + 40 * s.val := by
          have hm : (Usize.wrapping_mul 40#usize s).val = 40 * s.val := by
            rw [Usize.wrapping_mul_val_eq, UScalar.size_def]; exact Nat.mod_eq_of_lt (usize_lt_pow_w _ (by change 40 * s.val ≤ 2 ^ 31; omega))
          rw [Usize.wrapping_add_val_eq, UScalar.size_def, hbase, hm]; exact Nat.mod_eq_of_lt (usize_lt_pow_w _ (by omega))
        have hmx0 := vec_index_usize_eq w0' idx (by omega)
        have hmx1 := vec_index_usize_eq w1' idx (by omega)
        have hmx2 := vec_index_usize_eq w2' idx (by omega)
        obtain ⟨hc0, hc1, hc2, he0, he1, he2⟩ := hw_i k.val hk s.val hs_lt
        obtain ⟨ss1, ss2, b0, ss3, ss4, b1, ss5, ss6, b2,
          hm0, hst0, hm1, hst1, hm2, hst2, hcur3_l, hcur3_out, hcur3_in⟩ :=
          folded_point_scatter_step col10 (256 * sid.val) (by omega) k.val s.val hk hs_lt
            (w0'.val[idx.val]'(by omega)) (w1'.val[idx.val]'(by omega)) (w2'.val[idx.val]'(by omega))
            (by simpa only [hidx] using hc0) (by simpa only [hidx] using hc1) (by simpa only [hidx] using hc2)
            (fun l => by simpa only [hidx] using he0 l)
            (fun l => by simpa only [hidx] using he1 l)
            (fun l => by simpa only [hidx] using he2 l)
            cur hcur_l off hoff
        let cur3 := b2 ss6
        have hcur3_l' : cur3.val.length = 256 * 160 := hcur3_l
        have hprev1 : ∀ (k0 : ℕ) (hk0 : k0 < 256) (b : ℕ) (hb : b < 160),
            (k0 < k.val ∨ (k0 = k.val ∧ b < 40 * s1.val)) →
            (cur3.val[160 * k0 + b]'(by omega)).val.toUInt8 =
              Online.octet (Online.foldedAt ⟨256 * sid.val + k0, by omega⟩ (col10 (Fin.ofNat 10 (b / 4))) (b / 40)) b := by
          intro k0 hk0 b hb hcond
          by_cases hme : k0 = k.val ∧ 40 * s.val ≤ b ∧ b < 40 * s.val + 40
          · rcases hme with ⟨rfl, hlo_b, hhi_b⟩
            have hdiv : b / 40 = s.val := by omega
            have hpos : 160 * k.val + b = off.val + (b - 40 * s.val) := by omega
            have h1 := hcur3_in (b - 40 * s.val) (by omega)
            rw [show 40 * s.val + (b - 40 * s.val) = b by omega] at h1
            have hel : cur3.val[160 * k.val + b]'(by omega) = cur3.val[off.val + (b - 40 * s.val)]'(by omega) := by
              simp only [hpos]
            rw [hel, h1, hdiv]
          · rw [hcur3_out (160 * k0 + b) (by omega) (by omega)]
            exact hprev k0 hk0 b hb (by omega)
        obtain ⟨out, hrest, h1, h2⟩ := ih s1 (by omega) cur3 hcur3_l hprev1
        refine ⟨out, ?_, h1, h2⟩
        have hbody : f5w24_prover.subtree_folded_leaves_g_loop1_loop0.body w0' w1' w2' k base
            { start := s, «end» := 4#usize } cur =
            Result.ok (ControlFlow.cont ({ start := s1, «end» := 4#usize }, cur3)) := by
          unfold f5w24_prover.subtree_folded_leaves_g_loop1_loop0.body
          rw [hnext, prod_bind_ok]; dsimp only
          rw [rlift_bind, rlift_bind, rlift_bind, rlift_bind,
              hmx0, rok_bind, rlift_bind, hm0, prod_bind_ok, hst0, rok_bind,
              hmx1, rok_bind, rlift_bind, rlift_bind, hm1, prod_bind_ok, hst1, rok_bind,
              hmx2, rok_bind, rlift_bind, rlift_bind, hm2, prod_bind_ok, hst2, rok_bind]
        conv_lhs => unfold f5w24_prover.subtree_folded_leaves_g_loop1_loop0; rw [loop]
        dsimp only; rw [hbody, rok_bind]; exact hrest
    have houter : ∀ (rem : ℕ) (k : Usize) (_ : k.val + rem = 256) (cur : alloc.vec.Vec U8)
        (hcur_l : cur.val.length = 256 * 160)
        (hprev : ∀ (k0 : ℕ) (hk0 : k0 < k.val) (b : ℕ) (hb : b < 160),
          (cur.val[160 * k0 + b]'(by omega)).val.toUInt8 =
            Online.octet (Online.foldedAt ⟨256 * sid.val + k0, by omega⟩ (col10 (Fin.ofNat 10 (b / 4))) (b / 40)) b),
        ∃ out : alloc.vec.Vec U8,
          f5w24_prover.subtree_folded_leaves_g_loop1 160#usize { start := k, «end» := 256#usize }
            w0' w1' w2' cur = Result.ok out ∧
          ∃ hout_l : out.val.length = 256 * 160,
          ∀ (k0 : ℕ) (hk0 : k0 < 256) (b : ℕ) (hb : b < 160),
            (out.val[160 * k0 + b]'(by omega)).val.toUInt8 =
              Online.octet (Online.foldedAt ⟨256 * sid.val + k0, by omega⟩ (col10 (Fin.ofNat 10 (b / 4))) (b / 40)) b := by
      intro rem; induction rem with
      | zero =>
        intro k hk cur hcur_l hprev
        have hkeq : k = 256#usize := UScalar.val_eq_imp _ _ (by change k.val = 256; omega)
        refine ⟨cur, ?_, hcur_l, fun k0 hk0 b hb => hprev k0 (by omega) b hb⟩
        rw [hkeq]
        conv_lhs => unfold f5w24_prover.subtree_folded_leaves_g_loop1; rw [loop]
        have hbody : f5w24_prover.subtree_folded_leaves_g_loop1.body 160#usize w0' w1' w2'
            { start := 256#usize, «end» := 256#usize } cur = Result.ok (ControlFlow.done cur) := by
          unfold f5w24_prover.subtree_folded_leaves_g_loop1.body; rw [usize_step_next_eq_w, prod_bind_ok]
        dsimp only; rw [hbody, rok_bind]
      | succ rem ih =>
        intro k hk cur hcur_l hprev
        have hk_lt : k.val < 256 := by omega
        let k1 : Usize := UScalar.ofNatCore (k.val + 1) (usize_lt_pow_w _ (by omega))
        have hk1 : k1.val = k.val + 1 := rfl
        have hnext := usize_step_next_lt_w k 256#usize (by change k.val < 256; exact hk_lt) (by decide)
        let base := Usize.wrapping_mul k 160#usize
        have hbase : base.val = k.val * 160 := by
          rw [Usize.wrapping_mul_val_eq, UScalar.size_def]; exact Nat.mod_eq_of_lt (usize_lt_pow_w _ (by change k.val * 160 ≤ 2 ^ 31; omega))
        obtain ⟨cur1, hin, hcur1_l, hcur1_i⟩ :=
          hinner k hk_lt base hbase 4 0#usize (by change 0 + 4 = 4; rfl) cur hcur_l
            (fun k0 hk0 b hb hcond => by
              rcases hcond with hlt | ⟨_, h0⟩
              · exact hprev k0 hlt b hb
              · change b < 40 * 0 at h0; omega)
        obtain ⟨out, hrest, h1, h2⟩ := ih k1 (by omega) cur1 hcur1_l (fun k0 hk0 b hb => hcur1_i k0 (by omega) b hb (by omega))
        refine ⟨out, ?_, h1, h2⟩
        have hbody : f5w24_prover.subtree_folded_leaves_g_loop1.body 160#usize w0' w1' w2'
            { start := k, «end» := 256#usize } cur =
            Result.ok (ControlFlow.cont ({ start := k1, «end» := 256#usize }, cur1)) := by
          unfold f5w24_prover.subtree_folded_leaves_g_loop1.body
          rw [hnext, prod_bind_ok]; dsimp only
          rw [rlift_bind, hin, rok_bind]
        conv_lhs => unfold f5w24_prover.subtree_folded_leaves_g_loop1; rw [loop]
        dsimp only; rw [hbody, rok_bind]; exact hrest
    obtain ⟨lb1, hsc_ok, hlb1_l, hlb1_i⟩ :=
      houter 256 0#usize (by change 0 + 256 = 256; rfl) lb0 hlb0_l (fun _ h => by change _ < 0 at h; omega)
    obtain ⟨slv, blv, hdlv, hslv_v, hblv⟩ := vec_deref_mut_ok lv0
    obtain ⟨slv1, hhash, hslv1_l, hslv1_i⟩ :=
      hash_folded_active_g_batch_refines O hF salt_seed leaf_base (alloc.vec.Vec.deref lb1) slv
        (by rw [hslv_v, hlv0_l, hlb_val]; omega)
        (by rw [vec_deref_val, hlb1_l, hslv_v, hlv0_l])
    refine ⟨blv slv1, ?_, by rw [hblv, hslv1_l, hslv_v, hlv0_l], fun u hu => by
      have h1 : (blv slv1).val[u]'(by rw [hblv, hslv1_l, hslv_v, hlv0_l]; exact hu) =
          slv1.val[u]'(by rw [hslv1_l, hslv_v, hlv0_l]; exact hu) := by simp only [hblv]
      rw [h1, hslv1_i u (by rw [hslv_v, hlv0_l]; exact hu), hlb_val, vec_deref_val]
      exact active_folded_leaf_eq O salt_seed col10 sid.val hsid_act lb1 hlb1_l hlb1_i u hu⟩
    have hbr : ∀ {T : Type} (x : T),
        core.result.Result.Insts.CoreOpsTry.branch (E := verifier.Error) (core.result.Result.Ok x) =
        Result.ok (core.ops.control_flow.ControlFlow.Continue x) := fun _ => rfl
    have hss0_eq : ss0 = sw0 ∧ bs0 = bw0 := Prod.mk.inj (hds0.symm.trans hdw0)
    have hsw1_eq : sw1 = sw0 ∧ bw1 = bw0 := Prod.mk.inj (hdw1.symm.trans hdw0)
    have hsw2_eq : sw2 = sw0 ∧ bw2 = bw0 := Prod.mk.inj (hdw2.symm.trans hdw0)
    rcases hss0_eq with ⟨rfl, rfl⟩
    rcases hsw1_eq with ⟨rfl, rfl⟩
    rcases hsw2_eq with ⟨rfl, rfl⟩
    unfold f5w24_prover.subtree_folded_leaves_g
    rw [rlift_bind, rlift_bind, rlift_bind, subtree_leaves_eq, rok_bind, hlv0_ok, rok_bind,
        fibre_count_eq, rok_bind, rlift_bind, ite_eq_right hinact, rlift_bind,
        hpack_ok, rok_bind, hdom0_ok, rok_bind, hbr, rok_bind]
    dsimp only
    rw [hfill, rok_bind, hmxz, rok_bind, hw_ok, rok_bind, rok_bind, rok_bind, rok_bind,
        ha0, rok_bind, hdw0, lift_prod_bind, lift_prod_bind, hev0, prod_bind_ok,
        ha1, rok_bind, lift_prod_bind, hds1, lift_prod_bind, hev1, prod_bind_ok,
        ha2, rok_bind, lift_prod_bind, hds2, lift_prod_bind, hev2, prod_bind_ok,
        folded_leaf_bytes_eq, rok_bind, rlift_bind, hlb0_ok, rok_bind, hsc_ok, rok_bind]
    simp only [↓reduceIte]
    rw [hdlv, lift_prod_bind, hhash, rok_bind]

/-! ### 4. Circle Line Basis (256), `eval_q1_at_g`, and `open_fibre_f5` -/

/-- Exact `I32` range step for `0 ≤ b < 8`. -/
private theorem i32_step_next_lt (b : I32) (hb0 : 0 ≤ b.val) (hb8 : b.val < 8) :
    core.iter.range.IteratorRange.next core.iter.range.StepI32 { start := b, «end» := 8#i32 } =
      Result.ok (some b, { start := I32.wrapping_add b 1#i32, «end» := 8#i32 }) ∧
    (I32.wrapping_add b 1#i32).val = b.val + 1 := by
  have hwa : (I32.wrapping_add b 1#i32).val = b.val + 1 := by
    have hcases : b = 0#i32 ∨ b = 1#i32 ∨ b = 2#i32 ∨ b = 3#i32 ∨
                  b = 4#i32 ∨ b = 5#i32 ∨ b = 6#i32 ∨ b = 7#i32 := by
      rcases (by omega : b.val = 0 ∨ b.val = 1 ∨ b.val = 2 ∨ b.val = 3 ∨
                         b.val = 4 ∨ b.val = 5 ∨ b.val = 6 ∨ b.val = 7) with
        h | h | h | h | h | h | h | h
      · exact Or.inl (IScalar.val_eq_imp _ _ h)
      · exact Or.inr (Or.inl (IScalar.val_eq_imp _ _ h))
      · exact Or.inr (Or.inr (Or.inl (IScalar.val_eq_imp _ _ h)))
      · exact Or.inr (Or.inr (Or.inr (Or.inl (IScalar.val_eq_imp _ _ h))))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (IScalar.val_eq_imp _ _ h)))))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (IScalar.val_eq_imp _ _ h))))))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (IScalar.val_eq_imp _ _ h)))))))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (IScalar.val_eq_imp _ _ h)))))))
    rcases hcases with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide
  refine ⟨?_, hwa⟩
  unfold core.iter.range.IteratorRange.next core.iter.range.StepI32 core.iter.range.IScalarStep
    core.cmp.PartialOrdI32 core.clone.CloneI32
  dsimp only
  have hlt : liftFun2 core.cmp.impls.PartialOrdI32.lt b 8#i32 = Result.ok true := by
    simp [liftFun2, core.cmp.impls.PartialOrdI32.lt]; exact hb8
  have hcl : liftFun1 core.clone.impls.CloneI32.clone b = Result.ok b := rfl
  have hfc : core.iter.range.IScalarStep.forward_checked b 1#usize =
      Result.ok (some (I32.wrapping_add b 1#i32)) := by
    have hcases : b = 0#i32 ∨ b = 1#i32 ∨ b = 2#i32 ∨ b = 3#i32 ∨
                  b = 4#i32 ∨ b = 5#i32 ∨ b = 6#i32 ∨ b = 7#i32 := by
      rcases (by omega : b.val = 0 ∨ b.val = 1 ∨ b.val = 2 ∨ b.val = 3 ∨
                         b.val = 4 ∨ b.val = 5 ∨ b.val = 6 ∨ b.val = 7) with
        h | h | h | h | h | h | h | h
      · exact Or.inl (IScalar.val_eq_imp _ _ h)
      · exact Or.inr (Or.inl (IScalar.val_eq_imp _ _ h))
      · exact Or.inr (Or.inr (Or.inl (IScalar.val_eq_imp _ _ h)))
      · exact Or.inr (Or.inr (Or.inr (Or.inl (IScalar.val_eq_imp _ _ h))))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (IScalar.val_eq_imp _ _ h)))))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (IScalar.val_eq_imp _ _ h))))))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (IScalar.val_eq_imp _ _ h)))))))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (IScalar.val_eq_imp _ _ h)))))))
    have hle_max : b.val + ((1#usize).val : ℤ) ≤ IScalar.max IScalarTy.I32 := by
      have h1 : ((1#usize).val : ℤ) = 1 := by simp
      have h2 : IScalar.max IScalarTy.I32 = 2147483647 := IScalar.max_IScalarTy_I32_eq.trans I32.max_eq
      omega
    unfold core.iter.range.IScalarStep.forward_checked
    refine Eq.trans (dite_eq_left hle_max) ?_
    apply congrArg (Result.ok ∘ some); apply IScalar.val_eq_imp
    rcases hcases with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> rfl
  rw [hlt, rok_bind]; simp only [↓reduceIte]; rw [hcl, rok_bind, hfc, rok_bind]

private theorem i32_step_next_eq (b : I32) :
    core.iter.range.IteratorRange.next core.iter.range.StepI32 { start := b, «end» := b } =
      Result.ok (none, { start := b, «end» := b }) := by
  unfold core.iter.range.IteratorRange.next core.iter.range.StepI32 core.iter.range.IScalarStep
    core.cmp.PartialOrdI32 core.clone.CloneI32
  dsimp only
  have hlt : liftFun2 core.cmp.impls.PartialOrdI32.lt b b = Result.ok false := by
    simp [liftFun2, core.cmp.impls.PartialOrdI32.lt]
  rw [hlt, rok_bind]; simp only [Bool.false_eq_true, ↓reduceIte]

private theorem i32_hcast_u32_small (b : I32) (hb0 : 0 ≤ b.val) (hb8 : b.val < 8) :
    (IScalar.hcast .U32 b).val = b.val.toNat := by
  have hcases : b = 0#i32 ∨ b = 1#i32 ∨ b = 2#i32 ∨ b = 3#i32 ∨
                b = 4#i32 ∨ b = 5#i32 ∨ b = 6#i32 ∨ b = 7#i32 := by
    rcases (by omega : b.val = 0 ∨ b.val = 1 ∨ b.val = 2 ∨ b.val = 3 ∨
                       b.val = 4 ∨ b.val = 5 ∨ b.val = 6 ∨ b.val = 7) with
      h | h | h | h | h | h | h | h
    · exact Or.inl (IScalar.val_eq_imp _ _ h)
    · exact Or.inr (Or.inl (IScalar.val_eq_imp _ _ h))
    · exact Or.inr (Or.inr (Or.inl (IScalar.val_eq_imp _ _ h)))
    · exact Or.inr (Or.inr (Or.inr (Or.inl (IScalar.val_eq_imp _ _ h))))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (IScalar.val_eq_imp _ _ h)))))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (IScalar.val_eq_imp _ _ h))))))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (IScalar.val_eq_imp _ _ h)))))))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (IScalar.val_eq_imp _ _ h)))))))
  rcases hcases with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide

private theorem array256_len {α : Type} (a : Array α 256#usize) : a.val.length = 256 := a.property

private theorem line_succ_lt (x0 : M) (b j : ℕ) (hj : j < 2 ^ b) :
    V2.ZK3.Concrete.line x0 j (b + 1) = V2.ZK3.Concrete.line x0 j b := by
  unfold V2.ZK3.Concrete.line
  rw [Finset.prod_range_succ]
  have hbit : j.testBit b = false := Nat.testBit_eq_false_of_lt hj
  simp only [hbit, Bool.false_eq_true, ↓reduceIte, mul_one]

private theorem line_succ_add (x0 : M) (b j : ℕ) (hj : j < 2 ^ b) :
    V2.ZK3.Concrete.line x0 (2 ^ b + j) (b + 1) = V2.ZK3.Concrete.line x0 j b * sqMap^[b] x0 := by
  unfold V2.ZK3.Concrete.line
  rw [Finset.prod_range_succ]
  have hbit_b : (2 ^ b + j).testBit b = true := by
    rw [Nat.testBit, Nat.shiftRight_eq_div_pow]
    have : (2 ^ b + j) / 2 ^ b = 1 := by
      rw [Nat.add_div_left _ (Nat.two_pow_pos b), Nat.div_eq_of_lt hj]
    simp [this]
  simp only [hbit_b, ↓reduceIte]
  have hprod : (∏ k ∈ Finset.range b, if (2 ^ b + j).testBit k then (fun t => 2 * t ^ 2 - 1)^[k] x0 else 1) =
      ∏ k ∈ Finset.range b, if j.testBit k then (fun t => 2 * t ^ 2 - 1)^[k] x0 else 1 := by
    apply Finset.prod_congr rfl; intro k hk
    have hkb : k < b := Finset.mem_range.mp hk
    have hbit_k : (2 ^ b + j).testBit k = j.testBit k := by
      rw [Nat.testBit, Nat.testBit, Nat.shiftRight_eq_div_pow, Nat.shiftRight_eq_div_pow]
      have hd : 2 ^ k ∣ 2 ^ b := Nat.pow_dvd_pow 2 (le_of_lt hkb)
      obtain ⟨m, hm⟩ := hd
      have h2m : 2 ∣ m := by
        have h2k1 : 2 ^ (k + 1) ∣ 2 ^ b := Nat.pow_dvd_pow 2 hkb
        rw [pow_succ, hm] at h2k1
        exact (Nat.mul_dvd_mul_iff_left (Nat.two_pow_pos k)).mp h2k1
      rw [hm, Nat.mul_add_div (Nat.two_pow_pos k)]
      obtain ⟨q, rfl⟩ := h2m
      simp [Nat.add_mod, Nat.mul_mod_right]
    rw [hbit_k]
  rw [hprod]; rfl

private theorem sqMap_step_m31 (x : M31) (hx : CanonM31 x) :
    ∃ m m1 x1 : M31,
      aspis_core.field.M31.mul x x = Result.ok m ∧
      aspis_core.field.M31.double m = Result.ok m1 ∧
      aspis_core.field.M31.sub m1 aspis_core.field.M31.ONE = Result.ok x1 ∧
      CanonM31 x1 ∧ absM31 x1 = sqMap (absM31 x) := by
  obtain ⟨m, hm, cm, am⟩ := m31_mul_refines x x hx hx
  obtain ⟨m1, hm1, cm1, am1⟩ := m31_double_refines m cm
  have h1c : CanonM31 aspis_core.field.M31.ONE := by unfold CanonM31 aspis_core.field.M31.ONE p; decide
  have h1a : absM31 aspis_core.field.M31.ONE = 1 := by simp [absM31, aspis_core.field.M31.ONE]
  obtain ⟨x1, hx1, cx1, ax1⟩ := m31_sub_refines m1 aspis_core.field.M31.ONE cm1 h1c
  refine ⟨m, m1, x1, hm, hm1, hx1, cx1, ?_⟩
  rw [ax1, am1, am, h1a, sqMap]; ring

/-- Refinement of `eval_q1_at_g_loop0` (exact 256-entry circle line basis of `x0`). -/
private theorem eval_q1_at_g_basis_refines (x0 : M31) (hx0 : CanonM31 x0) :
    ∃ basis : Array M31 256#usize,
      f5w24_prover.eval_q1_at_g_loop0 { start := 0#i32, «end» := 8#i32 }
        (Array.repeat 256#usize aspis_core.field.M31.ONE) x0 = Result.ok basis ∧
      ∀ j : Fin 256,
        let b := basis.val[j.val]'(by rw [basis.property]; exact j.isLt)
        CanonM31 b ∧ absM31 b = V2.ZK3.Concrete.line (absM31 x0) j.val 8 := by
  have h1c : CanonM31 aspis_core.field.M31.ONE := by unfold CanonM31 aspis_core.field.M31.ONE p; decide
  have h1a : absM31 aspis_core.field.M31.ONE = 1 := by simp [absM31, aspis_core.field.M31.ONE]
  have houter : ∀ (rem : ℕ) (bit : I32) (_ : 0 ≤ bit.val) (_ : bit.val.toNat + rem = 8)
      (cur : Array M31 256#usize) (x : M31) (hx_c : CanonM31 x)
      (hx_a : absM31 x = sqMap^[bit.val.toNat] (absM31 x0))
      (hinv : ∀ (j : ℕ) (hj : j < 2 ^ bit.val.toNat),
        let b := cur.val[j]'(by rw [array256_len cur]; have hp : 2 ^ bit.val.toNat ≤ 256 := Nat.pow_le_pow_right (by decide : 1 ≤ 2) (by omega : bit.val.toNat ≤ 8); omega)
        CanonM31 b ∧ absM31 b = V2.ZK3.Concrete.line (absM31 x0) j bit.val.toNat),
      ∃ out : Array M31 256#usize,
        f5w24_prover.eval_q1_at_g_loop0 { start := bit, «end» := 8#i32 } cur x = Result.ok out ∧
        ∀ j : Fin 256,
          let b := out.val[j.val]'(by rw [out.property]; exact j.isLt)
          CanonM31 b ∧ absM31 b = V2.ZK3.Concrete.line (absM31 x0) j.val 8 := by
    intro rem; induction rem with
    | zero =>
      intro bit hb0 hrem cur x _ _ hinv
      have hbeq : bit = 8#i32 := IScalar.val_eq_imp _ _ (by change bit.val = 8; omega)
      refine ⟨cur, ?_, fun j => by
        have h := hinv j.val (by rw [show bit.val.toNat = 8 by omega]; exact j.isLt)
        simpa only [show bit.val.toNat = 8 by omega] using h⟩
      rw [hbeq]
      conv_lhs => unfold f5w24_prover.eval_q1_at_g_loop0; rw [loop]
      have hbody : f5w24_prover.eval_q1_at_g_loop0.body { start := 8#i32, «end» := 8#i32 } cur x =
          Result.ok (ControlFlow.done cur) := by
        unfold f5w24_prover.eval_q1_at_g_loop0.body; rw [i32_step_next_eq, prod_bind_ok]
      dsimp only; rw [hbody, rok_bind]
    | succ rem ih =>
      intro bit hb0 hrem cur x hx_c hx_a hinv
      have hb_lt : bit.val < 8 := by omega
      let bit1 : I32 := I32.wrapping_add bit 1#i32
      obtain ⟨hnext, hbit1_val⟩ := i32_step_next_lt bit hb0 hb_lt
      let sh : U32 := IScalar.hcast .U32 bit
      have hsh_val : sh.val = bit.val.toNat := i32_hcast_u32_small bit hb0 hb_lt
      let n : Usize := Usize.wrapping_shl 1#usize sh
      have hn_val : n.val = 2 ^ bit.val.toNat := by
        have hpow_le : 2 ^ bit.val.toNat ≤ 128 := Nat.pow_le_pow_right (by decide : 1 ≤ 2) (by omega : bit.val.toNat ≤ 7)
        have h1u : (1#usize).val = 1 := rfl
        rw [usize_shl_val _ _ (by omega) (by rw [hsh_val, h1u]; omega), hsh_val, h1u, one_mul]
      -- Inner loop over j = 0 .. n - 1
      have hinner : ∀ (rem_j : ℕ) (j : Usize) (_ : j.val + rem_j = n.val) (bcur : Array M31 256#usize)
          (hb_lo : ∀ (r : ℕ) (hr : r < n.val),
            let v := bcur.val[r]'(by rw [array256_len bcur]; have hp : 2 ^ bit.val.toNat ≤ 128 := Nat.pow_le_pow_right (by decide : 1 ≤ 2) (by omega : bit.val.toNat ≤ 7); omega)
            CanonM31 v ∧ absM31 v = V2.ZK3.Concrete.line (absM31 x0) r bit.val.toNat)
          (hb_hi : ∀ (r : ℕ) (hr : r < j.val),
            let v := bcur.val[n.val + r]'(by rw [array256_len bcur]; have hp : 2 ^ bit.val.toNat ≤ 128 := Nat.pow_le_pow_right (by decide : 1 ≤ 2) (by omega : bit.val.toNat ≤ 7); omega)
            CanonM31 v ∧ absM31 v = V2.ZK3.Concrete.line (absM31 x0) (n.val + r) (bit.val.toNat + 1)),
          ∃ bout : Array M31 256#usize,
            f5w24_prover.eval_q1_at_g_loop0_loop0 { start := j, «end» := n } bcur x n = Result.ok bout ∧
            ∀ (r : ℕ) (hr : r < 2 ^ (bit.val.toNat + 1)),
              let v := bout.val[r]'(by rw [array256_len bout]; have hp : 2 ^ (bit.val.toNat + 1) ≤ 256 := Nat.pow_le_pow_right (by decide : 1 ≤ 2) (by omega : bit.val.toNat + 1 ≤ 8); omega)
              CanonM31 v ∧ absM31 v = V2.ZK3.Concrete.line (absM31 x0) r (bit.val.toNat + 1) := by
        intro rem_j; induction rem_j with
        | zero =>
          intro j hj bcur hb_lo hb_hi
          have hjeq : j = n := UScalar.val_eq_imp _ _ (by omega)
          refine ⟨bcur, ?_, fun r hr => ?_⟩
          · rw [hjeq]
            conv_lhs => unfold f5w24_prover.eval_q1_at_g_loop0_loop0; rw [loop]
            have hbody : f5w24_prover.eval_q1_at_g_loop0_loop0.body x n { start := n, «end» := n } bcur =
                Result.ok (ControlFlow.done bcur) := by
              unfold f5w24_prover.eval_q1_at_g_loop0_loop0.body; rw [usize_step_next_eq_w, prod_bind_ok]
            dsimp only; rw [hbody, rok_bind]
          · by_cases hrn : r < n.val
            · obtain ⟨hc, ha⟩ := hb_lo r hrn
              exact ⟨hc, by rw [ha, line_succ_lt (absM31 x0) bit.val.toNat r (by omega)]⟩
            · have hr' : r - n.val < j.val := by rw [pow_succ'] at hr; omega
              have heq : n.val + (r - n.val) = r := by omega
              obtain ⟨hc, ha⟩ := hb_hi (r - n.val) hr'
              exact ⟨by simpa only [heq] using hc, by simpa only [heq] using ha⟩
        | succ rem_j ihj =>
          intro j hj bcur hb_lo hb_hi
          have hj_lt : j.val < n.val := by omega
          have hn_le : n.val ≤ 128 := by rw [hn_val]; exact Nat.pow_le_pow_right (by decide : 1 ≤ 2) (by omega : bit.val.toNat ≤ 7)
          let j1 : Usize := UScalar.ofNatCore (j.val + 1) (usize_lt_pow_w _ (by omega))
          have hj1 : j1.val = j.val + 1 := rfl
          have hnext_j := usize_step_next_lt_w j n hj_lt (by omega)
          have hget := array_index_usize_eq bcur j (by rw [array256_len bcur]; omega)
          obtain ⟨hcj, haj⟩ := hb_lo j.val hj_lt
          obtain ⟨m1, hm1, cm1, am1⟩ := m31_mul_refines (bcur.val[j.val]'(by rw [array256_len bcur]; omega)) x hcj hx_c
          let idx := Usize.wrapping_add n j
          have hidx : idx.val = n.val + j.val := by
            rw [Usize.wrapping_add_val_eq, UScalar.size_def]; exact Nat.mod_eq_of_lt (usize_lt_pow_w _ (by omega))
          obtain ⟨bcur1, hupd, hbcur1_v⟩ := array_update_eq bcur idx m1 (by rw [array256_len bcur, hidx]; omega)
          have hb_lo1 : ∀ (r : ℕ) (hr : r < n.val),
              let v := bcur1.val[r]'(by rw [array256_len bcur1]; omega)
              CanonM31 v ∧ absM31 v = V2.ZK3.Concrete.line (absM31 x0) r bit.val.toNat := by
            intro r hr
            have hel : bcur1.val[r]'(by rw [array256_len bcur1]; omega) = bcur.val[r]'(by rw [array256_len bcur]; omega) := by
              simp only [hbcur1_v]; exact list_getElem_set_ne bcur.val idx.val r m1 (by rw [array256_len bcur]; omega) (by omega)
            dsimp only; rw [hel]; exact hb_lo r hr
          have hb_hi1 : ∀ (r : ℕ) (hr : r < j1.val),
              let v := bcur1.val[n.val + r]'(by rw [array256_len bcur1]; omega)
              CanonM31 v ∧ absM31 v = V2.ZK3.Concrete.line (absM31 x0) (n.val + r) (bit.val.toNat + 1) := by
            intro r hr
            by_cases hreq : r = j.val
            · subst hreq
              have hel : bcur1.val[n.val + j.val]'(by rw [array256_len bcur1]; omega) = m1 := by
                simp only [hbcur1_v]; exact list_getElem_set_eq bcur.val idx.val (n.val + j.val) m1 (by rw [array256_len bcur]; omega) (by omega)
              refine ⟨by simpa only [hel] using cm1, ?_⟩
              rw [hel, am1, haj, hx_a, hn_val, line_succ_add (absM31 x0) bit.val.toNat j.val (by omega)]
            · have hel : bcur1.val[n.val + r]'(by rw [array256_len bcur1]; omega) = bcur.val[n.val + r]'(by rw [array256_len bcur]; omega) := by
                simp only [hbcur1_v]; exact list_getElem_set_ne bcur.val idx.val (n.val + r) m1 (by rw [array256_len bcur]; omega) (by omega)
              dsimp only; rw [hel]; exact hb_hi r (by omega)
          obtain ⟨bout, hrest_j, hbout⟩ := ihj j1 (by omega) bcur1 hb_lo1 hb_hi1
          refine ⟨bout, ?_, hbout⟩
          have hbody : f5w24_prover.eval_q1_at_g_loop0_loop0.body x n { start := j, «end» := n } bcur =
              Result.ok (ControlFlow.cont ({ start := j1, «end» := n }, bcur1)) := by
            unfold f5w24_prover.eval_q1_at_g_loop0_loop0.body
            rw [hnext_j, prod_bind_ok]; dsimp only
            rw [hget, rok_bind, hm1, rok_bind, rlift_bind, hupd, rok_bind]
          conv_lhs => unfold f5w24_prover.eval_q1_at_g_loop0_loop0; rw [loop]
          dsimp only; rw [hbody, rok_bind]; exact hrest_j
      obtain ⟨cur1, hin, hcur1_i⟩ :=
        hinner n.val 0#usize (by change 0 + n.val = n.val; omega) cur
          (fun r hr => hinv r (by omega)) (fun _ hr => by change _ < 0 at hr; omega)
      obtain ⟨m, m1, x1, hm, hm1, hx1, hx1_c, hx1_a⟩ := sqMap_step_m31 x hx_c
      have hbit1_val' : bit1.val = bit.val + 1 := hbit1_val
      have hx1_iter : absM31 x1 = sqMap^[bit1.val.toNat] (absM31 x0) := by
        rw [hx1_a, hx_a, show bit1.val.toNat = bit.val.toNat + 1 by omega, Function.iterate_succ_apply']
      obtain ⟨out, hrest, hout⟩ := ih bit1 (by omega) (by omega) cur1 x1 hx1_c hx1_iter
        (fun j hj => by
          have := hcur1_i j (by rw [show bit1.val.toNat = bit.val.toNat + 1 by omega] at hj; exact hj)
          simpa only [show bit1.val.toNat = bit.val.toNat + 1 by omega] using this)
      refine ⟨out, ?_, hout⟩
      have hbody : f5w24_prover.eval_q1_at_g_loop0.body { start := bit, «end» := 8#i32 } cur x =
          Result.ok (ControlFlow.cont ({ start := bit1, «end» := 8#i32 }, cur1, x1)) := by
        unfold f5w24_prover.eval_q1_at_g_loop0.body
        rw [hnext, prod_bind_ok]; dsimp only
        rw [rlift_bind, rlift_bind, hin, rok_bind, hm, rok_bind, hm1, rok_bind, hx1, rok_bind]
      conv_lhs => unfold f5w24_prover.eval_q1_at_g_loop0; rw [loop]
      dsimp only; rw [hbody, rok_bind]; exact hrest
  exact houter 8 0#i32 (by decide) (by decide) (Array.repeat 256#usize aspis_core.field.M31.ONE) x0 hx0 rfl
    (fun j hj => by
      have hj0 : j = 0 := by change j < 2 ^ (0 : ℕ) at hj; omega
      subst hj0
      refine ⟨?_, ?_⟩
      · simpa [Array.repeat_val] using h1c
      · simpa [Array.repeat_val, V2.ZK3.Concrete.line] using h1a)

/-- Exact refinement of `open_fibre_f5_loop0` (identical loop to `eval_q1_at_g_loop0`). -/
private theorem open_fibre_f5_basis_refines (x0 : M31) (hx0 : CanonM31 x0) :
    ∃ basis : Array M31 256#usize,
      f5w24_prover.open_fibre_f5_loop0 { start := 0#i32, «end» := 8#i32 }
        (Array.repeat 256#usize aspis_core.field.M31.ONE) x0 = Result.ok basis ∧
      ∀ j : Fin 256,
        let b := basis.val[j.val]'(by rw [basis.property]; exact j.isLt)
        CanonM31 b ∧ absM31 b = V2.ZK3.Concrete.line (absM31 x0) j.val 8 := by
  have h1c : CanonM31 aspis_core.field.M31.ONE := by unfold CanonM31 aspis_core.field.M31.ONE p; decide
  have h1a : absM31 aspis_core.field.M31.ONE = 1 := by simp [absM31, aspis_core.field.M31.ONE]
  have houter : ∀ (rem : ℕ) (bit : I32) (_ : 0 ≤ bit.val) (_ : bit.val.toNat + rem = 8)
      (cur : Array M31 256#usize) (x : M31) (hx_c : CanonM31 x)
      (hx_a : absM31 x = sqMap^[bit.val.toNat] (absM31 x0))
      (hinv : ∀ (j : ℕ) (hj : j < 2 ^ bit.val.toNat),
        let b := cur.val[j]'(by rw [array256_len cur]; have hp : 2 ^ bit.val.toNat ≤ 256 := Nat.pow_le_pow_right (by decide : 1 ≤ 2) (by omega : bit.val.toNat ≤ 8); omega)
        CanonM31 b ∧ absM31 b = V2.ZK3.Concrete.line (absM31 x0) j bit.val.toNat),
      ∃ out : Array M31 256#usize,
        f5w24_prover.open_fibre_f5_loop0 { start := bit, «end» := 8#i32 } cur x = Result.ok out ∧
        ∀ j : Fin 256,
          let b := out.val[j.val]'(by rw [out.property]; exact j.isLt)
          CanonM31 b ∧ absM31 b = V2.ZK3.Concrete.line (absM31 x0) j.val 8 := by
    intro rem; induction rem with
    | zero =>
      intro bit hb0 hrem cur x _ _ hinv
      have hbeq : bit = 8#i32 := IScalar.val_eq_imp _ _ (by change bit.val = 8; omega)
      refine ⟨cur, ?_, fun j => by
        have h := hinv j.val (by rw [show bit.val.toNat = 8 by omega]; exact j.isLt)
        simpa only [show bit.val.toNat = 8 by omega] using h⟩
      rw [hbeq]
      conv_lhs => unfold f5w24_prover.open_fibre_f5_loop0; rw [loop]
      have hbody : f5w24_prover.open_fibre_f5_loop0.body { start := 8#i32, «end» := 8#i32 } cur x =
          Result.ok (ControlFlow.done cur) := by
        unfold f5w24_prover.open_fibre_f5_loop0.body; rw [i32_step_next_eq, prod_bind_ok]
      dsimp only; rw [hbody, rok_bind]
    | succ rem ih =>
      intro bit hb0 hrem cur x hx_c hx_a hinv
      have hb_lt : bit.val < 8 := by omega
      let bit1 : I32 := I32.wrapping_add bit 1#i32
      obtain ⟨hnext, hbit1_val⟩ := i32_step_next_lt bit hb0 hb_lt
      let sh : U32 := IScalar.hcast .U32 bit
      have hsh_val : sh.val = bit.val.toNat := i32_hcast_u32_small bit hb0 hb_lt
      let n : Usize := Usize.wrapping_shl 1#usize sh
      have hn_val : n.val = 2 ^ bit.val.toNat := by
        have hpow_le : 2 ^ bit.val.toNat ≤ 128 := Nat.pow_le_pow_right (by decide : 1 ≤ 2) (by omega : bit.val.toNat ≤ 7)
        have h1u : (1#usize).val = 1 := rfl
        rw [usize_shl_val _ _ (by omega) (by rw [hsh_val, h1u]; omega), hsh_val, h1u, one_mul]
      have hinner : ∀ (rem_j : ℕ) (j : Usize) (_ : j.val + rem_j = n.val) (bcur : Array M31 256#usize)
          (hb_lo : ∀ (r : ℕ) (hr : r < n.val),
            let v := bcur.val[r]'(by rw [array256_len bcur]; have hp : 2 ^ bit.val.toNat ≤ 128 := Nat.pow_le_pow_right (by decide : 1 ≤ 2) (by omega : bit.val.toNat ≤ 7); omega)
            CanonM31 v ∧ absM31 v = V2.ZK3.Concrete.line (absM31 x0) r bit.val.toNat)
          (hb_hi : ∀ (r : ℕ) (hr : r < j.val),
            let v := bcur.val[n.val + r]'(by rw [array256_len bcur]; have hp : 2 ^ bit.val.toNat ≤ 128 := Nat.pow_le_pow_right (by decide : 1 ≤ 2) (by omega : bit.val.toNat ≤ 7); omega)
            CanonM31 v ∧ absM31 v = V2.ZK3.Concrete.line (absM31 x0) (n.val + r) (bit.val.toNat + 1)),
          ∃ bout : Array M31 256#usize,
            f5w24_prover.open_fibre_f5_loop0_loop0 { start := j, «end» := n } bcur x n = Result.ok bout ∧
            ∀ (r : ℕ) (hr : r < 2 ^ (bit.val.toNat + 1)),
              let v := bout.val[r]'(by rw [array256_len bout]; have hp : 2 ^ (bit.val.toNat + 1) ≤ 256 := Nat.pow_le_pow_right (by decide : 1 ≤ 2) (by omega : bit.val.toNat + 1 ≤ 8); omega)
              CanonM31 v ∧ absM31 v = V2.ZK3.Concrete.line (absM31 x0) r (bit.val.toNat + 1) := by
        intro rem_j; induction rem_j with
        | zero =>
          intro j hj bcur hb_lo hb_hi
          have hjeq : j = n := UScalar.val_eq_imp _ _ (by omega)
          refine ⟨bcur, ?_, fun r hr => ?_⟩
          · rw [hjeq]
            conv_lhs => unfold f5w24_prover.open_fibre_f5_loop0_loop0; rw [loop]
            have hbody : f5w24_prover.open_fibre_f5_loop0_loop0.body x n { start := n, «end» := n } bcur =
                Result.ok (ControlFlow.done bcur) := by
              unfold f5w24_prover.open_fibre_f5_loop0_loop0.body; rw [usize_step_next_eq_w, prod_bind_ok]
            dsimp only; rw [hbody, rok_bind]
          · by_cases hrn : r < n.val
            · obtain ⟨hc, ha⟩ := hb_lo r hrn
              exact ⟨hc, by rw [ha, line_succ_lt (absM31 x0) bit.val.toNat r (by omega)]⟩
            · have hr' : r - n.val < j.val := by rw [pow_succ'] at hr; omega
              have heq : n.val + (r - n.val) = r := by omega
              obtain ⟨hc, ha⟩ := hb_hi (r - n.val) hr'
              exact ⟨by simpa only [heq] using hc, by simpa only [heq] using ha⟩
        | succ rem_j ihj =>
          intro j hj bcur hb_lo hb_hi
          have hj_lt : j.val < n.val := by omega
          have hn_le : n.val ≤ 128 := by rw [hn_val]; exact Nat.pow_le_pow_right (by decide : 1 ≤ 2) (by omega : bit.val.toNat ≤ 7)
          let j1 : Usize := UScalar.ofNatCore (j.val + 1) (usize_lt_pow_w _ (by omega))
          have hj1 : j1.val = j.val + 1 := rfl
          have hnext_j := usize_step_next_lt_w j n hj_lt (by omega)
          have hget := array_index_usize_eq bcur j (by rw [array256_len bcur]; omega)
          obtain ⟨hcj, haj⟩ := hb_lo j.val hj_lt
          obtain ⟨m1, hm1, cm1, am1⟩ := m31_mul_refines (bcur.val[j.val]'(by rw [array256_len bcur]; omega)) x hcj hx_c
          let idx := Usize.wrapping_add n j
          have hidx : idx.val = n.val + j.val := by
            rw [Usize.wrapping_add_val_eq, UScalar.size_def]; exact Nat.mod_eq_of_lt (usize_lt_pow_w _ (by omega))
          obtain ⟨bcur1, hupd, hbcur1_v⟩ := array_update_eq bcur idx m1 (by rw [array256_len bcur, hidx]; omega)
          have hb_lo1 : ∀ (r : ℕ) (hr : r < n.val),
              let v := bcur1.val[r]'(by rw [array256_len bcur1]; omega)
              CanonM31 v ∧ absM31 v = V2.ZK3.Concrete.line (absM31 x0) r bit.val.toNat := by
            intro r hr
            have hel : bcur1.val[r]'(by rw [array256_len bcur1]; omega) = bcur.val[r]'(by rw [array256_len bcur]; omega) := by
              simp only [hbcur1_v]; exact list_getElem_set_ne bcur.val idx.val r m1 (by rw [array256_len bcur]; omega) (by omega)
            dsimp only; rw [hel]; exact hb_lo r hr
          have hb_hi1 : ∀ (r : ℕ) (hr : r < j1.val),
              let v := bcur1.val[n.val + r]'(by rw [array256_len bcur1]; omega)
              CanonM31 v ∧ absM31 v = V2.ZK3.Concrete.line (absM31 x0) (n.val + r) (bit.val.toNat + 1) := by
            intro r hr
            by_cases hreq : r = j.val
            · subst hreq
              have hel : bcur1.val[n.val + j.val]'(by rw [array256_len bcur1]; omega) = m1 := by
                simp only [hbcur1_v]; exact list_getElem_set_eq bcur.val idx.val (n.val + j.val) m1 (by rw [array256_len bcur]; omega) (by omega)
              refine ⟨by simpa only [hel] using cm1, ?_⟩
              rw [hel, am1, haj, hx_a, hn_val, line_succ_add (absM31 x0) bit.val.toNat j.val (by omega)]
            · have hel : bcur1.val[n.val + r]'(by rw [array256_len bcur1]; omega) = bcur.val[n.val + r]'(by rw [array256_len bcur]; omega) := by
                simp only [hbcur1_v]; exact list_getElem_set_ne bcur.val idx.val (n.val + r) m1 (by rw [array256_len bcur]; omega) (by omega)
              dsimp only; rw [hel]; exact hb_hi r (by omega)
          obtain ⟨bout, hrest_j, hbout⟩ := ihj j1 (by omega) bcur1 hb_lo1 hb_hi1
          refine ⟨bout, ?_, hbout⟩
          have hbody : f5w24_prover.open_fibre_f5_loop0_loop0.body x n { start := j, «end» := n } bcur =
              Result.ok (ControlFlow.cont ({ start := j1, «end» := n }, bcur1)) := by
            unfold f5w24_prover.open_fibre_f5_loop0_loop0.body
            rw [hnext_j, prod_bind_ok]; dsimp only
            rw [hget, rok_bind, hm1, rok_bind, rlift_bind, hupd, rok_bind]
          conv_lhs => unfold f5w24_prover.open_fibre_f5_loop0_loop0; rw [loop]
          dsimp only; rw [hbody, rok_bind]; exact hrest_j
      obtain ⟨cur1, hin, hcur1_i⟩ :=
        hinner n.val 0#usize (by change 0 + n.val = n.val; omega) cur
          (fun r hr => hinv r (by omega)) (fun _ hr => by change _ < 0 at hr; omega)
      obtain ⟨m, m1, x1, hm, hm1, hx1, hx1_c, hx1_a⟩ := sqMap_step_m31 x hx_c
      have hbit1_val' : bit1.val = bit.val + 1 := hbit1_val
      have hx1_iter : absM31 x1 = sqMap^[bit1.val.toNat] (absM31 x0) := by
        rw [hx1_a, hx_a, show bit1.val.toNat = bit.val.toNat + 1 by omega, Function.iterate_succ_apply']
      obtain ⟨out, hrest, hout⟩ := ih bit1 (by omega) (by omega) cur1 x1 hx1_c hx1_iter
        (fun j hj => by
          have hb1 : bit1.val.toNat = bit.val.toNat + 1 := by omega
          have := hcur1_i j (by rw [hb1] at hj; exact hj)
          simpa only [hb1] using this)
      refine ⟨out, ?_, hout⟩
      have hbody : f5w24_prover.open_fibre_f5_loop0.body { start := bit, «end» := 8#i32 } cur x =
          Result.ok (ControlFlow.cont ({ start := bit1, «end» := 8#i32 }, cur1, x1)) := by
        unfold f5w24_prover.open_fibre_f5_loop0.body
        rw [hnext, prod_bind_ok]; dsimp only
        rw [rlift_bind, rlift_bind, hin, rok_bind, hm, rok_bind, hm1, rok_bind, hx1, rok_bind]
      conv_lhs => unfold f5w24_prover.open_fibre_f5_loop0; rw [loop]
      dsimp only; rw [hbody, rok_bind]; exact hrest
  exact houter 8 0#i32 (by decide) (by decide) (Array.repeat 256#usize aspis_core.field.M31.ONE) x0 hx0 rfl
    (fun j hj => by
      have hj0 : j = 0 := by change j < 2 ^ (0 : ℕ) at hj; omega
      subst hj0
      refine ⟨?_, ?_⟩
      · simpa [Array.repeat_val] using h1c
      · simpa [Array.repeat_val, V2.ZK3.Concrete.line] using h1a)

/-- **Headline `eval_q1_at_g` refinement**: evaluates `q1` at fibre `u_idx < 2^21` in `G`,
matching the 256-term `Concrete.line` inner product at `x0 = 2 * (Domain.factored u_idx).1^2 - 1`. -/
theorem eval_q1_at_g_refines (q1 : Slice Decic) (hq1 : q1.val.length = 256)
    (hcan : ∀ j : Fin 256, CanonG (q1.val[j.val]'(by rw [hq1]; exact j.isLt)))
    (u_idx : Usize) (hu : u_idx.val < 2097152) :
    ∃ res : Decic,
      f5w24_prover.eval_q1_at_g q1 u_idx = Result.ok res ∧
      CanonG res ∧
      absG res = ∑ j : Fin 256,
        absG (q1.val[j.val]'(by rw [hq1]; exact j.isLt)) *
          algebraMap F G (algebraMap M F (V2.ZK3.Concrete.line (2 * (Domain.factored u_idx.val).1 ^ 2 - 1) j.val 8)) := by
  have hfi := fibre_index_new_ok u_idx hu
  obtain ⟨x0, hx0_ok, hx0_c, hx0_a⟩ := fast_domain_line_node_refines u_idx hu
  obtain ⟨basis, hbas_ok, hbas_i⟩ := eval_q1_at_g_basis_refines x0 hx0_c
  have hsum : ∀ (rem : ℕ) (j : Usize) (_ : j.val + rem = 256) (acc : Decic) (hacc_c : CanonG acc)
      (hacc_a : absG acc = ∑ k ∈ Finset.range j.val,
        if hk : k < 256 then
          absG (q1.val[k]'(by rw [hq1]; exact hk)) *
            algebraMap F G (algebraMap M F (V2.ZK3.Concrete.line (absM31 x0) k 8))
        else 0),
      ∃ res : Decic,
        f5w24_prover.eval_q1_at_g_loop1 { start := j, «end» := 256#usize } q1 basis acc = Result.ok res ∧
        CanonG res ∧
        absG res = ∑ k : Fin 256,
          absG (q1.val[k.val]'(by rw [hq1]; exact k.isLt)) *
            algebraMap F G (algebraMap M F (V2.ZK3.Concrete.line (absM31 x0) k.val 8)) := by
    intro rem; induction rem with
    | zero =>
      intro j hj acc hacc_c hacc_a
      have hjeq : j = 256#usize := UScalar.val_eq_imp _ _ (by change j.val = 256; omega)
      refine ⟨acc, ?_, hacc_c, ?_⟩
      · rw [hjeq]
        conv_lhs => unfold f5w24_prover.eval_q1_at_g_loop1; rw [loop]
        have hbody : f5w24_prover.eval_q1_at_g_loop1.body q1 basis { start := 256#usize, «end» := 256#usize } acc =
            Result.ok (ControlFlow.done acc) := by
          unfold f5w24_prover.eval_q1_at_g_loop1.body; rw [usize_step_next_eq_w, prod_bind_ok]
        dsimp only; rw [hbody, rok_bind]
      · rw [hacc_a, show j.val = 256 by omega, ← Fin.sum_univ_eq_sum_range (fun k =>
          if hk : k < 256 then
            absG (q1.val[k]'(by rw [hq1]; exact hk)) *
              algebraMap F G (algebraMap M F (V2.ZK3.Concrete.line (absM31 x0) k 8))
          else 0) 256]
        apply Finset.sum_congr rfl; intro k _
        rw [dite_eq_left k.isLt]
    | succ rem ih =>
      intro j hj acc hacc_c hacc_a
      have hj_lt : j.val < 256 := by omega
      let j1 : Usize := UScalar.ofNatCore (j.val + 1) (usize_lt_pow_w _ (by omega))
      have hnext := usize_step_next_lt_w j 256#usize (by change j.val < 256; exact hj_lt) (by decide)
      have hd := slice_index_usize_eq q1 j (by rw [hq1]; exact hj_lt)
      have hb := array_index_usize_eq basis j (by rw [basis.property]; exact hj_lt)
      obtain ⟨hbc, hba⟩ := hbas_i ⟨j.val, hj_lt⟩
      obtain ⟨d1, hd1, cd1, ad1⟩ := g_mul_m31 (q1.val[j.val]'(by rw [hq1]; exact hj_lt))
        (basis.val[j.val]'(by rw [basis.property]; exact hj_lt)) (hcan ⟨j.val, hj_lt⟩) hbc
      obtain ⟨acc1, hacc1, cacc1, aacc1⟩ := g_add acc d1 hacc_c cd1
      have ha1 : absG acc1 = ∑ k ∈ Finset.range j1.val,
          if hk : k < 256 then
            absG (q1.val[k]'(by rw [hq1]; exact hk)) *
              algebraMap F G (algebraMap M F (V2.ZK3.Concrete.line (absM31 x0) k 8))
          else 0 := by
        rw [show j1.val = j.val + 1 from rfl, Finset.sum_range_succ, aacc1, hacc_a, ad1, hba, dite_eq_left hj_lt]
      obtain ⟨res, hrest, hrc, hra⟩ := ih j1 (by change j.val + 1 + rem = 256; omega) acc1 cacc1 ha1
      refine ⟨res, ?_, hrc, hra⟩
      have hbody : f5w24_prover.eval_q1_at_g_loop1.body q1 basis { start := j, «end» := 256#usize } acc =
          Result.ok (ControlFlow.cont ({ start := j1, «end» := 256#usize }, acc1)) := by
        unfold f5w24_prover.eval_q1_at_g_loop1.body
        rw [hnext, prod_bind_ok]; dsimp only
        rw [hd, rok_bind, hb, rok_bind, hd1, rok_bind, hacc1, rok_bind]
      conv_lhs => unfold f5w24_prover.eval_q1_at_g_loop1; rw [loop]
      dsimp only; rw [hbody, rok_bind]; exact hrest
  obtain ⟨res, hloop, hrc, hra⟩ :=
    hsum 256 0#usize (by change 0 + 256 = 256; rfl) Decic.ZERO g_zero_canon (by simp [g_zero_abs])
  refine ⟨res, ?_, hrc, by simpa only [hx0_a] using hra⟩
  unfold f5w24_prover.eval_q1_at_g
  rw [hfi, rok_bind]
  have hunw : core.result.Result.unwrap aspis_core.r0.Error.Insts.CoreFmtDebug
      (core.result.Result.Ok u_idx) = Result.ok u_idx := rfl
  rw [hunw, rok_bind, hx0_ok, rok_bind]; dsimp +zetaHave only
  rw [hbas_ok, rok_bind, hloop]

/-! ### 5. `open_fibre_f5` Refinement (`c1_buf` = `c1LeafBytes`, `c2_buf` = `c2LeafBytes`) -/

private theorem payload_basis_symm_eq {K : Type} [Field K] {f : Polynomial K} (h : f ≠ 0)
    {n : ℕ} (d : f.natDegree = n) (x : Fin n → K) :
    (Payload.basis h d).symm x =
      ∑ i : Fin n, algebraMap K (AdjoinRoot f) (x i) * (AdjoinRoot.root f) ^ i.val := by
  subst n
  let b := AdjoinRoot.powerBasis h
  have eq : b.dim = f.natDegree := AdjoinRoot.powerBasis_dim h
  let e := finCongr eq
  change b.basis.equivFun.symm (fun i => x (e i)) = _
  rw [Module.Basis.equivFun_symm_apply, ← Equiv.sum_comp e]
  apply Finset.sum_congr rfl; intro i _
  rw [PowerBasis.basis_eq_pow, Algebra.smul_def]; rfl

/-- Linear independence of the 5 limbs of `eval5` via `Payload.quinticBasis`. -/
private theorem eval5_inj {a0 a1 a2 a3 a4 b0 b1 b2 b3 b4 : M}
    (h : eval5 a0 a1 a2 a3 a4 = eval5 b0 b1 b2 b3 b4) :
    a0 = b0 ∧ a1 = b1 ∧ a2 = b2 ∧ a3 = b3 ∧ a4 = b4 := by
  let va : Fin 5 → M := fun i => match i.val with
    | 0 => a0 | 1 => a1 | 2 => a2 | 3 => a3 | _ => a4
  let vb : Fin 5 → M := fun i => match i.val with
    | 0 => b0 | 1 => b1 | 2 => b2 | 3 => b3 | _ => b4
  have hsymm : ∀ v : Fin 5 → M,
      Payload.quinticBasis.symm v = eval5 (v 0) (v 1) (v 2) (v 3) (v 4) := by
    intro v
    rw [Payload.quinticBasis, payload_basis_symm_eq]
    simp only [Fin.sum_univ_succ, Fin.val_zero, Fin.val_succ, pow_zero, mul_one, Nat.reduceAdd,
      pow_one, Finset.univ_eq_empty, Finset.sum_empty, add_zero]
    unfold eval5; simp only [← add_assoc]; rfl
  have heq : Payload.quinticBasis.symm va = Payload.quinticBasis.symm vb := by
    rw [hsymm va, hsymm vb]; exact h
  have hfun := Payload.quinticBasis.symm.injective heq
  exact ⟨congrFun hfun 0, congrFun hfun 1, congrFun hfun 2, congrFun hfun 3, congrFun hfun 4⟩

private theorem limb_eq_getElem (x : Quintic) (k : Fin 5) :
    x.val[k.val]'(by rw [x.property]; exact k.isLt) = limb x k.val := by
  unfold limb; rw [List.getElem?_eq_getElem (by rw [x.property]; exact k.isLt)]; rfl

private theorem quintic_add_limbs (x y : Quintic) (hx : CanonF x) (hy : CanonF y) :
    ∃ z : Quintic, Quintic.add x y = Result.ok z ∧ CanonF z ∧
      ∀ k : Fin 5, absM31 (z.val[k.val]'(by rw [z.property]; exact k.isLt)) =
        absM31 (x.val[k.val]'(by rw [x.property]; exact k.isLt)) +
        absM31 (y.val[k.val]'(by rw [y.property]; exact k.isLt)) := by
  obtain ⟨z, hz, cz, az⟩ := f_add x y hx hy
  refine ⟨z, hz, cz, fun k => ?_⟩
  have heq : eval5 (absM31 (limb z 0)) (absM31 (limb z 1)) (absM31 (limb z 2)) (absM31 (limb z 3)) (absM31 (limb z 4)) =
      eval5 (absM31 (limb x 0) + absM31 (limb y 0)) (absM31 (limb x 1) + absM31 (limb y 1))
        (absM31 (limb x 2) + absM31 (limb y 2)) (absM31 (limb x 3) + absM31 (limb y 3))
        (absM31 (limb x 4) + absM31 (limb y 4)) := by
    rw [eval5_add]; exact az
  obtain ⟨e0, e1, e2, e3, e4⟩ := eval5_inj heq
  rw [limb_eq_getElem z k, limb_eq_getElem x k, limb_eq_getElem y k]
  fin_cases k
  · exact e0
  · exact e1
  · exact e2
  · exact e3
  · exact e4

private theorem quintic_sub_limbs (x y : Quintic) (hx : CanonF x) (hy : CanonF y) :
    ∃ z : Quintic, Quintic.sub x y = Result.ok z ∧ CanonF z ∧
      ∀ k : Fin 5, absM31 (z.val[k.val]'(by rw [z.property]; exact k.isLt)) =
        absM31 (x.val[k.val]'(by rw [x.property]; exact k.isLt)) -
        absM31 (y.val[k.val]'(by rw [y.property]; exact k.isLt)) := by
  obtain ⟨z, hz, cz, az⟩ := f_sub x y hx hy
  refine ⟨z, hz, cz, fun k => ?_⟩
  have heq : eval5 (absM31 (limb z 0)) (absM31 (limb z 1)) (absM31 (limb z 2)) (absM31 (limb z 3)) (absM31 (limb z 4)) =
      eval5 (absM31 (limb x 0) - absM31 (limb y 0)) (absM31 (limb x 1) - absM31 (limb y 1))
        (absM31 (limb x 2) - absM31 (limb y 2)) (absM31 (limb x 3) - absM31 (limb y 3))
        (absM31 (limb x 4) - absM31 (limb y 4)) := by
    rw [eval5_sub]; exact az
  obtain ⟨e0, e1, e2, e3, e4⟩ := eval5_inj heq
  rw [limb_eq_getElem z k, limb_eq_getElem x k, limb_eq_getElem y k]
  fin_cases k
  · exact e0
  · exact e1
  · exact e2
  · exact e3
  · exact e4

private theorem quintic_mul_m31_limbs (x : Quintic) (y : M31) (hx : CanonF x) (hy : CanonM31 y) :
    ∃ z : Quintic, Quintic.mul_m31 x y = Result.ok z ∧ CanonF z ∧
      ∀ k : Fin 5, absM31 (z.val[k.val]'(by rw [z.property]; exact k.isLt)) =
        absM31 (x.val[k.val]'(by rw [x.property]; exact k.isLt)) * absM31 y := by
  obtain ⟨z, hz, cz, az⟩ := f_mul_m31 x y hx hy
  refine ⟨z, hz, cz, fun k => ?_⟩
  have heq : eval5 (absM31 (limb z 0)) (absM31 (limb z 1)) (absM31 (limb z 2)) (absM31 (limb z 3)) (absM31 (limb z 4)) =
      eval5 (absM31 (limb x 0) * absM31 y) (absM31 (limb x 1) * absM31 y)
        (absM31 (limb x 2) * absM31 y) (absM31 (limb x 3) * absM31 y)
        (absM31 (limb x 4) * absM31 y) := by
    change absF z = _
    rw [az]; unfold absF eval5; simp only [map_mul]; ring
  obtain ⟨e0, e1, e2, e3, e4⟩ := eval5_inj heq
  rw [limb_eq_getElem z k, limb_eq_getElem x k]
  fin_cases k
  · exact e0
  · exact e1
  · exact e2
  · exact e3
  · exact e4

private theorem quintic_mul_from_m31_limbs (s : M31) (x : Quintic) (hs : CanonM31 s) (hx : CanonF x) :
    ∃ qs z : Quintic, Quintic.from_m31 s = Result.ok qs ∧ Quintic.mul qs x = Result.ok z ∧
      CanonF z ∧
      ∀ k : Fin 5, absM31 (z.val[k.val]'(by rw [z.property]; exact k.isLt)) =
        absM31 s * absM31 (x.val[k.val]'(by rw [x.property]; exact k.isLt)) := by
  obtain ⟨qs, hqs, cqs, aqs⟩ := f_from_m31 s hs
  obtain ⟨z, hz, cz, az⟩ := f_mul qs x cqs hx
  refine ⟨qs, z, hqs, hz, cz, ?_⟩
  have heq : eval5 (absM31 (limb z 0)) (absM31 (limb z 1)) (absM31 (limb z 2)) (absM31 (limb z 3)) (absM31 (limb z 4)) =
      eval5 (absM31 s * absM31 (limb x 0)) (absM31 s * absM31 (limb x 1))
        (absM31 s * absM31 (limb x 2)) (absM31 s * absM31 (limb x 3)) (absM31 s * absM31 (limb x 4)) := by
    change absF z = _
    rw [az, aqs]
    simp only [absF, eval5, map_mul]; ring
  obtain ⟨e0, e1, e2, e3, e4⟩ := eval5_inj heq
  intro k; rw [limb_eq_getElem z k, limb_eq_getElem x k]; fin_cases k
  · exact e0
  · exact e1
  · exact e2
  · exact e3
  · exact e4

/-- Refinement of `aspis_core.r0.fold.phi_inverse` at `M31` (`open_fibre_f5_loop1`). -/
private theorem phi_inverse_m31_refines (x y : M31) (hx : CanonM31 x) (hy : CanonM31 y)
    (h : Array M31 4#usize) (hh : ∀ s : Fin 4, CanonM31 (h.val[s.val]'(by rw [h.property]; exact s.isLt))) :
    ∃ vals : Array M31 4#usize,
      aspis_core.r0.fold.phi_inverse aspis_core.field.M31.Insts.Aspis_coreR0ScalarCodeField x y h = Result.ok vals ∧
      (∀ s : Fin 4, CanonM31 (vals.val[s.val]'(by rw [vals.property]; exact s.isLt))) ∧
      ∀ s : Fin 4,
        let h0 := absM31 (h.val[0]'(by rw [h.property]; decide))
        let h1 := absM31 (h.val[1]'(by rw [h.property]; decide))
        let h2 := absM31 (h.val[2]'(by rw [h.property]; decide))
        let h3 := absM31 (h.val[3]'(by rw [h.property]; decide))
        let v := absM31 y * h1; let w := absM31 x * h2; let z := absM31 x * absM31 y * h3
        absM31 (vals.val[s.val]'(by rw [vals.property]; exact s.isLt)) =
          if s.val = 0 then h0 + v + w + z else if s.val = 1 then h0 - v + w - z
          else if s.val = 2 then h0 - v - w + z else h0 + v - w - z := by
  let h0 := h.val[0]'(by rw [h.property]; decide); let h1 := h.val[1]'(by rw [h.property]; decide)
  let h2 := h.val[2]'(by rw [h.property]; decide); let h3 := h.val[3]'(by rw [h.property]; decide)
  obtain ⟨a, ha, ca, aa⟩ := m31_mul_refines y h1 hy (hh 1)
  obtain ⟨b, hb, cb, ab⟩ := m31_mul_refines x h2 hx (hh 2)
  obtain ⟨t, ht, ct, at'⟩ := m31_mul_refines x y hx hy
  obtain ⟨c, hc, cc, ac⟩ := m31_mul_refines t h3 ct (hh 3)
  obtain ⟨t1, ht1, ct1, at1⟩ := m31_add_refines h0 a (hh 0) ca
  obtain ⟨t2, ht2, ct2, at2⟩ := m31_add_refines t1 b ct1 cb
  obtain ⟨t3, ht3, ct3, at3⟩ := m31_add_refines t2 c ct2 cc
  obtain ⟨t4, ht4, ct4, at4⟩ := m31_sub_refines h0 a (hh 0) ca
  obtain ⟨t5, ht5, ct5, at5⟩ := m31_add_refines t4 b ct4 cb
  obtain ⟨t6, ht6, ct6, at6⟩ := m31_sub_refines t5 c ct5 cc
  obtain ⟨t7, ht7, ct7, at7⟩ := m31_sub_refines t4 b ct4 cb
  obtain ⟨t8, ht8, ct8, at8⟩ := m31_add_refines t7 c ct7 cc
  obtain ⟨t9, ht9, ct9, at9⟩ := m31_sub_refines t1 b ct1 cb
  obtain ⟨t10, ht10, ct10, at10⟩ := m31_sub_refines t9 c ct9 cc
  refine ⟨Array.make 4#usize [t3, t6, t8, t10], ?_, ?_, ?_⟩
  · unfold aspis_core.r0.fold.phi_inverse
    have hi0 := array_index_usize_eq h 0#usize (by rw [h.property]; decide)
    have hi1 := array_index_usize_eq h 1#usize (by rw [h.property]; decide)
    have hi2 := array_index_usize_eq h 2#usize (by rw [h.property]; decide)
    have hi3 := array_index_usize_eq h 3#usize (by rw [h.property]; decide)
    rw [hi0, rok_bind, hi1, rok_bind, hi2, rok_bind, hi3, rok_bind]
    change (do let a' ← aspis_core.field.M31.mul y h1
               let b' ← aspis_core.field.M31.mul x h2
               let t' ← aspis_core.field.M31.mul x y
               let c' ← aspis_core.field.M31.mul t' h3
               let t1' ← aspis_core.field.M31.add h0 a'
               let t2' ← aspis_core.field.M31.add t1' b'
               let t3' ← aspis_core.field.M31.add t2' c'
               let t4' ← aspis_core.field.M31.sub h0 a'
               let t5' ← aspis_core.field.M31.add t4' b'
               let t6' ← aspis_core.field.M31.sub t5' c'
               let t7' ← aspis_core.field.M31.sub t4' b'
               let t8' ← aspis_core.field.M31.add t7' c'
               let t9' ← aspis_core.field.M31.sub t1' b'
               let t10' ← aspis_core.field.M31.sub t9' c'
               Result.ok (Array.make 4#usize [t3', t6', t8', t10'])) = _
    rw [ha]; refine Eq.trans (bind_ok _ _) ?_
    rw [hb]; refine Eq.trans (bind_ok _ _) ?_
    rw [ht]; refine Eq.trans (bind_ok _ _) ?_
    rw [hc]; refine Eq.trans (bind_ok _ _) ?_
    rw [ht1]; refine Eq.trans (bind_ok _ _) ?_
    rw [ht2]; refine Eq.trans (bind_ok _ _) ?_
    rw [ht3]; refine Eq.trans (bind_ok _ _) ?_
    rw [ht4]; refine Eq.trans (bind_ok _ _) ?_
    rw [ht5]; refine Eq.trans (bind_ok _ _) ?_
    rw [ht6]; refine Eq.trans (bind_ok _ _) ?_
    rw [ht7]; refine Eq.trans (bind_ok _ _) ?_
    rw [ht8]; refine Eq.trans (bind_ok _ _) ?_
    rw [ht9]; refine Eq.trans (bind_ok _ _) ?_
    rw [ht10]; exact bind_ok _ _
  · intro s; fin_cases s <;> assumption
  · intro s; fin_cases s
    · change absM31 t3 = _; rw [ite_eq_left rfl, at3, at2, at1, aa, ab, ac, at']
    · change absM31 t6 = _; rw [ite_eq_right (by decide), ite_eq_left rfl, at6, at5, at4, aa, ab, ac, at']
    · change absM31 t8 = _; rw [ite_eq_right (by decide), ite_eq_right (by decide), ite_eq_left rfl, at8, at7, at4, aa, ab, ac, at']
    · change absM31 t10 = _; rw [ite_eq_right (by decide), ite_eq_right (by decide), ite_eq_right (by decide), at10, at9, at1, aa, ab, ac, at']

/-- Refinement of `open_fibre_f5.eval_f_col` to `Online.valueAt` on all 5 `M31` limbs. -/
private theorem open_fibre_eval_f_col_refines
    (u : ℕ) (hu : u < V2.Sound.N)
    (pt : aspis_core.r0.domain.Point M31) (hpt_x : CanonM31 pt.x) (hpt_y : CanonM31 pt.y)
    (hpt_fac : (absM31 pt.x, absM31 pt.y) = Domain.factored u)
    (basis : Array M31 256#usize)
    (hbas : ∀ j : Fin 256,
      let b := basis.val[j.val]'(by rw [basis.property]; exact j.isLt)
      CanonM31 b ∧ absM31 b = V2.ZK3.Concrete.line (2 * (Domain.factored u).1 ^ 2 - 1) j.val 8)
    (coeff : Array Quintic 1024#usize)
    (hcoeff : ∀ j : Fin 1024, CanonF (coeff.val[j.val]'(by rw [coeff.property]; exact j.isLt))) :
    ∃ vals : Array Quintic 4#usize,
      f5w24_prover.open_fibre_f5.eval_f_col basis pt coeff = Result.ok vals ∧
      (∀ s : Fin 4, CanonF (vals.val[s.val]'(by rw [vals.property]; exact s.isLt))) ∧
      ∀ (s : Fin 4) (k : Fin 5),
        absM31 ((vals.val[s.val]'(by rw [vals.property]; exact s.isLt)).val[k.val]'(by
          rw [(vals.val[s.val]'(by rw [vals.property]; exact s.isLt)).property]; exact k.isLt)) =
          Online.valueAt ⟨u, hu⟩ (fun j : Fin 1024 =>
            absM31 ((coeff.val[j.val]'(by rw [coeff.property]; exact j.isLt)).val[k.val]'(by
              rw [(coeff.val[j.val]'(by rw [coeff.property]; exact j.isLt)).property]; exact k.isLt))) s.val := by
  let colOf (k : Fin 5) : Online.Column := fun j =>
    absM31 ((coeff.val[j.val]'(by rw [coeff.property]; exact j.isLt)).val[k.val]'(by
      rw [(coeff.val[j.val]'(by rw [coeff.property]; exact j.isLt)).property]; exact k.isLt))
  -- Accumulate ch[r] = ∑ j : Fin 256, coeff[4*j + r] * basis[j]
  have hacc : ∀ (rem : ℕ) (j : Usize) (_ : j.val + rem = 256) (ch : Array Quintic 4#usize)
      (hch_c : ∀ r : Fin 4, CanonF (ch.val[r.val]'(by rw [ch.property]; exact r.isLt)))
      (hch_a : ∀ (r : Fin 4) (k : Fin 5),
        absM31 ((ch.val[r.val]'(by rw [ch.property]; exact r.isLt)).val[k.val]'(by
          rw [(ch.val[r.val]'(by rw [ch.property]; exact r.isLt)).property]; exact k.isLt)) =
          ∑ t ∈ Finset.range j.val, if ht : t < 256 then
            colOf k ⟨4 * t + r.val, by omega⟩ * V2.ZK3.Concrete.line (2 * (Domain.factored u).1 ^ 2 - 1) t 8
          else 0),
      ∃ ch_out : Array Quintic 4#usize,
        f5w24_prover.open_fibre_f5.eval_f_col_loop0 { start := j, «end» := 256#usize } basis coeff ch = Result.ok ch_out ∧
        (∀ r : Fin 4, CanonF (ch_out.val[r.val]'(by rw [ch_out.property]; exact r.isLt))) ∧
        ∀ (r : Fin 4) (k : Fin 5),
          absM31 ((ch_out.val[r.val]'(by rw [ch_out.property]; exact r.isLt)).val[k.val]'(by
            rw [(ch_out.val[r.val]'(by rw [ch_out.property]; exact r.isLt)).property]; exact k.isLt)) =
            Online.channel ⟨u, hu⟩ (colOf k) r := by
    intro rem; induction rem with
    | zero =>
      intro j hj ch hch_c hch_a
      have hjeq : j = 256#usize := UScalar.val_eq_imp _ _ (by change j.val = 256; omega)
      refine ⟨ch, ?_, hch_c, fun r k => ?_⟩
      · rw [hjeq]
        conv_lhs => unfold f5w24_prover.open_fibre_f5.eval_f_col_loop0; rw [loop]
        have hbody : f5w24_prover.open_fibre_f5.eval_f_col_loop0.body basis coeff
            { start := 256#usize, «end» := 256#usize } ch = Result.ok (ControlFlow.done ch) := by
          unfold f5w24_prover.open_fibre_f5.eval_f_col_loop0.body; rw [usize_step_next_eq_w, prod_bind_ok]
        dsimp only; rw [hbody, rok_bind]
      · rw [hch_a r k, show j.val = 256 by omega, Online.channel,
            ← Fin.sum_univ_eq_sum_range (fun t => if ht : t < 256 then
              colOf k ⟨4 * t + r.val, by omega⟩ * V2.ZK3.Concrete.line (2 * (Domain.factored u).1 ^ 2 - 1) t 8
            else 0) 256]
        apply Finset.sum_congr rfl; intro t _; rw [dite_eq_left t.isLt]
    | succ rem ih =>
      intro j hj ch hch_c hch_a
      have hj_lt : j.val < 256 := by omega
      let j1 : Usize := UScalar.ofNatCore (j.val + 1) (usize_lt_pow_w _ (by omega))
      have hnext := usize_step_next_lt_w j 256#usize (by change j.val < 256; exact hj_lt) (by decide)
      have hb_get := array_index_usize_eq basis j (by rw [basis.property]; exact hj_lt)
      obtain ⟨hbc, hba⟩ := hbas ⟨j.val, hj_lt⟩
      let bv := basis.val[j.val]'(by rw [basis.property]; exact hj_lt)
      -- Inner loop over r = 0..3
      have hinner : ∀ (rem_r : ℕ) (r : Usize) (_ : r.val + rem_r = 4) (ccur : Array Quintic 4#usize)
          (hcc_c : ∀ s : Fin 4, CanonF (ccur.val[s.val]'(by rw [ccur.property]; exact s.isLt)))
          (hcc_a : ∀ (s : Fin 4) (k : Fin 5),
            absM31 ((ccur.val[s.val]'(by rw [ccur.property]; exact s.isLt)).val[k.val]'(by
              rw [(ccur.val[s.val]'(by rw [ccur.property]; exact s.isLt)).property]; exact k.isLt)) =
              ∑ t ∈ Finset.range (if s.val < r.val then j.val + 1 else j.val), if ht : t < 256 then
                colOf k ⟨4 * t + s.val, by omega⟩ * V2.ZK3.Concrete.line (2 * (Domain.factored u).1 ^ 2 - 1) t 8
              else 0),
          ∃ ch1 : Array Quintic 4#usize,
            f5w24_prover.open_fibre_f5.eval_f_col_loop0_loop0 { start := r, «end» := 4#usize } coeff ccur j bv =
              Result.ok ch1 ∧
            (∀ s : Fin 4, CanonF (ch1.val[s.val]'(by rw [ch1.property]; exact s.isLt))) ∧
            ∀ (s : Fin 4) (k : Fin 5),
              absM31 ((ch1.val[s.val]'(by rw [ch1.property]; exact s.isLt)).val[k.val]'(by
                rw [(ch1.val[s.val]'(by rw [ch1.property]; exact s.isLt)).property]; exact k.isLt)) =
                ∑ t ∈ Finset.range j1.val, if ht : t < 256 then
                  colOf k ⟨4 * t + s.val, by omega⟩ * V2.ZK3.Concrete.line (2 * (Domain.factored u).1 ^ 2 - 1) t 8
                else 0 := by
        intro rem_r; induction rem_r with
        | zero =>
          intro r hr ccur hcc_c hcc_a
          have hreq : r = 4#usize := UScalar.val_eq_imp _ _ (by change r.val = 4; omega)
          refine ⟨ccur, ?_, hcc_c, fun s k => by simpa [show s.val < r.val by omega, show j1.val = j.val + 1 from rfl] using hcc_a s k⟩
          rw [hreq]
          conv_lhs => unfold f5w24_prover.open_fibre_f5.eval_f_col_loop0_loop0; rw [loop]
          have hbody : f5w24_prover.open_fibre_f5.eval_f_col_loop0_loop0.body coeff j bv
              { start := 4#usize, «end» := 4#usize } ccur = Result.ok (ControlFlow.done ccur) := by
            unfold f5w24_prover.open_fibre_f5.eval_f_col_loop0_loop0.body; rw [usize_step_next_eq_w, prod_bind_ok]
          dsimp only; rw [hbody, rok_bind]
        | succ rem_r ihr =>
          intro r hr ccur hcc_c hcc_a
          have hr_lt : r.val < 4 := by omega
          let r1 : Usize := UScalar.ofNatCore (r.val + 1) (usize_lt_pow_w _ (by omega))
          have hnext_r := usize_step_next_lt_w r 4#usize (by change r.val < 4; exact hr_lt) (by decide)
          have hq_get := array_index_usize_eq ccur r (by rw [ccur.property]; exact hr_lt)
          let idx := Usize.wrapping_add (Usize.wrapping_mul 4#usize j) r
          have hidx : idx.val = 4 * j.val + r.val := by
            have hm : (Usize.wrapping_mul 4#usize j).val = 4 * j.val := by
              rw [Usize.wrapping_mul_val_eq, UScalar.size_def]; exact Nat.mod_eq_of_lt (usize_lt_pow_w _ (by change 4 * j.val ≤ 2 ^ 31; omega))
            rw [Usize.wrapping_add_val_eq, UScalar.size_def, hm]; exact Nat.mod_eq_of_lt (usize_lt_pow_w _ (by omega))
          have hlen1024 : coeff.val.length = 1024 := coeff.property
          have hc_get := array_index_usize_eq coeff idx (by rw [hlen1024, hidx]; omega)
          obtain ⟨q2, hq2, cq2, aq2⟩ := quintic_mul_m31_limbs (coeff.val[idx.val]'(by rw [hlen1024, hidx]; omega)) bv
            (hcoeff ⟨idx.val, by omega⟩) hbc
          obtain ⟨q3, hq3, cq3, aq3⟩ := quintic_add_limbs (ccur.val[r.val]'(by rw [ccur.property]; exact hr_lt)) q2
            (hcc_c ⟨r.val, hr_lt⟩) cq2
          obtain ⟨ccur1, hupd, hccur1_v⟩ := array_update_eq ccur r q3 (by rw [ccur.property]; exact hr_lt)
          have hcc1_c : ∀ s : Fin 4, CanonF (ccur1.val[s.val]'(by rw [ccur1.property]; exact s.isLt)) := by
            intro s; by_cases hs : s.val = r.val
            · have hel : ccur1.val[s.val]'(by rw [ccur1.property]; exact s.isLt) = q3 := by
                simp only [hccur1_v]; exact list_getElem_set_eq ccur.val r.val s.val q3 (by rw [ccur.property]; exact hr_lt) (Eq.symm hs)
              simpa only [hel] using cq3
            · have hel : ccur1.val[s.val]'(by rw [ccur1.property]; exact s.isLt) = ccur.val[s.val]'(by rw [ccur.property]; exact s.isLt) := by
                simp only [hccur1_v]; exact list_getElem_set_ne ccur.val r.val s.val q3 (by rw [ccur.property]; exact s.isLt) (Ne.symm hs)
              simpa only [hel] using hcc_c s
          have hcc1_a : ∀ (s : Fin 4) (k : Fin 5),
              absM31 ((ccur1.val[s.val]'(by rw [ccur1.property]; exact s.isLt)).val[k.val]'(by
                rw [(ccur1.val[s.val]'(by rw [ccur1.property]; exact s.isLt)).property]; exact k.isLt)) =
                ∑ t ∈ Finset.range (if s.val < r1.val then j.val + 1 else j.val), if ht : t < 256 then
                  colOf k ⟨4 * t + s.val, by omega⟩ * V2.ZK3.Concrete.line (2 * (Domain.factored u).1 ^ 2 - 1) t 8
                else 0 := by
            intro s k
            by_cases hs : s.val = r.val
            · have hel : ccur1.val[s.val]'(by rw [ccur1.property]; exact s.isLt) = q3 := by
                simp only [hccur1_v]; exact list_getElem_set_eq ccur.val r.val s.val q3 (by rw [ccur.property]; exact hr_lt) (Eq.symm hs)
              have hlt1 : s.val < r1.val := by change s.val < r.val + 1; omega
              have hnlt : ¬ s.val < r.val := by omega
              simp only [hel, hlt1, ↓reduceIte]
              rw [aq3 k, aq2 k, hba, Finset.sum_range_succ, dite_eq_left hj_lt]
              have hprev := hcc_a ⟨r.val, hr_lt⟩ k
              simp only [lt_irrefl, ↓reduceIte] at hprev
              rw [hprev]
              congr 1
              · apply Finset.sum_congr rfl; intro t _; split_ifs <;> simp [hs]
              · simp only [colOf, hidx, hs]
            · have hel : ccur1.val[s.val]'(by rw [ccur1.property]; exact s.isLt) = ccur.val[s.val]'(by rw [ccur.property]; exact s.isLt) := by
                simp only [hccur1_v]; exact list_getElem_set_ne ccur.val r.val s.val q3 (by rw [ccur.property]; exact s.isLt) (Ne.symm hs)
              have hiff : (s.val < r1.val) ↔ (s.val < r.val) := by change (s.val < r.val + 1) ↔ _; omega
              simp only [hel, hiff]; exact hcc_a s k
          obtain ⟨ch1, hrest_r, hc1, ha1⟩ := ihr r1 (by change r.val + 1 + rem_r = 4; omega) ccur1 hcc1_c hcc1_a
          refine ⟨ch1, ?_, hc1, ha1⟩
          have hbody : f5w24_prover.open_fibre_f5.eval_f_col_loop0_loop0.body coeff j bv
              { start := r, «end» := 4#usize } ccur =
              Result.ok (ControlFlow.cont ({ start := r1, «end» := 4#usize }, ccur1)) := by
            unfold f5w24_prover.open_fibre_f5.eval_f_col_loop0_loop0.body
            rw [hnext_r, prod_bind_ok]; dsimp only
            rw [hq_get, rok_bind, rlift_bind, rlift_bind, hc_get, rok_bind, hq2, rok_bind, hq3, rok_bind, hupd, rok_bind]
          conv_lhs => unfold f5w24_prover.open_fibre_f5.eval_f_col_loop0_loop0; rw [loop]
          dsimp only; rw [hbody, rok_bind]; exact hrest_r
      obtain ⟨ch1, hin, hch1_c, hch1_a⟩ :=
        hinner 4 0#usize (by change 0 + 4 = 4; rfl) ch hch_c (fun s k => by
          simp only [show ¬ s.val < (0#usize).val by change ¬ s.val < 0; omega, ↓reduceIte]
          exact hch_a s k)
      obtain ⟨ch_out, hrest, hco_c, hco_a⟩ := ih j1 (by change j.val + 1 + rem = 256; omega) ch1 hch1_c hch1_a
      refine ⟨ch_out, ?_, hco_c, hco_a⟩
      have hbody : f5w24_prover.open_fibre_f5.eval_f_col_loop0.body basis coeff
          { start := j, «end» := 256#usize } ch =
          Result.ok (ControlFlow.cont ({ start := j1, «end» := 256#usize }, ch1)) := by
        unfold f5w24_prover.open_fibre_f5.eval_f_col_loop0.body
        rw [hnext, prod_bind_ok]; dsimp only
        rw [hb_get, rok_bind, hin, rok_bind]
      conv_lhs => unfold f5w24_prover.open_fibre_f5.eval_f_col_loop0; rw [loop]
      dsimp only; rw [hbody, rok_bind]; exact hrest
  obtain ⟨ch1, hch1_ok, hch1_c, hch1_a⟩ :=
    hacc 256 0#usize (by change 0 + 256 = 256; rfl) (Array.repeat 4#usize Quintic.ZERO)
      (fun r => by fin_cases r <;> simpa [Array.repeat_val] using quintic_zero_canon)
      (fun r k => by fin_cases r <;> fin_cases k <;> simp [Array.repeat_val, Quintic.ZERO, absM31])
  -- Now phi_inverse on Quintic with qx' = from_m31 pt.x, qx = from_m31 pt.y
  let h0 := ch1.val[0]'(by rw [ch1.property]; decide); let h1 := ch1.val[1]'(by rw [ch1.property]; decide)
  let h2 := ch1.val[2]'(by rw [ch1.property]; decide); let h3 := ch1.val[3]'(by rw [ch1.property]; decide)
  obtain ⟨qx, hqx, cqx, haqx⟩ := f_from_m31 pt.y hpt_y
  obtain ⟨qx', hqx', cqx', haqx'⟩ := f_from_m31 pt.x hpt_x
  obtain ⟨a, ha, ca, aa_abs⟩ := f_mul qx h1 cqx (hch1_c 1)
  have aa : ∀ k : Fin 5, absM31 (a.val[k.val]'(by rw [a.property]; exact k.isLt)) =
      absM31 pt.y * absM31 (h1.val[k.val]'(by rw [h1.property]; exact k.isLt)) := by
    have heq : eval5 (absM31 (limb a 0)) (absM31 (limb a 1)) (absM31 (limb a 2)) (absM31 (limb a 3)) (absM31 (limb a 4)) =
        eval5 (absM31 pt.y * absM31 (limb h1 0)) (absM31 pt.y * absM31 (limb h1 1))
              (absM31 pt.y * absM31 (limb h1 2)) (absM31 pt.y * absM31 (limb h1 3))
              (absM31 pt.y * absM31 (limb h1 4)) := by
      change absF a = _; rw [aa_abs, haqx]; simp only [absF, eval5, map_mul]; ring
    obtain ⟨e0, e1, e2, e3, e4⟩ := eval5_inj heq
    intro k; rw [limb_eq_getElem a k, limb_eq_getElem h1 k]; fin_cases k
    · exact e0
    · exact e1
    · exact e2
    · exact e3
    · exact e4
  obtain ⟨b, hb, cb, ab_abs⟩ := f_mul qx' h2 cqx' (hch1_c 2)
  have ab : ∀ k : Fin 5, absM31 (b.val[k.val]'(by rw [b.property]; exact k.isLt)) =
      absM31 pt.x * absM31 (h2.val[k.val]'(by rw [h2.property]; exact k.isLt)) := by
    have heq : eval5 (absM31 (limb b 0)) (absM31 (limb b 1)) (absM31 (limb b 2)) (absM31 (limb b 3)) (absM31 (limb b 4)) =
        eval5 (absM31 pt.x * absM31 (limb h2 0)) (absM31 pt.x * absM31 (limb h2 1))
              (absM31 pt.x * absM31 (limb h2 2)) (absM31 pt.x * absM31 (limb h2 3))
              (absM31 pt.x * absM31 (limb h2 4)) := by
      change absF b = _; rw [ab_abs, haqx']; simp only [absF, eval5, map_mul]; ring
    obtain ⟨e0, e1, e2, e3, e4⟩ := eval5_inj heq
    intro k; rw [limb_eq_getElem b k, limb_eq_getElem h2 k]; fin_cases k
    · exact e0
    · exact e1
    · exact e2
    · exact e3
    · exact e4
  obtain ⟨t, ht, ct, at'⟩ := f_mul qx' qx cqx' cqx
  obtain ⟨c, hc, cc, ac_abs⟩ := f_mul t h3 ct (hch1_c 3)
  have ac : ∀ k : Fin 5, absM31 (c.val[k.val]'(by rw [c.property]; exact k.isLt)) =
      absM31 pt.x * absM31 pt.y * absM31 (h3.val[k.val]'(by rw [h3.property]; exact k.isLt)) := by
    have heq : eval5 (absM31 (limb c 0)) (absM31 (limb c 1)) (absM31 (limb c 2)) (absM31 (limb c 3)) (absM31 (limb c 4)) =
        eval5 (absM31 pt.x * absM31 pt.y * absM31 (limb h3 0))
              (absM31 pt.x * absM31 pt.y * absM31 (limb h3 1))
              (absM31 pt.x * absM31 pt.y * absM31 (limb h3 2))
              (absM31 pt.x * absM31 pt.y * absM31 (limb h3 3))
              (absM31 pt.x * absM31 pt.y * absM31 (limb h3 4)) := by
      change absF c = _
      rw [ac_abs, at', haqx', haqx]
      simp only [absF, eval5, map_mul]; ring
    obtain ⟨e0, e1, e2, e3, e4⟩ := eval5_inj heq
    intro k; rw [limb_eq_getElem c k, limb_eq_getElem h3 k]; fin_cases k
    · exact e0
    · exact e1
    · exact e2
    · exact e3
    · exact e4
  obtain ⟨t1, ht1, ct1, at1⟩ := quintic_add_limbs h0 a (hch1_c 0) ca
  obtain ⟨t2, ht2, ct2, at2⟩ := quintic_add_limbs t1 b ct1 cb
  obtain ⟨t3, ht3, ct3, at3⟩ := quintic_add_limbs t2 c ct2 cc
  obtain ⟨t4, ht4, ct4, at4⟩ := quintic_sub_limbs h0 a (hch1_c 0) ca
  obtain ⟨t5, ht5, ct5, at5⟩ := quintic_add_limbs t4 b ct4 cb
  obtain ⟨t6, ht6, ct6, at6⟩ := quintic_sub_limbs t5 c ct5 cc
  obtain ⟨t7, ht7, ct7, at7⟩ := quintic_sub_limbs t4 b ct4 cb
  obtain ⟨t8, ht8, ct8, at8⟩ := quintic_add_limbs t7 c ct7 cc
  obtain ⟨t9, ht9, ct9, at9⟩ := quintic_sub_limbs t1 b ct1 cb
  obtain ⟨t10, ht10, ct10, at10⟩ := quintic_sub_limbs t9 c ct9 cc
  refine ⟨Array.make 4#usize [t3, t6, t8, t10], ?_, ?_, ?_⟩
  · unfold f5w24_prover.open_fibre_f5.eval_f_col
    dsimp +zetaHave only
    rw [hch1_ok, rok_bind, hqx', rok_bind, hqx, rok_bind]
    unfold aspis_core.r0.fold.phi_inverse
    have hi0 := array_index_usize_eq ch1 0#usize (by rw [ch1.property]; decide)
    have hi1 := array_index_usize_eq ch1 1#usize (by rw [ch1.property]; decide)
    have hi2 := array_index_usize_eq ch1 2#usize (by rw [ch1.property]; decide)
    have hi3 := array_index_usize_eq ch1 3#usize (by rw [ch1.property]; decide)
    rw [hi0, rok_bind, hi1, rok_bind, hi2, rok_bind, hi3, rok_bind]
    change (do let a' ← Quintic.mul qx h1
               let b' ← Quintic.mul qx' h2
               let t' ← Quintic.mul qx' qx
               let c' ← Quintic.mul t' h3
               let t1' ← Quintic.add h0 a'
               let t2' ← Quintic.add t1' b'
               let t3' ← Quintic.add t2' c'
               let t4' ← Quintic.sub h0 a'
               let t5' ← Quintic.add t4' b'
               let t6' ← Quintic.sub t5' c'
               let t7' ← Quintic.sub t4' b'
               let t8' ← Quintic.add t7' c'
               let t9' ← Quintic.sub t1' b'
               let t10' ← Quintic.sub t9' c'
               Result.ok (Array.make 4#usize [t3', t6', t8', t10'])) = _
    rw [ha]; refine Eq.trans (bind_ok _ _) ?_
    rw [hb]; refine Eq.trans (bind_ok _ _) ?_
    rw [ht]; refine Eq.trans (bind_ok _ _) ?_
    rw [hc]; refine Eq.trans (bind_ok _ _) ?_
    rw [ht1]; refine Eq.trans (bind_ok _ _) ?_
    rw [ht2]; refine Eq.trans (bind_ok _ _) ?_
    rw [ht3]; refine Eq.trans (bind_ok _ _) ?_
    rw [ht4]; refine Eq.trans (bind_ok _ _) ?_
    rw [ht5]; refine Eq.trans (bind_ok _ _) ?_
    rw [ht6]; refine Eq.trans (bind_ok _ _) ?_
    rw [ht7]; refine Eq.trans (bind_ok _ _) ?_
    rw [ht8]; refine Eq.trans (bind_ok _ _) ?_
    rw [ht9]; refine Eq.trans (bind_ok _ _) ?_
    rw [ht10]; exact bind_ok _ _
  · intro s; fin_cases s <;> assumption
  · intro s k
    have hxy : Domain.factored u = (absM31 pt.x, absM31 pt.y) := hpt_fac.symm
    have hc0 : absM31 (h0.val[k.val]'(by rw [h0.property]; exact k.isLt)) = Online.channel ⟨u, hu⟩ (colOf k) 0 := hch1_a 0 k
    have hc1 : absM31 (h1.val[k.val]'(by rw [h1.property]; exact k.isLt)) = Online.channel ⟨u, hu⟩ (colOf k) 1 := hch1_a 1 k
    have hc2 : absM31 (h2.val[k.val]'(by rw [h2.property]; exact k.isLt)) = Online.channel ⟨u, hu⟩ (colOf k) 2 := hch1_a 2 k
    have hc3 : absM31 (h3.val[k.val]'(by rw [h3.property]; exact k.isLt)) = Online.channel ⟨u, hu⟩ (colOf k) 3 := hch1_a 3 k
    unfold Online.valueAt; rw [hxy]; dsimp only
    fin_cases s
    · change absM31 (t3.val[k.val]'(by rw [t3.property]; exact k.isLt)) = _
      rw [at3 k, at2 k, at1 k, aa k, ab k, ac k, hc0, hc1, hc2, hc3]; rfl
    · change absM31 (t6.val[k.val]'(by rw [t6.property]; exact k.isLt)) = _
      rw [at6 k, at5 k, at4 k, aa k, ab k, ac k, hc0, hc1, hc2, hc3]; rfl
    · change absM31 (t8.val[k.val]'(by rw [t8.property]; exact k.isLt)) = _
      rw [at8 k, at7 k, at4 k, aa k, ab k, ac k, hc0, hc1, hc2, hc3]; rfl
    · change absM31 (t10.val[k.val]'(by rw [t10.property]; exact k.isLt)) = _
      rw [at10 k, at9 k, at1 k, aa k, ab k, ac k, hc0, hc1, hc2, hc3]; rfl

private theorem array5_len (q : Quintic) : q.val.length = 5 := q.property
private theorem array512_len (a : Array U8 512#usize) : a.val.length = 512 := a.property
private theorem array160_len (a : Array U8 160#usize) : a.val.length = 160 := a.property
private theorem array20_len (a : Array U8 20#usize) : a.val.length = 20 := a.property
private theorem array4_len {α : Type} (a : Array α 4#usize) : a.val.length = 4 := a.property
private theorem array1024_len {α : Type} (a : Array α 1024#usize) : a.val.length = 1024 := a.property

/-- Byte-level `U32.to_le_bytes` matches `Online.octet` on a canonical `M31`. -/
private theorem u32_to_le_bytes_octet (m : M31) (hm : CanonM31 m) (j : ℕ) (hj : j < 4) :
    ((core.num.U32.to_le_bytes m).val[j]'(by rw [array4_len]; exact hj)).val.toUInt8 =
      Online.octet (absM31 m) j := by
  have hwb := word_bytes m
  have h1 : (ProverRefine2.bytes (core.num.U32.to_le_bytes m).val)[j]'(by rw [hwb]; simp [le32]; exact hj) =
      (le32 m.val)[j]'(by simp [le32]; exact hj) := by simp only [hwb]
  simp only [ProverRefine2.bytes, List.getElem_map, ProverRefine2.byte] at h1
  rw [h1]
  have hz : (absM31 m).val = m.val := by
    unfold absM31; exact ZMod.val_natCast_of_lt hm
  unfold Online.octet le32
  rw [hz]
  rcases (by omega : j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3) with rfl | rfl | rfl | rfl <;>
    simp [Nat.div_one]

/-- Byte-level `Quintic.to_le_bytes` matches `Online.octet` on all 20 bytes (`5` limbs × `4` bytes). -/
private theorem quintic_to_le_bytes_octet (q : Quintic) (hq : CanonF q) :
    ∃ a : Array U8 20#usize,
      Quintic.to_le_bytes q = Result.ok a ∧
      ∀ (j : ℕ) (hj : j < 20),
        (a.val[j]'(by rw [array20_len a]; exact hj)).val.toUInt8 =
          Online.octet (absM31 (q.val[j / 4]'(by rw [array5_len q]; omega))) j := by
  obtain ⟨a, ha_ok, ha_b⟩ := f_to_le_bytes q
  refine ⟨a, ha_ok, fun j hj => ?_⟩
  have h1 : (ProverRefine2.bytes a.val)[j]'(by rw [ha_b, quinticBytes_len]; exact hj) =
      (quinticBytes q)[j]'(by rw [quinticBytes_len]; exact hj) := by simp only [ha_b]
  simp only [ProverRefine2.bytes, List.getElem_map, ProverRefine2.byte] at h1
  rw [h1]
  have hq_c : ∀ k : Fin 5, CanonM31 (limb q k) := fun k => by
    fin_cases k
    · exact hq.1
    · exact hq.2.1
    · exact hq.2.2.1
    · exact hq.2.2.2.1
    · exact hq.2.2.2.2
  have hlg : q.val[j / 4]'(by rw [array5_len q]; omega) = limb q (j / 4) := by
    unfold limb; rw [List.getElem?_eq_getElem (by rw [array5_len q]; omega)]; rfl
  have hdiv : j / 4 = 0 ∨ j / 4 = 1 ∨ j / 4 = 2 ∨ j / 4 = 3 ∨ j / 4 = 4 := by omega
  unfold quinticBytes Online.octet
  rw [hlg]
  rcases hdiv with h0 | h1 | h2 | h3 | h4
  · have hlt : j < 4 := by omega
    have hz : (absM31 (limb q (j / 4))).val = (limb q 0).val := by
      rw [h0]; unfold absM31; exact ZMod.val_natCast_of_lt (hq_c 0)
    rw [hz, List.getElem_append_left (by simp [le32]; omega), List.getElem_append_left (by simp [le32]; omega),
        List.getElem_append_left (by simp [le32]; omega), List.getElem_append_left (by simp [le32]; omega)]
    unfold le32; rcases (by omega : j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3) with rfl | rfl | rfl | rfl <;> simp
  · have hlt : j - 4 < 4 := by omega
    have hz : (absM31 (limb q (j / 4))).val = (limb q 1).val := by
      rw [h1]; unfold absM31; exact ZMod.val_natCast_of_lt (hq_c 1)
    rw [hz, List.getElem_append_left (by simp [le32]; omega), List.getElem_append_left (by simp [le32]; omega),
        List.getElem_append_left (by simp [le32]; omega), List.getElem_append_right (by simp [le32]; omega)]
    unfold le32; rcases (by omega : j = 4 ∨ j = 5 ∨ j = 6 ∨ j = 7) with rfl | rfl | rfl | rfl <;> simp
  · have hlt : j - 8 < 4 := by omega
    have hz : (absM31 (limb q (j / 4))).val = (limb q 2).val := by
      rw [h2]; unfold absM31; exact ZMod.val_natCast_of_lt (hq_c 2)
    rw [hz, List.getElem_append_left (by simp [le32]; omega), List.getElem_append_left (by simp [le32]; omega),
        List.getElem_append_right (by simp [le32]; omega)]
    unfold le32; rcases (by omega : j = 8 ∨ j = 9 ∨ j = 10 ∨ j = 11) with rfl | rfl | rfl | rfl <;> simp
  · have hlt : j - 12 < 4 := by omega
    have hz : (absM31 (limb q (j / 4))).val = (limb q 3).val := by
      rw [h3]; unfold absM31; exact ZMod.val_natCast_of_lt (hq_c 3)
    rw [hz, List.getElem_append_left (by simp [le32]; omega), List.getElem_append_right (by simp [le32]; omega)]
    unfold le32; rcases (by omega : j = 12 ∨ j = 13 ∨ j = 14 ∨ j = 15) with rfl | rfl | rfl | rfl <;> simp
  · have hlt : j - 16 < 4 := by omega
    have hz : (absM31 (limb q (j / 4))).val = (limb q 4).val := by
      rw [h4]; unfold absM31; exact ZMod.val_natCast_of_lt (hq_c 4)
    rw [hz, List.getElem_append_right (by simp [le32]; omega)]
    unfold le32; rcases (by omega : j = 16 ∨ j = 17 ∨ j = 18 ∨ j = 19) with rfl | rfl | rfl | rfl <;> simp

/-- **Headline `open_fibre_f5` refinement**: opening fibre `u < 2^21` returns the exact 512-byte C1
leaf (`c1LeafBytes`) and exact 160-byte C2 leaf (`c2LeafBytes`). -/
theorem open_fibre_f5_refines (hrev : U32ReverseBitsExactSpec)
    (u : aspis_core.r0.domain.FibreIndex) (hu : u.val < V2.Sound.N)
    (base_coeffs : Array (Array M31 1024#usize) 27#usize)
    (h1_coeffs h2_coeffs d_coeffs : Array Quintic 1024#usize)
    (hbase : ∀ (c : Fin 27) (j : Fin 1024),
      CanonM31 ((base_coeffs.val[c.val]'(by rw [base_coeffs.property]; exact c.isLt)).val[j.val]'(by
        rw [(base_coeffs.val[c.val]'(by rw [base_coeffs.property]; exact c.isLt)).property]; exact j.isLt)))
    (hh1 : ∀ j : Fin 1024, CanonF (h1_coeffs.val[j.val]'(by rw [h1_coeffs.property]; exact j.isLt)))
    (hh2 : ∀ j : Fin 1024, CanonF (h2_coeffs.val[j.val]'(by rw [h2_coeffs.property]; exact j.isLt)))
    (hd : ∀ j : Fin 1024, CanonF (d_coeffs.val[j.val]'(by rw [d_coeffs.property]; exact j.isLt))) :
    ∃ (c1_buf : Array U8 512#usize) (c2_buf : Array U8 160#usize),
      f5w24_prover.open_fibre_f5 u base_coeffs h1_coeffs h2_coeffs d_coeffs = Result.ok (c1_buf, c2_buf) ∧
      ProverRefine2.bytes c1_buf.val = c1LeafBytes (c1Col32 base_coeffs d_coeffs) u.val hu ∧
      ProverRefine2.bytes c2_buf.val = c2LeafBytes (c2Col10 h1_coeffs h2_coeffs) u.val hu := by
  have hN := sound_N_eq'
  let col32 := c1Col32 base_coeffs d_coeffs
  let col10 := c2Col10 h1_coeffs h2_coeffs
  obtain ⟨pt, hpt_ok, hpt_x, hpt_y, hpt_fac⟩ := r0_fibre_point_m31_refines hrev u (by omega)
  obtain ⟨msq, mdbl, x0, hmsq, hmdbl, hx0, hx0_c, hx0_a⟩ := sqMap_step_m31 pt.x hpt_x
  have hx0_fac : absM31 x0 = 2 * (Domain.factored u.val).1 ^ 2 - 1 := by
    rw [hx0_a, sqMap, show absM31 pt.x = (Domain.factored u.val).1 from congrArg Prod.fst hpt_fac]
  obtain ⟨basis, hbas_ok, hbas_i⟩ := open_fibre_f5_basis_refines x0 hx0_c
  have hbas_fac : ∀ j : Fin 256,
      let b := basis.val[j.val]'(by rw [basis.property]; exact j.isLt)
      CanonM31 b ∧ absM31 b = V2.ZK3.Concrete.line (2 * (Domain.factored u.val).1 ^ 2 - 1) j.val 8 := fun j => by
    obtain ⟨hc, ha⟩ := hbas_i j; exact ⟨hc, by rw [ha, hx0_fac]⟩
  -- Loop 1: 27 base columns written into c1_buf[128*s + 4*c .. +4)
  have hloop1 : ∀ (rem : ℕ) (c : Usize) (_ : c.val + rem = 27) (cur : Array U8 512#usize)
      (hprev : ∀ (k : ℕ) (hk : k < 512), (k % 128) / 4 < c.val →
        (cur.val[k]'(by rw [cur.property]; exact hk)).val.toUInt8 =
          Online.octet (Online.valueAt ⟨u.val, hu⟩ (col32 (Fin.ofNat 32 (k / 4))) (k / 128)) k),
      ∃ out : Array U8 512#usize,
        f5w24_prover.open_fibre_f5_loop1 { start := c, «end» := 27#usize } base_coeffs pt.x pt.y basis cur =
          Result.ok out ∧
        ∀ (k : ℕ) (hk : k < 512), (k % 128) / 4 < 27 →
          (out.val[k]'(by rw [out.property]; exact hk)).val.toUInt8 =
            Online.octet (Online.valueAt ⟨u.val, hu⟩ (col32 (Fin.ofNat 32 (k / 4))) (k / 128)) k := by
    intro rem; induction rem with
    | zero =>
      intro c hc cur hprev
      have hceq : c = 27#usize := UScalar.val_eq_imp _ _ (by change c.val = 27; omega)
      refine ⟨cur, ?_, fun k hk hlt => hprev k hk (by omega)⟩
      rw [hceq]
      conv_lhs => unfold f5w24_prover.open_fibre_f5_loop1; rw [loop]
      have hbody : f5w24_prover.open_fibre_f5_loop1.body base_coeffs pt.x pt.y basis
          { start := 27#usize, «end» := 27#usize } cur = Result.ok (ControlFlow.done cur) := by
        unfold f5w24_prover.open_fibre_f5_loop1.body; rw [usize_step_next_eq_w, prod_bind_ok]
      dsimp only; rw [hbody, rok_bind]
    | succ rem ih =>
      intro c hc cur hprev
      have hc_lt : c.val < 27 := by omega
      let c1 : Usize := UScalar.ofNatCore (c.val + 1) (usize_lt_pow_w _ (by omega))
      have hnext := usize_step_next_lt_w c 27#usize (by change c.val < 27; exact hc_lt) (by decide)
      have hcf_get := array_index_usize_eq base_coeffs c (by rw [base_coeffs.property]; exact hc_lt)
      let coeff := base_coeffs.val[c.val]'(by rw [base_coeffs.property]; exact hc_lt)
      -- Inner channel sum loop (256 × 4) for base column `c`
      have hch_loop : ∀ (rem_j : ℕ) (j : Usize) (_ : j.val + rem_j = 256) (ch : Array M31 4#usize)
          (hch_c : ∀ r : Fin 4, CanonM31 (ch.val[r.val]'(by rw [ch.property]; exact r.isLt)))
          (hch_a : ∀ r : Fin 4,
            absM31 (ch.val[r.val]'(by rw [ch.property]; exact r.isLt)) =
              ∑ t ∈ Finset.range j.val, if ht : t < 256 then
                col32 ⟨c.val, by omega⟩ ⟨4 * t + r.val, by omega⟩ * V2.ZK3.Concrete.line (2 * (Domain.factored u.val).1 ^ 2 - 1) t 8
              else 0),
          ∃ ch_out : Array M31 4#usize,
            f5w24_prover.open_fibre_f5_loop1_loop0 { start := j, «end» := 256#usize } basis coeff ch = Result.ok ch_out ∧
            (∀ r : Fin 4, CanonM31 (ch_out.val[r.val]'(by rw [ch_out.property]; exact r.isLt))) ∧
            ∀ r : Fin 4,
              absM31 (ch_out.val[r.val]'(by rw [ch_out.property]; exact r.isLt)) =
                Online.channel ⟨u.val, hu⟩ (col32 ⟨c.val, by omega⟩) r := by
        intro rem_j; induction rem_j with
        | zero =>
          intro j hj ch hch_c hch_a
          have hjeq : j = 256#usize := UScalar.val_eq_imp _ _ (by change j.val = 256; omega)
          refine ⟨ch, ?_, hch_c, fun r => ?_⟩
          · rw [hjeq]
            conv_lhs => unfold f5w24_prover.open_fibre_f5_loop1_loop0; rw [loop]
            have hbody : f5w24_prover.open_fibre_f5_loop1_loop0.body basis coeff
                { start := 256#usize, «end» := 256#usize } ch = Result.ok (ControlFlow.done ch) := by
              unfold f5w24_prover.open_fibre_f5_loop1_loop0.body; rw [usize_step_next_eq_w, prod_bind_ok]
            dsimp only; rw [hbody, rok_bind]
          · rw [hch_a r, show j.val = 256 by omega, Online.channel,
                ← Fin.sum_univ_eq_sum_range (fun t => if ht : t < 256 then
                  col32 ⟨c.val, by omega⟩ ⟨4 * t + r.val, by omega⟩ * V2.ZK3.Concrete.line (2 * (Domain.factored u.val).1 ^ 2 - 1) t 8
                else 0) 256]
            apply Finset.sum_congr rfl; intro t _; rw [dite_eq_left t.isLt]
        | succ rem_j ihj =>
          intro j hj ch hch_c hch_a
          have hj_lt : j.val < 256 := by omega
          let j1 : Usize := UScalar.ofNatCore (j.val + 1) (usize_lt_pow_w _ (by omega))
          have hnj := usize_step_next_lt_w j 256#usize (by change j.val < 256; exact hj_lt) (by decide)
          have hb_get := array_index_usize_eq basis j (by rw [basis.property]; exact hj_lt)
          obtain ⟨hbc, hba⟩ := hbas_fac ⟨j.val, hj_lt⟩
          let bv := basis.val[j.val]'(by rw [basis.property]; exact hj_lt)
          have hin_r : ∀ (rem_r : ℕ) (r : Usize) (_ : r.val + rem_r = 4) (ccur : Array M31 4#usize)
              (hcc_c : ∀ s : Fin 4, CanonM31 (ccur.val[s.val]'(by rw [ccur.property]; exact s.isLt)))
              (hcc_a : ∀ s : Fin 4,
                absM31 (ccur.val[s.val]'(by rw [ccur.property]; exact s.isLt)) =
                  ∑ t ∈ Finset.range (if s.val < r.val then j.val + 1 else j.val), if ht : t < 256 then
                    col32 ⟨c.val, by omega⟩ ⟨4 * t + s.val, by omega⟩ * V2.ZK3.Concrete.line (2 * (Domain.factored u.val).1 ^ 2 - 1) t 8
                  else 0),
              ∃ ch1 : Array M31 4#usize,
                f5w24_prover.open_fibre_f5_loop1_loop0_loop0 { start := r, «end» := 4#usize } coeff ccur j bv = Result.ok ch1 ∧
                (∀ s : Fin 4, CanonM31 (ch1.val[s.val]'(by rw [ch1.property]; exact s.isLt))) ∧
                ∀ s : Fin 4,
                  absM31 (ch1.val[s.val]'(by rw [ch1.property]; exact s.isLt)) =
                    ∑ t ∈ Finset.range j1.val, if ht : t < 256 then
                      col32 ⟨c.val, by omega⟩ ⟨4 * t + s.val, by omega⟩ * V2.ZK3.Concrete.line (2 * (Domain.factored u.val).1 ^ 2 - 1) t 8
                    else 0 := by
            intro rem_r; induction rem_r with
            | zero =>
              intro r hr ccur hcc_c hcc_a
              have hreq : r = 4#usize := UScalar.val_eq_imp _ _ (by change r.val = 4; omega)
              refine ⟨ccur, ?_, hcc_c, fun s => by simpa [show s.val < r.val by omega, show j1.val = j.val + 1 from rfl] using hcc_a s⟩
              rw [hreq]
              conv_lhs => unfold f5w24_prover.open_fibre_f5_loop1_loop0_loop0; rw [loop]
              have hbody : f5w24_prover.open_fibre_f5_loop1_loop0_loop0.body coeff j bv
                  { start := 4#usize, «end» := 4#usize } ccur = Result.ok (ControlFlow.done ccur) := by
                unfold f5w24_prover.open_fibre_f5_loop1_loop0_loop0.body; rw [usize_step_next_eq_w, prod_bind_ok]
              dsimp only; rw [hbody, rok_bind]
            | succ rem_r ihr =>
              intro r hr ccur hcc_c hcc_a
              have hr_lt : r.val < 4 := by omega
              let r1 : Usize := UScalar.ofNatCore (r.val + 1) (usize_lt_pow_w _ (by omega))
              have hnr := usize_step_next_lt_w r 4#usize (by change r.val < 4; exact hr_lt) (by decide)
              have hm_get := array_index_usize_eq ccur r (by rw [ccur.property]; exact hr_lt)
              let idx := Usize.wrapping_add (Usize.wrapping_mul 4#usize j) r
              have hidx : idx.val = 4 * j.val + r.val := by
                have hm : (Usize.wrapping_mul 4#usize j).val = 4 * j.val := by
                  rw [Usize.wrapping_mul_val_eq, UScalar.size_def]; exact Nat.mod_eq_of_lt (usize_lt_pow_w _ (by change 4 * j.val ≤ 2 ^ 31; omega))
                rw [Usize.wrapping_add_val_eq, UScalar.size_def, hm]; exact Nat.mod_eq_of_lt (usize_lt_pow_w _ (by omega))
              have hc_get := array_index_usize_eq coeff idx (by rw [array1024_len coeff, hidx]; omega)
              obtain ⟨m2, hm2, cm2, am2⟩ := m31_mul_refines (coeff.val[idx.val]'(by rw [array1024_len coeff, hidx]; omega)) bv
                (by simpa only [coeff, hidx] using hbase ⟨c.val, hc_lt⟩ ⟨4 * j.val + r.val, by omega⟩) hbc
              obtain ⟨m3, hm3, cm3, am3⟩ := m31_add_refines (ccur.val[r.val]'(by rw [ccur.property]; exact hr_lt)) m2
                (hcc_c ⟨r.val, hr_lt⟩) cm2
              obtain ⟨ccur1, hupd, hccur1_v⟩ := array_update_eq ccur r m3 (by rw [ccur.property]; exact hr_lt)
              have hcc1_c : ∀ s : Fin 4, CanonM31 (ccur1.val[s.val]'(by rw [ccur1.property]; exact s.isLt)) := by
                intro s; by_cases hs : s.val = r.val
                · have hel : ccur1.val[s.val]'(by rw [ccur1.property]; exact s.isLt) = m3 := by
                    simp only [hccur1_v]; exact list_getElem_set_eq ccur.val r.val s.val m3 (by rw [ccur.property]; exact hr_lt) (Eq.symm hs)
                  simpa only [hel] using cm3
                · have hel : ccur1.val[s.val]'(by rw [ccur1.property]; exact s.isLt) = ccur.val[s.val]'(by rw [ccur.property]; exact s.isLt) := by
                    simp only [hccur1_v]; exact list_getElem_set_ne ccur.val r.val s.val m3 (by rw [ccur.property]; exact s.isLt) (Ne.symm hs)
                  simpa only [hel] using hcc_c s
              have hcc1_a : ∀ s : Fin 4,
                  absM31 (ccur1.val[s.val]'(by rw [ccur1.property]; exact s.isLt)) =
                    ∑ t ∈ Finset.range (if s.val < r1.val then j.val + 1 else j.val), if ht : t < 256 then
                      col32 ⟨c.val, by omega⟩ ⟨4 * t + s.val, by omega⟩ * V2.ZK3.Concrete.line (2 * (Domain.factored u.val).1 ^ 2 - 1) t 8
                    else 0 := by
                intro s; by_cases hs : s.val = r.val
                · have hel : ccur1.val[s.val]'(by rw [ccur1.property]; exact s.isLt) = m3 := by
                    simp only [hccur1_v]; exact list_getElem_set_eq ccur.val r.val s.val m3 (by rw [ccur.property]; exact hr_lt) (Eq.symm hs)
                  have hlt1 : s.val < r1.val := by change s.val < r.val + 1; omega
                  simp only [hel, hlt1, ↓reduceIte]
                  rw [am3, am2, hba, Finset.sum_range_succ, dite_eq_left hj_lt]
                  have hprev := hcc_a ⟨r.val, hr_lt⟩; simp only [lt_irrefl, ↓reduceIte] at hprev
                  rw [hprev]; congr 1
                  · apply Finset.sum_congr rfl; intro t _; split_ifs <;> simp [hs]
                  · simp only [col32, c1Col32, hc_lt, ↓reduceDIte, coeff, hidx, hs]
                · have hel : ccur1.val[s.val]'(by rw [ccur1.property]; exact s.isLt) = ccur.val[s.val]'(by rw [ccur.property]; exact s.isLt) := by
                    simp only [hccur1_v]; exact list_getElem_set_ne ccur.val r.val s.val m3 (by rw [ccur.property]; exact s.isLt) (Ne.symm hs)
                  have hiff : (s.val < r1.val) ↔ (s.val < r.val) := by change (s.val < r.val + 1) ↔ _; omega
                  simp only [hel, hiff]; exact hcc_a s
              obtain ⟨ch1, hrest_r, hc1, ha1⟩ := ihr r1 (by change r.val + 1 + rem_r = 4; omega) ccur1 hcc1_c hcc1_a
              refine ⟨ch1, ?_, hc1, ha1⟩
              have hbody : f5w24_prover.open_fibre_f5_loop1_loop0_loop0.body coeff j bv
                  { start := r, «end» := 4#usize } ccur =
                  Result.ok (ControlFlow.cont ({ start := r1, «end» := 4#usize }, ccur1)) := by
                unfold f5w24_prover.open_fibre_f5_loop1_loop0_loop0.body
                rw [hnr, prod_bind_ok]; dsimp only
                rw [hm_get, rok_bind, rlift_bind, rlift_bind, hc_get, rok_bind, hm2, rok_bind, hm3, rok_bind, hupd, rok_bind]
              conv_lhs => unfold f5w24_prover.open_fibre_f5_loop1_loop0_loop0; rw [loop]
              dsimp only; rw [hbody, rok_bind]; exact hrest_r
          obtain ⟨ch1, hin, hch1_c, hch1_a⟩ :=
            hin_r 4 0#usize (by change 0 + 4 = 4; rfl) ch hch_c (fun s => by
              simp only [show ¬ s.val < (0#usize).val by change ¬ s.val < 0; omega, ↓reduceIte]; exact hch_a s)
          obtain ⟨ch_out, hrest_j, hco_c, hco_a⟩ := ihj j1 (by change j.val + 1 + rem_j = 256; omega) ch1 hch1_c hch1_a
          refine ⟨ch_out, ?_, hco_c, hco_a⟩
          have hbody : f5w24_prover.open_fibre_f5_loop1_loop0.body basis coeff
              { start := j, «end» := 256#usize } ch =
              Result.ok (ControlFlow.cont ({ start := j1, «end» := 256#usize }, ch1)) := by
            unfold f5w24_prover.open_fibre_f5_loop1_loop0.body
            rw [hnj, prod_bind_ok]; dsimp only; rw [hb_get, rok_bind, hin, rok_bind]
          conv_lhs => unfold f5w24_prover.open_fibre_f5_loop1_loop0; rw [loop]
          dsimp only; rw [hbody, rok_bind]; exact hrest_j
      have h0c : CanonM31 aspis_core.field.M31.ZERO := by unfold CanonM31 aspis_core.field.M31.ZERO p; decide
      obtain ⟨ch1, hch1_ok, hch1_c, hch1_a⟩ :=
        hch_loop 256 0#usize (by change 0 + 256 = 256; rfl) (Array.repeat 4#usize aspis_core.field.M31.ZERO)
          (fun r => by fin_cases r <;> simpa [Array.repeat_val] using h0c)
          (fun r => by fin_cases r <;> simp [Array.repeat_val, aspis_core.field.M31.ZERO, absM31])
      obtain ⟨vals, hvals_ok, hvals_c, hvals_a⟩ := phi_inverse_m31_refines pt.x pt.y hpt_x hpt_y ch1 hch1_c
      have hvals_val : ∀ s : Fin 4,
          absM31 (vals.val[s.val]'(by rw [vals.property]; exact s.isLt)) =
            Online.valueAt ⟨u.val, hu⟩ (col32 ⟨c.val, by omega⟩) s.val := by
        have hc0 : absM31 (ch1.val[0]'(by rw [ch1.property]; decide)) = Online.channel ⟨u.val, hu⟩ (col32 ⟨c.val, by omega⟩) 0 := hch1_a 0
        have hc1 : absM31 (ch1.val[1]'(by rw [ch1.property]; decide)) = Online.channel ⟨u.val, hu⟩ (col32 ⟨c.val, by omega⟩) 1 := hch1_a 1
        have hc2 : absM31 (ch1.val[2]'(by rw [ch1.property]; decide)) = Online.channel ⟨u.val, hu⟩ (col32 ⟨c.val, by omega⟩) 2 := hch1_a 2
        have hc3 : absM31 (ch1.val[3]'(by rw [ch1.property]; decide)) = Online.channel ⟨u.val, hu⟩ (col32 ⟨c.val, by omega⟩) 3 := hch1_a 3
        intro s; rw [hvals_a s]; unfold Online.valueAt; rw [hpt_fac.symm]; dsimp only
        rw [hc0, hc1, hc2, hc3]
      -- Inner write loop over s = 0..3: writes vals[s].to_le_bytes at 128*s + 4*c .. +4
      have hwr : ∀ (rem_s : ℕ) (s : Usize) (_ : s.val + rem_s = 4) (bcur : Array U8 512#usize)
          (hb_i : ∀ (k : ℕ) (hk : k < 512),
            ((k % 128) / 4 < c.val ∨ ((k % 128) / 4 = c.val ∧ k / 128 < s.val)) →
            (bcur.val[k]'(by rw [bcur.property]; exact hk)).val.toUInt8 =
              Online.octet (Online.valueAt ⟨u.val, hu⟩ (col32 (Fin.ofNat 32 (k / 4))) (k / 128)) k),
          ∃ bout : Array U8 512#usize,
            f5w24_prover.open_fibre_f5_loop1_loop1 { start := s, «end» := 4#usize } bcur c vals = Result.ok bout ∧
            ∀ (k : ℕ) (hk : k < 512), (k % 128) / 4 < c1.val →
              (bout.val[k]'(by rw [bout.property]; exact hk)).val.toUInt8 =
                Online.octet (Online.valueAt ⟨u.val, hu⟩ (col32 (Fin.ofNat 32 (k / 4))) (k / 128)) k := by
        intro rem_s; induction rem_s with
        | zero =>
          intro s hs bcur hb_i
          have hseq : s = 4#usize := UScalar.val_eq_imp _ _ (by change s.val = 4; omega)
          refine ⟨bcur, ?_, fun k hk hlt => hb_i k hk (by change (k % 128) / 4 < c.val + 1 at hlt; omega)⟩
          rw [hseq]
          conv_lhs => unfold f5w24_prover.open_fibre_f5_loop1_loop1; rw [loop]
          have hbody : f5w24_prover.open_fibre_f5_loop1_loop1.body c vals { start := 4#usize, «end» := 4#usize } bcur =
              Result.ok (ControlFlow.done bcur) := by
            unfold f5w24_prover.open_fibre_f5_loop1_loop1.body; rw [usize_step_next_eq_w, prod_bind_ok]
          dsimp only; rw [hbody, rok_bind]
        | succ rem_s ihs =>
          intro s hs bcur hb_i
          have hs_lt : s.val < 4 := by omega
          let s1 : Usize := UScalar.ofNatCore (s.val + 1) (usize_lt_pow_w _ (by omega))
          have hns := usize_step_next_lt_w s 4#usize (by change s.val < 4; exact hs_lt) (by decide)
          let off := Usize.wrapping_add (Usize.wrapping_mul s 128#usize) (Usize.wrapping_mul 4#usize c)
          let off_e := Usize.wrapping_add off 4#usize
          have hoff : off.val = s.val * 128 + 4 * c.val := by
            have hm1 : (Usize.wrapping_mul s 128#usize).val = s.val * 128 := by
              rw [Usize.wrapping_mul_val_eq, UScalar.size_def]; exact Nat.mod_eq_of_lt (usize_lt_pow_w _ (by change s.val * 128 ≤ 2 ^ 31; omega))
            have hm2 : (Usize.wrapping_mul 4#usize c).val = 4 * c.val := by
              rw [Usize.wrapping_mul_val_eq, UScalar.size_def]; exact Nat.mod_eq_of_lt (usize_lt_pow_w _ (by change 4 * c.val ≤ 2 ^ 31; omega))
            rw [Usize.wrapping_add_val_eq, UScalar.size_def, hm1, hm2]; exact Nat.mod_eq_of_lt (usize_lt_pow_w _ (by omega))
          have hoffe : off_e.val = off.val + 4 := by
            rw [Usize.wrapping_add_val_eq, UScalar.size_def]; exact Nat.mod_eq_of_lt (usize_lt_pow_w _ (by change off.val + 4 ≤ 2 ^ 31; omega))
          obtain ⟨sub, back, hm_ok, hsub_v, hback⟩ :=
            array_index_mut_range_u8_ok bcur off off_e (by omega) (by rw [array512_len bcur]; omega)
          have hvm := array_index_usize_eq vals s (by rw [vals.property]; exact hs_lt)
          let mv := vals.val[s.val]'(by rw [vals.property]; exact hs_lt)
          let le_a := core.num.U32.to_le_bytes mv
          have hcp : core.slice.Slice.copy_from_slice core.marker.CopyU8 sub (Array.to_slice le_a) = Result.ok (Array.to_slice le_a) :=
            slice_copy_u8_full sub (Array.to_slice le_a) (by
              rw [hsub_v, list_length_slice bcur.val off.val off_e.val (by omega) (by rw [array512_len bcur]; omega),
                  Array.val_to_slice, array4_len]; omega)
          let bcur1 := back (Array.to_slice le_a)
          have hbcur1_v : bcur1.val = bcur.val.take off.val ++ le_a.val ++ bcur.val.drop off_e.val := by
            simpa only [Array.val_to_slice] using hback (Array.to_slice le_a) (by rw [Array.val_to_slice, array4_len]; omega)
          have hb_i1 : ∀ (k : ℕ) (hk : k < 512),
              ((k % 128) / 4 < c.val ∨ ((k % 128) / 4 = c.val ∧ k / 128 < s1.val)) →
              (bcur1.val[k]'(by rw [array512_len bcur1]; exact hk)).val.toUInt8 =
                Online.octet (Online.valueAt ⟨u.val, hu⟩ (col32 (Fin.ofNat 32 (k / 4))) (k / 128)) k := by
            intro k hk hcond
            by_cases hme : k / 128 = s.val ∧ (k % 128) / 4 = c.val
            · rcases hme with ⟨hks, hkc⟩
              have hin := getElem_splice_in bcur.val le_a.val off.val off_e.val k (by omega) (by rw [array512_len bcur]; omega)
                (by rw [array4_len le_a]; omega) (by omega) (by omega)
              have hel : bcur1.val[k]'(by rw [array512_len bcur1]; exact hk) = le_a.val[k - off.val]'(by rw [array4_len le_a]; omega) := by
                simp only [hbcur1_v]; exact hin
              have hcol : Fin.ofNat 32 (k / 4) = ⟨c.val, by omega⟩ := by
                apply Fin.ext; change (k / 4) % 32 = c.val; omega
              rw [hel, u32_to_le_bytes_octet mv (hvals_c ⟨s.val, hs_lt⟩) (k - off.val) (by omega),
                  hvals_val ⟨s.val, hs_lt⟩, hcol, hks]
              unfold Online.octet; rw [show (k - off.val) % 4 = k % 4 by omega]
            · have hout := getElem_splice_out bcur.val le_a.val off.val off_e.val k (by omega) (by rw [array512_len bcur]; omega)
                (by rw [array4_len le_a]; omega) (by rw [array512_len bcur]; exact hk) (by omega)
              have hel : bcur1.val[k]'(by rw [array512_len bcur1]; exact hk) = bcur.val[k]'(by rw [array512_len bcur]; exact hk) := by
                simp only [hbcur1_v]; exact hout
              rw [hel]; exact hb_i k hk (by change _ ∨ (_ ∧ k / 128 < s.val + 1) at hcond; omega)
          obtain ⟨bout, hrest_s, hbout⟩ := ihs s1 (by change s.val + 1 + rem_s = 4; omega) bcur1 hb_i1
          refine ⟨bout, ?_, hbout⟩
          have hbody : f5w24_prover.open_fibre_f5_loop1_loop1.body c vals { start := s, «end» := 4#usize } bcur =
              Result.ok (ControlFlow.cont ({ start := s1, «end» := 4#usize }, bcur1)) := by
            unfold f5w24_prover.open_fibre_f5_loop1_loop1.body
            rw [hns, prod_bind_ok]; dsimp only
            rw [c1_point_bytes_eq, rok_bind, rlift_bind, rlift_bind, rlift_bind, rlift_bind,
                hm_ok, prod_bind_ok, hvm, rok_bind, rlift_bind, rlift_bind, hcp, rok_bind]
          conv_lhs => unfold f5w24_prover.open_fibre_f5_loop1_loop1; rw [loop]
          dsimp only; rw [hbody, rok_bind]; exact hrest_s
      obtain ⟨cur1, hwr_ok, hcur1_i⟩ :=
        hwr 4 0#usize (by change 0 + 4 = 4; rfl) cur (fun k hk hcond => by
          rcases hcond with hlt | ⟨_, h0⟩
          · exact hprev k hk hlt
          · change k / 128 < 0 at h0; omega)
      obtain ⟨out, hrest, hout⟩ := ih c1 (by change c.val + 1 + rem = 27; omega) cur1 hcur1_i
      refine ⟨out, ?_, hout⟩
      have hbody : f5w24_prover.open_fibre_f5_loop1.body base_coeffs pt.x pt.y basis
          { start := c, «end» := 27#usize } cur =
          Result.ok (ControlFlow.cont ({ start := c1, «end» := 27#usize }, cur1)) := by
        unfold f5w24_prover.open_fibre_f5_loop1.body
        rw [hnext, prod_bind_ok]; dsimp only
        rw [hcf_get, rok_bind, hch1_ok, rok_bind, hvals_ok, rok_bind, hwr_ok, rok_bind]
      conv_lhs => unfold f5w24_prover.open_fibre_f5_loop1; rw [loop]
      dsimp only; rw [hbody, rok_bind]; exact hrest
  obtain ⟨c1_1, hloop1_ok, hc1_1_i⟩ :=
    hloop1 27 0#usize (by change 0 + 27 = 27; rfl) (Array.repeat 512#usize 0#u8)
      (fun _ _ h => by change _ < 0 at h; omega)
  -- Evaluate D, H1, H2 via eval_f_col
  obtain ⟨d_vals, hd_ok, hd_c, hd_a⟩ := open_fibre_eval_f_col_refines u.val hu pt hpt_x hpt_y hpt_fac basis hbas_fac d_coeffs hd
  obtain ⟨h1_vals, hh1_ok, hh1_c, hh1_a⟩ := open_fibre_eval_f_col_refines u.val hu pt hpt_x hpt_y hpt_fac basis hbas_fac h1_coeffs hh1
  obtain ⟨h2_vals, hh2_ok, hh2_c, hh2_a⟩ := open_fibre_eval_f_col_refines u.val hu pt hpt_x hpt_y hpt_fac basis hbas_fac h2_coeffs hh2
  -- Loop 2: write d_vals[s] (20 bytes) at 128*s + 108 .. +20
  have hloop2 : ∀ (rem : ℕ) (s : Usize) (_ : s.val + rem = 4) (cur : Array U8 512#usize)
      (hprev : ∀ (k : ℕ) (hk : k < 512), ((k % 128) / 4 < 27 ∨ k / 128 < s.val) →
        (cur.val[k]'(by rw [cur.property]; exact hk)).val.toUInt8 =
          Online.octet (Online.valueAt ⟨u.val, hu⟩ (col32 (Fin.ofNat 32 (k / 4))) (k / 128)) k),
      ∃ out : Array U8 512#usize,
        f5w24_prover.open_fibre_f5_loop2 { start := s, «end» := 4#usize } cur d_vals = Result.ok out ∧
        ∀ (k : ℕ) (hk : k < 512),
          (out.val[k]'(by rw [out.property]; exact hk)).val.toUInt8 =
            Online.octet (Online.valueAt ⟨u.val, hu⟩ (col32 (Fin.ofNat 32 (k / 4))) (k / 128)) k := by
    intro rem; induction rem with
    | zero =>
      intro s hs cur hprev
      have hseq : s = 4#usize := UScalar.val_eq_imp _ _ (by change s.val = 4; omega)
      refine ⟨cur, ?_, fun k hk => hprev k hk (Or.inr (by omega))⟩
      rw [hseq]
      conv_lhs => unfold f5w24_prover.open_fibre_f5_loop2; rw [loop]
      have hbody : f5w24_prover.open_fibre_f5_loop2.body d_vals { start := 4#usize, «end» := 4#usize } cur =
          Result.ok (ControlFlow.done cur) := by
        unfold f5w24_prover.open_fibre_f5_loop2.body; rw [usize_step_next_eq_w, prod_bind_ok]
      dsimp only; rw [hbody, rok_bind]
    | succ rem ih =>
      intro s hs cur hprev
      have hs_lt : s.val < 4 := by omega
      let s1 : Usize := UScalar.ofNatCore (s.val + 1) (usize_lt_pow_w _ (by omega))
      have hnext := usize_step_next_lt_w s 4#usize (by change s.val < 4; exact hs_lt) (by decide)
      let off := Usize.wrapping_add (Usize.wrapping_mul s 128#usize) (Usize.wrapping_mul 27#usize 4#usize)
      let off_e := Usize.wrapping_add off 20#usize
      have hoff : off.val = s.val * 128 + 108 := by
        have hm1 : (Usize.wrapping_mul s 128#usize).val = s.val * 128 := by
          rw [Usize.wrapping_mul_val_eq, UScalar.size_def]; exact Nat.mod_eq_of_lt (usize_lt_pow_w _ (by change s.val * 128 ≤ 2 ^ 31; omega))
        have hm2 : (Usize.wrapping_mul 27#usize 4#usize).val = 108 := by
          rw [Usize.wrapping_mul_val_eq, UScalar.size_def]; exact Nat.mod_eq_of_lt (usize_lt_pow_w _ (by decide))
        rw [Usize.wrapping_add_val_eq, UScalar.size_def, hm1, hm2]; exact Nat.mod_eq_of_lt (usize_lt_pow_w _ (by omega))
      have hoffe : off_e.val = off.val + 20 := by
        rw [Usize.wrapping_add_val_eq, UScalar.size_def]; exact Nat.mod_eq_of_lt (usize_lt_pow_w _ (by change off.val + 20 ≤ 2 ^ 31; omega))
      obtain ⟨sub, back, hm_ok, hsub_v, hback⟩ :=
        array_index_mut_range_u8_ok cur off off_e (by omega) (by rw [array512_len cur]; omega)
      have hdv := array_index_usize_eq d_vals s (by rw [d_vals.property]; exact hs_lt)
      obtain ⟨le_a, hle_ok, hle_i⟩ := quintic_to_le_bytes_octet (d_vals.val[s.val]'(by rw [d_vals.property]; exact hs_lt)) (hd_c ⟨s.val, hs_lt⟩)
      have hcp : core.slice.Slice.copy_from_slice core.marker.CopyU8 sub (Array.to_slice le_a) = Result.ok (Array.to_slice le_a) :=
        slice_copy_u8_full sub (Array.to_slice le_a) (by
          rw [hsub_v, list_length_slice cur.val off.val off_e.val (by omega) (by rw [array512_len cur]; omega),
              Array.val_to_slice, array20_len]; omega)
      let cur1 := back (Array.to_slice le_a)
      have hcur1_v : cur1.val = cur.val.take off.val ++ le_a.val ++ cur.val.drop off_e.val := by
        simpa only [Array.val_to_slice] using hback (Array.to_slice le_a) (by rw [Array.val_to_slice, array20_len]; omega)
      have hprev1 : ∀ (k : ℕ) (hk : k < 512), ((k % 128) / 4 < 27 ∨ k / 128 < s1.val) →
          (cur1.val[k]'(by rw [array512_len cur1]; exact hk)).val.toUInt8 =
            Online.octet (Online.valueAt ⟨u.val, hu⟩ (col32 (Fin.ofNat 32 (k / 4))) (k / 128)) k := by
        intro k hk hcond
        by_cases hme : k / 128 = s.val ∧ 108 ≤ k % 128
        · rcases hme with ⟨hks, hge108⟩
          have hin := getElem_splice_in cur.val le_a.val off.val off_e.val k (by omega) (by rw [array512_len cur]; omega)
            (by rw [array20_len le_a]; omega) (by omega) (by omega)
          have hel : cur1.val[k]'(by rw [array512_len cur1]; exact hk) = le_a.val[k - off.val]'(by rw [array20_len le_a]; omega) := by
            simp only [hcur1_v]; exact hin
          have hcol : Fin.ofNat 32 (k / 4) = ⟨27 + (k - off.val) / 4, by omega⟩ := by
            apply Fin.ext; change (k / 4) % 32 = 27 + (k - off.val) / 4; omega
          have hd_col : col32 ⟨27 + (k - off.val) / 4, by omega⟩ =
              fun j : Fin 1024 => absM31 ((d_coeffs.val[j.val]'(by rw [d_coeffs.property]; exact j.isLt)).val[(k - off.val) / 4]'(by
                rw [array5_len]; omega)) := by
            funext j; simp [col32, c1Col32, show ¬ 27 + (k - off.val) / 4 < 27 by omega]
          rw [hel, hle_i (k - off.val) (by omega), hd_a ⟨s.val, hs_lt⟩ ⟨(k - off.val) / 4, by omega⟩, hcol, hd_col, hks]
          unfold Online.octet; rw [show (k - off.val) % 4 = k % 4 by omega]
        · have hout := getElem_splice_out cur.val le_a.val off.val off_e.val k (by omega) (by rw [array512_len cur]; omega)
            (by rw [array20_len le_a]; omega) (by rw [array512_len cur]; exact hk) (by omega)
          have hel : cur1.val[k]'(by rw [array512_len cur1]; exact hk) = cur.val[k]'(by rw [array512_len cur]; exact hk) := by
            simp only [hcur1_v]; exact hout
          rw [hel]; exact hprev k hk (by change _ ∨ k / 128 < s.val + 1 at hcond; omega)
      obtain ⟨out, hrest, hout⟩ := ih s1 (by change s.val + 1 + rem = 4; omega) cur1 hprev1
      refine ⟨out, ?_, hout⟩
      have hbody : f5w24_prover.open_fibre_f5_loop2.body d_vals { start := s, «end» := 4#usize } cur =
          Result.ok (ControlFlow.cont ({ start := s1, «end» := 4#usize }, cur1)) := by
        unfold f5w24_prover.open_fibre_f5_loop2.body
        rw [hnext, prod_bind_ok]; dsimp only
        rw [c1_point_bytes_eq, rok_bind, rlift_bind, rlift_bind, rlift_bind, rlift_bind,
            hm_ok, prod_bind_ok, hdv, rok_bind, hle_ok, rok_bind, rlift_bind, hcp, rok_bind]
      conv_lhs => unfold f5w24_prover.open_fibre_f5_loop2; rw [loop]
      dsimp only; rw [hbody, rok_bind]; exact hrest
  obtain ⟨c1_2, hloop2_ok, hc1_2_i⟩ :=
    hloop2 4 0#usize (by change 0 + 4 = 4; rfl) c1_1 (fun k hk hcond => by
      rcases hcond with hlt | h0
      · exact hc1_1_i k hk hlt
      · change k / 128 < 0 at h0; omega)
  -- Loop 3: write h1_vals[s] (20 bytes) and h2_vals[s] (20 bytes) into c2_buf[40*s .. 40*s + 40)
  have hloop3 : ∀ (rem : ℕ) (s : Usize) (_ : s.val + rem = 4) (cur : Array U8 160#usize)
      (hprev : ∀ (k : ℕ) (hk : k < 160), k / 40 < s.val →
        (cur.val[k]'(by rw [cur.property]; exact hk)).val.toUInt8 =
          Online.octet (Online.valueAt ⟨u.val, hu⟩ (col10 (Fin.ofNat 10 (k / 4))) (k / 40)) k),
      ∃ out : Array U8 160#usize,
        f5w24_prover.open_fibre_f5_loop3 { start := s, «end» := 4#usize } h1_vals h2_vals cur = Result.ok out ∧
        ∀ (k : ℕ) (hk : k < 160),
          (out.val[k]'(by rw [out.property]; exact hk)).val.toUInt8 =
            Online.octet (Online.valueAt ⟨u.val, hu⟩ (col10 (Fin.ofNat 10 (k / 4))) (k / 40)) k := by
    intro rem; induction rem with
    | zero =>
      intro s hs cur hprev
      have hseq : s = 4#usize := UScalar.val_eq_imp _ _ (by change s.val = 4; omega)
      refine ⟨cur, ?_, fun k hk => hprev k hk (by omega)⟩
      rw [hseq]
      conv_lhs => unfold f5w24_prover.open_fibre_f5_loop3; rw [loop]
      have hbody : f5w24_prover.open_fibre_f5_loop3.body h1_vals h2_vals { start := 4#usize, «end» := 4#usize } cur =
          Result.ok (ControlFlow.done cur) := by
        unfold f5w24_prover.open_fibre_f5_loop3.body; rw [usize_step_next_eq_w, prod_bind_ok]
      dsimp only; rw [hbody, rok_bind]
    | succ rem ih =>
      intro s hs cur hprev
      have hs_lt : s.val < 4 := by omega
      let s1 : Usize := UScalar.ofNatCore (s.val + 1) (usize_lt_pow_w _ (by omega))
      have hnext := usize_step_next_lt_w s 4#usize (by change s.val < 4; exact hs_lt) (by decide)
      let off := Usize.wrapping_mul s 40#usize
      let off20 := Usize.wrapping_add off 20#usize
      let off40 := Usize.wrapping_add off 40#usize
      have hoff : off.val = s.val * 40 := by
        rw [Usize.wrapping_mul_val_eq, UScalar.size_def]; exact Nat.mod_eq_of_lt (usize_lt_pow_w _ (by change s.val * 40 ≤ 2 ^ 31; omega))
      have hoff20 : off20.val = off.val + 20 := by
        rw [Usize.wrapping_add_val_eq, UScalar.size_def]; exact Nat.mod_eq_of_lt (usize_lt_pow_w _ (by change off.val + 20 ≤ 2 ^ 31; omega))
      have hoff40 : off40.val = off.val + 40 := by
        rw [Usize.wrapping_add_val_eq, UScalar.size_def]; exact Nat.mod_eq_of_lt (usize_lt_pow_w _ (by change off.val + 40 ≤ 2 ^ 31; omega))
      obtain ⟨sub1, b1, hm1, hsub1_v, hb1⟩ := array_index_mut_range_u8_ok cur off off20 (by omega) (by rw [array160_len cur]; omega)
      have hv1 := array_index_usize_eq h1_vals s (by rw [h1_vals.property]; exact hs_lt)
      obtain ⟨le1, hle1_ok, hle1_i⟩ := quintic_to_le_bytes_octet (h1_vals.val[s.val]'(by rw [h1_vals.property]; exact hs_lt)) (hh1_c ⟨s.val, hs_lt⟩)
      have hcp1 : core.slice.Slice.copy_from_slice core.marker.CopyU8 sub1 (Array.to_slice le1) = Result.ok (Array.to_slice le1) :=
        slice_copy_u8_full sub1 (Array.to_slice le1) (by
          rw [hsub1_v, list_length_slice cur.val off.val off20.val (by omega) (by rw [array160_len cur]; omega),
              Array.val_to_slice, array20_len]; omega)
      let cur1 := b1 (Array.to_slice le1)
      have hcur1_v : cur1.val = cur.val.take off.val ++ le1.val ++ cur.val.drop off20.val := by
        simpa only [Array.val_to_slice] using hb1 (Array.to_slice le1) (by rw [Array.val_to_slice, array20_len]; omega)
      obtain ⟨sub2, b2, hm2, hsub2_v, hb2⟩ := array_index_mut_range_u8_ok cur1 off20 off40 (by omega) (by rw [array160_len cur1]; omega)
      have hv2 := array_index_usize_eq h2_vals s (by rw [h2_vals.property]; exact hs_lt)
      obtain ⟨le2, hle2_ok, hle2_i⟩ := quintic_to_le_bytes_octet (h2_vals.val[s.val]'(by rw [h2_vals.property]; exact hs_lt)) (hh2_c ⟨s.val, hs_lt⟩)
      have hcp2 : core.slice.Slice.copy_from_slice core.marker.CopyU8 sub2 (Array.to_slice le2) = Result.ok (Array.to_slice le2) :=
        slice_copy_u8_full sub2 (Array.to_slice le2) (by
          rw [hsub2_v, list_length_slice cur1.val off20.val off40.val (by omega) (by rw [array160_len cur1]; omega),
              Array.val_to_slice, array20_len]; omega)
      let cur2 := b2 (Array.to_slice le2)
      have hcur2_v : cur2.val = cur1.val.take off20.val ++ le2.val ++ cur1.val.drop off40.val := by
        simpa only [Array.val_to_slice] using hb2 (Array.to_slice le2) (by rw [Array.val_to_slice, array20_len]; omega)
      have hprev1 : ∀ (k : ℕ) (hk : k < 160), k / 40 < s1.val →
          (cur2.val[k]'(by rw [array160_len cur2]; exact hk)).val.toUInt8 =
            Online.octet (Online.valueAt ⟨u.val, hu⟩ (col10 (Fin.ofNat 10 (k / 4))) (k / 40)) k := by
        intro k hk hcond
        by_cases hks : k / 40 = s.val
        · by_cases hlt20 : k % 40 < 20
          · have h21 : cur2.val[k]'(by rw [array160_len cur2]; exact hk) = cur1.val[k]'(by rw [array160_len cur1]; exact hk) := by
              simp only [hcur2_v]; exact getElem_splice_out cur1.val le2.val off20.val off40.val k (by omega) (by rw [array160_len cur1]; omega) (by rw [array20_len le2]; omega) (by rw [array160_len cur1]; exact hk) (Or.inl (by omega))
            have h10 : cur1.val[k]'(by rw [array160_len cur1]; exact hk) = le1.val[k - off.val]'(by rw [array20_len le1]; omega) := by
              simp only [hcur1_v]; exact getElem_splice_in cur.val le1.val off.val off20.val k (by omega) (by rw [array160_len cur]; omega) (by rw [array20_len le1]; omega) (by omega) (by omega)
            have hcol : Fin.ofNat 10 (k / 4) = ⟨(k - off.val) / 4, by omega⟩ := by
              apply Fin.ext; change (k / 4) % 10 = (k - off.val) / 4; omega
            have hc_eq : col10 ⟨(k - off.val) / 4, by omega⟩ =
                fun j : Fin 1024 => absM31 ((h1_coeffs.val[j.val]'(by rw [h1_coeffs.property]; exact j.isLt)).val[(k - off.val) / 4]'(by
                  rw [array5_len]; omega)) := by
              funext j; simp [col10, c2Col10, show (k - off.val) / 4 < 5 by omega]
            rw [h21, h10, hle1_i (k - off.val) (by omega), hh1_a ⟨s.val, hs_lt⟩ ⟨(k - off.val) / 4, by omega⟩, hcol, hc_eq, hks]
            unfold Online.octet; rw [show (k - off.val) % 4 = k % 4 by omega]
          · have h21 : cur2.val[k]'(by rw [array160_len cur2]; exact hk) = le2.val[k - off20.val]'(by rw [array20_len le2]; omega) := by
              simp only [hcur2_v]; exact getElem_splice_in cur1.val le2.val off20.val off40.val k (by omega) (by rw [array160_len cur1]; omega) (by rw [array20_len le2]; omega) (by omega) (by omega)
            have hcol : Fin.ofNat 10 (k / 4) = ⟨5 + (k - off20.val) / 4, by omega⟩ := by
              apply Fin.ext; change (k / 4) % 10 = 5 + (k - off20.val) / 4; omega
            have hc_eq : col10 ⟨5 + (k - off20.val) / 4, by omega⟩ =
                fun j : Fin 1024 => absM31 ((h2_coeffs.val[j.val]'(by rw [h2_coeffs.property]; exact j.isLt)).val[(k - off20.val) / 4]'(by
                  rw [array5_len]; omega)) := by
              funext j; simp [col10, c2Col10, show ¬ 5 + (k - off20.val) / 4 < 5 by omega]
            rw [h21, hle2_i (k - off20.val) (by omega), hh2_a ⟨s.val, hs_lt⟩ ⟨(k - off20.val) / 4, by omega⟩, hcol, hc_eq, hks]
            unfold Online.octet; rw [show (k - off20.val) % 4 = k % 4 by omega]
        · have h21 : cur2.val[k]'(by rw [array160_len cur2]; exact hk) = cur1.val[k]'(by rw [array160_len cur1]; exact hk) := by
            simp only [hcur2_v]; exact getElem_splice_out cur1.val le2.val off20.val off40.val k (by omega) (by rw [array160_len cur1]; omega) (by rw [array20_len le2]; omega) (by rw [array160_len cur1]; exact hk) (by omega)
          have h10 : cur1.val[k]'(by rw [array160_len cur1]; exact hk) = cur.val[k]'(by rw [array160_len cur]; exact hk) := by
            simp only [hcur1_v]; exact getElem_splice_out cur.val le1.val off.val off20.val k (by omega) (by rw [array160_len cur]; omega) (by rw [array20_len le1]; omega) (by rw [array160_len cur]; exact hk) (by omega)
          rw [h21, h10]; exact hprev k hk (by change k / 40 < s.val + 1 at hcond; omega)
      obtain ⟨out, hrest, hout⟩ := ih s1 (by change s.val + 1 + rem = 4; omega) cur2 hprev1
      refine ⟨out, ?_, hout⟩
      have hbody : f5w24_prover.open_fibre_f5_loop3.body h1_vals h2_vals { start := s, «end» := 4#usize } cur =
          Result.ok (ControlFlow.cont ({ start := s1, «end» := 4#usize }, cur2)) := by
        unfold f5w24_prover.open_fibre_f5_loop3.body
        rw [hnext, prod_bind_ok]; dsimp only
        rw [c2_point_bytes_eq, rok_bind, rlift_bind, rlift_bind, hm1, prod_bind_ok, hv1, rok_bind,
            hle1_ok, rok_bind, rlift_bind, hcp1, rok_bind, rlift_bind, rlift_bind, hm2, prod_bind_ok,
            hv2, rok_bind, hle2_ok, rok_bind, rlift_bind, hcp2, rok_bind]
      conv_lhs => unfold f5w24_prover.open_fibre_f5_loop3; rw [loop]
      dsimp only; rw [hbody, rok_bind]; exact hrest
  obtain ⟨c2_1, hloop3_ok, hc2_1_i⟩ :=
    hloop3 4 0#usize (by change 0 + 4 = 4; rfl) (Array.repeat 160#usize 0#u8)
      (fun _ _ h => by change _ < 0 at h; omega)
  refine ⟨c1_2, c2_1, ?_, ?_, ?_⟩
  · unfold f5w24_prover.open_fibre_f5
    dsimp +zetaHave only
    rw [hpt_ok, rok_bind, hmsq, rok_bind, hmdbl, rok_bind, hx0, rok_bind, hbas_ok, rok_bind,
        hloop1_ok, rok_bind, hd_ok, rok_bind, hloop2_ok, rok_bind,
        hh1_ok, rok_bind, hh2_ok, rok_bind, hloop3_ok, rok_bind]
  · apply List.ext_getElem
      (by simp only [ProverRefine2.bytes, List.length_map, c1LeafBytes, List.length_ofFn, array512_len])
    intro k hk1 _
    have hk : k < 512 := by simp only [ProverRefine2.bytes, List.length_map, array512_len] at hk1; exact hk1
    simp only [ProverRefine2.bytes, List.getElem_map, ProverRefine2.byte, c1LeafBytes, List.getElem_ofFn]
    exact hc1_2_i k hk
  · apply List.ext_getElem
      (by simp only [ProverRefine2.bytes, List.length_map, c2LeafBytes, List.length_ofFn, array160_len])
    intro k hk1 _
    have hk : k < 160 := by simp only [ProverRefine2.bytes, List.length_map, array160_len] at hk1; exact hk1
    simp only [ProverRefine2.bytes, List.getElem_map, ProverRefine2.byte, c2LeafBytes, List.getElem_ofFn]
    exact hc2_1_i k hk

#print axioms pack_q1_g_coeffs_refines
#print axioms commit_folded_g_refines
#print axioms subtree_folded_leaves_g_refines
#print axioms eval_q1_at_g_refines
#print axioms open_fibre_f5_refines

end
end V2.ProverRefine4
