import Padding8
import Link8

namespace V2.Prover8.Fill
open Aeneas Aeneas.Std AspisV2Prover V2.Prover7.Withdrawal
open V2.ProverRefine2 V2.ProverRefine3 V2.ProverRefine4
open aspis_prover.state_only_hiding aspis_prover.state_only_entropy alloc.vec
open aspis_statement.pool_v1.pair_forest_hiding aspis_statement.trace_v4
noncomputable section
set_option maxRecDepth 4096
set_option maxHeartbeats 1000000
attribute [local irreducible] budget Reads

theorem ten {a : Flags} {d : Usize} (hd : Inactive a d) {s t : Expander} (h : Reads 10240 s t) :
    ∃ w, sample_mask_columns alg s a d = Result.ok (.Ok w,t) := by
  unfold sample_mask_columns
  obtain ⟨_,head,h⟩ := splitReads 1024 9216 h
  obtain ⟨_,hc⟩ := column hd head
  rw [hc,prod_bind_ok,br,bind_ok]
  dsimp only
  obtain ⟨_,head,h⟩ := splitReads 1024 8192 h
  obtain ⟨_,hc⟩ := column hd head
  rw [hc,prod_bind_ok,br,bind_ok]
  dsimp only
  obtain ⟨_,head,h⟩ := splitReads 1024 7168 h
  obtain ⟨_,hc⟩ := column hd head
  rw [hc,prod_bind_ok,br,bind_ok]
  dsimp only
  obtain ⟨_,head,h⟩ := splitReads 1024 6144 h
  obtain ⟨_,hc⟩ := column hd head
  rw [hc,prod_bind_ok,br,bind_ok]
  dsimp only
  obtain ⟨_,head,h⟩ := splitReads 1024 5120 h
  obtain ⟨_,hc⟩ := column hd head
  rw [hc,prod_bind_ok,br,bind_ok]
  dsimp only
  obtain ⟨_,head,h⟩ := splitReads 1024 4096 h
  obtain ⟨_,hc⟩ := column hd head
  rw [hc,prod_bind_ok,br,bind_ok]
  dsimp only
  obtain ⟨_,head,h⟩ := splitReads 1024 3072 h
  obtain ⟨_,hc⟩ := column hd head
  rw [hc,prod_bind_ok,br,bind_ok]
  dsimp only
  obtain ⟨_,head,h⟩ := splitReads 1024 2048 h
  obtain ⟨_,hc⟩ := column hd head
  rw [hc,prod_bind_ok,br,bind_ok]
  dsimp only
  obtain ⟨_,head,h⟩ := splitReads 1024 1024 h
  obtain ⟨_,hc⟩ := column hd head
  rw [hc,prod_bind_ok,br,bind_ok]
  dsimp only
  obtain ⟨_,hc⟩ := column hd h
  rw [hc,prod_bind_ok,br,bind_ok]
  exact ⟨_,rfl⟩

def reserve (used : Bool) : PreReservedNonce := ⟨digest0,nonce,used⟩

theorem for_layout (h : Interior) (c : Slice TraceCell) (a : Flags) (d : Usize)
    (first : first_inactive_row a = Result.ok d) (hd : Inactive a d)
    (count : (Slice.len c).val + (10240 + (4096 + budget a d 1024 0#usize)) = 21345) :
    ∃ m, build_mask_material_for_layout alg
      PreReservedNonce.Insts.Aspis_proverState_only_hidingStateOnlyMaskNonceStore
      () binding (attemptContext digest0 nonce) entropy (reserve false) c a =
      Result.ok (.Ok m,reserve true) := by
  obtain ⟨s,hs,hst⟩ := legacy_reads h
  rw [← count] at hst
  obtain ⟨_,h0,r1⟩ := splitReads _ _ hst
  obtain ⟨_,h1,r2⟩ := splitReads _ _ r1
  obtain ⟨_,h2,h3⟩ := splitReads _ _ r2
  obtain ⟨_,hc⟩ := cells (Slice.len c) (by omega) h0
  obtain ⟨_,ht⟩ := ten hd h1
  obtain ⟨_,hg⟩ := g hd h2
  obtain ⟨_,hp⟩ := padding hd h3
  unfold build_mask_material_for_layout
  have hn : PreReservedNonce.Insts.Aspis_proverState_only_hidingStateOnlyMaskNonceStore.reserve
      (reserve false) (attemptContext digest0 nonce).statement_digest
        (attemptContext digest0 nonce).mask_nonce = Result.ok (true,reserve true) :=
    pre_reserved_nonce_reserve_ok digest0 nonce
  have hseed := mask_seed
  simp only [attemptContext] at hn hseed ⊢
  rw [hn,prod_bind_ok,ite_eq_left rfl,hseed,bind_ok,br,bind_ok]
  dsimp only
  rw [hs,bind_ok,first,bind_ok]
  rw [hc,prod_bind_ok,br,bind_ok]
  dsimp only
  rw [ht,prod_bind_ok,br,bind_ok]
  dsimp only
  rw [hg,prod_bind_ok,br,bind_ok]
  dsimp only
  rw [hp,prod_bind_ok,br,bind_ok]
  exact ⟨_,rfl⟩

def Geometry : Prop :=
  ∃ (c : Vec TraceCell) (a : Flags) (d : Usize),
    pool_v1_pair_forest_relation_free_mask_cells_v1 = Result.ok (.Ok c) ∧
    pool_v1_pair_forest_copy_active_rows = Result.ok (.Ok a) ∧
    first_inactive_row a = Result.ok d ∧ Inactive a d ∧
    c.val.length + (10240 + (4096 + budget a d 1024 0#usize)) = 21345

theorem material (h : Interior) (geometry : Geometry) :
    ∃ m, build_pool_v1_pair_forest_mask_material_v1_from_entropy_ref alg
      PreReservedNonce.Insts.Aspis_proverState_only_hidingStateOnlyMaskNonceStore
      () binding (attemptContext digest0 nonce) entropy (reserve false) =
      Result.ok (.Ok m,reserve true) := by
  obtain ⟨c,a,d,hc,ha,hf,hd,count⟩ := geometry
  unfold build_pool_v1_pair_forest_mask_material_v1_from_entropy_ref
  rw [ite_eq_right (by simp [attemptContext]),ite_eq_right (by simp [attemptContext]),hc]
  simp only [core.result.Result.map_err, core.result.Result.Insts.CoreOpsTry.branch, bind_ok,ha]
  exact for_layout h (Vec.deref c) a d hf hd (by simpa [Slice.len,Vec.deref] using count)

#print axioms ten
#print axioms for_layout
#print axioms material
end
end V2.Prover8.Fill
