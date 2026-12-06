import PartsPathAttachment
namespace I2
open Aeneas Aeneas.Std Result ProverAspis
open aspis_statement.pool_v1.pair_forest_copy_builder
open aspis_r0_block_writer_copies
set_option linter.unusedSimpArgs false
set_option backward.isDefEq.respectTransparency false

theorem digest8_read state out (h : digest8 state = ok out) :
    ∀ k, k < 8 → out[k]! = state[k]! := by
  unfold digest8 at h
  apply from_fn_indexed 8#usize digest8.closure.Insts.CoreOpsFunctionFnMutTupleUsizeU32
    (fun j x => x = state[j]!) (fun c => c = state) state out rfl ?_ h
  intro c i x c' hc hi hh
  subst c
  simp only [digest8.closure.Insts.CoreOpsFunctionFnMutTupleUsizeU32,
    digest8.closure.Insts.CoreOpsFunctionFnMutTupleUsizeU32.call_mut] at hh
  obtain ⟨a,ha,hh⟩ := I1.bind_returns _ _ _ hh
  cases Result.ok_injective hh
  exact ⟨index_read _ _ _ ha,rfl⟩

/-- Same symbolic permutation return on both sides; its rounds remain opaque. -/
theorem block_digest_output_read (platform : I1.PlatformWord64) pre ab rounds block digest
    (hp : perm pre ab = ok rounds)
    (hw : write_block pre ab rounds = ok block)
    (hd : block_digest_r pre ab = ok digest) :
    ∀ k, k < 8 → block[176+k]! = digest[k]! := by
  unfold block_digest_r at hd
  rw [hp] at hd
  simp only [bind_ok] at hd
  obtain ⟨last,hl,hd⟩ := I1.bind_returns _ _ _ hd
  have reads := digest8_read last digest hd
  rw [index_read _ _ _ hl] at reads
  intro k hk
  exact (block_output_read platform pre ab rounds block hw k (by omega)).trans (reads k hk).symm

/-- A node writer's final row attaches to the native node digest after retaining
its consumed true selector; this does not establish node selection itself. -/
theorem writer_node_digest_read (platform : I1.PlatformWord64) w p h block left right digest
    (hkind : node_kind h = ok true)
    (hchildren : children w p h = ok (left,right))
    (hwrite : rust_writer_chain w p h = ok block)
    (hdigest : node_digest_r left right = ok digest) :
    ∀ k, k < 8 → block[176+k]! = digest[k]! := by
  obtain ⟨_,_,_,pre,ab,rounds,hpre,hab,hperm,hblock,_⟩ :=
    writer_node_read platform w p h block left right hkind hchildren hwrite
  unfold node_digest_r at hdigest
  rw [hpre] at hdigest
  simp only [bind_ok] at hdigest
  rw [hab] at hdigest
  simp only [bind_ok] at hdigest
  exact block_digest_output_read platform pre ab rounds block digest hperm hblock hdigest

#print axioms digest8_read
#print axioms writer_node_digest_read
end I2
