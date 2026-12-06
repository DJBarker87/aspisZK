import OccupancyBank12
namespace I2
open Aeneas Aeneas.Std Result ProverAspis
open aspis_statement.pool_v1.pair_forest_copy_builder
set_option backward.isDefEq.respectTransparency false
set_option linter.unusedSimpArgs false

theorem output_children_calls12 w p left right output
    (h : children w p 33#usize = ok (left,right)) (ho : out_rec w p = ok output) :
    right=output.commitment ∧
    (p.transfer=true → note_digest_r w p 29#usize = ok left ∧ note_digest_r w p 32#usize = ok right) ∧
    (p.transfer=false → note_digest_r w p 32#usize = ok left) := by
  have branch : children w p 33#usize =
      (if p.transfer then do
        let l ← recip_dr w p
        let r ← change_dr w p
        ok (l,r)
      else do
        let l ← change_dr w p
        ok (l,ZERO8)) := by
    simp [children]
  rw [branch] at h
  cases transfer : p.transfer
  · simp only [transfer,Bool.false_eq_true,↓reduceIte] at h
    obtain ⟨change,hc,h⟩ := I1.bind_returns _ _ _ h
    have pair := Result.ok_injective h
    have le : change=left := congrArg Prod.fst pair
    have re : ZERO8=right := congrArg Prod.snd pair
    have commitment : output.commitment=ZERO8 := by
      simp only [out_rec,transfer,Bool.false_eq_true,↓reduceIte] at ho
      cases Result.ok_injective ho
      rfl
    refine ⟨re.symm.trans commitment.symm,?_,?_⟩
    · intro hbad
      cases hbad
    · intro _
      simpa only [change_dr,le] using hc
  · simp only [transfer,↓reduceIte] at h
    obtain ⟨recipient,hr,h⟩ := I1.bind_returns _ _ _ h
    obtain ⟨change,hc,h⟩ := I1.bind_returns _ _ _ h
    have pair := Result.ok_injective h
    have le : recipient=left := congrArg Prod.fst pair
    have re : change=right := congrArg Prod.snd pair
    have commitment : output.commitment=change := by
      simp only [out_rec,transfer,↓reduceIte] at ho
      rw [hc] at ho
      simp only [bind_ok] at ho
      obtain ⟨last,hl,ho⟩ := I1.bind_returns _ _ _ ho
      obtain ⟨inverse,hi,ho⟩ := I1.bind_returns _ _ _ ho
      cases Result.ok_injective ho
      rfl
    refine ⟨re.symm.trans commitment.symm,?_,?_⟩
    · intro _
      exact ⟨by simpa only [recip_dr,le] using hr,by simpa only [change_dr,re] using hc⟩
    · intro hbad
      cases hbad

theorem writer_children_exists12 w p h block (nk : node_kind h = ok true)
    (hw : rust_writer_chain w p h = ok block) : ∃ l r, children w p h = ok (l,r) := by
  unfold rust_writer_chain at hw
  simp only [nk,bind_ok,↓reduceIte] at hw
  obtain ⟨⟨l,r⟩,hc,hw⟩ := I1.bind_returns _ _ _ hw
  exact ⟨l,r,hc⟩

theorem sponge_digest_bank_general12 (platform : I1.PlatformWord64)
    (c : I1.Compilation) w p pt
    (hs : NativeStorage w p c.trace.stable.c1 c.trace.late c.semantic_c1.c1)
    (hpt : parts w p = ok pt)
    (blocks : ∀ n : Usize, n.val < 57 → rust_writer_chain w p n = ok pt.blocks.val[n.val]!)
    h (hb : h.val<57) (nk : node_kind h = ok false) (zk : zero_kind p h = ok false) digest
    (hd : note_digest_r w p h = ok digest) :
    ∀ k, k < 8 → bankWord9 c k (16*h.val+11) = digest[k]! := by
  intro k hk
  rw [block_bank_word9 platform c w p pt hs hpt k (16*h.val+11) (by omega) (by omega)]
  have div : (16*h.val+11)/16 = h.val := by omega
  have rem : (16*h.val+11)%16 = 11 := by omega
  rw [div,rem]
  exact writer_sponge_digest_read platform w p h _ digest nk zk (blocks h hb) hd k hk

#print axioms output_children_calls12
#print axioms writer_children_exists12
#print axioms sponge_digest_bank_general12
end I2
