import SaltRead12
namespace I2
open Aeneas Aeneas.Std Result ProverAspis
open aspis_statement.pool_v1.pair_forest_copy_builder
set_option backward.isDefEq.respectTransparency false
set_option linter.unusedSimpArgs false

def ScalarWords12 (c : I1.Compilation) : Prop :=
  (∀ k, k < 8 → bankWord9 c k 11 = bankWord9 c k 28) ∧
  (∀ k, k < 8 → bankWord9 c k 12 = bankWord9 c k 412) ∧
  (∀ k, k < 6 → bankWord9 c (2+k) 44 = bankWord9 c k 428) ∧
  (∀ k, k < 2 → bankWord9 c k 60 = bankWord9 c (6+k) 428)

theorem scalar_words12 (std : StdRangeInclusiveContains) (platform : I1.PlatformWord64)
    (c : I1.Compilation) (storage : CompilationStorage c) : ScalarWords12 c := by
  obtain ⟨w,p,hs⟩ := storage
  obtain ⟨pt,cur,left,right,hpt,ha,blocks,hpath,rest⟩ := native_readback_join platform w p _ _ _ hs
  have chunks := sponge_chunk_bank12 std platform c w p pt hs hpt blocks
  obtain ⟨c0,l0,hc0,hl0,r0⟩ := chunks 0#usize (by decide)
  obtain ⟨c1,l1,hc1,hl1,r1⟩ := chunks 1#usize (by decide)
  obtain ⟨c2,l2,hc2,hl2,r2⟩ := chunks 2#usize (by decide)
  obtain ⟨c3,l3,hc3,hl3,r3⟩ := chunks 3#usize (by decide)
  obtain ⟨c25,l25,hc25,hl25,r25⟩ := chunks 25#usize (by decide)
  obtain ⟨c26,l26,hc26,hl26,r26⟩ := chunks 26#usize (by decide)
  simp only [sclen] at hl0 hl1 hl2 hl3 hl25 hl26
  simp only [↓reduceIte] at hl0 hl1 hl2 hl3 hl25 hl26
  have e0 : l0 = 8#usize := Result.ok_injective hl0.symm
  have e1 : l1 = 8#usize := Result.ok_injective hl1.symm
  have e2 : l2 = 8#usize := Result.ok_injective hl2.symm
  have e3 : l3 = 2#usize := Result.ok_injective hl3.symm
  have e25 : l25 = 8#usize := Result.ok_injective hl25.symm
  have e26 : l26 = 8#usize := Result.ok_injective hl26.symm
  subst l0; subst l1; subst l2; subst l3; subst l25; subst l26
  change ∀ k, k < 8 → k < 8 → bankWord9 c k 12 = c0[k]! at r0
  change ∀ k, k < 8 → k < 8 → bankWord9 c k 28 = c1[k]! at r1
  change ∀ k, k < 8 → k < 8 → bankWord9 c k 44 = c2[k]! at r2
  change ∀ k, k < 8 → k < 2 → bankWord9 c k 60 = c3[k]! at r3
  change ∀ k, k < 8 → k < 8 → bankWord9 c k 412 = c25[k]! at r25
  change ∀ k, k < 8 → k < 8 → bankWord9 c k 428 = c26[k]! at r26
  have sk0 : c0 = w.sk := by
    have eq : ok w.sk = ok c0 := by simpa [schunk] using hc0
    exact (Result.ok_injective eq).symm
  have sk25 : c25 = w.sk := by
    have eq : ok w.sk = ok c25 := by simpa [schunk] using hc25
    exact (Result.ok_injective eq).symm
  have salt26 : c26 = w.salt := by
    have eq : ok w.salt = ok c26 := by simpa [schunk] using hc26
    exact (Result.ok_injective eq).symm
  rw [sk0] at r0
  rw [sk25] at r25
  rw [salt26] at r26
  have owner : owner_d w = ok c1 := by simpa [schunk] using hc1
  have hd : note_digest_r w p 0#usize = ok c1 := by
    simpa [note_digest_r,sponge_pre,schunk,sclen,bind_ok,owner_d] using owner
  have rOwner := sponge_digest_bank12 std platform c w p pt hs hpt blocks 0#usize (by decide) c1 hd
  have hhead : note_c2r w.input_value p.asset w.salt = ok c2 := by simpa [schunk] using hc2
  have htail : note_c3r w.salt = ok c3 := by simpa [schunk] using hc3
  have head := note_c2r_read12 platform _ _ _ _ hhead
  have tail := note_c3r_read12 _ _ htail
  refine ⟨?_,?_,?_,?_⟩
  · intro k hk
    exact (rOwner k hk).trans (r1 k hk hk).symm
  · intro k hk
    exact (r0 k hk hk).trans (r25 k hk hk).symm
  · intro k hk
    have hr := r2 (2+k) (by omega) (by omega)
    have he := head (2+k) (by omega)
    have cnd0 : ¬2+k=0 := by omega
    have cnd1 : ¬2+k=1 := by omega
    simp only [cnd0,cnd1,↓reduceIte,show 2+k-2=k from (by omega)] at he
    exact (hr.trans he).trans (by simpa only [salt26] using (r26 k (by omega) (by omega)).symm)
  · intro k hk
    have hr := r3 k (by omega) hk
    have he : c3[k]! = w.salt[6+k]! := by
      have spec := tail k (by omega)
      interval_cases k <;> simpa using spec
    exact (hr.trans he).trans (by simpa only [salt26] using (r26 (6+k) (by omega) (by omega)).symm)

#print axioms scalar_words12
end I2
