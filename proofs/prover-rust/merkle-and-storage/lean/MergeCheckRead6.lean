import AcceptedPathStorage
namespace I2
open Aeneas Aeneas.Std Result ProverAspis
open aspis_r0_writer_copies
set_option linter.unusedSimpArgs false
set_option backward.isDefEq.respectTransparency false

def forbiddenBank (stable late : Array U32 16384#usize) (k : Nat) :=
  if 544 ≤ k % 1024 ∧ k % 1024 < 864 then stable else late

theorem merge_check_step (platform : I1.PlatformWord64) st lt b (i : Usize) b' i'
    (hi : i.val < 16384)
    (h : merge_check_loop.body st lt b i = ok (.cont (b',i')))
    (hb : b' = true) :
    i'.val = i.val+1 ∧ b = true ∧ (forbiddenBank st lt i.val)[i.val]! = 0#u32 := by
  unfold merge_check_loop.body at h
  rw [show TRACE_CELLS = ok 16384#usize from by
    unfold TRACE_CELLS
    change UScalar.tryMk .Usize 16384 = ok 16384#usize
    rcases platform with hbits | hbits <;>
      simp [UScalar.tryMk,UScalar.tryMkOpt,UScalar.check_bounds,
        UScalar.max,UScalarTy.Usize_numBits_eq,hbits,Result.ofOption]] at h
  have hi' : i < 16384#usize := hi
  simp only [bind_ok,hi',↓reduceIte] at h
  obtain ⟨r,hr,h⟩ := I1.bind_returns _ _ _ h
  have vr := UScalar.rem_spec i (y := 1024#usize) (by simp)
  rw [hr] at vr
  have vr := (Aeneas.Std.WP.spec_ok _).mp vr
  change r.val = i.val % 1024 at vr
  have succ := I1.usize_small_succ i (by omega)
  obtain ⟨b2,hb2,h⟩ := I1.bind_returns _ _ _ h
  simp only [lift,bind_ok] at h
  cases Result.ok_injective h
  subst b'
  have value : b = true ∧ (forbiddenBank st lt i.val)[i.val]! = 0#u32 := by
    unfold forbiddenBank
    split at hb2
    · rename_i hge
      split at hb2
      · rename_i hlt
        obtain ⟨x,hx,hb2⟩ := I1.bind_returns _ _ _ hb2
        have read := index_read _ _ _ hx
        split at hb2
        · cases Result.ok_injective hb2
        · rename_i hz
          have eq : x = 0#u32 := by apply UScalar.eq_of_val_eq; simpa using hz
          cases Result.ok_injective hb2
          have bounds : 544 ≤ i.val % 1024 ∧ i.val % 1024 < 864 := by
            change 544 ≤ r.val at hge
            change r.val < 864 at hlt
            omega
          exact ⟨rfl,by rw [if_pos bounds]; exact read.symm.trans eq⟩
      · rename_i hlt
        obtain ⟨x,hx,hb2⟩ := I1.bind_returns _ _ _ hb2
        have read := index_read _ _ _ hx
        split at hb2
        · cases Result.ok_injective hb2
        · rename_i hz
          have eq : x = 0#u32 := by apply UScalar.eq_of_val_eq; simpa using hz
          cases Result.ok_injective hb2
          have bounds : ¬(544 ≤ i.val % 1024 ∧ i.val % 1024 < 864) := by
            change ¬ r.val < 864 at hlt
            omega
          exact ⟨rfl,by rw [if_neg bounds]; exact read.symm.trans eq⟩
    · rename_i hge
      obtain ⟨x,hx,hb2⟩ := I1.bind_returns _ _ _ hb2
      have read := index_read _ _ _ hx
      split at hb2
      · cases Result.ok_injective hb2
      · rename_i hz
        have eq : x = 0#u32 := by apply UScalar.eq_of_val_eq; simpa using hz
        cases Result.ok_injective hb2
        have bounds : ¬(544 ≤ i.val % 1024 ∧ i.val % 1024 < 864) := by
          change ¬ 544 ≤ r.val at hge
          omega
        exact ⟨rfl,by rw [if_neg bounds]; exact read.symm.trans eq⟩
  exact ⟨succ,value⟩

theorem merge_check_read (platform : I1.PlatformWord64) st lt
    (h : merge_check st lt = ok true) (k : Usize) (hk : k.val < 16384) :
    (forbiddenBank st lt k.val)[k.val]! = 0#u32 := by
  have result : true = true → (forbiddenBank st lt k.val)[k.val]! = 0#u32 := by
    apply I1.loop_return_invariant
      (fun p => merge_check_loop.body st lt p.1 p.2)
      (fun p => p.2.val ≤ 16384 ∧
        (p.1 = true → k.val < p.2.val → (forbiddenBank st lt k.val)[k.val]! = 0#u32))
      (fun b => b = true → (forbiddenBank st lt k.val)[k.val]! = 0#u32)
      ?_ (true,0#usize) ⟨by simp,by intro _ hh; simp at hh⟩ true h
    rintro ⟨b,i⟩ ⟨hi,hinv⟩ res hh
    dsimp only at hi hinv
    have original := hh
    unfold merge_check_loop.body at hh
    obtain ⟨limit,hlimit,hh⟩ := I1.bind_returns _ _ _ hh
    have ev := trace_cells_value platform limit hlimit
    subst limit
    split at hh
    · rename_i hlt
      obtain ⟨r,hr,hh⟩ := I1.bind_returns _ _ _ hh
      obtain ⟨b',hb',hh⟩ := I1.bind_returns _ _ _ hh
      simp only [lift,bind_ok] at hh
      cases Result.ok_injective hh
      change (i.wrapping_add 1#usize).val ≤ 16384 ∧ _
      have next := I1.usize_small_succ i (by change i.val < 16384 at hlt; omega)
      refine ⟨by rw [next]; change i.val < 16384 at hlt; omega,?_⟩
      intro ht hpassed
      have step := merge_check_step platform st lt b i b' (i.wrapping_add 1#usize) hlt original ht
      by_cases he : k = i
      · simpa only [he] using step.2.2
      · have hne : k.val ≠ i.val := by intro eq; exact he (UScalar.eq_of_val_eq eq)
        exact hinv step.2.1 (by rw [next] at hpassed; omega)
    · rename_i hlt
      cases Result.ok_injective hh
      intro ht
      exact hinv ht (by change ¬i.val < 16384 at hlt; omega)
  exact result rfl

#print axioms merge_check_step
#print axioms merge_check_read
end I2
