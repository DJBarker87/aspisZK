import CompilerRowFrameCells23
import I3BoundedRange
noncomputable section
namespace I2
open Aeneas Aeneas.Std Result ProverAspis
set_option backward.isDefEq.respectTransparency false
set_option linter.unusedSimpArgs false

def Grp24 (v : Nat) : List Nat :=
  if v=0 then [960,961,972] else if v=1 then [962,963,974] else [964,965,968]

def Match24 (v t c : Nat) : Prop := c ≤ 10 ∧ t ∈ Grp24 v

def Cls24 (t c : Nat) : Prop :=
  (∃ v, v<3 ∧ Match24 v t c) ∨ (t=966 ∧ c<3) ∨ (t=967 ∧ c<2)

theorem usize_eq_val24 (a b : Usize) : a=b ↔ a.val=b.val := ⟨fun h => by rw [h], UScalar.eq_of_val_eq⟩

theorem xor12_vals24 : (960 ^^^ 12 = 972) ∧ (962 ^^^ 12 = 974) ∧ (964 ^^^ 12 = 968) := by decide

theorem usize_xor12_val24 (b : Usize) :
    (b ^^^ 12#usize).val = b.val ^^^ 12 := by
  simp [UScalar.val_xor]



theorem value_body_step24 (platform : I1.PlatformWord64) (t c : Usize) (iter : core.ops.range.Range Usize)
    (he : iter.end.val=3) (hs : iter.start.val ≤ 3)
    (hnot : ∀ v, v < iter.start.val → ¬ Match24 v t.val c.val) (hcls : Cls24 t.val c.val) :
    I1.Returns (fun r => match r with
      | .cont iter' => iter'.end.val=3 ∧ iter'.start.val ≤ 3 ∧ ∀ v, v < iter'.start.val → ¬ Match24 v t.val c.val
      | .done b => b=true)
      (aspis_statement.pool_v1.pair_tree_hiding.value_aux_cell_is_used_loop.body t c iter) := by
  intro r hr
  unfold aspis_statement.pool_v1.pair_tree_hiding.value_aux_cell_is_used_loop.body at hr
  obtain ⟨⟨o,iter1⟩,hnext,hr⟩ := I1.bind_returns _ _ _ hr
  obtain ⟨s,hsv,vs⟩ := pair_value_aux_start23
  cases o with
  | none =>
    have hst := I3.bounded_next_none 3 (by omega) iter iter1 he hs hnext
    rw [hsv] at hr
    simp only [bind_ok,lift] at hr
    have h6 := wrap_add_small platform s 6#usize (by simp [vs])
    have h7 := wrap_add_small platform s 7#usize (by simp [vs])
    have n0 := hnot 0 (by omega)
    have n1 := hnot 1 (by omega)
    have n2 := hnot 2 (by omega)
    have tail : (t.val=966 ∧ c.val<3) ∨ (t.val=967 ∧ c.val<2) := by
      simp only [Match24,Grp24] at n0 n1 n2
      simp at n0 n1 n2
      unfold Cls24 at hcls
      rcases hcls with ⟨v,hv,hm⟩ | h | h
      · exfalso
        simp only [Match24,Grp24] at hm
        interval_cases v <;> simp at hm <;> omega
      · exact Or.inl h
      · exact Or.inr h
    simp only [usize_eq_val24,UScalar.lt_equiv,h6,h7,vs] at hr
    rcases tail with ⟨h966,hc⟩ | ⟨h967,hc⟩
    · simp [h966,hc] at hr
      subst hr
      rfl
    · simp [h967,hc] at hr
      subst hr
      simp [hc]
  | some value =>
    obtain ⟨hk,hs1,he1,hlt⟩ := I3.bounded_next_some 3 (by omega) iter iter1 value he hs hnext
    try simp only at hr
    simp only [bind_ok,lift] at hr
    rw [hsv] at hr
    simp only [bind_ok] at hr
    have hvk : value.val = iter.start.val := by rw [hk]
    have hv3 : value.val < 3 := by omega
    have hm := wrap_mul_small platform 2#usize value (by simp; omega)
    have hBv : (Usize.wrapping_add s (Usize.wrapping_mul 2#usize value)).val = 960 + 2*value.val := by
      rw [wrap_add_small platform _ _ (by rw [hm,vs]; simp; omega),hm,vs]; simp
    have hB1v : ((Usize.wrapping_add s (Usize.wrapping_mul 2#usize value)).wrapping_add 1#usize).val =
        960 + 2*value.val + 1 := by
      rw [wrap_add_small platform _ 1#usize (by rw [hBv]; simp; omega),hBv]; simp
    have hB2v : (Usize.wrapping_add s (Usize.wrapping_mul 2#usize value) ^^^ 12#usize).val =
        (960 + 2*value.val) ^^^ 12 := by
      rw [usize_xor12_val24,hBv]
    have h10 : (10#usize).val = 10 := by simp
    try dsimp only at hr
    simp only [usize_eq_val24,UScalar.le_equiv,hBv,hB1v,hB2v,h10] at hr
    have cont : ¬ Match24 value.val t.val c.val →
        (iter1.end.val=3 ∧ iter1.start.val ≤ 3 ∧ ∀ v, v < iter1.start.val → ¬ Match24 v t.val c.val) := by
      intro hn
      refine ⟨by rw [he1]; exact he,by omega,?_⟩
      intro v hv
      by_cases hvs : v < iter.start.val
      · exact hnot v hvs
      · have : v = value.val := by omega
        rw [this]; exact hn
    have hsz : Usize.size = 18446744073709551616 := by
      simp [Usize.size, Usize.numBits, platform, I1.PlatformWord64]
    have hvc : value.val = 0 ∨ value.val = 1 ∨ value.val = 2 := by omega
    rcases hvc with hv | hv | hv
    all_goals
      simp [hv, usize_eq_val24, Usize.wrapping_add_val_eq, Usize.wrapping_mul_val_eq, vs, hsz,
        UScalar.val_xor, UScalar.le_equiv] at hr
      split_ifs at hr <;> cases Result.ok_injective hr <;>
        first | rfl | exact cont (by rintro ⟨hc,hmem⟩; simp [Grp24,hv] at hmem; omega)

theorem value_used24 (platform : I1.PlatformWord64) (t c : Usize) (hcls : Cls24 t.val c.val) (x : Bool)
    (h : aspis_statement.pool_v1.pair_tree_hiding.value_aux_cell_is_used t c = ok x) : x = true := by
  unfold aspis_statement.pool_v1.pair_tree_hiding.value_aux_cell_is_used
    aspis_statement.pool_v1.pair_tree_hiding.value_aux_cell_is_used_loop at h
  exact I1.loop_return_invariant
    (fun iter1 => aspis_statement.pool_v1.pair_tree_hiding.value_aux_cell_is_used_loop.body t c iter1)
    (fun iter => iter.end.val=3 ∧ iter.start.val ≤ 3 ∧ ∀ v, v < iter.start.val → ¬ Match24 v t.val c.val)
    (fun b => b = true)
    (by
      intro iter hi r hr
      have key := value_body_step24 platform t c iter hi.1 hi.2.1 hi.2.2 hcls r hr
      cases r <;> exact key)
    {start := 0#usize, «end» := 3#usize} ⟨rfl, by simp, by intro v hv; simp at hv⟩ x h

#print axioms value_body_step24
#print axioms value_used24
end I2
