import PackedLoops
namespace V2.Refine
open Aeneas Aeneas.Std AspisV2 V2.Sound V2.Sound.RO.Exchange
open AspisV2.aspis_core.field.quintic AspisV2.aspis_r1_cost_probe
open V2.Sound.RO.Exchange.Strict.Sequential
noncomputable section
theorem full_chunks (l : List U8) (k : ℕ) (hk : 0 < k) (n : ℕ) (h : k*n ≤ l.length ∧ l.length < k*(n+1)) :
    let xs := (List.toChunksExact k hk l).1
    xs.length = n ∧ ∀ j c, xs[j]? = some c → c = (l.drop (k*j)).take k := by
  induction n generalizing l with
  | zero =>
    have lt : l.length < k := by simpa using h.2
    simp [List.toChunksExact,lt]
  | succ n ih =>
    simp only [Nat.mul_succ] at h
    have ge : ¬ l.length < k := by omega
    have len : k*n ≤ (l.drop k).length ∧ (l.drop k).length < k*(n+1) := by rw [List.length_drop,Nat.mul_succ]; omega
    obtain ⟨cnt,part⟩ := ih _ len
    rw [List.toChunksExact,dite_eq_right ge]
    refine ⟨congrArg Nat.succ cnt,?_⟩
    intro j c eq
    cases j with
    | zero => simpa using (Option.some.inj eq).symm
    | succ j =>
      rw [Nat.mul_succ,Nat.add_comm,← List.drop_drop]
      exact part j c eq

theorem full_list (s : Slice U8) (k : Usize) (hk : 0 < k.val) (n : ℕ)
    (h : k.val*n ≤ s.val.length ∧ s.val.length < k.val*(n+1)) :
    ∃ xs rem, core.slice.Slice.chunks_exact s k = Result.ok ⟨xs,rem⟩ ∧
      xs.length = n ∧ ∀ j c, xs[j]? = some c →
        c.val.length = k.val ∧ bytes c.val = slice (bytes s.val) (k.val*j) k.val := by
  unfold core.slice.Slice.chunks_exact
  rw [dite_eq_left hk]
  obtain ⟨cnt,part⟩ := full_chunks _ _ hk _ h
  refine ⟨_,_,rfl,by simp [cnt],?_⟩
  intro j c eq
  have lt := (List.getElem?_eq_some_iff.mp eq).choose
  simp only [List.length_map,List.length_attach,cnt] at lt
  have val := congrArg (Option.map (fun x : Slice U8 => x.val)) eq
  simp [← List.getElem?_map,List.map_map,Function.comp_def] at val
  have a := part j c.val val
  rw [a,List.length_take,List.length_drop]
  have bound := Nat.mul_le_mul_left k.val (show j+1 ≤ n from lt)
  rw [Nat.mul_succ] at bound
  exact ⟨min_eq_left (by omega),by simp [slice,bytes]⟩


#print axioms full_chunks
#print axioms full_list
end
end V2.Refine
