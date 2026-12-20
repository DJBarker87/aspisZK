import Priv.P9.Minors

noncomputable section
namespace V2.ZK.Concrete.DOnly
open Sound LinearMap Module Dependence
open scoped Classical V2.Sound.Concrete
set_option autoImplicit false
set_option maxRecDepth 2048

variable (p : Points)
theorem onto (h : 209 ≤ (helperMatrix p).rank) : Function.Surjective (project p) := by
  have lo := (unrestricted p).rank_submatrix_le id
    (fun i : Fin 817 => ⟨column inactive i,(column_spec inactive i).1⟩)
  have dim : finrank G (U p) = 209 := le_antisymm (unrestrictedUpper p) (h.trans lo)
  exact (injective_iff_surjective_of_finrank_eq_finrank (by simp [dim])).mp (injective p)

variable {p} {y : U p} (h : ∀ k : Fin 209, k.val < 198 → project p y k = 0)
include h
theorem first (k : ℕ) (hk : k < 198) : read (keep p k) y.val = 0 :=
  h ⟨k,by omega⟩ hk

theorem earlyFixed (n : ℕ) (hn : n < 8 ∨ 92 ≤ n ∧ n < 156) : read n y.val = 0 := by
  rcases hn with h₀|h₁
  · simpa only [keep,if_pos h₀] using first h n (by omega)
  · have eq : keep p (71+(n-92)) = n := by unfold keep; split_ifs <;> omega
    rw [← eq]; exact first h _ (by omega)

theorem earlyNonconstant (q : Fin 21) (s : ℕ) (lo : 0 < s) (hi : s < 4) :
    read (orig q s) y.val = 0 ∧ read (chan q s) y.val = 0 := by
  have eq₁ : keep p (8+3*q.val+(s-1)) = orig q s := by
    unfold keep orig
    rw [if_neg (by omega),if_pos (by omega)]
    omega
  have eq₂ : keep p (135+3*q.val+(s-1)) = chan q s := by
    unfold keep chan
    rw [if_neg (by omega),if_neg (by omega),if_neg (by omega),if_pos (by omega)]
    omega
  rw [← eq₁,← eq₂]
  exact ⟨first h _ (by omega),first h _ (by omega)⟩

theorem earlyChannels (q : Fin 21) (s : ℕ) (hs : s < 4) :
    read (orig q s) y.val = 0 ∧ read (chan q s) y.val = 0 := by
  by_cases h₀ : s = 0
  · subst s
    have b := secondLine p q y
    rw [zeroDot (y := y) 64 _ msg (fun i hi => earlyFixed h _ (.inr (by unfold msg; omega))),
        concentrated 0 (by decide) (fun i hi ne => (earlyNonconstant h q i (by omega) hi).2),
        pow_zero,one_mul] at b
    have a := firstLine p q y
    rw [concentrated 0 (by decide) (fun i hi ne => (earlyNonconstant h q i (by omega) hi).1),
        pow_zero,one_mul,zeroDot (y := y) _ _ _ (by
          intro i hi
          by_cases he : i = 0
          · subst i; exact b
          · exact (earlyNonconstant h q i (by omega) hi).2)] at a
    exact ⟨a,b⟩
  exact earlyNonconstant h _ _ (by omega) hs

theorem lowZero (k : Fin 92) : read k.val y.val = 0 := by
  by_cases a : k.val < 8
  · exact earlyFixed h _ (.inl a)
  let q : Fin 21 := ⟨(k.val-8)/4,by omega⟩
  have eq : k.val = orig q ((k.val-8)%4) := by unfold orig q; simp; omega
  rw [eq]
  exact (earlyChannels h q _ (by omega)).1

omit h
def ix (i : Fin 6) : Fin 209 := ⟨198+i.val,by omega⟩

theorem extra (full : 209 ≤ (helperMatrix p).rank) (v : V G 6) :
    ∃ z : U p, (∀ k : Fin 92, read k.val z.val = 0) ∧ ∀ i, project p z (ix i) = v i := by
  obtain ⟨z,hz⟩ := onto p full (fun i => if 198 ≤ i.val then v (Fin.ofNat 6 (i.val-198)) else 0)
  exact ⟨z,lowZero (y := z) (by intro k hk; simp only [hz,if_neg (not_le.mpr hk)]),
    fun i => by simp [hz,ix,Fin.ofNat,Nat.mod_eq_of_lt i.isLt]⟩

#print axioms onto
#print axioms lowZero
#print axioms extra
end V2.ZK.Concrete.DOnly
