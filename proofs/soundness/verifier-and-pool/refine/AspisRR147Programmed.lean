import AspisRR146Semantics
import AspisRR141FreshHit
import AspisRR141TwoKinds

set_option autoImplicit false
noncomputable section
namespace AspisRR.Round147
open AspisV8R19.MemoizedProgramLaw AspisV8R19.OracleResampling
open AspisV8PairedCommitment
open AspisRR.Round139 (touched)
attribute [local instance] Classical.propDecidable
variable {I A O R : Type} [DecidableEq I]

/-- Coverage refers to successful logged reads, including returned CACHE
answers. A CACHE-only first touch is impossible: it aborts without a log. -/
def Coverage (S : I → Prop) (det : Option O → I → Option A)
    (p : Round146.Code I A O) (H : I → A) : Prop :=
  ∀ u, let r := Round146.fresh S H (fun _ => none) u p
    (∀ i a, det r.2 i = some a → ¬S i ∧ (i,a) ∈ r.1) ∧
    (∀ i, (det r.2 i).isSome ↔ ∃ a, det r.2 i = some a ∧ (i,a) ∈ r.1)

namespace Core
open Round146.Core
private theorem replay_put_same (own : Table I A) (i : I) (a : A)
    (h : own i = some a) : put own i a = own := by
  funext x; by_cases hx : x = i <;> simp [put,hx,h]

/-- Off Alias an earlier non-shared answer cannot be overwritten, even by
an intentional own-cache hit. -/
theorem preserve (S : I → Prop) (H : I → A) (u : Nat → A)
    (p : Code I A O) (own : Table I A) (j : Nat) (i : I) (a : A)
    (ns : ¬S i) (ha : own i = some a) (na : ¬Alias S H u p own j) :
    Round142.replay own (fresh S H (fun _ => none) u p own j).1 i = some a := by
  induction p generalizing own j with
  | done o => exact ha
  | ask m x k ih =>
    cases m with
    | cache =>
      cases hc : own x with
      | none => simpa [fresh,run,hc,Round142.replay] using ha
      | some b =>
        have nt : ¬Alias S H u (k b) own (j+1) := by simpa [Alias,event,hc] using na
        simpa [fresh,run,hc,Round142.replay,List.foldl_cons,replay_put_same own x b hc] using
          ih b own (j+1) ha nt
    | renew =>
      let b := if S x then H x else u j
      have ne : i ≠ x := by
        intro e; subst x
        exact na (Or.inl ⟨ns,by simp [ha]⟩)
      have ht : put own x b i = some a := by simp [put,ne,ha]
      have nt : ¬Alias S H u (k b) (put own x b) (j+1) :=
        fun h => na (Or.inr h)
      simpa [fresh,run,b,Round142.replay,List.foldl_cons] using ih b _ (j+1) ht nt

/-- Unlike the old nodup proof, this permits repeated CACHE log entries. -/
theorem read_cache (S : I → Prop) (H : I → A) (u : Nat → A)
    (p : Code I A O) (own : Table I A) (j : Nat) (i : I) (a : A)
    (ns : ¬S i) (read : (i,a) ∈ (fresh S H (fun _ => none) u p own j).1)
    (na : ¬Alias S H u p own j) :
    Round142.replay own (fresh S H (fun _ => none) u p own j).1 i = some a := by
  induction p generalizing own j with
  | done o => simp [fresh,run] at read
  | ask m x k ih =>
    cases m with
    | cache =>
      cases hc : own x with
      | none => simp [fresh,run,hc] at read
      | some b =>
        have nt : ¬Alias S H u (k b) own (j+1) := by simpa [Alias,event,hc] using na
        simp only [fresh,run,hc,List.mem_cons,Prod.mk.injEq] at read
        have h := replay_put_same own x b hc
        simp only [fresh,run,hc,Round142.replay,List.foldl_cons,h]
        rcases read with ⟨rfl,rfl⟩ | read
        · exact preserve S H u (k a) own (j+1) i a ns hc nt
        · exact ih b own (j+1) read nt
    | renew =>
      let b := if S x then H x else u j
      have nt : ¬Alias S H u (k b) (put own x b) (j+1) := fun h => na (Or.inr h)
      simp only [fresh,run,Bool.false_eq_true,ite_false,List.mem_cons,Prod.mk.injEq] at read
      change Round142.replay (put own x b)
        (fresh S H (fun _ => none) u (k b) (put own x b) (j+1)).1 i = some a
      rcases read with ⟨rfl,h⟩ | read
      · have hb : b = a := h.symm
        exact preserve S H u (k b) (put own i b) (j+1) i a ns (by simp [put,hb]) nt
      · exact ih b _ (j+1) read nt
end Core

/-- Determined mismatch is still charged only to RENEW Alias. CACHE/MEMO
hits return an earlier answer, add no address and cannot create a mismatch. -/
theorem mismatch_alias (S : I → Prop) (H : I → A)
    (det : Option O → I → Option A) (p : Round146.Code I A O)
    (coverage : Coverage S det p H) (u : Nat → A) (i : I)
    (bad : Round141.Mismatch det (Round146.fresh S H (fun _ => none) u p).2
      (Round139.freshCache S (Round146.fresh S H (fun _ => none) u p).1) i) :
    Round146.Alias S H u p := by
  by_contra na
  obtain ⟨a,hd,hc⟩ := bad
  obtain ⟨ns,hr⟩ := (coverage u).1 i a hd
  have h := Core.read_cache S H u (Round146.emptyCode p) (fun _ => none) 0 i a ns hr na
  exact hc (by simpa [Round139.freshCache,ns,Round139.cache,Round142.replay,Round146.fresh] using h)

/-- Application of the round-141 arbitrary-view first-touch theorem. -/
theorem first_touch_hit_alias (S : I → Prop) (H : I → A)
    (det : Option O → I → Option A) (p : Round146.Code I A O)
    (coverage : Coverage S det p H) (u : Nat → A) (suffix : Program I A R) :
    let r := Round146.fresh S H (fun _ => none) u p
    eval (complete (Round139.freshCache S r.1) H) suffix =
      eval (Round139.programmed det r.2 H) suffix ∨
    touched (Round139.Hidden S det r.2 (Round139.freshCache S r.1))
      (Round139.programmed det r.2 H) suffix ∨ Round146.Alias S H u p := by
  let r := Round146.fresh S H (fun _ => none) u p
  by_cases ha : Round146.Alias S H u p
  · exact Or.inr (Or.inr ha)
  by_cases ht : touched (Round139.Hidden S det r.2 (Round139.freshCache S r.1))
      (Round139.programmed det r.2 H) suffix
  · exact Or.inr (Or.inl ht)
  left
  apply Round141.first_touch
  rw [Round141.touched_log]
  rintro ⟨i,a,hi,hb⟩
  rcases hb with hh | hm
  · exact ht ((Round141.touched_log _ _ _).mpr ⟨i,a,hi,hh⟩)
  · exact ha (mismatch_alias S H det p coverage u i hm)

#print axioms Core.preserve
#print axioms Core.read_cache
#print axioms mismatch_alias
#print axioms first_touch_hit_alias
end AspisRR.Round147
