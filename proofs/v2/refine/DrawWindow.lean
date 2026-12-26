import ProbePrefix
namespace V2.Refine
open V2.Sound V2.Sound.RO V2.Sound.RO.Exchange
open V2.Sound.RO.Exchange.Strict V2.Sound.RO.Exchange.Strict.Sequential
open V2.Sound.RO.Exchange.Strict.Run
noncomputable section
open scoped Classical

variable {Q : ℕ} {e : Fin orderF ≃ F} {t : Trace} {l : List (Fin Q)}

theorem draw_window {H : Bytes → Block} {prior rest : List Bytes} {p : ℕ} {s : Slot e}
    {d : Digest} (long : ∀ x ∈ rest, NoSlot x) :
    FirstDraw e H (prior ++ rest) p s d ↔ FirstDraw e H prior p s d := by
  refine ⟨?_,fun h => draw_append h rest⟩
  rintro ⟨pre,x,post,eq,val,fresh,hit,early⟩
  have lt : pre.length < prior.length := by
    by_contra! le
    have drop : rest = (pre ++ x :: post).drop prior.length := by
      rw [← eq,List.drop_left]
    have mem : x ∈ rest := by
      rw [drop,List.drop_append_of_le_length le]
      simp
    obtain ⟨_,r,n,_,assigned⟩ := hit
    simp [slot,long x mem r n] at assigned
  cases rest with
  | nil =>
    rw [List.append_nil] at eq
    exact ⟨pre,x,post,eq,val,fresh,hit,early⟩
  | cons y v =>
    obtain ⟨w,sp⟩ := earlier_split (pre := prior) rfl eq lt
    exact ⟨pre,x,w,sp,val,fresh,hit,early⟩

theorem sweep_width {H d nodes xs n ks ans} (run : Sweep H d nodes xs n ks ans) :
    ∀ x ∈ ks, x.length = 66 := by
  have br (a b : Digest) : (branch a b).length = 66 := by simp [branch,octets_size]
  have side (i) (a b : Digest) : (sideKey i a b).length = 66 := by
    unfold sideKey; split <;> exact br _ _
  induction run with
  | finish | short => simp
  | step h _ ih =>
    intro x hx
    rcases List.mem_append.mp hx with m|m
    · cases h <;> cases d <;> simp [calls] at m <;>
        rcases m with rfl|rfl <;> first | exact side _ _ _ | exact br _ _
    exact ih x m

theorem traversal_width {H d nodes n xs k ks ans} (run : Traverse H d nodes n xs k ks ans) :
    ∀ x ∈ ks, x.length = 66 := by
  induction run with
  | endTree => simp
  | short h => exact sweep_width h
  | next h _ ih =>
    intro x hx
    exact (List.mem_append.mp hx).elim (sweep_width h x) (ih x)

#print axioms draw_window
#print axioms sweep_width
#print axioms traversal_width
end
end V2.Refine
