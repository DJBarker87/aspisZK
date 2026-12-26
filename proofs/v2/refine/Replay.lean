import History
import Reader
import P5.Packing

noncomputable section

namespace V2.Refine
open Aeneas Aeneas.Std V2.Sound.RO V2.Sound.RO.Exchange
open scoped Classical

variable {α : Type}

def settled (f : ℕ → List α) :=
  if h : ∃ xs n, ∀ m ≥ n, f m = xs then h.choose else []

theorem settled_eq {f : ℕ → List α} {xs : List α} (n : ℕ) (h : ∀ m ≥ n, f m = xs) :
    settled f = xs := by
  unfold settled
  split
  · rename_i e
    obtain ⟨p,hp⟩ := e.choose_spec
    exact (hp (max n p) (le_max_right _ _)).symm.trans (h _ (le_max_left _ _))
  · exact False.elim (by rename_i e; exact e ⟨xs,n,h⟩)

def callsOf (p : Plan α) (H : Bytes → Block) :=
  settled fun n => (((p.view n).read H).map Prod.fst).getD []

theorem stable_calls (p : Plan α) (H : Bytes → Block) (spec : SHA H) (live : p.erase ≠ .div) :
    ∃ n, ∀ m ≥ n, (p.view m).read H = some (callsOf p H,p.erase) := by
  obtain ⟨ks,n,hn⟩ := p.valid H spec live
  have e : callsOf p H = ks := by
    apply settled_eq n
    intro m hm
    simp only [hn m hm, Option.map_some, Option.getD_some]
  rw [e]
  exact ⟨n,hn⟩

theorem byte_inj : Function.Injective byte := by
  intro x y eq
  exact UScalar.val_eq_imp x y (by rw [← byte_val,← byte_val y,eq])

theorem value_inj : Function.Injective value := by
  intro x y eq
  rw [Array.eq_iff]
  apply List.map_injective_iff.mpr byte_inj
  exact (octets_value x).symm.trans ((congrArg octets eq).trans (octets_value y))

/-- Replay only answers that are already visible to the caller. -/
def Dialogue.nextKey : Dialogue α → List Digest → Bytes
  | .ask k _, [] => k
  | .ask _ f, d::ds => (f (Function.invFun value d)).nextKey ds
  | _, _ => []

theorem next_key (t : Dialogue α) (H : Bytes → Block) (pre post : List Bytes)
    (k : Bytes) (r : Result α) (run : t.read H = some (pre ++ k::post,r)) :
    t.nextKey (pre.map (value ∘ H)) = k := by
  induction pre generalizing t with
  | nil =>
    cases t <;> simp [Dialogue.read,Dialogue.nextKey] at run ⊢
    exact run.2
  | cons a pre ih =>
    cases t with
    | cut => contradiction
    | stop => simp [Dialogue.read] at run
    | ask b f =>
      rw [Dialogue.read,List.cons_append,Option.map_eq_some_iff] at run
      obtain ⟨⟨_,_⟩,rest,eq⟩ := run
      cases eq
      simp only [List.map_cons,Function.comp_apply,Dialogue.nextKey,
        Function.leftInverse_invFun value_inj (H a)]
      exact ih _ rest

def onlineUser (p : Plan α) (prior : ℕ) : User :=
  fun _ log => settled fun n =>
    (p.view n).nextKey ((log.reverse.drop prior).map Prod.snd)

def history (H : Bytes → Block) (ks : List Bytes) : Trace := ks.reverse.map (event H)

theorem issue_next (p : Plan α) (H : Bytes → Block) (spec : SHA H) (live : p.erase ≠ .div)
    (base : Trace) (pre post : List Bytes) (k : Bytes) (n : ℕ)
    (eq : callsOf p H = pre ++ k::post) :
    onlineUser p base.length n (history H pre ++ base) = k := by
  obtain ⟨m,h⟩ := stable_calls p H spec live
  apply settled_eq m
  intro j hj
  have step := h j hj
  rw [eq] at step
  simpa [history,← List.map_reverse,event,Function.comp_def] using
    next_key (p.view j) H pre post k _ step

#print axioms settled_eq
#print axioms stable_calls
#print axioms byte_inj
#print axioms value_inj
#print axioms next_key
#print axioms issue_next
end V2.Refine
end
