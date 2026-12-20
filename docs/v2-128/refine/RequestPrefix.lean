import ProbeRead
namespace V2.Refine
open V2.Sound V2.Sound.RO V2.Sound.RO.Exchange
open V2.Sound.RO.Exchange.Strict V2.Sound.RO.Exchange.Strict.Sequential
open V2.Sound.RO.Exchange.Strict.Run
noncomputable section
open scoped Classical

variable {Q : ℕ} {e : Fin orderF ≃ F} {t : Trace} {l : List (Fin Q)}

variable {H : Bytes → Block} {ks pre post : List Bytes} {x : Bytes} {i : Fin ks.reverse.length}

theorem request_split (ks : List Bytes) (a : Fin ks.reverse.length) :
    ∃ pre x post, ks = pre ++ x::post ∧ a.val = pre.length := by
  have lt : a.val < ks.length := by simpa using a.isLt
  exact ⟨ks.take a.val,ks[a.val],ks.drop (a.val+1),by
    rw [← List.drop_eq_getElem_cons lt,List.take_append_drop],
    by rw [List.length_take,min_eq_left lt.le]⟩

theorem request_entry (H : Bytes → Block) (eq : ks = pre ++ x :: post)
    (hi : i.val = pre.length) :
    entry (history H ks) i = some (event H x) ∧
    beforeRead (history H ks) i = history H pre := by
  have len : ks.reverse.length = pre.length+1+post.length := by
    rw [eq,List.length_reverse,List.length_append,List.length_cons]; omega
  have log : history H ks = history H post ++ event H x :: history H pre := by
    rw [history,eq,List.reverse_append,List.reverse_cons,List.map_append,List.map_append]
    simp [history]
  have size : (history H post).length = post.length := by simp [history]
  constructor
  · rw [entry,show ks.reverse.length - (i.val+1) = post.length by omega,log,← size,
      List.drop_left]; rfl
  rw [beforeRead,show ks.reverse.length-i.val = post.length+1 by omega,log,← size,
    ← List.drop_drop,List.drop_left]; rfl

theorem no_previous (H : Bytes → Block) :
    (history H pre).lookup x = none ↔ x ∉ pre := by
  constructor
  · intro empty mem
    have hit := lookup_event H pre.reverse x (by simpa)
    rw [history,hit] at empty
    contradiction
  intro absent
  apply List.lookup_eq_none_iff.mpr
  intro pair hp
  obtain ⟨k,hk,rfl⟩ := List.mem_map.mp hp
  exact bne_iff_ne.mpr (fun eq => absent ((show x = k from eq).symm ▸ List.mem_reverse.mp hk))

def Directed (e : Fin orderF ≃ F) (H : Bytes → Block) (pre : List Bytes) (x : Bytes)
    (pos : ℕ) (s : Slot e) :=
  pos < pre.length ∧ ∃ r n, locate (history H pre) (digest x 0) 0 8 = some (pos,r,n) ∧
    slot e r (x.drop 32) n = some s

theorem route_prefix {pos : Fin ks.reverse.length} {s : Slot e}
    (eq : ks = pre ++ x :: post) (hi : i.val = pre.length) :
    route e (history H ks) i = some (pos,s) ↔ Directed e H pre x pos.val s := by
  obtain ⟨entryEq,before⟩ := request_entry H eq hi
  simp only [route,entryEq,event,before,Directed,Option.bind_eq_bind,Option.bind_eq_some_iff,
    Option.some.injEq,exists_eq_left']
  constructor
  · rintro ⟨⟨j,r,n⟩,loc,k,slotEq,last⟩
    split at last
    next lt =>
      obtain ⟨rfl,rfl⟩ := Prod.mk.inj (Option.some.inj last)
      exact ⟨by rw [← hi]; exact lt,r,n,loc,slotEq⟩
    contradiction
  rintro ⟨lt,r,n,loc,slotEq⟩
  exact ⟨(pos.val,r,n),loc,s,slotEq,by rw [dite_eq_left (show pos.val < i.val by omega)]⟩

#print axioms request_split
#print axioms request_entry
#print axioms no_previous
#print axioms route_prefix
end
end V2.Refine
