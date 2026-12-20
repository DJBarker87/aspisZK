import RequestPrefix
namespace V2.Refine
open V2.Sound V2.Sound.RO V2.Sound.RO.Exchange
open V2.Sound.RO.Exchange.Strict V2.Sound.RO.Exchange.Strict.Sequential
open V2.Sound.RO.Exchange.Strict.Run
noncomputable section
open scoped Classical

variable {Q : ℕ} {e : Fin orderF ≃ F} {t : Trace} {l : List (Fin Q)}

def FirstDraw (e : Fin orderF ≃ F) (H : Bytes → Block) (ks : List Bytes)
    (p : ℕ) (s : Slot e) (d : Digest) :=
  ∃ pre x post, ks = pre ++ x::post ∧ d = value (H x) ∧ x ∉ pre ∧ Directed e H pre x p s ∧
    ∀ u y v, pre = u ++ y::v → ¬Directed e H u y p s

theorem earlier_split {ks pre post u v : List Bytes} {x y : Bytes}
    (first : ks = pre ++ x::post) (second : ks = u ++ y::v) (lt : u.length < pre.length) :
    ∃ w, pre = u ++ y::w := by
  have take : pre = ks.take pre.length := by rw [first,List.take_left]
  obtain ⟨n,hn⟩ := Nat.exists_eq_add_of_le (show u.length+1 ≤ pre.length from lt)
  refine ⟨v.take n,?_⟩
  conv => lhs; rw [take,second,hn,Nat.add_assoc,Nat.add_comm 1 n,List.take_append]
  simp [List.take_of_length_le]

theorem probe_prefix {H : Bytes → Block} {ks : List Bytes} {pos : Fin ks.reverse.length}
    {i : Test} {k : Fin (streamCount i)} {j : Fin (width i)} {d : Digest} :
    probe e (history H ks) pos i k j = some d ↔
    FirstDraw e H ks pos.val ⟨i,k,j⟩ d := by
  rw [probe_iff]
  constructor
  · rintro ⟨x,a,hit,fresh,ha⟩
    obtain ⟨pre,y,post,eq,len⟩ := request_split ks a
    obtain ⟨read,before⟩ := request_entry H eq len
    rw [read,event,Option.some.injEq,Prod.mk.injEq] at hit
    rw [before,no_previous,← hit.1] at fresh
    obtain ⟨routeEq,early⟩ := assigned_iff.mp ha
    refine ⟨pre,y,post,eq,hit.2.symm,fresh,(route_prefix eq len).mp routeEq,?_⟩
    intro u z v splitPre routeZ
    have earlier : ks = u ++ z :: (v ++ x :: post) := by
      rw [eq,splitPre,hit.1,List.append_assoc,List.cons_append]
    have lt : u.length < a.val := by simp [len,splitPre]
    let b : Fin ks.reverse.length := ⟨u.length,lt.trans a.isLt⟩
    exact early b lt ((route_prefix earlier rfl).mpr routeZ)
  rintro ⟨pre,x,post,eq,rfl,fresh,hit,early⟩
  let a : Fin ks.reverse.length := ⟨pre.length,by rw [List.length_reverse,eq,List.length_append,List.length_cons]; omega⟩
  have len : a.val = pre.length := rfl
  obtain ⟨read,before⟩ := request_entry H eq len
  refine ⟨x,a,read,by rw [before,no_previous]; exact fresh,
    assigned_iff.mpr ⟨(route_prefix eq len).mpr hit,?_⟩⟩
  intro b lt same
  obtain ⟨u,y,v,sp,lb⟩ := request_split ks b
  obtain ⟨w,ew⟩ := earlier_split eq sp (by rw [← lb,← len]; exact lt)
  exact early u y w ew ((route_prefix sp lb).mp same)

theorem draw_append {H : Bytes → Block} {ks : List Bytes} {p : ℕ} {s : Slot e} {d : Digest}
    (h : FirstDraw e H ks p s d) (extra : List Bytes) : FirstDraw e H (ks ++ extra) p s d := by
  obtain ⟨pre,x,post,eq,ok⟩ := h
  exact ⟨pre,x,post ++ extra,by rw [eq,List.append_assoc,List.cons_append],ok⟩

#print axioms earlier_split
#print axioms probe_prefix
#print axioms draw_append
end
end V2.Refine
