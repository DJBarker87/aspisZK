import GroupRows

namespace V2.Refine.OnlineProof
open V2.Sound V2.Sound.RO V2.Sound.RO.Exchange
open V2.Sound.RO.Exchange.Strict V2.Sound.RO.Exchange.Strict.Sequential
open V2.Sound.RO.Exchange.Strict.Run
open scoped Classical V2.Sound.Concrete
noncomputable section
set_option autoImplicit false
variable {Q : ℕ} {e : Fin orderF ≃ F} {t : Trace} {l : List (Fin Q)}

variable {x c pub : Bytes} {s : Stops} {z : Digest} {log : Recorded t e l}

def absorbed (t : Trace) (b : Script Q) (r : ℕ) := output t (absorbPos b r)

theorem row_origin (ord : OrderedStates t Q) (log : Recorded t e l)
    (ok : parseProof t (script log) x c s pub = some z)
    {r : ℕ} (hr : r ∈ rows) :
    Origin t (startPos (script log) r) r (absorbed t (script log) r) ∧
    ∃ u, squeezeRow t s r (absorbed t (script log) r) = some u := by
  have small : r ≤ 55 := by
    simp only [rows,List.mem_append,List.mem_range,List.mem_range'] at hr
    omega
  obtain ⟨pre,post,split⟩ := List.append_of_mem hr
  obtain ⟨_,_,all⟩ := allFrames _ _ _ _ _ _ _ ok
  obtain ⟨d,f,v,u,_,fr,inp,hit,sq,_⟩ := all pre r post split
  have stepEq : step t (script log) x c s d r = some u := by
    simp only [Sequential.step,fr,inp,guard,↓reduceIte,Option.bind_eq_bind,Option.bind_some,Option.pure_def,hit,sq]
  obtain ⟨fresh,shape,rowEq,_,tail⟩ := at_row ord log small stepEq
  refine ⟨?_,u,tail⟩
  by_cases a : r ≤ 3
  · rw [startPos,ite_eq_left a]
    have g := group_rows ord log ok (u := 0) (n := r) (.inl rfl) (by simpa)
    simp only [zero_add,↓reduceIte] at g
    exact frame_origin ord fresh shape rowEq g.le (fun b h _ => g.trace b h)
      (fun _ _ h => False.elim (by omega)) (fun h => False.elim (h a))
  by_cases b : 5 ≤ r ∧ r ≤ 14
  · rw [startPos,ite_eq_right a,ite_eq_left b]
    have g := group_rows ord log ok (u := 5) (n := r-5) (.inr rfl)
      (by rw [ite_eq_right (by decide : ¬(5:ℕ) = 0)]; omega)
    simp only [Nat.add_sub_of_le b.1,show ¬(5:ℕ) = 0 by decide,↓reduceIte] at g
    exact frame_origin ord fresh shape rowEq g.le (fun _ _ h => False.elim (a h))
      (fun i h _ => g.trace i h) (by intro _ ne; rw [show r = 5 by omega]; rfl)
  rw [startPos,ite_eq_right a,ite_eq_right b]
  exact frame_origin ord fresh shape rowEq le_rfl (fun _ _ h => False.elim (a h))
    (fun _ _ h => False.elim (by omega)) (fun _ _ => rfl)

def AtBlock (t : Trace) (pos : Fin Q) (r n : ℕ) (d : Digest) :=
  ∃ a : Fin Q, ∃ key, Fresh t a key d ∧ StateKey key ∧ pos ≤ a ∧
    ∀ b : Fin Q, a < b → ∀ i fuel, n < fuel → (i = 0 ∨ r = 34) →
      Exchange.locate (beforeRead t b) d i fuel = some (pos.val,r,i+n)

theorem at_first {r d} {pos : Fin Q} (h : Origin t pos r d) :
    AtBlock t pos r 0 d := h.state

theorem next_block (ord : OrderedStates t Q) {n d u} {pos : Fin Q}
    (h : AtBlock t pos 34 n d) (next : advance t d [2] = some u) :
    AtBlock t pos 34 (n+1) u := by
  obtain ⟨a,x,f,key,le,loc⟩ := h
  obtain ⟨c,fc⟩ := ord.first next
  have drop := drop_head d [2]
  have lt := ord.earlier (by rw [digest_head]; exact f) fc key (.inr (.inl drop))
  have ck : StateKey (octets d ++ [2]) := .inr (.inl drop)
  refine ⟨c,_,fc,ck,le.trans lt.le,?_⟩
  intro b hb i fuel large _
  cases fuel with
  | zero => omega
  | succ m =>
    simp only [Exchange.locate,first_state ord fc ck hb,Option.bind_eq_bind,Option.bind_some,
      drop,↓reduceIte,digest_head,loc b (lt.trans hb) (i+1) m (by omega) (.inr rfl)]
    rw [show i+1+n = i+(n+1) by omega]

theorem read_at (ord : OrderedStates t Q) (uniq : Uncontested e t Q)
    {r n d} {pos : Fin Q} (h : AtBlock t pos r n d) (lt : n < 8)
    {i : Test} {k : Fin (v2 e i).count} {j : Fin (width i)} {tail : Bytes}
    (short : tail.length ≤ 2) (addr : slot e r (1::tail) n = some ⟨i,k,j⟩)
    {v : Digest} (seen : t.lookup (octets d ++ 1::tail) = some v) :
    probe e t pos i k j = some v := by
  obtain ⟨a,x,f,key,le,loc⟩ := h
  obtain ⟨b,fb⟩ := ord.first seen
  have cons : Consumer (octets d ++ 1::tail) := by
    have size : (octets d ++ 1::tail).length = 32+(tail.length+1) := by
      rw [List.length_append,octets,List.length_ofFn,List.length_cons]
    exact .inr (.inr ⟨by omega,by omega,by rw [← List.head?_drop,drop_head]; rfl⟩)
  have ab := ord.earlier (by rw [digest_head]; exact f) fb key cons
  apply routed_probe ord.size uniq fb (le.trans_lt ab) (r := r) (n := n)
  · rw [digest_head,loc b ab 0 8 lt (.inl rfl),zero_add]
  rw [drop_head]; exact addr

#print axioms row_origin
#print axioms at_first
#print axioms next_block
#print axioms read_at
end
end V2.Refine.OnlineProof
