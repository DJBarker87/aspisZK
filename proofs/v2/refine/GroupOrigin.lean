import CoinFrame

namespace V2.Refine.OnlineProof
open V2.Sound V2.Sound.RO V2.Sound.RO.Exchange
open V2.Sound.RO.Exchange.Strict V2.Sound.RO.Exchange.Strict.Sequential
open V2.Sound.RO.Exchange.Strict.Run
open scoped Classical V2.Sound.Concrete
noncomputable section
set_option autoImplicit false
variable {Q : ℕ} {e : Fin orderF ≃ F} {t : Trace} {l : List (Fin Q)}

def startPos (b : Script Q) (r : ℕ) :=
  if r ≤ 3 then (b .copy 0).pos
  else if 5 ≤ r ∧ r ≤ 14 then (b .equality 0).pos
  else (b (stageOf r).1 (stageOf r).2).pos

structure Group (t : Trace) (pos a : Fin Q) (s n : ℕ) (x : Bytes) (d : Digest) : Prop where
  fresh : Fresh t a x d
  shape : framed x (s+n)
  le : pos ≤ a
  trace : ∀ b : Fin Q, a < b → back (beforeRead t b) s n a.val x = some pos.val

theorem group_next (ord : OrderedStates t Q) {pos a c : Fin Q} {s n : ℕ} {x y d u}
    (old : Group t pos a s n x d)
    (step : t.lookup (octets d ++ [2]) = some (digest y 0))
    (fresh : Fresh t c y u) (fr : framed y (s+(n+1))) :
    Group t pos c s (n+1) y u := by
  obtain ⟨j,hj⟩ := ord.first step
  have akey : StateKey x := Or.inl ⟨_,old.shape⟩
  have drop := drop_head d [2]
  have jkey : StateKey (octets d ++ [2]) := Or.inr (Or.inl drop)
  have aj := ord.earlier (by rw [digest_head]; exact old.fresh) hj akey (Or.inr (Or.inl drop))
  have jc := ord.earlier hj fresh jkey (Or.inl ⟨_,fr⟩)
  refine ⟨fresh,fr,old.le.trans (aj.trans jc).le,?_⟩
  intro b lt
  have jb := jc.trans lt
  have ab := aj.trans jb
  rw [back, Nat.add_assoc,ite_eq_right (not_not.mpr fr),first_state ord hj jkey jb]
  simp only [Option.bind_eq_bind,Option.bind_some,drop,ne_eq,not_true_eq_false,↓reduceIte,
    digest_head,first_state ord old.fresh akey ab,old.trace b ab]

theorem init_parse {data root : Bytes} (sz : data.length = 2037) (sr : root.length = 32) :
    let x := header ++ data ++ root
    StateKey x ∧ parse x = .ask .copy 0 x 0 (digest x (header.length + 2037)) := by
  intro x
  have len : x.length = header.length + 2037 + 32 := by simp [x,sz,sr]
  have ne : x ≠ branch (digest x 2) (digest x 34) := by
    intro eq
    have h := congrArg List.length eq
    simp only [branch,List.length_append,octets,List.length_ofFn,List.length_cons,List.length_nil] at h
    omega
  have start : x.take header.length = header := by
    rw [show x = header ++ (data ++ root) from List.append_assoc _ _ _,List.take_left]
  have nl : ¬leaf x := by unfold leaf; omega
  exact ⟨.inr (.inr ⟨len,start⟩),by rw [parse,ite_eq_right ne,ite_eq_right nl,ite_eq_left ⟨len,start⟩]⟩

theorem group_copy (ord : OrderedStates t Q) (log : Recorded t e l)
    {data root f : Bytes} {d y} {a : Fin Q}
    (sz : data.length = 2037) (sr : root.length = 32)
    (read : input t (script log .copy 0).pos = header ++ data ++ root)
    (hit : t.lookup (header ++ data ++ root) = some d)
    (f0 : Fresh t a (octets d ++ f) y) (fr : framed (octets d ++ f) 0) :
    Group t (script log .copy 0).pos a 0 0 (octets d ++ f) y := by
  obtain ⟨key,parsed⟩ := init_parse sz sr
  have start := script_fresh ord log .copy 0 (by decide) read hit
  have lt := ord.earlier (by rw [digest_head]; exact start) f0 key (Or.inl ⟨_,fr⟩)
  refine ⟨f0,fr,lt.le,?_⟩
  intro b hb
  simp only [back,fr,not_true_eq_false,↓reduceIte,digest_head,first_state ord start key
    (lt.trans hb),Option.bind_eq_bind,Option.bind_some,parsed]

#print axioms group_next
#print axioms init_parse
#print axioms group_copy
end
end V2.Refine.OnlineProof
