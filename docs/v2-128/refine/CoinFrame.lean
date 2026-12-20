import StateOrigin

namespace V2.Refine.OnlineProof
open V2.Sound V2.Sound.RO V2.Sound.RO.Exchange
open V2.Sound.RO.Exchange.Strict V2.Sound.RO.Exchange.Strict.Sequential
open V2.Sound.RO.Exchange.Strict.Run
open scoped Classical V2.Sound.Concrete
noncomputable section
set_option autoImplicit false
variable {Q : ℕ} {e : Fin orderF ≃ F} {t : Trace} {l : List (Fin Q)}

theorem digest_head (d : Digest) (xs : Bytes) : digest (octets d ++ xs) 0 = d := by
  unfold digest octets
  apply (finFunctionFinEquiv (m := 256) (n := 32)).symm.injective
  rw [Equiv.symm_apply_apply]
  funext j
  apply Fin.ext
  change ((octets d ++ xs)[0+j.val]?.getD 0).toNat = _
  have lt : j.val < (octets d).length := by rw [octets,List.length_ofFn]; exact j.isLt
  rw [zero_add,List.getElem?_append_left lt,List.getElem?_eq_getElem lt]
  simp only [octets,List.getElem_ofFn]
  simp

theorem drop_head (d : Digest) (xs : Bytes) : (octets d ++ xs).drop 32 = xs := by
  rw [← (show (octets d).length = 32 from List.length_ofFn),List.drop_left]

theorem frame_shape {r : ℕ} {x c f : Bytes} (hr : r ≤ 55)
    (fr : frameBytes x c r = some f) (d : Digest) :
    framed (octets d ++ f) r ∧ Exchange.row (octets d ++ f) = r := by
  unfold frameBytes at fr
  simp only [Option.bind_eq_bind,Option.bind_eq_some_iff] at fr
  obtain ⟨⟨tag,n⟩,sh,ok⟩ := fr
  dsimp only at ok
  have take {P : Prop} [Decidable P] {v : Bytes} (h : (if P then some v else none) = some f) :
      P ∧ v = f := by split at h; exact ⟨by assumption,Option.some.inj h⟩; contradiction
  obtain ⟨good,rfl⟩ := take ok
  ·
    constructor
    · refine ⟨tag,n,sh,?_,?_⟩
      · simp only [List.length_append,octets,List.length_ofFn,le32,List.length_cons,List.length_nil,good.2.1]
        omega
      rw [drop_head,List.take_left' (by simp [le32]; omega),List.append_assoc]
    · unfold Exchange.row
      rw [show 33 = 32+1 by rfl,← List.getElem?_drop,drop_head]
      change (160+r).toUInt8.toNat - 160 = r
      simp [Nat.mod_eq_of_lt (show 160+r < 256 by omega)]

theorem script_fresh (ord : OrderedStates t Q) (log : Recorded t e l)
    (i : Test) (k : ℕ) (lt : k < arity i) {x y}
    (inp : input t (script log i k).pos = x) (hit : t.lookup x = some y) :
    Fresh t (script log i k).pos x y := by
  obtain ⟨a,f⟩ := ord.first hit
  have eq : input t a = x := by rw [input,f.1]; rfl
  have orig := (Run.frame (ledger log) i k lt).1
  rcases lt_trichotomy a (script log i k).pos with h|h|h
  · exact False.elim (orig.1 _ h (eq.trans inp.symm))
  · exact h ▸ f
  exact False.elim (earlier_mem ord.size h inp f.2)

structure Origin (t : Trace) (pos : Fin Q) (r : ℕ) (d : Digest) : Prop where
  state : ∃ a : Fin Q, ∃ x, Fresh t a x d ∧ StateKey x ∧ pos ≤ a ∧
    ∀ b : Fin Q, a < b → ∀ n fuel, 0 < fuel → (n = 0 ∨ r = 34) →
      locate (beforeRead t b) d n fuel = some (pos.val,r,n)

theorem frame_origin (ord : OrderedStates t Q) {a pos : Fin Q} {r : ℕ} {x d}
    (fresh : Fresh t a x d) (fr : framed x r) (rowEq : Exchange.row x = r)
    (le : pos ≤ a)
    (early : ∀ b : Fin Q, a < b → r ≤ 3 → back (beforeRead t b) 0 r a.val x = some pos.val)
    (mid : ∀ b : Fin Q, a < b → 6 ≤ r ∧ r ≤ 14 →
      back (beforeRead t b) 5 (r-5) a.val x = some pos.val)
    (other : ¬r ≤ 3 → ¬(6 ≤ r ∧ r ≤ 14) → pos = a) :
    Origin t pos r d := by
  have key : StateKey x := Or.inl ⟨r,fr⟩
  have ne : x.drop 32 ≠ [2] := by
    intro bad
    have h := congrArg List.length bad
    obtain ⟨_,_,_,sz,_⟩ := fr
    rw [List.length_drop,List.length_singleton] at h
    omega
  refine ⟨a,x,fresh,key,le,?_⟩
  intro b lt n fuel hf hn
  cases fuel with
  | zero => omega
  | succ m =>
    have ok : ¬(¬framed x r ∨ n ≠ 0 ∧ r ≠ 34) := by
      rintro (h|⟨u,v⟩)
      · exact h fr
      exact hn.elim u v
    simp only [Exchange.locate,first_state ord fresh key lt,Option.bind_eq_bind,Option.bind_some,ne,
      rowEq,ok,↓reduceIte]
    split
    next h => rw [early b lt h]; rfl
    next h =>
      split
      next g => rw [mid b lt g]; rfl
      next g => rw [other h g]

#print axioms digest_head
#print axioms drop_head
#print axioms frame_shape
#print axioms script_fresh
#print axioms frame_origin
end
end V2.Refine.OnlineProof
