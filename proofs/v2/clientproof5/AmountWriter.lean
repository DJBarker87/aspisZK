import PathWriter
noncomputable section
namespace V2.ClientProof.Construction.Auxiliary
open Aeneas Aeneas.Std AspisV2Client aspis_statement.pool_v1.f5w24_trace
open aspis_statement.pool_v1.f5w24_types aspis_statement.poseidon24
open V2.ClientProof.Matrix V2.Funds.BoundedCollision
open Perm (DigestCanonical digest24OfArray StateCanonical state24OfArray digestOfState24)
open V2.ClientProof.Interval (inc number more ended)
open Value
set_option autoImplicit false
set_option maxRecDepth 4096
set_option maxHeartbeats 650000

def base (i : Nat) := 1008+2*i
def atRow (i j : Nat) :=
  if j < 10 then base i else if j < 20 then base i + 1 else (if i < 2 then 1020+2*i else 1016)

theorem flip (i : Nat) (lt : i < 3) : base i ^^^ 12 = (if i < 2 then 1020+2*i else 1016) := by
  interval_cases i <;> decide

def Digits (a : Grid) (i : Nat) (x : U32) (n : Nat) :=
  ∀ j < n, ∃ b, read a (j%10) (atRow i j) = some b ∧ b.val = bit x j

def Contents (a : Grid) (i : Nat) (x : U32) :=
  Digits a i x 30 ∧ read a 10 (base i) = some x ∧
    read a 10 (base i+1) = some 0#u32 ∧ read a 10 ((if i < 2 then 1020+2*i else 1016)) = some 0#u32

def Outside (i r : Nat) := r ≠ base i ∧ r ≠ base i+1 ∧ r ≠ (if i < 2 then 1020+2*i else 1016)

theorem aside {i k : Nat} (hi : i < 3) (hk : k < 3) (ne : i ≠ k) :
    Outside i (base k) ∧ Outside i (base k+1) ∧ Outside i ((if k < 2 then 1020+2*k else 1016)) := by
  unfold Outside base; split_ifs <;> omega

theorem keepContents {a u : Grid} {i : Nat} {x : U32} (p : Contents a i x)
    (same : ∀ c r, (r = base i ∨ r = base i+1 ∨ r = (if i < 2 then 1020+2*i else 1016)) → read u c r = read a c r) :
    Contents u i x := by
  refine ⟨?_,(same _ _ (by simp)).trans p.2.1,(same _ _ (by simp)).trans p.2.2.1,
    (same _ _ (by simp)).trans p.2.2.2⟩
  intro j hj
  rw [same _ _ (by unfold atRow; split_ifs <;> simp)]
  exact p.1 _ hj

theorem digits (t : CTrace) (x : U32) (b : Usize) (i : Nat) (ht : Good t)
    (hi : i < 3) (hb : b.val = base i) :
    ∃ u, write_value_aux_24_loop0_loop0 ⟨0#usize,30#usize⟩ t x b = .ok u ∧ Good u ∧
      Digits u.state i x 30 ∧
      ∀ c r, c = 10 ∨ Outside i r → read u.state c r = read t.state c r := by
  unfold write_value_aux_24_loop0_loop0
  refine Decoding.count 30#usize (fun n u => Good u ∧ Digits u.state i x n ∧
    ∀ c r, c = 10 ∨ Outside i r → read u.state c r = read t.state c r)
    id _ t ⟨ht,by simp [Digits],fun _ _ _ => rfl⟩ ?_ ?_
  · rintro j hj v ⟨g,prev,frame⟩
    change j.val < 30 at hj
    obtain ⟨r,hr,er⟩ := fromSpec (UScalar.rem_spec j (y := 10#usize) (by decide))
    rw [UScalar.ofNatCore_val_eq] at er
    let row := if j < 10#usize then b else if j < 20#usize then
      Usize.wrapping_add b 1#usize else b ^^^ 12#usize
    have val : row.val = atRow i j.val := by
      simp only [row,atRow,UScalar.lt_equiv,UScalar.ofNatCore_val_eq]
      split
      · exact hb
      split
      · rw [plus (by change b.val+1 ≤ 1024; unfold base at hb; omega),hb]; rfl
      simp [hb,flip i hi]
    obtain ⟨a,_,p,q,f,w⟩ := save v.state r row _ g.1 (by omega)
      (by rw [val]; unfold atRow base; split_ifs <;> omega)
      (lowBit (U32.wrapping_shr x (UScalar.cast .U32 j)))
    rw [er,val] at w
    refine ⟨{v with state := v.state.set r (a.set row (U32.wrapping_shr x (UScalar.cast .U32 j) &&& 1#u32))},?_,⟨f,g.2⟩,?_,?_⟩
    · simp only [write_value_aux_24_loop0_loop0.body,more j 30#usize hj,uncurry,bind_ok,lift]
      by_cases l : j < 10#usize
      · simp only [row,l,ite_true] at p q ⊢
        simp only [bind_ok,uncurry,hr,p,q]
      by_cases m : j < 20#usize <;>
        simp only [row,l,m,ite_true,ite_false] at p q ⊢ <;>
        simp only [bind_ok,uncurry,hr,p,q]
    · intro k hk
      by_cases e : k = j.val
      · subst k; exact ⟨_,w.1,bitEq _ _ hj⟩
      rw [w.2 _ _ (by unfold atRow base; split_ifs <;> omega)]
      exact prev k (by omega)
    intro c a h
    rw [w.2 _ _ (by unfold Outside at h; unfold atRow; split_ifs at * <;> omega),frame c a h]
  intro v
  simp only [write_value_aux_24_loop0_loop0.body,ended,uncurry,bind_ok,id]

def SectionData (sel : U32) (a : Grid) :=
  read a 0 913 = some sel ∧ ∀ i < 24, Route a (913+4*i)

def Written (sel : U32) (a : Grid) (xs : Values) (n : Nat) :=
  SectionData sel a ∧
    ∀ i < 3, if i < n then ∀ x, xs.val[i]? = some x → Contents a i x
    else read a 10 (base i+1) = some 0#u32 ∧ read a 10 ((if i < 2 then 1020+2*i else 1016)) = some 0#u32

theorem values {sel : U32} (t : CTrace) (xs : Values) (ht : Tracked sel t) (h : Clean xs.val) :
    ∃ u, write_value_aux_24_loop0 ⟨0#usize,3#usize⟩ t xs = .ok u ∧
      Good u ∧ Written sel u.state xs 3 := by
  unfold write_value_aux_24_loop0
  refine Decoding.count 3#usize (fun n u => Good u ∧ Written sel u.state xs n) id _ t
    ⟨ht.1,⟨ht.2.first,ht.2.route⟩,?_⟩ ?_ ?_
  · intro i hi
    rw [ite_eq_right (by omega)]
    unfold base
    exact ⟨ht.2.pad _ (by omega) (by omega),ht.2.pad _ (by split <;> omega) (by split <;> omega)⟩
  · rintro i hi v ⟨gv,⟨first,path⟩,prev⟩
    change i.val < 3 at hi
    have lt : i.val < xs.val.length := by rw [xs.property]; exact hi
    let x := xs.val[i.val]
    have hx : Array.index_usize xs i = .ok x :=
      Funds5P.InitState.array_index_usize_eq _ _ _ (List.getElem?_eq_getElem lt)
    let b := Usize.wrapping_add 1008#usize (Usize.wrapping_mul 2#usize i)
    have hb : b.val = base i.val := by
      have sz : 1024 < UScalar.size .Usize := UScalar.hSize 1024#usize
      have e : (Usize.wrapping_mul 2#usize i).val = 2*i.val := by
        rw [Usize.wrapping_mul_val_eq,UScalar.ofNatCore_val_eq,Nat.mod_eq_of_lt (by omega)]
      unfold b
      rw [plus (by rw [e,UScalar.ofNatCore_val_eq]; omega),e]; rfl
    obtain ⟨u,hu,gu,d,frame⟩ := digits v x b i.val gv hi hb
    obtain ⟨a,_,p,q,g,w⟩ := save u.state 10#usize b x gu.1 (by decide)
      (by rw [hb]; unfold base; omega) (h x (List.getElem_mem lt))
    rw [hb,UScalar.ofNatCore_val_eq] at w
    have away (c r : Nat) (off : Outside i.val r) :
        read (u.state.set 10#usize (a.set b x)) c r = read v.state c r :=
      (w.2 _ _ (.inr (Ne.symm off.1))).trans (frame _ _ (.inr off))
    refine ⟨{u with state := u.state.set 10#usize (a.set b x)},?_,⟨g,gu.2⟩,⟨(away _ _ (by unfold Outside base; split_ifs <;> omega)).trans first,
      fun j hj => moveRoute (path _ hj) (fun c r lo high => away c r (by unfold Outside base; split_ifs <;> omega))⟩,?_⟩
    · unfold b at hu q ⊢
      simp only [write_value_aux_24_loop0.body,more i 3#usize hi,uncurry,bind_ok,lift,hx,valueBase,hu,p,q]
    intro j hj
    specialize prev j hj
    by_cases e : j = i.val
    · subst j
      rw [ite_eq_right (by omega)] at prev
      rw [ite_eq_left (by omega)]
      intro z ez
      have same : x = z := Option.some.inj ((List.getElem?_eq_getElem lt).symm.trans ez)
      subst z
      refine ⟨?_,w.1,?_,?_⟩
      · intro k hk
        rw [w.2 _ _ (by omega)]
        exact d k hk
      · rw [w.2 _ _ (by omega),frame _ _ (.inl rfl),prev.1]
      rw [w.2 _ _ (by unfold base; split_ifs <;> omega),frame _ _ (.inl rfl),prev.2]
    obtain ⟨a1,a2,a3⟩ := aside hi hj (Ne.symm e)
    by_cases l : j < i.val
    · rw [ite_eq_left l] at prev
      rw [ite_eq_left (by omega)]
      intro z ez
      apply keepContents (prev z ez)
      rintro c r (rfl|rfl|rfl)
      · exact away c _ a1
      · exact away c _ a2
      exact away c _ a3
    rw [ite_eq_right l] at prev
    rw [ite_eq_right (by omega),away _ _ a2,away _ _ a3]
    exact prev
  intro v
  simp only [write_value_aux_24_loop0.body,ended,uncurry,bind_ok,id]

#print axioms values
end V2.ClientProof.Construction.Auxiliary
