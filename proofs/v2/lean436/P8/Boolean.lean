import P8.Opening

noncomputable section
namespace V2.Sound.IOP.Payment
open Finset
open scoped Classical V2.Sound.Concrete

def binary (n r : ℕ) (i : Fin n) := r.testBit (n-1-i.val)

theorem distinctBits {n a b : ℕ} (ha : a < 2^n) (hb : b < 2^n)
    (h : binary n a = binary n b) : a = b := by
  apply Nat.eq_of_testBit_eq
  intro k
  by_cases lt : k < n
  · simpa only [binary,show n-1-(n-1-k) = k by omega] using
      congrFun h ⟨n-1-k,by omega⟩
  · have le := Nat.pow_le_pow_right (by decide : 0 < 2) (show n ≤ k by omega)
    rw [Nat.testBit_lt_two_pow (ha.trans_le le),Nat.testBit_lt_two_pow (hb.trans_le le)]

def bitOrder : Fin 1024 ≃ Bits :=
  Equiv.ofBijective (fun j => binary 10 j.val) (by
    apply (Fintype.bijective_iff_injective_and_card _).mpr
    exact ⟨fun a b h => Fin.ext (distinctBits a.isLt b.isLt h),by simp [Bits]⟩)

def rowOrder : Fin 1024 ≃ Row := number.symm.trans perm
def booleanRows : Bits ≃ Row := bitOrder.symm.trans rowOrder

def cubePt (r : Fin 1024) := bitPoint (bitOrder r)

theorem indicator {n a b : ℕ} (ha : a < 2^n) (hb : b < 2^n) :
    (∏ i : Fin n, if binary n a i then (if binary n b i then 1 else 0 : F)
      else 1-(if binary n b i then 1 else 0)) = if a = b then 1 else 0 := by
  by_cases he : a = b
  · subst b
    rw [if_pos rfl]
    apply prod_eq_one
    intro i _
    cases binary n a i <;> simp
  · rw [if_neg he]
    have ne : ¬∀ i, binary n a i = binary n b i :=
      fun h => he (distinctBits ha hb (funext h))
    push Not at ne
    obtain ⟨j,hj⟩ := ne
    apply prod_eq_zero (mem_univ j)
    cases h : binary n a j <;> cases k : binary n b j <;> simp_all

theorem selBit (r : Fin 1024) (k : ℕ) (hk : k < 1024) :
    selector (cubePt r) k = if k = r.val then 1 else 0 :=
  indicator (n := 10) hk r.isLt

theorem lowBit (r : Fin 1024) (k : ℕ) (hk : k < 16) :
    localSelector (cubePt r) k = if k = r.val%16 then 1 else 0 := by
  refine Eq.trans ?_ (indicator (n := 4) hk (Nat.mod_lt r.val (by decide)))
  apply prod_congr rfl
  intro j _
  change (if k.testBit (3-j.val) then
    (if r.val.testBit (9-(6+j.val)) then 1 else 0 : F) else
    1 - (if r.val.testBit (9-(6+j.val)) then 1 else 0)) = _
  simp only [binary,show 16 = 2^4 from rfl,Nat.testBit_mod_two_pow,
    show 9-(6+j.val) = 3-j.val by omega,show 4-1 = 3 from rfl,
    decide_eq_true (show 3-j.val < 4 by omega),Bool.true_and]

theorem blockBit (r : Fin 1024) :
    block (cubePt r) = if r.val/16 < 57 then 1 else 0 := by
  have eq (k : Fin 57) : blockSelector (cubePt r) k.val = if k.val = r.val/16 then 1 else 0 := by
    rw [← indicator (n := 6) (by omega : k.val < 2^6) (by omega : r.val/16 < 2^6)]
    apply prod_congr rfl
    intro j _
    have h : binary 6 (r.val/16) j = r.val.testBit (9-j.val) := by
      rw [binary,show 16 = 2^4 from rfl,Nat.testBit_div_two_pow,show 6-1-j.val+4 = 9-j.val by omega]
    rw [h]
    rfl
  simp only [block,eq]
  split
  · rename_i h
    rw [sum_eq_single (⟨_,h⟩ : Fin 57)]
    · exact if_pos rfl
    · exact fun k _ hk => if_neg fun e => hk (Fin.ext e)
    · simp
  · rename_i h
    exact sum_eq_zero fun k _ => if_neg (by omega)

theorem poseidonBit (r : Fin 1024) (z y x : State) (g : ℕ) :
    evaluatePoseidon24Quad (localSelector (cubePt r)) (block (cubePt r)) z y x g =
      poseidon r.val z y x g := by
  have h := oneHot (r.val%16) (by omega) (block (cubePt r)) z y x g
  unfold evaluatePoseidon24Quad fullRC quadRC doubleRC at h ⊢
  simp (disch := decide) only [lowBit]
  rw [h,blockBit,poseidon]
  split_ifs <;> simp_all only [one_mul,zero_mul,not_true_eq_false,and_true,and_false]

#print axioms distinctBits
#print axioms selBit
#print axioms lowBit
#print axioms blockBit
#print axioms poseidonBit
end V2.Sound.IOP.Payment
