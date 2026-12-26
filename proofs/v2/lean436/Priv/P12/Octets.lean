import Priv.P12.ProofSize

noncomputable section
namespace V2.ZK.Campaign.Seeded.Online.Wire
open Sound Sound.RO Sound.RO.Exchange Sound.RO.Exchange.Strict.Sequential
open scoped Classical V2.Sound.Concrete
set_option autoImplicit false
set_option maxRecDepth 2048

def encoded (n : ℕ) (f : ℕ → M) :=
  List.ofFn fun k : Fin n => octet (f (k.val/4)) k.val

theorem offsetByte (n : ℕ) (f : ℕ → M) (i k : ℕ) (hk : k < 4) (hi : 4*i+k < n) :
    ((encoded n f)[4*i+k]?.getD 0).toNat = ((f i).val / 256^k)%256 := by
  unfold encoded
  rw [List.getElem?_eq_getElem (by simp [hi]),List.getElem_ofFn,Option.getD_some]
  simp only [octet,show (4*i+k)/4 = i by omega,show (4*i+k)%4 = k by omega]
  simp

theorem decoded (n : ℕ) (f : ℕ → M) (i : ℕ) (hi : i < n/4) :
    Payload.word (encoded n f) (4*i) = (f i).val := by
  have lt : (f i).val < 2147483647 := (f i).val_lt
  have z := offsetByte n f i 0 (by decide) (by omega)
  rw [Nat.add_zero] at z
  rw [Payload.word,z,offsetByte _ _ _ 1 (by decide) (by omega),
    offsetByte _ _ _ 2 (by decide) (by omega),offsetByte _ _ _ 3 (by decide) (by omega)]
  norm_num
  omega

theorem encodedOK (n : ℕ) (f : ℕ → M) : wordsOK (encoded n f) n :=
  ⟨List.length_ofFn,fun i hi => (decoded n f i hi).trans_lt (f i).val_lt⟩

theorem joinOK (a b : Bytes) (h : wordsOK a 512) (g : wordsOK b 160) :
    wordsOK (a++b) 672 := by
  have ha := h.1
  refine ⟨by rw [List.length_append,ha,g.1],?_⟩
  intro i hi
  by_cases lt : i < 128
  · have e (k) (hk : k < 4) : (a++b)[4*i+k]? = a[4*i+k]? :=
      List.getElem?_append_left (by omega)
    have z := e 0 (by decide)
    rw [Nat.add_zero] at z
    rw [Payload.word,z,e 1 (by decide),e 2 (by decide),e 3 (by decide)]
    exact h.2 i lt
  · have e (k) : (a++b)[4*i+k]? = b[4*(i-128)+k]? := by
      rw [List.getElem?_append_right (by omega),show 4*i+k-a.length = 4*(i-128)+k by omega]
    have z := e 0
    simp only [Nat.add_zero] at z
    rw [Payload.word,z,e,e,e]
    exact g.2 _ (by omega)

theorem chop (a b c : Bytes) (n m : ℕ) (u : a.length = n) (v : b.length = m) :
    slice (a++b++c) n m = b := by
  rw [slice,← u,← v,List.append_assoc,List.drop_left,List.take_left]

theorem nth {n : ℕ} (f : Fin n → Bytes) (d : ℕ) (h : ∀ i, (f i).length = d) (j : Fin n) :
    ∃ a b, (List.ofFn f).flatten = a ++ f j ++ b ∧ a.length = d*j.val := by
  induction n with
  | zero => exact Fin.elim0 j
  | succ n ih =>
    rw [List.ofFn_succ,List.flatten_cons]
    cases j using Fin.cases with
    | zero => exact ⟨[],_,rfl,by simp⟩
    | succ j =>
      obtain ⟨a,b,e,l⟩ := ih (fun i => f i.succ) (fun i => h _) j
      refine ⟨f 0 ++ a,b,?_,?_⟩
      · rw [e]; simp [List.append_assoc]
      · rw [List.length_append,h,l,Fin.val_succ,Nat.mul_succ,add_comm]

#print axioms decoded
#print axioms joinOK
#print axioms nth
end V2.ZK.Campaign.Seeded.Online.Wire
