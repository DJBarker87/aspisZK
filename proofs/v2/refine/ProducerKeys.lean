import OriginalProducer
namespace V2.Refine
open V2.Sound V2.Sound.RO V2.Sound.RO.Exchange
open V2.Sound.RO.Exchange.Strict V2.Sound.RO.Exchange.Strict.Sequential
open V2.Sound.RO.Exchange.Strict.Run
noncomputable section
open scoped Classical

variable {Q : ℕ} {e : Fin orderF ≃ F} {t : Trace} {l : List (Fin Q)}

theorem octets_size (d : Digest) : (octets d).length = 32 := List.length_ofFn

theorem digest_prefix (d : Digest) (xs : Bytes) : digest (octets d ++ xs) 0 = d := by
  apply octets_injective
  conv => lhs; unfold octets digest
  simp only [Equiv.symm_apply_apply]
  apply List.ext_getElem
  · rw [List.length_ofFn,octets_size]
  intro j hj h
  rw [List.getElem_ofFn]
  change ((octets d ++ xs)[0+j]?.getD 0).toNat.toUInt8 = _
  rw [zero_add,List.getElem?_append_left h,List.getElem?_eq_getElem h]
  simp

theorem digest_drop (x : Bytes) (n : ℕ) : digest x n = digest (x.drop n) 0 := by
  unfold digest
  apply congrArg (finFunctionFinEquiv (m := 256) (n := 32))
  funext j
  apply Fin.ext
  simp only [zero_add,List.getElem?_drop]

theorem no_long {x : Bytes} (size : 36 ≤ x.length) : NoSlot x := by
  intro r n
  have len : 4 ≤ (x.drop 32).length := by rw [List.length_drop]; omega
  generalize x.drop 32 = l at *
  match l with
  | _::_::_::_::_ => simp [position]
  | [] | [_] | [_,_] | [_,_,_] => simp at len

theorem parse_initial (data root : Bytes) (sz : data.length = 2037) (sr : root.length = 32) :
    let x := header ++ data ++ root
    NoSlot x ∧ parse x = .ask .copy 0 x 0 (digest x (header.length + 2037)) := by
  intro x
  have len : x.length = header.length + 2037 + 32 := by simp [x,sz,sr]
  have big : 2069 ≤ x.length := by omega
  have ne : x ≠ branch (digest x 2) (digest x 34) := by
    intro eq
    have l := congrArg List.length eq
    simp only [branch,List.length_append,octets_size,List.length_cons,List.length_nil] at l
    omega
  have start : x.take header.length = header := by
    rw [show x = header ++ (data ++ root) from List.append_assoc _ _ _,List.take_left]
  have nl : ¬leaf x := by unfold leaf; omega
  exact ⟨no_long (by omega),by rw [parse,ite_eq_right ne,ite_eq_right nl,ite_eq_left ⟨len,start⟩]⟩

theorem parse_advance (d : Digest) (tail : Bytes) (le : tail.length ≤ 3) :
    let x := octets d ++ 2::tail
    NoSlot x ∧ parse x = .ask .copy 6 x d 0 := by
  intro x
  have len : x.length = 32 + (tail.length+1) := by rw [List.length_append,octets_size,List.length_cons]
  have ne : x ≠ branch (digest x 2) (digest x 34) := by
    intro eq
    have l := congrArg List.length eq
    simp only [branch,List.length_append,octets_size,List.length_cons,List.length_nil] at l
    omega
  have nl : ¬leaf x := by unfold leaf; omega
  have nf : ¬framed x (Exchange.row x) := by
    rintro ⟨tag,n,_,size,_⟩
    omega
  have drop : x.drop 32 = 2::tail := by
    unfold x
    rw [← octets_size d,List.drop_left]
  have at32 : x[32]? = some 2 := by rw [← List.head?_drop,drop]; rfl
  constructor
  · intro r n
    rw [drop]
    simp [position]
  · rw [parse,ite_eq_right ne,ite_eq_right nl,ite_eq_right (by omega),ite_eq_right (by omega),ite_eq_right nf,
      ite_eq_left ⟨by omega,by omega,Or.inr at32⟩]
    simp only [x,digest_prefix]

theorem parse_reseed (d : Digest) :
    let x := reseed ++ octets d
    NoSlot x ∧ parse x = .ask .copy 5 x d 0 := by
  intro x
  have size : reseed.length = 34 := by decide
  have len : x.length = 66 := by rw [List.length_append,size,octets_size]
  have ne : x ≠ branch (digest x 2) (digest x 34) := by
    intro eq
    have bad := congrArg List.head? eq
    exact (by decide : (some (0x55 : UInt8)) ≠ some 0x52) bad
  have nl : ¬leaf x := by unfold leaf; omega
  have start : x.take 34 = reseed := by unfold x; rw [← size,List.take_left]
  have read : digest x 34 = d := by
    rw [digest_drop,show x.drop 34 = octets d by unfold x; rw [← size,List.drop_left]]
    simpa only [List.append_nil] using digest_prefix d []
  exact ⟨no_long (by omega),by rw [parse,ite_eq_right ne,ite_eq_right nl,ite_eq_right (by omega),
    ite_eq_left ⟨len,start⟩,read]⟩

#print axioms octets_size
#print axioms digest_prefix
#print axioms digest_drop
#print axioms no_long
#print axioms parse_initial
#print axioms parse_advance
#print axioms parse_reseed
end
end V2.Refine
