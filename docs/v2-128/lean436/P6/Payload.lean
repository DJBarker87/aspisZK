import P5.Wire

open scoped Classical V2.Sound.Concrete
noncomputable section
namespace V2.Sound.RO.Exchange.Payload
open IOP

def basis {K : Type} [Field K] {f : Polynomial K} (h : f ≠ 0) {n : ℕ}
    (d : f.natDegree = n) : AdjoinRoot f ≃ (Fin n → K) :=
  let b := AdjoinRoot.powerBasis h
  b.basis.equivFun.toEquiv.trans (Equiv.arrowCongr
    (finCongr ((AdjoinRoot.powerBasis_dim h).trans d)) (Equiv.refl K))

def quinticBasis : F ≃ (Fin 5 → M) := basis quintic_irreducible.ne_zero degree_f

def limbs : G ≃ (Fin 2 → Fin 5 → M) :=
  (basis field_tower.1.ne_zero (n := 2)
    (by rw [quadratic,Polynomial.natDegree_sub_C,Polynomial.natDegree_X_pow])).trans
    (Equiv.piCongrRight fun _ => quinticBasis)

def word (x : Bytes) (i : ℕ) :=
  (x[i]?.getD 0).toNat + 256*(x[i+1]?.getD 0).toNat +
    65536*(x[i+2]?.getD 0).toNat + 16777216*(x[i+3]?.getD 0).toNat

def offset (i : Tail) (j : Fin 2) (k : Fin 5) := 40*i.val + 20*j.val + 4*k.val

def canonical (x : Bytes) :=
  x.length = 2560 ∧ ∀ i j k, word x (offset i j k) < p

/-- Registration needs a total function even on an unsubmitted prefix. -/
def decode (x : Bytes) (i : Tail) : G :=
  limbs.symm fun j k => (word x (offset i j k) : M)

def parseFinal (x : Bytes) := if canonical x then some (decode x) else none

theorem lastByte (i : Tail) (j : Fin 2) (k : Fin 5) : offset i j k + 3 < 2560 := by
  unfold offset; omega

theorem wordSpec (x : Bytes) (h : canonical x) (i : Tail) (j : Fin 2) (k : Fin 5) :
    (limbs (decode x i) j k).val = word x (offset i j k) := by
  rw [decode,Equiv.apply_symm_apply,ZMod.val_natCast,Nat.mod_eq_of_lt (h.2 i j k)]

theorem exactPayload (x : Bytes) (y : Tail → G) :
    parseFinal x = some y ↔ x.length = 2560 ∧
      ∀ i j k, word x (offset i j k) = (limbs (y i) j k).val := by
  constructor
  · unfold parseFinal
    split
    · rename_i h
      intro eq
      cases Option.some.inj eq
      exact ⟨h.1,fun i j k => (wordSpec x h i j k).symm⟩
    · simp
  · rintro ⟨len,h⟩
    have ok : canonical x := ⟨len,fun i j k => by rw [h]; exact ZMod.val_lt _⟩
    rw [parseFinal,if_pos ok]
    apply congrArg some
    funext i
    apply limbs.injective
    funext j k
    apply ZMod.val_injective
    rw [wordSpec x ok,h]

theorem coeffs {x : Bytes} {y : Tail → G} (h : parseFinal x = some y) :
    decode x = y := by
  unfold parseFinal at h
  split at h
  · exact Option.some.inj h
  · contradiction

#print axioms lastByte
#print axioms wordSpec
#print axioms exactPayload
#print axioms coeffs
end V2.Sound.RO.Exchange.Payload
