import Priv.P9.Slots

noncomputable section
namespace V2.ZK.Hybrid.Lazy.Forest.Derivation.Extended.Schedule
open Sound.RO Sound.RO.Exchange Observer Honest
open scoped Classical V2.Sound.Concrete
set_option autoImplicit false
set_option synthInstance.maxSize 4096

abbrev Unused := Fin 64 → Fin 2048
abbrev Spare := rest selected → Digest
abbrev Rest := (Fin 8 → Unused) × Spare

def arrange : (Trial.Triple × (Trial.ScanWords × Unused) × Draws 22) ≃ Trial.Pool × Unused where
  toFun x := (((x.1,x.2.1.1),x.2.2),x.2.1.2)
  invFun x := (x.1.1.1,(x.1.1.2,x.2),x.1.2)
  left_inv _ := rfl
  right_inv _ := rfl

def parts : (Challenge → Digest) ≃ Trial.Pool × Unused :=
  (Equiv.sumArrowEquivProdArrow _ _ _).trans <|
    (Equiv.prodCongr (Equiv.curry _ _ _) ((Equiv.sumArrowEquivProdArrow _ _ _).trans
      (Equiv.prodCongr scanWords.symm (Equiv.refl _)))).trans arrange

def rowSplit : (Row → Digest) ≃ Sample × Unused :=
  (Equiv.sumArrowEquivProdArrow _ _ _).trans <|
    (Equiv.prodCongr (Equiv.refl _) ((Equiv.sumArrowEquivProdArrow _ _ _).trans
      ((Equiv.prodCongr (Equiv.refl _) parts).trans (Equiv.prodAssoc _ _ _).symm))).trans
        (Equiv.prodAssoc _ _ _).symm

def extract : (Chosen → Digest) ≃ Bundle × (Fin 8 → Unused) :=
  (Equiv.curry _ _ _).trans ((Equiv.piCongrRight fun _ => rowSplit).trans
    (Equiv.arrowProdEquivProdArrow _ _ _))

def byQuery : AllWords ≃ Bundle × Rest :=
  (partition selected selectedInj).trans
    ((Equiv.prodCongr extract (Equiv.refl _)).trans (Equiv.prodAssoc _ _ _))

theorem cancel {A B C D : Type} [Fintype A] [Fintype B] [Fintype C] [Fintype D]
    [Nonempty A] (h : Fintype.card (A × B) = Fintype.card ((A × C) × D)) :
    Fintype.card B = Fintype.card (C × D) := by
  rw [Fintype.card_prod,Fintype.card_prod,Fintype.card_prod,mul_assoc] at h
  rw [Fintype.card_prod]
  exact Nat.eq_of_mul_eq_mul_left Fintype.card_pos h

theorem surplus :
    Fintype.card Rest = Fintype.card (High × Labels remainingSlots radix) :=
  cancel (A := Bundle) ((Fintype.card_congr byQuery).symm.trans allocation)

/-- Only the coordinates discarded by the observation need a
cardinality equivalence. All the observed words have fixed addresses. -/
def alloc : AllWords ≃ Draw × Labels remainingSlots radix :=
  byQuery.trans ((Equiv.prodCongr (Equiv.refl _) (Fintype.equivOfCardEq surplus)).trans
    (Equiv.prodAssoc _ _ _).symm)

theorem rows (x : AllWords) (i : Fin 8) (j : Fin 10) :
    ((alloc x).1.1 i).1 j = x (prior (old (order (i,j)))) := rfl

theorem blocks (x : AllWords) (i : Fin 8) (j : Expanders) :
    ((alloc x).1.1 i).2.1 j = x (blockAt (i,j)) := rfl

def pool (x : AllWords) (i : Fin 8) := ((alloc x).1.1 i).2.2

theorem coordinates (x : AllWords) (i : Fin 8) (j : Fin 3) (k : Fin 16) (l : Fin 22) :
    (pool x i).1.1 j k = x (hashAt (i,number (.inl (j,k)))) ∧
    (pool x i).2 l = x (hashAt (i,ordinary l)) := ⟨rfl,rfl⟩

theorem queries (x : AllWords) (i : Fin 8) :
    (pool x i).1.2 = (scanWords.symm fun j => x (hashAt (i,number (.inr (.inl j))))).1 := rfl

#print axioms surplus
#print axioms alloc
#print axioms rows
#print axioms blocks
#print axioms coordinates
#print axioms queries
end V2.ZK.Hybrid.Lazy.Forest.Derivation.Extended.Schedule
