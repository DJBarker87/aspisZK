import Priv.P7.Oracle

noncomputable section
namespace V2.ZK.Hybrid.Lazy.Forest
open PMF Sound.RO Sound.RO.Exchange
open scoped Classical

structure Inputs where
  binding : Fin 8 → Digest
  nonce : Fin 8 → Digest
  secret : Fin 8 → Digest
  statement : Digest
  fingerprints : Fin 16 → UInt8

def domain := "aspis:state-only:private-leaf-salt:v1".toUTF8.data.toList
def leafDomain := "UNPROVED:V2:F5W24:LEAF-SALTS".toUTF8.data.toList

variable (a : Inputs)

def context (i : Fin 8) :=
  [1] ++ octets a.statement ++ (octets (a.nonce i) ++ List.ofFn a.fingerprints)

def master (i : Fin 8) : Bytes :=
  (domain ++ octets (a.binding i)) ++ octets (a.nonce i) ++
    ([0x7d] ++ le32 0 ++ octets (a.secret i))

def seed (d : Digest) (i : Tree) : Bytes :=
  leafDomain ++ octets d ++ context a i.1 ++ [tag i]

theorem nonceMaster (i : Fin 8) :
    digest (master a i) (domain.length+32) = a.nonce i := by
  have len : (domain ++ octets (a.binding i)).length = domain.length+32 := by simp [octets]
  rw [← len]; exact recover _ _ _

theorem nonceTree (d : Digest) (i : Tree) :
    digest (seed a d i) (leafDomain.length+65) = a.nonce i.1 := by
  let pre := leafDomain ++ octets d ++ ([1] ++ octets a.statement)
  have len : pre.length = leafDomain.length+65 := by simp [pre,octets]
  rw [← len]
  convert recover pre (List.ofFn a.fingerprints ++ [tag i]) (a.nonce i.1) using 2
  simp only [seed,context,pre,List.append_assoc]

theorem tagDistinct (i j : Tree) (same : i.1 = j.1) (tags : tag i = tag j) : i = j := by
  apply Prod.ext same
  obtain ⟨_,i⟩ := i
  obtain ⟨_,j⟩ := j
  fin_cases i <;> fin_cases j <;> first | rfl | exact (absurd tags (by simp [tag]))

def keys : (Fin 8 ⊕ (Tree × Digest)) → Bytes :=
  Sum.elim (master a) (fun p => seed a p.2 p.1)

abbrev Domain := ↥(Set.range (keys a))

def firstKey (i : Fin 8) : Domain a := ⟨master a i,.intro (.inl i) rfl⟩
def secondKey (x : Fin 8 → Digest) (j : Tree) : Domain a :=
  ⟨seed a (x j.1) j,.intro (.inr (j,x j.1)) rfl⟩

theorem different (x : Fin 8 → Digest) (j : Tree) :
    secondKey a x j ∉ Set.range (firstKey a) := by
  rintro ⟨i,eq⟩
  have h : (master a i).head? = (seed a (x j.1) j).head? :=
    congrArg List.head? (congrArg Subtype.val eq)
  change (some (97 : UInt8)) = some 85 at h
  contradiction

attribute [local irreducible] seed master domain leafDomain keys

theorem masters (h : Function.Injective a.nonce) : Function.Injective (firstKey a) := by
  intro i j eq
  apply h
  rw [← nonceMaster a i,← nonceMaster a j]
  have ex : master a i = master a j := congrArg Subtype.val eq
  rw [ex]

theorem treeKeys (h : Function.Injective a.nonce) (x : Fin 8 → Digest) :
    Function.Injective (secondKey a x) := by
  intro i j eq
  have e := congrArg (fun d : Domain a => d.val) eq
  change seed a (x i.1) i = seed a (x j.1) j at e
  apply tagDistinct
  · apply h
    rw [← nonceTree a (x i.1) i,e,nonceTree]
  · have g := congrArg List.getLast? e
    unfold seed at g; simpa using g

def ProductLaw {I J K X : Type} [Fintype I] [Fintype J] [Fintype K]
    (f : I → K) (g : (I → Digest) → J → K) (k : (I → Digest) → (J → Digest) → PMF X) :=
    (uniformOfFintype (K → Digest)).bind (fun H => k (H ∘ f) (H ∘ g (H ∘ f))) =
    (uniformOfFintype (I → Digest)).bind (fun x =>
      (uniformOfFintype (J → Digest)).bind (k x))

/-- Conditionally on fixed fixture data with distinct nonces, the eight
tagged secrets and twenty-four tree seeds have the product law. -/
theorem seeds {X : Type} (h : Function.Injective a.nonce)
    (k : (Fin 8 → Digest) → (Tree → Digest) → PMF X) :
    ProductLaw (firstKey a) (secondKey a) k :=
  adaptive (firstKey a) (secondKey a) (masters a h) (treeKeys a h) (different a) k

#print axioms nonceMaster
#print axioms nonceTree
#print axioms tagDistinct
#print axioms different
#print axioms masters
#print axioms treeKeys
#print axioms seeds
end V2.ZK.Hybrid.Lazy.Forest
