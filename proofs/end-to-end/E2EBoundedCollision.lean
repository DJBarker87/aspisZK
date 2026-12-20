import E2EWitnessHardnessN1

/-! Collision search over a finite query transcript. The two projections use
separate domains, so equal digests in different domains never count. -/
set_option autoImplicit false
namespace AspisE2E.Bounded
open WitnessHardnessN1 (Key)
open UtxoConservation (epsP2Coll)

variable {α Ω : Type} [DecidableEq α]

def receipts (f : α → Key) (xs : List α) := xs.map fun x => (x, f x)

def search (f : α → Key) (xs : List α) : Option (α × α) :=
  let log := receipts f xs
  ((log.product log).find? fun p => decide (p.1.1 ≠ p.2.1 ∧ p.1.2 = p.2.2)).map
    fun p => (p.1.1, p.2.1)

theorem sound {f : α → Key} {xs : List α} {a b : α}
    (h : search f xs = some (a,b)) : a ∈ xs ∧ b ∈ xs ∧ a ≠ b ∧ f a = f b := by
  obtain ⟨⟨x,y⟩, hit, eq⟩ := Option.map_eq_some_iff.mp h
  obtain ⟨hx,hy⟩ := List.mem_product.mp (List.mem_of_find?_eq_some hit)
  obtain ⟨u, hu, rfl⟩ := List.mem_map.mp hx
  obtain ⟨v, hv, rfl⟩ := List.mem_map.mp hy
  cases eq
  have hh := List.find?_some hit
  exact ⟨hu,hv, of_decide_eq_true hh⟩

theorem complete {f : α → Key} {xs : List α} {a b : α}
    (ha : a ∈ xs) (hb : b ∈ xs) (ne : a ≠ b) (eq : f a = f b) :
    (search f xs).isSome := by
  rw [search, Option.isSome_map, List.find?_isSome]
  refine ⟨((a,f a),(b,f b)), List.mem_product.mpr ⟨?_,?_⟩, ?_⟩
  · exact List.mem_map.mpr ⟨a, ha, rfl⟩
  · exact List.mem_map.mpr ⟨b, hb, rfl⟩
  · exact decide_eq_true (show a ≠ b ∧ f a = f b from ⟨ne,eq⟩)

structure Queries (α : Type) where
  owners : List Key
  inputs : List α

def found (f : α → Key) (q : Queries α) : Prop :=
  (search R0P.ownerKey q.owners).isSome ∨ (search f q.inputs).isSome

/-- One permutation per owner, two per nullifier and three per note.
The caller specifies the latter domain's cost. -/
def charge (width : Nat) (q : Queries α) := q.owners.length + width * q.inputs.length

/-- Per-strategy collision assumption following E2EUtxoConservation §8
(9 December CR3) and E2EWitnessHardnessN1 (10 December N1).
The strategy supplies the inputs. The fixed challenger evaluates and searches
only logs within the remaining allowance. The external charge includes
preprocessing and generating the inputs. Its adequacy is a separate obligation. -/
def wins (f : α → Key) (width allowance : Nat) (q : Queries α) : Prop :=
  charge width q ≤ allowance ∧ found f q

def CollisionBound (prob : (Ω → Prop) → ℚ) (f : α → Key)
    (width external allowance : Nat) (strategy : Ω → Queries α) : Prop :=
  prob (fun ω => wins f width allowance (strategy ω)) ≤ epsP2Coll (external + allowance)

theorem empty (f : α → Key) (w n : Nat) : ¬ wins f w n ⟨[], []⟩ := by
  rintro ⟨_,h|h⟩ <;> cases h

#print axioms complete
#print axioms sound
#print axioms empty
end AspisE2E.Bounded
