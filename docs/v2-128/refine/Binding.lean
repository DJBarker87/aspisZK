import BufferReady
import ThreeTrees
namespace V2.Refine
open Aeneas Aeneas.Std AspisV2 V2.Sound
open AspisV2.aspis_core.field.quintic AspisV2.aspis_core.field.decic
noncomputable section
open AspisV2.aspis_r1_cost_probe.f5w24_one_tx AspisV2.aspis_r1_cost_probe.f5w24_format
open V2.Sound.RO V2.Sound.RO.Exchange V2.Sound.RO.Exchange.Strict.Sequential
open V2.Sound.RO.Exchange.Strict.Run

theorem bind_prefix {d : Bool} {H : Bytes → Block} {b : Slice U8} {keys : RowKeys}
    {p : Rows} {xs : List Cell} (pre : LeafPrefix d H b keys p 21 xs)
    (u : Locations) (atKey : ∀ j, (rowIndex (at21 keys j)).val = u j)
    (small : ∀ j, u j < 2^21) :
    Bounded xs ∧ BoundLeaves H xs false u (leafA d b ∘ p) ∧
      (d → BoundLeaves H xs true u (leafB b ∘ p)) := by
  have origin (x : Cell) (mem : x ∈ xs) : ∃ j, x.key.val = u j := by
    obtain ⟨j,_,eq⟩ := pre.used x mem
    exact ⟨j,by rw [eq,atKey]⟩
  have each (j : Fin 21) : ∃ x ∈ xs, x.key.val = u j ∧ matchesLeaf d H b (p j) x := by
    obtain ⟨x,mem,eq,hit⟩ := pre.covers j j.isLt
    exact ⟨x,mem,by rw [eq,atKey],hit⟩
  have pos : positions xs = active u 0 := by
    ext i
    rw [member_key,active,Finset.mem_image]
    simp only [Finset.mem_univ,true_and,pow_zero,Nat.div_one]
    constructor
    · rintro ⟨x,hx,rfl⟩
      obtain ⟨j,e⟩ := origin x hx
      exact ⟨j,e.symm⟩
    · rintro ⟨j,rfl⟩
      obtain ⟨x,hx,e,_⟩ := each j
      exact ⟨x,hx,e⟩
  refine ⟨?_,⟨pos,?_⟩,fun hd => ⟨pos,?_⟩⟩
  · intro x hx
    obtain ⟨j,eq⟩ := origin x hx
    rw [eq]
    exact small j
  · intro j
    obtain ⟨x,hx,e,hit⟩ := each j
    exact ⟨x,hx,e,hit.1⟩
  · intro j
    obtain ⟨x,hx,e,hit⟩ := each j
    exact ⟨x,hx,e,hit.2 hd⟩

#print axioms bind_prefix
end
end V2.Refine
