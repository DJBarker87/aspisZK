import SingleVerdict
import PairVerdict
namespace V2.Refine
open Aeneas Aeneas.Std AspisV2 V2.Sound
noncomputable section
open V2.Sound.RO V2.Sound.RO.Exchange V2.Sound.RO.Exchange.Strict.Sequential
open AspisV2.aspis_r1_cost_probe.f5w24_one_tx AspisV2.aspis_r1_cost_probe.f5w24_verify
open AspisV2.aspis_r1_cost_probe.f5w24_format

open V2.Sound.RO.Exchange.Strict.Run

def positions (xs : List Cell) := (xs.map fun z => z.key.val).toFinset
def absent (s : Finset ℕ) := s.image sibling \ s
def gaps (xs : List Cell) := (absent (positions xs)).sort (· ≤ ·)

theorem member_key (i : ℕ) (xs : List Cell) :
    i ∈ positions xs ↔ ∃ x ∈ xs, x.key.val = i := by simp [positions]

theorem sib_half (i : ℕ) : sibling i / 2 = i / 2 := by
  unfold sibling
  split <;> omega

theorem sib_sib (i : ℕ) : sibling (sibling i) = i := by
  unfold sibling
  split_ifs <;> omega

theorem absent_iff (i : ℕ) (s : Finset ℕ) : i ∈ absent s ↔ sibling i ∈ s ∧ i ∉ s := by
  rw [absent,Finset.mem_sdiff,Finset.mem_image]
  exact and_congr_left' ⟨by rintro ⟨j,h,rfl⟩; rwa [sib_sib],fun h => ⟨_,h,sib_sib i⟩⟩

theorem positions_cons (x : Cell) (xs : List Cell) :
    positions (x::xs) = insert x.key.val (positions xs) := by simp [positions]

def Later (i : ℕ) (xs : List Cell) := ∀ z ∈ xs, i/2 < z.key.val/2

theorem later_key {i : ℕ} {xs : List Cell} (lt : Later i xs) {j : ℕ} (h : j ∈ positions xs) :
    i/2 < j/2 := by
  obtain ⟨x,hx,rfl⟩ := (member_key _ _).mp h
  exact lt x hx

theorem later_gap {i : ℕ} {xs : List Cell} (lt : Later i xs) {j : ℕ} (h : j ∈ gaps xs) :
    i/2 < j/2 := by
  have mem : j ∈ absent (positions xs) := by simpa [gaps] using h
  simpa [sib_half] using later_key lt ((absent_iff _ _).mp mem).1

theorem gaps_one (x : Cell) (xs : List Cell) (lt : Later x.key.val xs) :
    gaps (x::xs) = sibling x.key.val :: gaps xs := by
  have e : absent (positions (x::xs)) = insert (sibling x.key.val) (absent (positions xs)) := by
    ext i
    rw [positions_cons,absent_iff,Finset.mem_insert,Finset.mem_insert,Finset.mem_insert,absent_iff]
    have swap : sibling i = x.key.val ↔ i = sibling x.key.val := by
      exact ⟨fun h => by rw [← h,sib_sib],fun h => by rw [h,sib_sib]⟩
    have a := sib_half i
    have b := sib_half x.key.val
    have c := @later_key _ _ lt i
    have d := @later_key _ _ lt (sibling i)
    have ne : sibling i ≠ i := by unfold sibling; split <;> omega
    by_cases h : i = x.key.val
    · have l : sibling i ≠ x.key.val := h ▸ ne
      have m : sibling i ∉ positions xs := fun g => by have := d g; omega
      simp [h] at l m
      simp [h,m,Ne.symm l]
    by_cases k : i = sibling x.key.val
    · have m : i ∉ positions xs := fun g => by have := c g; omega
      rw [swap]
      simp only [m,h,not_false_eq_true,or_false,and_true]
    simp [h,k,swap]
  have more (j) (h : j ∈ absent (positions xs)) : sibling x.key.val < j := by
    have a := later_gap lt (j := j) (by simpa [gaps] using h)
    have b := sib_half x.key.val
    omega
  unfold gaps
  rw [e,Finset.sort_insert _ (fun j h => (more j h).le) (fun h => (more _ h).false)]

theorem gaps_two (x y : Cell) (xs : List Cell) (lt : Later x.key.val xs)
    (pair : y.key.val = sibling x.key.val) : gaps (x::y::xs) = gaps xs := by
  suffices absent (positions (x::y::xs)) = absent (positions xs) by rw [gaps,this,gaps]
  ext i
  rw [positions_cons,positions_cons,absent_iff,absent_iff,pair]
  simp only [Finset.mem_insert]
  have b := sib_half x.key.val
  have a := sib_half i
  have c := @later_key _ _ lt i
  have d := @later_key _ _ lt (sibling i)
  have e := sib_sib i
  have f := sib_sib x.key.val
  by_cases h : i = x.key.val
  · have m : sibling i ∉ positions xs := fun g => by have := d g; omega
    simp [h] at m
    simp [h,m]
  by_cases k : i = sibling x.key.val
  · have m : sibling i ∉ positions xs := fun g => by have := d g; omega
    simp [k] at m
    simp [k,m]
  have l : sibling i ≠ x.key.val := fun g => k (by rw [←g,e])
  have r : sibling i ≠ sibling x.key.val := fun g => h (by rw [←e,g,f])
  simp [h,k,l,r]

#print axioms member_key
#print axioms sib_half
#print axioms sib_sib
#print axioms absent_iff
#print axioms positions_cons
#print axioms later_key
#print axioms later_gap
#print axioms gaps_one
#print axioms gaps_two
end
end V2.Refine
