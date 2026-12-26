import P6.Poseidon
import P6.Layout

noncomputable section
namespace V2.ZK.Concrete
open Sound Sound.IOP Payment
open scoped Classical V2.Sound.Concrete

def early (i : ℕ) := if i ≥ 13 then 27 else if 2 ≤ i ∧ i < 6 then 0 else 3
def middle (i : ℕ) := if i%4 = 1 then 16 else if i%4 = 2 then 7 else 27
def last (i : ℕ) :=
  if i = 11 ∨ i = 13 then 27 else
  if i = 15 then 0 else if i = 6 then 8 else if i = 7 then 11 else
  if i = 9 then 14 else if i = 10 then 15 else 16

def width (b i : ℕ) :=
  if b < 57 then early i else if b < 63 then middle i else last i

abbrev Free := Σ r : Fin 64 × Fin 16, Fin (width r.1 r.2)

theorem total (b : Fin 64) :
    ∑ i : Fin 16, width b i = if b.val < 57 then 108 else if b.val < 63 then 308 else 246 := by
  have sums (g : ℕ → ℕ) :
      (∑ i : Fin 16, g i) = (List.ofFn fun i : Fin 16 => g i).sum := by
    rw [List.sum_ofFn]
  rw [sums]
  unfold width
  split_ifs <;> decide

theorem sizeFree : Fintype.card Free = 8250 := by
  rw [Fintype.card_sigma,Fintype.sum_prod_type]
  simp only [Fintype.card_fin,total]
  rw [← List.sum_ofFn]
  decide

def source : Free ≃ Fin 8250 := Fintype.equivFinOfCardEq sizeFree

theorem widthCap (b i : ℕ) : width b i ≤ 27 := by
  unfold width early middle last
  split_ifs <;> omega

def col (x : Free) : Fin 27 :=
  ⟨27 - width x.1.1 x.1.2 + x.2.val, by
    have := widthCap x.1.1 x.1.2
    have := x.2.isLt
    omega⟩
def coeff (x : Free) := swapDigits (finProdFinEquiv x.1)

theorem independent : Function.Injective (fun x : Free => (col x,coeff x)) := by
  rintro ⟨r,i⟩ ⟨s,j⟩ eq
  have h : r = s := finProdFinEquiv.injective
    (involution.injective (congrArg Prod.snd eq))
  subst s
  have hc : 27 - width r.1 r.2 + i.val = 27 - width r.1 r.2 + j.val :=
    congrArg (fun x => x.1.val) eq
  have ij : i = j := Fin.ext (by omega)
  cases ij
  rfl

theorem includes (j : Fin 1024) (h : common j) :
    width (row j / 16) (row j % 16) = 27 := by
  have bound : row j < 1024 := (swapDigits j).isLt
  have ne : j.val ≠ 1023 := by simpa only [common,Bool.and_eq_true,bne_iff_ne] using
    (Bool.and_eq_true_iff.mp h).1
  have endNe : row j ≠ 1023 := fun eq =>
    ne (congrArg Fin.val (involution.injective (show swapDigits j = swapDigits 1023 from
      Fin.ext eq)))
  simp only [common,Bool.and_eq_true] at h
  unfold width
  split_ifs with a b
  · rw [if_pos a] at h
    exact if_pos (by simpa using h.2)
  · rw [if_neg a,if_pos b] at h
    unfold middle
    simp at h
    split_ifs <;> omega
  · rw [if_neg a,if_neg b] at h
    unfold last
    simp at h
    exact if_pos (by omega)

#print axioms total
#print axioms sizeFree
#print axioms widthCap
#print axioms independent
#print axioms includes
end V2.ZK.Concrete
