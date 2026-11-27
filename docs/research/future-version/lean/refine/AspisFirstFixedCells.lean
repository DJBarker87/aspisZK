import R1FixedWidthDecoder

set_option autoImplicit false
namespace AspisRefine
open AspisR1

/-- Construct a fixed-width decoder result from its exact length and cells.
The induction keeps bytes and decoded values symbolic. -/
theorem fixed_decode_of_cells {B A : Type} (d : List B → Option A) (k n : Nat)
    (bytes : List B) (f : Fin n → A) (hlen : bytes.length = k*n)
    (cells : ∀ j : Fin n, d ((bytes.drop (j.val*k)).take k) = some (f j)) :
    FixedWidthDecoder.decode d k n bytes = some f := by
  induction n generalizing bytes with
  | zero =>
    have hf : f = Fin.elim0 := by funext j; exact Fin.elim0 j
    simp [FixedWidthDecoder.decode,hlen,hf]
  | succ n ih =>
    have head := cells ⟨0,Nat.zero_lt_succ n⟩
    simp only [Nat.zero_mul,List.drop_zero] at head
    have tail := ih (bytes.drop k) (fun j => f j.succ)
      (by simp only [List.length_drop,hlen,Nat.mul_succ]; omega)
      (by
        intro j
        simpa only [List.drop_drop,Fin.val_succ,Nat.add_mul,Nat.one_mul,
          Nat.add_comm k] using cells j.succ)
    simp only [FixedWidthDecoder.decode,head,Option.bind_some,tail]
    change some (Fin.cons (f 0) (fun j => f j.succ)) = some f
    congr 1
    funext j
    exact Fin.cases rfl (fun _ => rfl) j

/-- Successful decoding identifies each symbolic input cell. -/
theorem fixed_decode_cell {B A : Type} (d : List B → Option A) (k n : Nat)
    (bytes : List B) (f : Fin n → A)
    (h : FixedWidthDecoder.decode d k n bytes = some f) (j : Fin n) :
    d ((bytes.drop (j.val*k)).take k) = some (f j) := by
  induction n generalizing bytes with
  | zero => exact Fin.elim0 j
  | succ n ih =>
    change (d (bytes.take k)).bind _ = some f at h
    obtain ⟨a,ha,h⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨tail,ht,he⟩ := Option.bind_eq_some_iff.mp h
    have eq : Fin.cons a tail = f := Option.some.inj he
    subst f
    refine Fin.cases ?_ (fun t => ?_) j
    · simpa only [Fin.val_zero,Nat.zero_mul,List.drop_zero,Fin.cons_zero] using ha
    · simpa only [Fin.val_succ,Nat.add_mul,Nat.one_mul,List.drop_drop,
        Nat.add_comm k,Fin.cons_succ] using ih (bytes.drop k) tail ht t

#print axioms fixed_decode_of_cells
#print axioms fixed_decode_cell
end AspisRefine
