import AspisHonestOracleRows

/-! Eight chosen blocks, whose u32 words enumerate 4*i. Only symbolic byte
arithmetic is used; the scanner is treated in a separate shape lemma. -/
set_option autoImplicit false
namespace AspisRefine.HonestQueryWords
open AspisV8R19.SourceDuplexStep AspisV8R19.DuplexFrames AspisV8R19.SamplerWords

def block (b : Fin 8) : State := fun j =>
  if j.val % 4 = 0 then ⟨4*(8*b.val+j.val/4), by have := b.isLt; have := j.isLt; omega⟩ else 0

theorem word_read (b j : Fin 8) : word (block b) j = 4*(8*b.val+j.val) := by
  have h0 : (4*j.val)%4 = 0 := by omega
  have h1 : (4*j.val+1)%4 ≠ 0 := by omega
  have h2 : (4*j.val+2)%4 ≠ 0 := by omega
  have h3 : (4*j.val+3)%4 ≠ 0 := by omega
  have hd : (4*j.val)/4 = j.val := by omega
  simp only [word, block, h0, h1, h2, h3, ite_true, ite_false, hd]
  simp

theorem words_read (b : Fin 8) :
    words 18 (block b) = ((List.range 8).map (fun j => 8*b.val+j)).map (4*·) := by
  unfold words
  have h (j : Fin 8) : masked 18 (word (block b) j) = 4*(8*b.val+j.val) := by
    rw [word_read, masked_eq_mod]
    apply Nat.mod_eq_of_lt
    have := b.isLt
    have := j.isLt
    change 4*(8*b.val+j.val) < 262144
    omega
  simp_rw [h]
  have hr : List.range 8 = List.ofFn (fun j : Fin 8 => j.val) := by
    symm
    exact List.ofFn_getElem (xs := List.range 8)
  rw [hr]
  simp only [List.map_ofFn, Function.comp_def]

#print axioms word_read
#print axioms words_read
end AspisRefine.HonestQueryWords
