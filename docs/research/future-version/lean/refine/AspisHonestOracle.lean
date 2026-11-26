import AspisAcceptedQueryRow31
import FS2.DuplexDecode

/-! One total byte oracle, fixed before any committed words are chosen.
Absorb answers encode the label. The query row uses a separate eight-state
chain. All other pair answers are zero. Merkle answers are computed by this
same function; none are prescribed independently of their addresses. -/
set_option autoImplicit false
noncomputable section
namespace AspisRefine.HonestOracle
open AspisV8R19.SourceDuplexStep AspisV8R19.DuplexFrames
open AspisV8R19.MemoizedProgramLaw
open FS FS2 FS2.Duplex AspisR1
attribute [local instance] Classical.propDecidable

def code (b : Fin 256) : State := fun j => if j.val = 0 then b else 0

def absorbed (label : Fin 256) : State := code (if label = 191 then 240 else label)

def oracle (blocks : Fin 8 → State) (a : Bytes) : State :=
  if a.length = 66 ∧ a.getD 0 0 = 18 ∧ a.getD 33 0 = 255 then
    fun j => a.getD (1+j.val) 0 + a.getD (34+j.val) 0
  else if a.length = 33 then
    if h : 240 ≤ (a.getD 0 0).val ∧ (a.getD 0 0).val < 248 then
      if a.getD 32 0 = 1 then blocks ⟨(a.getD 0 0).val-240, by omega⟩
      else if a.getD 32 0 = 2 then code ⟨(a.getD 0 0).val+1, by omega⟩ else 0
    else 0
  else if a.getD 32 1 = 0 then absorbed (a.getD 33 0) else 0

theorem code_injective : Function.Injective code := by
  intro a b h
  have := congrFun h 0
  simpa only [code, Fin.val_zero, ite_true] using this

theorem pair_first (b tag : Fin 256) : (bytes (code b) ++ [tag]).getD 0 0 = b := by
  rw [List.getD_eq_getElem?_getD, List.getElem?_append_left (by rw [bytes_length]; omega)]
  simp only [bytes, List.getElem?_ofFn, dif_pos (by omega : 0 < 32)]
  rfl

theorem pair_tag (st : State) (tag default : Fin 256) :
    (bytes st ++ [tag]).getD 32 default = tag := by
  rw [List.getD_eq_getElem?_getD, List.getElem?_append_right (by rw [bytes_length]), bytes_length]
  rfl

theorem absorb_answer (blocks : Fin 8 → State) (st : State) (label : Fin 256) (payload : Bytes)
    (hlabel : label ≠ 255) :
    oracle blocks (absorb (bytes st) label payload) = absorbed label := by
  have len : (absorb (bytes st) label payload).length ≠ 33 := by
    simp only [absorb, List.length_append, List.length_cons, List.length_nil, bytes_length]
    omega
  have nonnode : ¬ ((absorb (bytes st) label payload).length = 66 ∧
      (absorb (bytes st) label payload).getD 0 0 = 18 ∧
      (absorb (bytes st) label payload).getD 33 0 = 255) := by
    intro h
    exact hlabel (by simpa only [absorb, absorb_getD33] using h.2.2)
  rw [oracle, if_neg nonnode, if_neg len]
  change (if (bytes st ++ [0,label] ++ payload).getD 32 1 = 0 then
    absorbed ((bytes st ++ [0,label] ++ payload).getD 33 0) else 0) = _
  rw [absorb_getD32, if_pos rfl, absorb_getD33]

theorem ordinary_pair (blocks : Fin 8 → State) (b : Fin 256) (hb : b.val < 240) (tag : Fin 256) :
    oracle blocks (bytes (code b) ++ [tag]) = 0 := by
  simp only [oracle, List.length_append, bytes_length, List.length_singleton,
    Nat.reduceAdd, show ¬ (33 = 66) by omega, false_and, ite_false, ite_true, pair_first]
  rw [dif_neg (by omega : ¬ (240 ≤ b.val ∧ b.val < 248))]

theorem query_squeeze (blocks : Fin 8 → State) (j : Fin 8) :
    oracle blocks (squeeze (bytes (code ⟨240+j.val, by omega⟩))) = blocks j := by
  have hj := j.isLt
  simp only [squeeze, oracle, List.length_append, bytes_length, List.length_singleton,
    Nat.reduceAdd, show ¬ (33 = 66) by omega, false_and, ite_false, ite_true, pair_first]
  rw [dif_pos (by omega : 240 ≤ 240+j.val ∧ 240+j.val < 248)]
  simp only [pair_tag, ite_true]
  apply congrArg blocks
  apply Fin.ext
  simp only [Fin.val_mk]
  omega

theorem query_advance (blocks : Fin 8 → State) (j : Fin 8) :
    oracle blocks (advance (bytes (code ⟨240+j.val, by omega⟩))) = code ⟨241+j.val, by omega⟩ := by
  have hj := j.isLt
  simp only [advance, oracle, List.length_append, bytes_length, List.length_singleton,
    Nat.reduceAdd, show ¬ (33 = 66) by omega, false_and, ite_false, ite_true, pair_first]
  rw [dif_pos (by omega : 240 ≤ 240+j.val ∧ 240+j.val < 248)]
  simp only [pair_tag]
  simp only [show (2 : Fin 256) ≠ 1 by decide, ite_false, ite_true]
  apply congrArg code
  apply Fin.ext
  simp only [Fin.val_mk]
  omega

/-- Consistency includes all repeated transcript and Merkle addresses. It
follows from a single explicit total function, without an injectivity premise. -/
theorem repeated_answer (blocks : Fin 8 → State) (a b : Bytes) (h : a = b) :
    oracle blocks a = oracle blocks b := congrArg (oracle blocks) h

#print axioms code_injective
#print axioms pair_first
#print axioms pair_tag
#print axioms absorb_answer
#print axioms ordinary_pair
#print axioms query_squeeze
#print axioms query_advance
#print axioms repeated_answer
end AspisRefine.HonestOracle
