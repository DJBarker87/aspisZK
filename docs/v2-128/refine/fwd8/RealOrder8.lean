import fwd8.Compose8

/-!
# The scan order of the pinned V2-PIN-5 withdrawal proof (`fwd8.RealOrder8`)

Records the 21 distinct query indices of the pinned V2-PIN-5 withdrawal proof
`b3replay/chain-fixtures/step3_withdrawal_C1_to_C2.proof.bin` (SHA-256 prefix `ae8c6915`,
`ASPIS5F5`, 65,372 bytes) in the order in which the verifier draws them.  The second index
(`980561`) exceeds the third (`913697`).

I prove the following facts.

1. `collectOrdered_prefix`: if the first `k` draws of a sequence are distinct and fill the
   remaining `21 - acc.length` places, `collectOrdered` returns them in draw order.
2. `scanTupleOf_of_prefix`: if the first 21 draws of a 64-draw sequence are distinct,
   `scanTupleOf` returns exactly those draws in draw order.
3. `realOrd_injective`, `realOrd_not_sorted`: the recorded order, read as a tuple of `Line₁`
   through the index equivalence `line`, is injective and not increasing.
4. `scanTupleOf_real`: every 64-draw sequence whose first 21 draws are the recorded indices has
   scan tuple `realOrd`.
The specialisation to the proof bytes is in Withdrawal8.
-/

open Finset
open scoped Classical V2.Sound.Concrete
noncomputable section
set_option autoImplicit false
set_option maxRecDepth 4096

namespace V2.Refine.Fwd8

open Aeneas Aeneas.Std AspisV2
open AspisV2.aspis_r1_cost_probe aspis_core.field.quintic aspis_core.field.decic
open f5w24_one_tx f5w24_verify f5w24_format aspis_statement.pool_v1.f5w24_types
open V2.Sound V2.Sound.IOP V2.Sound.RO V2.Sound.RO.Exchange
open V2.Sound.RO.Exchange.Strict V2.Sound.RO.Exchange.Strict.Sequential
open V2.Sound.RO.Exchange.Strict.Run
open V2.Sound.Geom V2.Sound.GeomDec
open V2.Refine V2.Refine.OnlineProof

theorem collectOrdered_prefix {I : Type} (k : ℕ) : ∀ (N : ℕ) (x : Fin N → I) (acc : List I)
    (hk : k ≤ N), acc.length + k = 21 →
    (acc ++ List.ofFn (fun i : Fin k => x ⟨i.val, by omega⟩)).Nodup →
    collectOrdered N x acc = acc ++ List.ofFn (fun i : Fin k => x ⟨i.val, by omega⟩) := by
  induction k with
  | zero =>
    intro N x acc _ hlen _
    cases N with
    | zero => simp [collectOrdered]
    | succ N => simp [collectOrdered, show acc.length = 21 by omega]
  | succ k ih =>
    intro N x acc hk hlen hnd
    cases N with
    | zero => omega
    | succ N =>
      have hne : acc.length ≠ 21 := by omega
      have hsplit : List.ofFn (fun i : Fin (k + 1) => x ⟨i.val, by omega⟩) =
          x 0 :: List.ofFn (fun i : Fin k => Fin.tail x ⟨i.val, by omega⟩) := by
        rw [List.ofFn_succ]
        rfl
      rw [hsplit] at hnd ⊢
      have hnot : x 0 ∉ acc := by
        intro hm
        have := List.nodup_append.mp hnd
        exact this.2.2 _ hm _ List.mem_cons_self rfl
      have hnd' : (acc ++ [x 0] ++ List.ofFn (fun i : Fin k => Fin.tail x ⟨i.val, by omega⟩)).Nodup := by
        simpa [List.append_assoc] using hnd
      have step := ih N (Fin.tail x) (acc ++ [x 0]) (by omega) (by simp; omega) hnd'
      simp only [collectOrdered, hne, ↓reduceIte, hnot]
      rw [step]
      simp [List.append_assoc]

theorem scanTupleOf_of_prefix (y : Fin 64 → Line₁)
    (hinj : Function.Injective fun i : Fin 21 => y ⟨i.val, by omega⟩) :
    scanTupleOf y = fun i => y ⟨i.val, by omega⟩ := by
  have hnd : ([] ++ List.ofFn (fun i : Fin 21 => y ⟨i.val, by omega⟩)).Nodup := by
    simpa using List.nodup_ofFn.mpr hinj
  have hcol := collectOrdered_prefix 21 64 y [] (by omega) rfl hnd
  funext i
  unfold scanTupleOf
  rw [hcol, List.nil_append, List.getElem?_eq_getElem (by rw [List.length_ofFn]; exact i.isLt),
    List.getElem_ofFn]
  rfl

/-- The 21 scan-order query indices of the frozen V2-PIN-5 withdrawal
(`step3_withdrawal_C1_to_C2.proof.bin`, `ae8c6915...`, `ASPIS5F5`). -/
def realList : List ℕ :=
  [929484, 980561, 913697, 457702, 1631423, 1819055, 1651109, 1483997,
   279186, 659419, 510946, 2013683, 2027475, 1788604, 6701, 718288,
   36430, 1668242, 2050896, 830430, 672686]

theorem realList_length : realList.length = 21 := rfl

theorem realList_nodup : realList.Nodup := by
  unfold realList
  simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or, List.nodup_nil,
    and_true]
  norm_num

/-- Index `i` of the referee's list as a `Fin (2^21)`. -/
def realIndex (i : Fin 21) : Fin (2 ^ 21) :=
  ⟨realList[i.val]'(by rw [realList_length]; exact i.isLt) % 2 ^ 21, Nat.mod_lt _ (by norm_num)⟩

/-- The referee's order as a tuple of query lines. -/
def realOrd (i : Fin 21) : Line₁ := V2.Sound.RO.Exchange.line.symm (realIndex i)

theorem realIndex_val_lt (i : Fin 21) :
    realList[i.val]'(by rw [realList_length]; exact i.isLt) < 2 ^ 21 := by
  fin_cases i <;> simp [realList]

theorem realIndex_injective : Function.Injective realIndex := by
  intro i j h
  have hv := congrArg Fin.val h
  simp only [realIndex, Nat.mod_eq_of_lt (realIndex_val_lt i),
    Nat.mod_eq_of_lt (realIndex_val_lt j)] at hv
  exact Fin.ext ((List.Nodup.getElem_inj_iff realList_nodup).mp hv)

theorem realOrd_injective : Function.Injective realOrd :=
  V2.Sound.RO.Exchange.line.symm.injective.comp realIndex_injective

/-- The V2-PIN-5 withdrawal scan order is not increasing in the line index: draw 1
(`980561`) precedes draw 2 (`913697`). -/
theorem realOrd_not_sorted :
    ¬ StrictMono fun i : Fin 21 => (V2.Sound.RO.Exchange.line (realOrd i)).val := by
  intro hmono
  have h := hmono (show (1 : Fin 21) < 2 by decide)
  simp only [realOrd, Equiv.apply_symm_apply, realIndex] at h
  norm_num [realList] at h

theorem scanTupleOf_real (y : Fin 64 → Line₁)
    (hfirst : ∀ i : Fin 21, y ⟨i.val, by omega⟩ = realOrd i) :
    scanTupleOf y = realOrd := by
  have hinj : Function.Injective fun i : Fin 21 => y ⟨i.val, by omega⟩ := by
    intro i j hij
    simp only [hfirst] at hij
    exact realOrd_injective hij
  rw [scanTupleOf_of_prefix y hinj]
  funext i
  exact hfirst i

#print axioms collectOrdered_prefix
#print axioms scanTupleOf_of_prefix
#print axioms realOrd_injective
#print axioms realOrd_not_sorted
#print axioms scanTupleOf_real

end V2.Refine.Fwd8
