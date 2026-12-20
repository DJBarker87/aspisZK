import rev.QueryOrderModel

namespace V2.Refine.Rev
open V2.Sound V2.Sound.IOP V2.Sound.RO V2.Sound.RO.Exchange
open V2.Sound.RO.Exchange.Strict.Sequential
noncomputable section
set_option autoImplicit false

/-- A prefix of distinct words suffices. No reduction of the remaining
scan or of a recurrence over a concrete history is needed. -/
theorem scan_distinct_prefix {A : Type} [DecidableEq A] {n : ℕ}
    (stream : Fin n → Option A) (acc xs : List A)
    (size : (acc ++ xs).length = 21) (space : xs.length ≤ n)
    (fresh : (acc ++ xs).Nodup)
    (reads : ∀ i : Fin xs.length, stream ⟨i.val,lt_of_lt_of_le i.isLt space⟩ = some xs[i.val]) :
    scanList n stream acc = some (acc ++ xs) := by
  induction xs generalizing n acc with
  | nil =>
    rw [List.append_nil] at size ⊢
    cases n with
    | zero => rfl
    | succ n => rw [scanList,ite_eq_left size]
  | cons a xs ih =>
    cases n with
    | zero => simp at space
    | succ n =>
      have small : acc.length ≠ 21 := by
        rw [List.length_append,List.length_cons] at size
        omega
      have new : a ∉ acc := by
        intro ha
        exact (List.nodup_append.mp fresh).2.2 a ha a (by simp) rfl
      have first : stream 0 = some a := reads ⟨0,Nat.zero_lt_succ _⟩
      rw [scanList,ite_eq_right small,first]
      simp only [ite_eq_right new]
      have eq : acc ++ a :: xs = (acc ++ [a]) ++ xs := by simp
      rw [eq] at size fresh ⊢
      apply ih (Fin.tail stream) _ size (by simpa using space) fresh
      intro i
      exact reads i.succ

namespace Withdrawal

/-- SHA-256 results at request indices 160, 162 and 164, little endian. -/
def blocks (i : Fin 8) : Option Digest :=
  match i.val with
  | 0 => some 28240446627481716702867604902873590952236787905497371345530086302468487423242
  | 1 => some 261530966428576479901053034301001602161949873175644190953977296425937206933
  | 2 => some 108599341751419649477395757713591568169975743171890960157705018537829087700693
  | _ => none

def raw (i : Fin 8) : Option (Fin 8 → Fin (2^32)) :=
  match i.val with
  | 0 => some ![3608585482,2222019957,1215059968,2017665297,3548280000,4232471810,1237596095,1047496383]
  | 1 => some ![507707029,4083588851,1074644701,171388750,3274461240,597966950,2975214100,9700722]
  | 2 => some ![1077012181,3314298865,2155632853,246410192,4170818290,3310411198,3649478596,4028173463]
  | _ => none

theorem raw_blocks (i : Fin 8) :
    blocks i = (raw i).map (finFunctionFinEquiv (m := 2^32) (n := 8)) := by
  fin_cases i <;> rfl

theorem unpack_blocks (i : Fin 64) :
    Partial.unpack blocks i =
      let p := (finProdFinEquiv (m := 8) (n := 8)).symm i
      (raw p.1).map fun w => (word.symm (w p.2)).1 := by
  simp only [Partial.unpack,raw_blocks,Option.map_map,Function.comp_def,Equiv.symm_apply_apply]

def residues : List (Fin (2^21)) :=
  [1484042,1135989,808960,205073,1995968,419074,276415,1017535,196245,433907,
   902877,1519438,806968,278630,1452564,1312114,1173205,798705,1857749,1043408,1680114]

def indices := residues.map line.symm

theorem withdrawal_scan : scanOrderProbe blocks = some indices := by
  have sz : indices.length = 21 := by rw [indices,List.length_map]; rfl
  have nd : residues.Nodup := by decide
  apply scan_distinct_prefix _ [] indices sz (by omega) (nd.map line.symm.injective)
  have read : ∀ i : Fin 21, Partial.unpack blocks ⟨i.val,by omega⟩ = some (indices[i.val]'(by omega)) := by
    intro i
    rw [unpack_blocks]
    fin_cases i <;> rfl
  intro i
  exact read ⟨i.val,by omega⟩

theorem withdrawal_sample :
    Partial.scan 64 (Partial.unpack blocks) ∅ = some indices.toFinset ∧
    indices.toFinset.card = 21 := by
  have info := scanList_nodup_toFinset 64 (Partial.unpack blocks) [] indices
    List.nodup_nil withdrawal_scan
  exact ⟨info.2,by rw [List.toFinset_card_of_nodup info.1,indices,List.length_map]; rfl⟩

#print axioms withdrawal_scan
#print axioms withdrawal_sample
end Withdrawal
end
end V2.Refine.Rev
