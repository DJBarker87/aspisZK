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

/-- Frozen V2-PIN-3 withdrawal (`5406a314...`, `ASPIS5FG`) SHA-256 outputs at row-34
query-scan blocks 0, 1, 2, little endian. -/
def blocks (i : Fin 8) : Option Digest :=
  match i.val with
  | 0 => some 43942945748658321316458416229342889458469902618964956516879333046438668016552
  | 1 => some 7897943178132658272081352552910647651514238670307732609197537458724358246716
  | 2 => some 68287552264322267607750335645989228591051088647991667347201940426759885585601
  | _ => none

def raw (i : Fin 8) : Option (Fin 8 → Fin (2^32)) :=
  match i.val with
  | 0 => some ![2237668264,1276167282,3648173959,3213267405,3273593562,2514758399,2158097385,1629934446]
  | 1 => some ![962777404,3439447125,3159101412,157089392,966395527,2563418083,605994829,292950994]
  | 2 => some ![1403288769,1467716219,3936827011,2941187312,1235860278,1384071466,3187419973,2532926088]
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
  [7080,1098866,1226631,430541,2036442,273151,127977,447342,184636,117845,
   790500,1900144,1705607,698339,2015053,1446866,294081,1806971,472707,980208,637750]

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

namespace Transfer

/-- Frozen V2-PIN-3 transfer (`aae7ac78...`, `ASPIS5FG`) SHA-256 outputs at row-34
query-scan blocks 0, 1, 2, little endian. -/
def blocks (i : Fin 8) : Option Digest :=
  match i.val with
  | 0 => some 24038160919011645351327073215719983829583386026925886378534058488007784941078
  | 1 => some 54571773335935500995866245918784552275293313573103775881950709207900375432601
  | 2 => some 69174435608260921391563184725216458939086296329862490523574453982557220624391
  | _ => none

def raw (i : Fin 8) : Option (Fin 8 → Fin (2^32)) :=
  match i.val with
  | 0 => some ![1618757142,2913254078,1546135145,44332520,3782652099,1421483902,1374904619,891624943]
  | 1 => some ![1048526233,3032746677,492421965,2150619987,1002175702,1759028923,497004181,2024179573]
  | 2 => some ![3195262983,2493593905,2867240643,1668393477,662614863,2065019200,1223738695,2565822420]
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
  [1852950,309950,534121,292328,1487043,1711998,1270059,335343,2047385,264885,
   1688397,1039187,1834198,1615547,2076309,427893,1300487,80177,433859,1157637,2011983]

def indices := residues.map line.symm

theorem transfer_scan : scanOrderProbe blocks = some indices := by
  have sz : indices.length = 21 := by rw [indices,List.length_map]; rfl
  have nd : residues.Nodup := by decide
  apply scan_distinct_prefix _ [] indices sz (by omega) (nd.map line.symm.injective)
  have read : ∀ i : Fin 21, Partial.unpack blocks ⟨i.val,by omega⟩ = some (indices[i.val]'(by omega)) := by
    intro i
    rw [unpack_blocks]
    fin_cases i <;> rfl
  intro i
  exact read ⟨i.val,by omega⟩

theorem transfer_sample :
    Partial.scan 64 (Partial.unpack blocks) ∅ = some indices.toFinset ∧
    indices.toFinset.card = 21 := by
  have info := scanList_nodup_toFinset 64 (Partial.unpack blocks) [] indices
    List.nodup_nil transfer_scan
  exact ⟨info.2,by rw [List.toFinset_card_of_nodup info.1,indices,List.length_map]; rfl⟩

#print axioms transfer_scan
#print axioms transfer_sample
end Transfer
end
end V2.Refine.Rev
