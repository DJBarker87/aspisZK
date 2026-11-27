import AspisRR178FirstReads

set_option autoImplicit false
noncomputable section
namespace AspisRR.Round178
open FS FS2 AspisV8PairedCommitment
open AspisV8R19.DuplexFrames AspisV8R19.SourceDuplexStep
open AspisV8R19.MemoizedProgramLaw AspisV8R19.OracleProgramOps
open AspisV8R19.OracleResampling
attribute [local instance] Classical.propDecidable
attribute [local irreducible] mean

/-- All three inventories share one product vector. Repeats test no new
candidate; Q counts distinct inputs from the original empty table. -/
theorem reference_first_three_term {O : Type} (M B S G W Q : Nat)
    (labels : Fin B → Fin M) (seeds : Fin S → Fin M) (guards : Fin G → Fin M)
    (seedDecode : Fin S → Bytes → Bytes) (guardDecode : Fin G → Bytes → Bytes)
    (p : Program Bytes State O) (base : Table Bytes State)
    (windows : ∀ H, distinctW (eval (complete base H) p).1 ≤ W)
    (queries : ∀ H, firstReads emptyTable (eval (complete base H) p).1 ≤ Q) :
    mean (fun values : Fin M → State => lazyMean p base (fun r =>
      if ∃ input answer, (input,answer) ∈ r.1 ∧
        Round177.danger labels seeds guards seedDecode guardDecode values input then (1:ℚ) else 0)) ≤
      (W:ℚ)*B/(2:ℚ)^256 + (Q:ℚ)*S/(2:ℚ)^256 + (Q:ℚ)*G/(2:ℚ)^256 := by
  have union (values : Fin M → State) :
      lazyMean p base (fun r => if ∃ input answer, (input,answer) ∈ r.1 ∧
        Round177.danger labels seeds guards seedDecode guardDecode values input then (1:ℚ) else 0) ≤
      lazyMean p base (fun r => if ∃ input answer, (input,answer) ∈ r.1 ∧
        Round177.projectedWindow labels values input then (1:ℚ) else 0) +
      lazyMean p base (fun r => if ∃ input answer, (input,answer) ∈ r.1 ∧
        Round176.coordinateHit seeds seedDecode values input then (1:ℚ) else 0) +
      lazyMean p base (fun r => if ∃ input answer, (input,answer) ∈ r.1 ∧
        Round176.coordinateHit guards guardDecode values input then (1:ℚ) else 0) := by
    rw [← lazyMean_add,← lazyMean_add]
    apply Round164.table_score_mono
    intro H
    by_cases hit : ∃ input answer, (input,answer) ∈ (eval (complete base H) p).1 ∧
        Round177.danger labels seeds guards seedDecode guardDecode values input
    · rw [if_pos hit]
      obtain ⟨input,answer,mem,hit | hit | hit⟩ := hit
      · have one : ∃ q v, (q,v) ∈ (eval (complete base H) p).1 ∧
            Round177.projectedWindow labels values q := ⟨input,answer,mem,hit⟩
        simp only [if_pos one]; split <;> split <;> norm_num
      · have one : ∃ q v, (q,v) ∈ (eval (complete base H) p).1 ∧
            Round176.coordinateHit seeds seedDecode values q := ⟨input,answer,mem,hit⟩
        simp only [if_pos one]; split <;> split <;> norm_num
      · have one : ∃ q v, (q,v) ∈ (eval (complete base H) p).1 ∧
            Round176.coordinateHit guards guardDecode values q := ⟨input,answer,mem,hit⟩
        simp only [if_pos one]; split <;> split <;> norm_num
    · rw [if_neg hit]; split <;> split <;> split <;> norm_num
  have integrated := mean_mono union
  simp only [AspisRR.HonestIdeal.mean_add] at integrated
  exact integrated.trans (add_le_add
    (add_le_add (reference_first_windows M B W labels p base windows)
      (reference_first_touch M S Q seeds seedDecode p base queries))
    (reference_first_touch M G Q guards guardDecode p base queries))

/-- Honest write-address grammar constructs the full stopped-cache transport.
The Collision exclusion can be kept in good without conditioning. -/
theorem guarded_first_three_term {O : Type} (M B S G W Q : Nat)
    (labels : Fin B → Fin M) (seeds : Fin S → Fin M) (guards : Fin G → Fin M)
    (seedDecode : Fin S → Bytes → Bytes) (guardDecode : Fin G → Bytes → Bytes)
    (p : Program Bytes State O) (base : Table Bytes State)
    (entries : (Fin M → State) → List (Bytes × State))
    (shape : ∀ values entry, entry ∈ entries values →
      Round177.danger labels seeds guards seedDecode guardDecode values entry.1)
    (good : (Fin M → State) → View Bytes State O → Prop)
    (windows : ∀ H, distinctW (eval (complete base H) p).1 ≤ W)
    (queries : ∀ H, firstReads emptyTable (eval (complete base H) p).1 ≤ Q) :
    mean (fun values : Fin M → State =>
      lazyMean p (Round167.cacheWrites (entries values) base) (fun r =>
        if good values r ∧ ∃ input answer, (input,answer) ∈ r.1 ∧
          Round177.danger labels seeds guards seedDecode guardDecode values input then (1:ℚ) else 0)) ≤
      (W:ℚ)*B/(2:ℚ)^256 + (Q:ℚ)*S/(2:ℚ)^256 + (Q:ℚ)*G/(2:ℚ)^256 := by
  apply le_trans (mean_mono (fun values => ?_))
    (reference_first_three_term M B S G W Q labels seeds guards seedDecode guardDecode p base windows queries)
  rw [← Round167.cache_first_bad_law _ (entries values) base (shape values) p]
  apply Round164.table_score_mono
  intro H
  by_cases hit : good values (eval (complete (Round167.cacheWrites (entries values) base) H) p) ∧
      ∃ input answer, (input,answer) ∈ (eval (complete (Round167.cacheWrites (entries values) base) H) p).1 ∧
        Round177.danger labels seeds guards seedDecode guardDecode values input
  · rw [if_pos hit,if_pos hit.2]
  · rw [if_neg hit]; split <;> norm_num

#print axioms reference_first_three_term
#print axioms guarded_first_three_term
end AspisRR.Round178
end
