import AspisRR177Coordinates

set_option autoImplicit false
noncomputable section
namespace AspisRR.Round177
open FS FS2 AspisV8PairedCommitment
open AspisV8R19.DuplexFrames AspisV8R19.SourceDuplexStep
open AspisV8R19.MemoizedProgramLaw AspisV8R19.OracleProgramOps
open AspisV8R19.OracleResampling
attribute [local instance] Classical.propDecidable
attribute [local irreducible] mean

def projectedWindow {M B : Nat} (pick : Fin B → Fin M)
    (values : Fin M → State) (input : Bytes) : Prop :=
  ∃ i, Round56.SuppliedLabel input (values (pick i))

theorem projected_fixed_windows (M B : Nat) (pick : Fin B → Fin M)
    (log : List (Bytes × State)) :
    mean (fun values : Fin M → State =>
      if ∃ input answer, (input,answer) ∈ log ∧ projectedWindow pick values input
        then (1:ℚ) else 0) ≤
      (Round133.W (Round167.inputReads log):ℚ)*B/(2:ℚ)^256 := by
  let reads := Round167.inputReads log
  have same (values : Fin M → State) :
      (∃ input answer, (input,answer) ∈ log ∧ projectedWindow pick values input) ↔
      (∃ i q, q ∈ Round133.queryWindows reads ∧
        bytes (values (pick i)) = Round123.seedSuffix q) := by
    constructor
    · rintro ⟨input,answer,mem,i,hit⟩
      refine ⟨i,bytes (values (pick i)),List.mem_flatMap.mpr
        ⟨(.adversary,input),List.mem_filter.mpr
          ⟨List.mem_map.mpr ⟨(input,answer),mem,rfl⟩,by
            simp [Round133.QueryOrigin,Round80.NonHonest]⟩,
          (Round125.supplied_iff input _).mp hit⟩,?_⟩
      exact (Round176.suffix_bytes _).symm
    · rintro ⟨i,q,mem,eq⟩
      obtain ⟨⟨origin,input⟩,hr,hw⟩ := List.mem_flatMap.mp mem
      obtain ⟨mem,_⟩ := List.mem_filter.mp hr
      obtain ⟨⟨a,v⟩,member,ha⟩ := List.mem_map.mp mem
      have inputEq : a = input := congrArg Prod.snd ha
      subst input
      have suffix : Round123.seedSuffix q = q := by
        simp [Round123.seedSuffix,Round125.window_width a q hw]
      rw [suffix] at eq
      refine ⟨a,v,member,i,(Round125.supplied_iff a _).mpr ?_⟩
      rw [eq]; exact hw
  simp_rw [same]
  exact Round176.projected_guesses M B pick (fun _ => Round133.queryWindows reads)
    (Round133.W reads) (fun _ => le_of_eq (Round133.queryWindows_length reads))

theorem projected_reference_windows {O : Type} (M B W : Nat) (pick : Fin B → Fin M)
    (p : Program Bytes State O) (base : Table Bytes State)
    (windows : ∀ H, Round133.W (Round167.inputReads (eval (complete base H) p).1) ≤ W) :
    mean (fun values : Fin M → State => lazyMean p base (fun r =>
      if ∃ input answer, (input,answer) ∈ r.1 ∧ projectedWindow pick values input
        then (1:ℚ) else 0)) ≤ (W:ℚ)*B/(2:ℚ)^256 := by
  rw [← lazyMean_mean]
  apply Round102.lazyMean_bound
  intro H
  exact (projected_fixed_windows M B pick _).trans (by
    apply div_le_div_of_nonneg_right _ (by positivity)
    apply mul_le_mul_of_nonneg_right _ (by positivity)
    exact_mod_cast windows H)

/-- One vector can supply all three inventories; repeated and overlapping
coordinates are allowed. No independence between the inventories is assumed. -/
def danger {M B S G : Nat} (labels : Fin B → Fin M) (seeds : Fin S → Fin M)
    (guards : Fin G → Fin M) (seedDecode : Fin S → Bytes → Bytes)
    (guardDecode : Fin G → Bytes → Bytes) (values : Fin M → State) (input : Bytes) : Prop :=
  projectedWindow labels values input ∨
    Round176.coordinateHit seeds seedDecode values input ∨
    Round176.coordinateHit guards guardDecode values input

/-- The complete three-term first-bad estimate on the reference product law.
The suffix is arbitrary, including its cached reads and terminal verifier. -/
theorem reference_three_term {O : Type} (M B S G W Q : Nat)
    (labels : Fin B → Fin M) (seeds : Fin S → Fin M) (guards : Fin G → Fin M)
    (seedDecode : Fin S → Bytes → Bytes) (guardDecode : Fin G → Bytes → Bytes)
    (p : Program Bytes State O) (base : Table Bytes State)
    (windows : ∀ H, Round133.W (Round167.inputReads (eval (complete base H) p).1) ≤ W)
    (queries : ∀ H, (eval (complete base H) p).1.length ≤ Q) :
    mean (fun values : Fin M → State => lazyMean p base (fun r =>
      if ∃ input answer, (input,answer) ∈ r.1 ∧
        danger labels seeds guards seedDecode guardDecode values input then (1:ℚ) else 0)) ≤
      (W:ℚ)*B/(2:ℚ)^256 + (Q:ℚ)*S/(2:ℚ)^256 + (Q:ℚ)*G/(2:ℚ)^256 := by
  have union (values : Fin M → State) :
      lazyMean p base (fun r => if ∃ input answer, (input,answer) ∈ r.1 ∧
        danger labels seeds guards seedDecode guardDecode values input then (1:ℚ) else 0) ≤
      lazyMean p base (fun r => if ∃ input answer, (input,answer) ∈ r.1 ∧
        projectedWindow labels values input then (1:ℚ) else 0) +
      lazyMean p base (fun r => if ∃ input answer, (input,answer) ∈ r.1 ∧
        Round176.coordinateHit seeds seedDecode values input then (1:ℚ) else 0) +
      lazyMean p base (fun r => if ∃ input answer, (input,answer) ∈ r.1 ∧
        Round176.coordinateHit guards guardDecode values input then (1:ℚ) else 0) := by
    rw [← lazyMean_add,← lazyMean_add]
    apply Round164.table_score_mono
    intro H
    by_cases hit : ∃ input answer, (input,answer) ∈ (eval (complete base H) p).1 ∧
        danger labels seeds guards seedDecode guardDecode values input
    · rw [if_pos hit]
      obtain ⟨input,answer,mem,hit | hit | hit⟩ := hit
      · have one : ∃ q v, (q,v) ∈ (eval (complete base H) p).1 ∧
            projectedWindow labels values q := ⟨input,answer,mem,hit⟩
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
    (add_le_add (projected_reference_windows M B W labels p base windows)
      (Round176.reference_touch_bound M S Q seeds seedDecode p base queries))
    (Round176.reference_touch_bound M G Q guards guardDecode p base queries))

/-- Honest write-address grammar constructs the full stopped-cache transport.
The Collision exclusion can be kept in good without conditioning. -/
theorem guarded_three_term {O : Type} (M B S G W Q : Nat)
    (labels : Fin B → Fin M) (seeds : Fin S → Fin M) (guards : Fin G → Fin M)
    (seedDecode : Fin S → Bytes → Bytes) (guardDecode : Fin G → Bytes → Bytes)
    (p : Program Bytes State O) (base : Table Bytes State)
    (entries : (Fin M → State) → List (Bytes × State))
    (shape : ∀ values entry, entry ∈ entries values →
      danger labels seeds guards seedDecode guardDecode values entry.1)
    (good : (Fin M → State) → View Bytes State O → Prop)
    (windows : ∀ H, Round133.W (Round167.inputReads (eval (complete base H) p).1) ≤ W)
    (queries : ∀ H, (eval (complete base H) p).1.length ≤ Q) :
    mean (fun values : Fin M → State =>
      lazyMean p (Round167.cacheWrites (entries values) base) (fun r =>
        if good values r ∧ ∃ input answer, (input,answer) ∈ r.1 ∧
          danger labels seeds guards seedDecode guardDecode values input then (1:ℚ) else 0)) ≤
      (W:ℚ)*B/(2:ℚ)^256 + (Q:ℚ)*S/(2:ℚ)^256 + (Q:ℚ)*G/(2:ℚ)^256 := by
  apply le_trans (mean_mono (fun values => ?_))
    (reference_three_term M B S G W Q labels seeds guards seedDecode guardDecode p base windows queries)
  rw [← Round167.cache_first_bad_law _ (entries values) base (shape values) p]
  apply Round164.table_score_mono
  intro H
  by_cases hit : good values (eval (complete (Round167.cacheWrites (entries values) base) H) p) ∧
      ∃ input answer, (input,answer) ∈ (eval (complete (Round167.cacheWrites (entries values) base) H) p).1 ∧
        danger labels seeds guards seedDecode guardDecode values input
  · rw [if_pos hit,if_pos hit.2]
  · rw [if_neg hit]; split <;> norm_num

#print axioms projected_fixed_windows
#print axioms projected_reference_windows
#print axioms reference_three_term
#print axioms guarded_three_term
end AspisRR.Round177
end
