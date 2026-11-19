import AspisRR167Suffix
import AspisRR123SeedGuessBound

set_option autoImplicit false
noncomputable section
namespace AspisRR.Round167
open FS FS2 AspisV8PairedCommitment
open AspisV8R19.DuplexFrames AspisV8R19.SourceDuplexStep
open AspisV8R19.MemoizedProgramLaw AspisV8R19.OracleProgramOps
open AspisV8R19.OracleResampling
attribute [local instance] Classical.propDecidable
attribute [local irreducible] mean

variable {O : Type}

def labelInput {B : Nat} (labels : Fin B → State) (input : Bytes) : Prop :=
  ∃ i, Round56.SuppliedLabel input (labels i)

def secretInput {N : Nat} (secret : Fin N → State) (decode : Bytes → Bytes)
    (input : Bytes) : Prop :=
  ∃ i, bytes (secret i) = Round123.seedSuffix (decode input)

def boundaryDanger {B N : Nat} (labels : Fin B → State) (secret : Fin N → State)
    (decode : Bytes → Bytes) (input : Bytes) : Prop :=
  labelInput labels input ∨ secretInput secret decode input

/-- All inputs are counted, so this auxiliary bound covers verifier queries
and cached reads as well as adversary queries. -/
def inputReads (log : List (Bytes × State)) : List (VisitTrace.Origin × Bytes) :=
  log.map (fun av => (.adversary,av.1))

theorem fixed_input_windows (B : Nat) (log : List (Bytes × State)) :
    mean (fun labels : Fin B → State =>
      if ∃ input answer, (input,answer) ∈ log ∧ labelInput labels input then (1:ℚ) else 0) ≤
      (Round133.W (inputReads log) : ℚ) * B / (2:ℚ)^256 := by
  have equivalent (labels : Fin B → State) :
      (∃ input answer, (input,answer) ∈ log ∧ labelInput labels input) ↔
      (∃ i input origin, (origin,input) ∈ inputReads log ∧
        Round133.QueryOrigin origin ∧ Round56.SuppliedLabel input (labels i)) := by
    constructor
    · rintro ⟨input,answer,mem,i,hit⟩
      exact ⟨i,input,.adversary,List.mem_map.mpr ⟨(input,answer),mem,rfl⟩,
        Or.inl (Or.inl rfl),hit⟩
    · rintro ⟨i,input,origin,mem,_,hit⟩
      obtain ⟨⟨a,v⟩,ha,eq⟩ := List.mem_map.mp mem
      have same : a = input := congrArg Prod.snd eq
      subst input
      exact ⟨a,v,ha,i,hit⟩
  simp_rw [equivalent]
  exact Round133.fixed_windows B (inputReads log)

theorem reference_window_bound (B W : Nat) (p : Program Bytes State O)
    (base : Table Bytes State)
    (budget : ∀ H, Round133.W (inputReads (eval (complete base H) p).1) ≤ W) :
    mean (fun labels : Fin B → State => lazyMean p base (fun r =>
      if ∃ input answer, (input,answer) ∈ r.1 ∧ labelInput labels input then (1:ℚ) else 0)) ≤
      (W:ℚ) * B / (2:ℚ)^256 := by
  rw [← lazyMean_mean]
  apply Round102.lazyMean_bound
  intro H
  exact (fixed_input_windows B _).trans (by
    apply div_le_div_of_nonneg_right _ (by positivity)
    apply mul_le_mul_of_nonneg_right _ (by positivity)
    exact_mod_cast budget H)

/-- One decoder candidate per issued input, unioned over N independent
uniform secrets. No posterior entropy claim is used. -/
theorem reference_secret_bound (N Q : Nat) (decode : Bytes → Bytes)
    (p : Program Bytes State O) (base : Table Bytes State)
    (budget : ∀ H, (eval (complete base H) p).1.length ≤ Q) :
    mean (fun secret : Fin N → State => lazyMean p base (fun r =>
      if ∃ input answer, (input,answer) ∈ r.1 ∧ secretInput secret decode input
        then (1:ℚ) else 0)) ≤ (Q:ℚ) * N / (2:ℚ)^256 := by
  rw [← lazyMean_mean]
  apply Round102.lazyMean_bound
  intro H
  let log := (eval (complete base H) p).1
  have equivalent (secret : Fin N → State) :
      (∃ input answer, (input,answer) ∈ log ∧ secretInput secret decode input) ↔
      (∃ i q, q ∈ log.map (fun av => decode av.1) ∧
        bytes (secret i) = Round123.seedSuffix q) := by
    constructor
    · rintro ⟨input,answer,mem,i,hit⟩
      exact ⟨i,decode input,List.mem_map.mpr ⟨(input,answer),mem,rfl⟩,hit⟩
    · rintro ⟨i,q,mem,hit⟩
      obtain ⟨⟨input,answer⟩,ha,rfl⟩ := List.mem_map.mp mem
      exact ⟨input,answer,ha,i,hit⟩
  change mean (fun secret : Fin N → State =>
    if ∃ input answer, (input,answer) ∈ log ∧ secretInput secret decode input
      then (1:ℚ) else 0) ≤ _
  simp_rw [equivalent]
  apply le_trans (Round123.campaign_seed_guess (a := N) (log.map (fun av => decode av.1)))
  rw [List.length_map]
  apply div_le_div_of_nonneg_right _ (by positivity)
  apply mul_le_mul_of_nonneg_right _ (by positivity)
  exact_mod_cast budget H

/-- Direct corrected first-bad bound for a structural honest boundary.
The public continuation p and base cache are fixed after the opened labels
and public randomness are fixed. Hidden answers appear only in the finite
honest cache writes certified below. The suffix remains arbitrary. -/
theorem boundary_first_bad_bound (B N W Q : Nat) (decode : Bytes → Bytes)
    (p : Program Bytes State O) (base : Table Bytes State)
    (entries : (Fin B → State) → (Fin N → State) → List (Bytes × State))
    (shape : ∀ labels secret entry, entry ∈ entries labels secret →
      boundaryDanger labels secret decode entry.1)
    (windows : ∀ H, Round133.W (inputReads (eval (complete base H) p).1) ≤ W)
    (queries : ∀ H, (eval (complete base H) p).1.length ≤ Q) :
    mean (fun labels => mean (fun secret =>
      lazyMean p (cacheWrites (entries labels secret) base) (fun r =>
        if ∃ input answer, (input,answer) ∈ r.1 ∧ boundaryDanger labels secret decode input
          then (1:ℚ) else 0))) ≤
      (W:ℚ)*B/(2:ℚ)^256 + (Q:ℚ)*N/(2:ℚ)^256 := by
  have union (labels : Fin B → State) (secret : Fin N → State) :
      lazyMean p (cacheWrites (entries labels secret) base) (fun r =>
        if ∃ input answer, (input,answer) ∈ r.1 ∧ boundaryDanger labels secret decode input
          then (1:ℚ) else 0) ≤
      lazyMean p base (fun r =>
        if ∃ input answer, (input,answer) ∈ r.1 ∧ labelInput labels input then (1:ℚ) else 0) +
      lazyMean p base (fun r =>
        if ∃ input answer, (input,answer) ∈ r.1 ∧ secretInput secret decode input
          then (1:ℚ) else 0) := by
    rw [cache_first_bad_law _ _ _ (shape labels secret) p,← lazyMean_add]
    apply Round164.table_score_mono
    intro H
    by_cases hit : ∃ input answer, (input,answer) ∈ (eval (complete base H) p).1 ∧
        boundaryDanger labels secret decode input
    · obtain ⟨input,answer,mem,hit⟩ := hit
      have all : ∃ i a, (i,a) ∈ (eval (complete base H) p).1 ∧
          boundaryDanger labels secret decode i := ⟨input,answer,mem,hit⟩
      rw [if_pos all]
      rcases hit with label | secretHit
      · rw [if_pos ⟨input,answer,mem,label⟩]; split <;> norm_num
      · have hs : ∃ i a, (i,a) ∈ (eval (complete base H) p).1 ∧
            secretInput secret decode i := ⟨input,answer,mem,secretHit⟩
        simp only [if_pos hs]; split <;> norm_num
    · rw [if_neg hit]; split <;> split <;> norm_num
  have averaged := mean_mono (fun labels => mean_mono (union labels))
  simp only [AspisRR.HonestIdeal.mean_add,mean_const] at averaged
  exact averaged.trans (add_le_add (reference_window_bound B W p base windows)
    (reference_secret_bound N Q decode p base queries))

#print axioms fixed_input_windows
#print axioms reference_window_bound
#print axioms reference_secret_bound
#print axioms boundary_first_bad_bound
end AspisRR.Round167
end
