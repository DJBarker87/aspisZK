import AspisRR177Kernel

set_option autoImplicit false
noncomputable section
namespace AspisRR.Round183
open FS FS2 AspisV8PairedCommitment
open AspisV8R19.DuplexFrames AspisV8R19.SourceDuplexStep
open AspisV8R19.MemoizedProgramLaw AspisV8R19.OracleProgramOps
open AspisV8R19.OracleResampling
attribute [local instance] Classical.propDecidable
attribute [local irreducible] mean

/-- A coordinate map of a finite private carrier whose marginal law, on the
carrier points satisfying `good`, is dominated by the uniform law on `State`.
This is a statement about one coordinate only; nothing is assumed about the
joint law of different coordinates, and `good` is carried as an unnormalized
indicator. -/
def SubUniform {X : Type} [Fintype X] (good : X → Prop) (ρ : X → State) : Prop :=
  ∀ f : State → ℚ, (∀ s, 0 ≤ f s) → mean (fun x => if good x then f (ρ x) else 0) ≤ mean f

theorem sub_uniform_guess {X : Type} [Fintype X] [Nonempty X] (good : X → Prop) (ρ : X → State)
    (marginal : SubUniform good ρ) (qs : List Bytes) :
    mean (fun x => if good x ∧ ∃ q ∈ qs, bytes (ρ x) = Round123.seedSuffix q then (1:ℚ) else 0) ≤
      (qs.length:ℚ)/(2:ℚ)^256 := by
  have step := marginal (fun s => if ∃ q ∈ qs, bytes s = Round123.seedSuffix q then (1:ℚ) else 0)
    (fun s => by split <;> norm_num)
  have same : (fun x => if good x ∧ ∃ q ∈ qs, bytes (ρ x) = Round123.seedSuffix q then (1:ℚ) else 0) =
      (fun x => if good x then (if ∃ q ∈ qs, bytes (ρ x) = Round123.seedSuffix q then (1:ℚ) else 0)
        else 0) := by
    funext x
    by_cases g : good x <;> by_cases h : ∃ q ∈ qs, bytes (ρ x) = Round123.seedSuffix q <;> simp [g,h]
  rw [same]
  exact step.trans (Round123.list_seed_guess qs)

/-- The union estimate over `n` coordinates, each with one decoded candidate
per query. Coordinates may repeat or overlap; only marginals are used. -/
theorem abstract_guesses {X : Type} [Fintype X] [Nonempty X] (good : X → Prop) {n : Nat}
    (ρ : Fin n → X → State) (marginal : ∀ i, SubUniform good (ρ i))
    (queries : Fin n → List Bytes) (Q : Nat) (cap : ∀ i, (queries i).length ≤ Q) :
    mean (fun x => if good x ∧ ∃ i q, q ∈ queries i ∧ bytes (ρ i x) = Round123.seedSuffix q
      then (1:ℚ) else 0) ≤ (Q:ℚ)*n/(2:ℚ)^256 := by
  have union := Round123.finite_union (fun (x : X) (i : Fin n) =>
    good x ∧ ∃ q ∈ queries i, bytes (ρ i x) = Round123.seedSuffix q)
  have first : mean (fun x => if good x ∧ ∃ i q, q ∈ queries i ∧
        bytes (ρ i x) = Round123.seedSuffix q then (1:ℚ) else 0) ≤
      ∑ i : Fin n, mean (fun x => if good x ∧ ∃ q ∈ queries i,
        bytes (ρ i x) = Round123.seedSuffix q then (1:ℚ) else 0) := by
    have e : (fun x => if good x ∧ ∃ i q, q ∈ queries i ∧ bytes (ρ i x) = Round123.seedSuffix q
        then (1:ℚ) else 0) =
      (fun t => if ∃ u, good t ∧ ∃ q ∈ queries u, bytes (ρ u t) = Round123.seedSuffix q
        then (1:ℚ) else 0) := by
      funext x
      have iff : (good x ∧ ∃ i q, q ∈ queries i ∧ bytes (ρ i x) = Round123.seedSuffix q) ↔
          (∃ u, good x ∧ ∃ q ∈ queries u, bytes (ρ u x) = Round123.seedSuffix q) := by
        constructor
        · rintro ⟨g,i,q,m,e⟩; exact ⟨i,g,q,m,e⟩
        · rintro ⟨i,g,q,m,e⟩; exact ⟨g,i,q,m,e⟩
      exact if_congr iff rfl rfl
    rw [e]
    convert union
  apply le_trans first
  calc
    _ ≤ ∑ i : Fin n, (Q:ℚ)/(2:ℚ)^256 := by
      apply Finset.sum_le_sum
      intro i _
      apply (sub_uniform_guess good (ρ i) (marginal i) (queries i)).trans
      apply div_le_div_of_nonneg_right _ (by positivity)
      exact_mod_cast cap i
    _ = _ := by simp; ring

/-- Danger of a private-coordinate sample: supplied label windows, secret
seed guesses and guard guesses, all decoded from the same query. -/
def abstractDanger {X : Type} {B S G : Nat} (lab : Fin B → X → State)
    (sd : Fin S → X → State) (gd : Fin G → X → State)
    (seedDecode : Fin S → Bytes → Bytes) (guardDecode : Fin G → Bytes → Bytes)
    (x : X) (input : Bytes) : Prop :=
  (∃ j, Round56.SuppliedLabel input (lab j x)) ∨
    (∃ i, bytes (sd i x) = Round123.seedSuffix (seedDecode i input)) ∨
    ∃ g, bytes (gd g x) = Round123.seedSuffix (guardDecode g input)

/-- Fixed-log window bound for abstract label coordinates. -/
theorem abstract_fixed_windows {X : Type} [Fintype X] [Nonempty X] (good : X → Prop) {B : Nat}
    (lab : Fin B → X → State) (marginal : ∀ j, SubUniform good (lab j))
    (log : List (Bytes × State)) :
    mean (fun x => if good x ∧ ∃ input answer, (input,answer) ∈ log ∧
        ∃ j, Round56.SuppliedLabel input (lab j x) then (1:ℚ) else 0) ≤
      (Round133.W (Round167.inputReads log):ℚ)*B/(2:ℚ)^256 := by
  let reads := Round167.inputReads log
  have same (x : X) :
      (∃ input answer, (input,answer) ∈ log ∧ ∃ j, Round56.SuppliedLabel input (lab j x)) ↔
      (∃ i q, q ∈ Round133.queryWindows reads ∧ bytes (lab i x) = Round123.seedSuffix q) := by
    constructor
    · rintro ⟨input,answer,mem,i,hit⟩
      refine ⟨i,bytes (lab i x),List.mem_flatMap.mpr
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
  have rewrite : (fun x => if good x ∧ ∃ input answer, (input,answer) ∈ log ∧
        ∃ j, Round56.SuppliedLabel input (lab j x) then (1:ℚ) else 0) =
      (fun x => if good x ∧ ∃ i q, q ∈ Round133.queryWindows reads ∧
        bytes (lab i x) = Round123.seedSuffix q then (1:ℚ) else 0) := by
    funext x
    have iff : (good x ∧ ∃ input answer, (input,answer) ∈ log ∧ ∃ j, Round56.SuppliedLabel input (lab j x)) ↔
        (good x ∧ ∃ i q, q ∈ Round133.queryWindows reads ∧ bytes (lab i x) = Round123.seedSuffix q) :=
      and_congr_right (fun _ => same x)
    exact if_congr iff rfl rfl
  rw [rewrite]
  exact (abstract_guesses good lab marginal (fun _ => Round133.queryWindows reads)
    (Round133.W reads) (fun _ => le_of_eq (Round133.queryWindows_length reads))).trans
    (le_of_eq (by ring))


/-- Fixed-log touch bound for abstract secret coordinates. -/
theorem abstract_fixed_touch {X : Type} [Fintype X] [Nonempty X] (good : X → Prop) {n : Nat}
    (ρ : Fin n → X → State) (marginal : ∀ i, SubUniform good (ρ i))
    (decode : Fin n → Bytes → Bytes) (log : List (Bytes × State)) :
    mean (fun x => if good x ∧ ∃ input answer, (input,answer) ∈ log ∧
        ∃ i, bytes (ρ i x) = Round123.seedSuffix (decode i input) then (1:ℚ) else 0) ≤
      (log.length:ℚ)*n/(2:ℚ)^256 := by
  have same (x : X) :
      (∃ input answer, (input,answer) ∈ log ∧ ∃ i, bytes (ρ i x) = Round123.seedSuffix (decode i input)) ↔
      (∃ i q, q ∈ log.map (fun av => decode i av.1) ∧ bytes (ρ i x) = Round123.seedSuffix q) := by
    constructor
    · rintro ⟨input,answer,mem,i,eq⟩
      exact ⟨i,decode i input,List.mem_map.mpr ⟨(input,answer),mem,rfl⟩,eq⟩
    · rintro ⟨i,q,mem,eq⟩
      obtain ⟨⟨input,answer⟩,member,rfl⟩ := List.mem_map.mp mem
      exact ⟨input,answer,member,i,eq⟩
  have rewrite : (fun x => if good x ∧ ∃ input answer, (input,answer) ∈ log ∧
        ∃ i, bytes (ρ i x) = Round123.seedSuffix (decode i input) then (1:ℚ) else 0) =
      (fun x => if good x ∧ ∃ i q, q ∈ log.map (fun av => decode i av.1) ∧
        bytes (ρ i x) = Round123.seedSuffix q then (1:ℚ) else 0) := by
    funext x
    simp only [same x]
    congr
  rw [rewrite]
  have := abstract_guesses good ρ marginal (fun i => log.map (fun av => decode i av.1)) log.length
    (fun _ => by rw [List.length_map])
  convert this using 2
  funext x
  congr

/-- The complete three-term first-bad estimate for abstract private
coordinates with only marginal assumptions, against an independent reference
program and base cache. The suffix is arbitrary. -/
theorem abstract_three_term {O X : Type} [Fintype X] [Nonempty X] (good : X → Prop)
    {B S G : Nat} (W Q : Nat)
    (lab : Fin B → X → State) (sd : Fin S → X → State) (gd : Fin G → X → State)
    (labMarginal : ∀ j, SubUniform good (lab j)) (sdMarginal : ∀ i, SubUniform good (sd i))
    (gdMarginal : ∀ g, SubUniform good (gd g))
    (seedDecode : Fin S → Bytes → Bytes) (guardDecode : Fin G → Bytes → Bytes)
    (p : Program Bytes State O) (base : Table Bytes State)
    (windows : ∀ H, Round133.W (Round167.inputReads (eval (complete base H) p).1) ≤ W)
    (queries : ∀ H, (eval (complete base H) p).1.length ≤ Q) :
    mean (fun x : X => lazyMean p base (fun r =>
      if good x ∧ ∃ input answer, (input,answer) ∈ r.1 ∧
        abstractDanger lab sd gd seedDecode guardDecode x input then (1:ℚ) else 0)) ≤
      (W:ℚ)*B/(2:ℚ)^256 + (Q:ℚ)*S/(2:ℚ)^256 + (Q:ℚ)*G/(2:ℚ)^256 := by
  have union (x : X) :
      lazyMean p base (fun r => if good x ∧ ∃ input answer, (input,answer) ∈ r.1 ∧
        abstractDanger lab sd gd seedDecode guardDecode x input then (1:ℚ) else 0) ≤
      lazyMean p base (fun r => if good x ∧ ∃ input answer, (input,answer) ∈ r.1 ∧
        ∃ j, Round56.SuppliedLabel input (lab j x) then (1:ℚ) else 0) +
      lazyMean p base (fun r => if good x ∧ ∃ input answer, (input,answer) ∈ r.1 ∧
        ∃ i, bytes (sd i x) = Round123.seedSuffix (seedDecode i input) then (1:ℚ) else 0) +
      lazyMean p base (fun r => if good x ∧ ∃ input answer, (input,answer) ∈ r.1 ∧
        ∃ g, bytes (gd g x) = Round123.seedSuffix (guardDecode g input) then (1:ℚ) else 0) := by
    rw [← lazyMean_add,← lazyMean_add]
    apply Round164.table_score_mono
    intro H
    by_cases hit : good x ∧ ∃ input answer, (input,answer) ∈ (eval (complete base H) p).1 ∧
        abstractDanger lab sd gd seedDecode guardDecode x input
    · rw [if_pos hit]
      obtain ⟨g,input,answer,mem,h | h | h⟩ := hit
      · have one : good x ∧ ∃ q v, (q,v) ∈ (eval (complete base H) p).1 ∧
            ∃ j, Round56.SuppliedLabel q (lab j x) := ⟨g,input,answer,mem,h⟩
        simp only [if_pos one]; split <;> split <;> norm_num
      · have one : good x ∧ ∃ q v, (q,v) ∈ (eval (complete base H) p).1 ∧
            ∃ i, bytes (sd i x) = Round123.seedSuffix (seedDecode i q) := ⟨g,input,answer,mem,h⟩
        simp only [if_pos one]; split <;> split <;> norm_num
      · have one : good x ∧ ∃ q v, (q,v) ∈ (eval (complete base H) p).1 ∧
            ∃ i, bytes (gd i x) = Round123.seedSuffix (guardDecode i q) := ⟨g,input,answer,mem,h⟩
        simp only [if_pos one]; split <;> split <;> norm_num
    · rw [if_neg hit]; split <;> split <;> split <;> norm_num
  have integrated := mean_mono union
  simp only [AspisRR.HonestIdeal.mean_add] at integrated
  refine integrated.trans (add_le_add (add_le_add ?_ ?_) ?_)
  · rw [← lazyMean_mean]
    apply Round102.lazyMean_bound
    intro H
    apply (abstract_fixed_windows good lab labMarginal _).trans
    apply div_le_div_of_nonneg_right _ (by positivity)
    apply mul_le_mul_of_nonneg_right _ (by positivity)
    exact_mod_cast windows H
  · rw [← lazyMean_mean]
    apply Round102.lazyMean_bound
    intro H
    apply (abstract_fixed_touch good sd sdMarginal seedDecode _).trans
    apply div_le_div_of_nonneg_right _ (by positivity)
    apply mul_le_mul_of_nonneg_right _ (by positivity)
    exact_mod_cast queries H
  · rw [← lazyMean_mean]
    apply Round102.lazyMean_bound
    intro H
    apply (abstract_fixed_touch good gd gdMarginal guardDecode _).trans
    apply div_le_div_of_nonneg_right _ (by positivity)
    apply mul_le_mul_of_nonneg_right _ (by positivity)
    exact_mod_cast queries H

#print axioms abstract_fixed_touch
#print axioms abstract_three_term

/-- The coordinate projection of the uniform product law satisfies the marginal
premise exactly, so the premise is satisfiable. -/
theorem sub_uniform_coordinate {n : Nat} (i : Fin n) :
    SubUniform (fun _ : Fin n → State => True) (fun x => x i) := by
  intro f _
  simp only [if_true]
  exact le_of_eq (Round123.mean_coordinate i f)

/-- Restricting a carrier by an indicator only decreases a marginal. -/
theorem sub_uniform_restrict {X : Type} [Fintype X] [Nonempty X] (good : X → Prop) (ρ : X → State)
    (full : SubUniform (fun _ : X => True) ρ) : SubUniform good ρ := by
  intro f hf
  refine le_trans (mean_mono (g := fun x => f (ρ x)) (fun x => ?_)) (by simpa only [if_true] using full f hf)
  by_cases g : good x
  · rw [if_pos g]
  · rw [if_neg g]; exact hf _

/-- On the product law over `Fin M → State`, the abstract estimate recovers
round 177's `reference_three_term` with the indices `pick` as coordinates. -/
theorem abstract_recovers_reference {O : Type} (M B S G W Q : Nat)
    (labels : Fin B → Fin M) (seeds : Fin S → Fin M) (guards : Fin G → Fin M)
    (seedDecode : Fin S → Bytes → Bytes) (guardDecode : Fin G → Bytes → Bytes)
    (p : Program Bytes State O) (base : Table Bytes State)
    (windows : ∀ H, Round133.W (Round167.inputReads (eval (complete base H) p).1) ≤ W)
    (queries : ∀ H, (eval (complete base H) p).1.length ≤ Q) :
    mean (fun values : Fin M → State => lazyMean p base (fun r =>
      if ∃ input answer, (input,answer) ∈ r.1 ∧
        Round177.danger labels seeds guards seedDecode guardDecode values input then (1:ℚ) else 0)) ≤
      (W:ℚ)*B/(2:ℚ)^256 + (Q:ℚ)*S/(2:ℚ)^256 + (Q:ℚ)*G/(2:ℚ)^256 := by
  have step := abstract_three_term (X := Fin M → State) (fun _ => True) W Q
    (fun j x => x (labels j)) (fun i x => x (seeds i)) (fun g x => x (guards g))
    (fun j => sub_uniform_coordinate (labels j)) (fun i => sub_uniform_coordinate (seeds i))
    (fun g => sub_uniform_coordinate (guards g)) seedDecode guardDecode p base windows queries
  simp only [true_and,abstractDanger] at step
  unfold Round177.danger Round177.projectedWindow Round176.coordinateHit
  convert step using 5

#print axioms sub_uniform_coordinate
#print axioms sub_uniform_restrict
#print axioms abstract_recovers_reference

#print axioms sub_uniform_guess
#print axioms abstract_guesses
#print axioms abstract_fixed_windows
end AspisRR.Round183
end
