import AspisRR172LogicalReads
import AspisRR171End

set_option autoImplicit false
noncomputable section
namespace AspisRR.Round172
open FS FS2 AspisV8PairedCommitment AspisR1
open AspisV8R19.DuplexFrames AspisV8R19.SourceDuplexStep
open AspisV8R19.MemoizedProgramLaw AspisV8R19.OracleProgramOps
open AspisV8R19.OracleResampling
attribute [local instance] Classical.propDecidable
attribute [local irreducible] mean

variable {I A : Type} [DecidableEq I]

/-- Honest read grammar: a hit returns its existing answer; only a miss
creates a new write, whose address must have the specified guard. -/
def GuardedReads (danger : I → Prop) : Table I A → List (I × A) → Prop
  | _, [] => True
  | t, (input,answer)::rest =>
    (t input = some answer ∨ (t input = none ∧ danger input)) ∧
      GuardedReads danger (put t input answer) rest

theorem guarded_reads_valid (danger : I → Prop) (t : Table I A)
    (tr : List (I × A)) (shape : GuardedReads danger t tr) : ReadLog t tr := by
  induction tr generalizing t with
  | nil => trivial
  | cons entry rest ih =>
    exact ⟨shape.1.elim Or.inr (fun h => Or.inl h.1),ih _ shape.2⟩

/-- Guarded misses and arbitrary earlier hits preserve every safe cache cell. -/
theorem guarded_reads_safe (danger : I → Prop) (t : Table I A)
    (tr : List (I × A)) (shape : GuardedReads danger t tr)
    (input : I) (safe : ¬ danger input) :
    Round167.cacheWrites tr t input = t input := by
  induction tr generalizing t with
  | nil => rfl
  | cons entry rest ih =>
    rcases entry with ⟨key,answer⟩
    change Round167.cacheWrites rest (put t key answer) input = t input
    rw [ih _ shape.2]
    rcases shape.1 with hit | ⟨_,guard⟩
    · have unchanged : put t key answer = t := by
        funext x
        by_cases eq : x = key
        · subst x; simp only [put,ite_true,hit]
        · simp only [put,if_neg eq]
      rw [unchanged]
    · have ne : input ≠ key := fun eq => safe (eq ▸ guard)
      simp only [put,if_neg ne]

/-- The actual frontier entries, indexed by its address list and the
published answers. The definition applies even to a malformed roots list. -/
def frontierEntries {B S R : Nat}
    (address : (Fin B → State) → (Fin S → State) → Fin R → Bytes)
    (labels : Fin B → State) (secret : Fin S → State) (roots : List State) :=
  (List.ofFn (address labels secret)).zip roots

/-- PublicationFrontier with chronological honest cache reads. The only
new-write clauses concern honest addresses; hits need no new guard or draw.
There is no suffix, adversary, event-mass or transport field. -/
def PublicationFrontier {B S R : Nat} (left : Fin R → Fin B)
    (address : (Fin B → State) → (Fin S → State) → Fin R → Bytes)
    (right : (Fin B → State) → (Fin S → State) → Fin R → State)
    (reads : (Fin B → State) → (Fin S → State) → List State → List (Bytes × State))
    (decode : Bytes → Bytes) : Prop :=
  (∀ labels secret, Round170.ParentFrontier (address labels secret)
    (fun i => labels (left i)) (right labels secret)) ∧
  ∀ labels secret roots, GuardedReads (Round167.boundaryDanger labels secret decode)
    (Round167.cacheWrites (frontierEntries address labels secret roots) emptyTable)
    (reads labels secret roots)

/-- The actual frontier evaluation is exactly its address/answer pairing.
This retains repeats and requires no freshness premise. -/
theorem read_frontier_entries (addresses : List Bytes) (H : Bytes → State) :
    (eval H (Round170.readFrontier addresses)).1 =
      addresses.zip ((eval H (Round170.readFrontier addresses)).1.map Prod.snd) := by
  induction addresses with
  | nil => rfl
  | cons input rest ih =>
    simpa only [Round170.readFrontier,Round168.Fixed.readAll,eval,List.map_cons,List.zip_cons_cons] using
      congrArg (List.cons (input,H input)) ih

/-- Full safe-cache erasure, derived from the hit/miss grammar. -/
theorem publication_cache_safe {B S R : Nat} (left : Fin R → Fin B)
    (address : (Fin B → State) → (Fin S → State) → Fin R → Bytes)
    (right : (Fin B → State) → (Fin S → State) → Fin R → State)
    (reads : (Fin B → State) → (Fin S → State) → List State → List (Bytes × State))
    (decode : Bytes → Bytes) (honest : PublicationFrontier left address right reads decode)
    (labels : Fin B → State) (secret : Fin S → State) (H : Bytes → State)
    (input : Bytes) (safe : ¬ Round167.boundaryDanger labels secret decode input) :
    let v := eval H (Round170.readFrontier (List.ofFn (address labels secret)))
    Round167.cacheWrites (reads labels secret (v.1.map Prod.snd))
      (Round167.cacheWrites v.1 emptyTable) input = emptyTable input := by
  intro v
  have shape := honest.2 labels secret (v.1.map Prod.snd)
  have entries : frontierEntries address labels secret (v.1.map Prod.snd) = v.1 :=
    (read_frontier_entries _ H).symm
  rw [entries] at shape
  rw [guarded_reads_safe _ _ _ shape input safe]
  apply Round167.cacheWrites_safe _ _ emptyTable _ input safe
  intro entry mem
  obtain ⟨i,window⟩ := Round170.frontier_write_shape R (address labels secret)
    (fun i => labels (left i)) (right labels secret) (honest.1 labels secret) H entry mem
  exact Or.inl ⟨left i,window⟩

/-- Every first-bad observable is preserved with all chronological honest
cache hits. The good branch is unnormalized. -/
theorem publication_frontier_first_bad_law {O : Type} {B S R : Nat}
    (left : Fin R → Fin B)
    (address : (Fin B → State) → (Fin S → State) → Fin R → Bytes)
    (right : (Fin B → State) → (Fin S → State) → Fin R → State)
    (reads : (Fin B → State) → (Fin S → State) → List State → List (Bytes × State))
    (decode : Bytes → Bytes) (honest : PublicationFrontier left address right reads decode)
    (labels : Fin B → State) (secret : Fin S → State)
    (distinct : Function.Injective (address labels secret))
    (p : List State → Program Bytes State O) :
    let danger := Round167.boundaryDanger labels secret decode
    lazyMean (Round170.readFrontier (List.ofFn (address labels secret))) emptyTable (fun v =>
      lazyMean (p (v.1.map Prod.snd))
        (Round167.cacheWrites (reads labels secret (v.1.map Prod.snd))
          (Round167.cacheWrites v.1 emptyTable))
        (fun s => if ∃ input answer, (input,answer) ∈ s.1 ∧ danger input then (1:ℚ) else 0)) =
    mean (fun roots : Fin R → State => lazyMean (p (List.ofFn roots)) emptyTable
      (fun s => if ∃ input answer, (input,answer) ∈ s.1 ∧ danger input then (1:ℚ) else 0)) := by
  intro danger
  calc
    _ = lazyMean (Round170.readFrontier (List.ofFn (address labels secret))) emptyTable
        (fun v => lazyMean (p (v.1.map Prod.snd)) emptyTable
          (fun s => if ∃ input answer, (input,answer) ∈ s.1 ∧ danger input then (1:ℚ) else 0)) := by
      apply OracleProgramLawExt.lazyMean_eq_of_eval
      intro H
      rw [Round167.firstUnsafe_detect_law,Round167.firstUnsafe_detect_law]
      apply Round167.firstUnsafe_lazyMean_eq
      exact publication_cache_safe left address right reads decode honest labels secret H
    _ = _ := Round170.finite_fresh_roots R (address labels secret) distinct
      (fun roots => lazyMean (p roots) emptyTable
        (fun s => if ∃ input answer, (input,answer) ∈ s.1 ∧ danger input then (1:ℚ) else 0))

/-- Terminal-boundary estimate for EVERY suffix of this honest frontier.
The alias branch has mass zero in the left subdistribution; it receives no
additional birthday charge here. Connecting its exclusion to the campaign's
Collision event is a separate event inclusion, not posterior uniformity. -/
theorem publication_frontier_bound {O : Type} (b n r W Q : Nat)
    (left : Fin r → Fin b)
    (address : (Fin b → State) → (Fin n → State) → Fin r → Bytes)
    (right : (Fin b → State) → (Fin n → State) → Fin r → State)
    (reads : (Fin b → State) → (Fin n → State) → List State → List (Bytes × State))
    (decode : Bytes → Bytes) (honest : PublicationFrontier left address right reads decode)
    (p : List State → Program Bytes State O)
    (windows : ∀ (roots : Fin r → State) H,
      Round133.W (Round167.inputReads (eval H (p (List.ofFn roots))).1) ≤ W)
    (queries : ∀ (roots : Fin r → State) H, (eval H (p (List.ofFn roots))).1.length ≤ Q) :
    mean (fun labels : Fin b → State => mean (fun secret : Fin n → State =>
      if Function.Injective (address labels secret) then
        lazyMean (Round170.readFrontier (List.ofFn (address labels secret))) emptyTable (fun v =>
          lazyMean (p (v.1.map Prod.snd))
            (Round167.cacheWrites (reads labels secret (v.1.map Prod.snd))
              (Round167.cacheWrites v.1 emptyTable))
            (fun s => if ∃ input answer, (input,answer) ∈ s.1 ∧
              Round167.boundaryDanger labels secret decode input then (1:ℚ) else 0))
      else 0)) ≤ (W:ℚ)*b/(2:ℚ)^256 + (Q:ℚ)*n/(2:ℚ)^256 := by
  let reference := fun (labels : Fin b → State) (secret : Fin n → State) =>
    mean (fun roots : Fin r → State => lazyMean (p (List.ofFn roots)) emptyTable
      (fun s => if ∃ input answer, (input,answer) ∈ s.1 ∧
        Round167.boundaryDanger labels secret decode input then (1:ℚ) else 0))
  have step (labels : Fin b → State) (secret : Fin n → State) :
      (if Function.Injective (address labels secret) then
        lazyMean (Round170.readFrontier (List.ofFn (address labels secret))) emptyTable (fun v =>
          lazyMean (p (v.1.map Prod.snd))
            (Round167.cacheWrites (reads labels secret (v.1.map Prod.snd))
              (Round167.cacheWrites v.1 emptyTable))
            (fun s => if ∃ input answer, (input,answer) ∈ s.1 ∧
              Round167.boundaryDanger labels secret decode input then (1:ℚ) else 0))
      else 0) ≤ reference labels secret := by
    by_cases good : Function.Injective (address labels secret)
    · rw [if_pos good]
      exact le_of_eq (publication_frontier_first_bad_law left address right reads decode
        honest labels secret good p)
    · rw [if_neg good]
      change 0 ≤ mean (fun roots : Fin r → State => _)
      have zero : mean (fun _ : Fin r → State => (0:ℚ)) = 0 := mean_const _
      conv_lhs => rw [← zero]
      apply mean_mono
      intro roots
      conv_lhs => rw [← lazyMean_const (p (List.ofFn roots)) emptyTable (0:ℚ)]
      apply Round164.table_score_mono
      intro H
      split <;> norm_num
  apply le_trans (mean_mono (fun labels => mean_mono (step labels)))
  change mean (fun labels : Fin b → State => mean (fun secret : Fin n → State =>
    mean (fun roots : Fin r → State => _))) ≤ _
  have swap : mean (fun labels : Fin b → State => mean (fun secret : Fin n → State =>
      reference labels secret)) = mean (fun roots : Fin r → State =>
        mean (fun labels : Fin b → State => mean (fun secret : Fin n → State =>
          lazyMean (p (List.ofFn roots)) emptyTable (fun s =>
            if ∃ input answer, (input,answer) ∈ s.1 ∧
              Round167.boundaryDanger labels secret decode input then (1:ℚ) else 0)))) := by
    unfold reference
    simp_rw [mean_comm (fun (secret : Fin n → State) (roots : Fin r → State) => _)]
    exact mean_comm _
  rw [show mean (fun labels : Fin b → State => mean (fun secret : Fin n → State =>
    mean (fun roots : Fin r → State => _))) = _ from swap]
  apply le_trans (mean_mono (fun roots =>
    Round167.boundary_first_bad_bound b n W Q decode (p (List.ofFn roots)) emptyTable
      (fun _ _ => []) (by intro labels secret entry mem; simp at mem)
      (fun H => windows roots _) (fun H => queries roots _)))
  exact le_of_eq (mean_const _)

/-- The empty-read parent grammar is inhabited. -/
theorem parent_frontier_membership (B S R : Nat) (left : Fin R → Fin B)
    (right : (Fin B → State) → (Fin S → State) → Fin R → State)
    (decode : Bytes → Bytes) :
    PublicationFrontier left
      (fun labels secret i => Fixed.nodeAddress (labels (left i)) (right labels secret i))
      right (fun _ _ _ => []) decode :=
  ⟨fun _ _ _ => rfl,fun _ _ _ => True.intro⟩

#print axioms guarded_reads_valid
#print axioms guarded_reads_safe
#print axioms read_frontier_entries
#print axioms publication_cache_safe
#print axioms publication_frontier_first_bad_law
#print axioms publication_frontier_bound
#print axioms parent_frontier_membership
end AspisRR.Round172
end
