import AspisRR171FreshLaw
import AspisRR167Kernel

set_option autoImplicit false
noncomputable section
namespace AspisRR.Round171
open FS FS2 FS2.Duplex AspisV8PairedCommitment AspisR1
open AspisV8R19.DuplexFrames AspisV8R19.SourceDuplexStep
open AspisV8R19.MemoizedProgramLaw AspisV8R19.OracleProgramOps
open AspisV8R19.OracleResampling
attribute [local instance] Classical.propDecidable
attribute [local irreducible] mean

/-- A structural class of honest frontier reads and retained writes.
Each parent hashes a selected hidden left child and an arbitrary right child.
Every additional private write has a hidden-label or secret-decoder window.
There is no suffix, adversary, probability, or transport field. -/
def PublicationFrontier {B N R : Nat} (left : Fin R → Fin B)
    (address : (Fin B → State) → (Fin N → State) → Fin R → Bytes)
    (right : (Fin B → State) → (Fin N → State) → Fin R → State)
    (extra : (Fin B → State) → (Fin N → State) → List State → List (Bytes × State))
    (decode : Bytes → Bytes) : Prop :=
  (∀ labels secret, Round170.ParentFrontier (address labels secret)
    (fun i => labels (left i)) (right labels secret)) ∧
  ∀ labels secret roots entry, entry ∈ extra labels secret roots →
    Round167.boundaryDanger labels secret decode entry.1

/-- Every extra write and every actual frontier cache entry is guarded.
This is derived solely from the honest-code grammar above. -/
theorem publication_frontier_write_shape {B N R : Nat} (left : Fin R → Fin B)
    (address : (Fin B → State) → (Fin N → State) → Fin R → Bytes)
    (right : (Fin B → State) → (Fin N → State) → Fin R → State)
    (extra : (Fin B → State) → (Fin N → State) → List State → List (Bytes × State))
    (decode : Bytes → Bytes) (honest : PublicationFrontier left address right extra decode)
    (labels : Fin B → State) (secret : Fin N → State) (H : Bytes → State) :
    let r := eval H (Round170.readFrontier (List.ofFn (address labels secret)))
    ∀ entry ∈ extra labels secret (r.1.map Prod.snd) ++ r.1,
      Round167.boundaryDanger labels secret decode entry.1 := by
  intro r entry mem
  rcases List.mem_append.mp mem with added | frontier
  · exact honest.2 labels secret _ entry added
  · obtain ⟨i,window⟩ := Round170.frontier_write_shape R (address labels secret)
      (fun i => labels (left i)) (right labels secret) (honest.1 labels secret) H entry frontier
    exact Or.inl ⟨left i,window⟩

/-- Full joint publication/cache first-bad law on each fresh honest branch.
The published roots and the suffix may be arbitrary in the observable.
No conditional normalization is performed. -/
theorem publication_frontier_first_bad_law {O : Type}
    {b n r : Nat}
    (left : Fin r → Fin b)
    (address : (Fin b → State) → (Fin n → State) → Fin r → Bytes)
    (right : (Fin b → State) → (Fin n → State) → Fin r → State)
    (extra : (Fin b → State) → (Fin n → State) → List State → List (Bytes × State))
    (decode : Bytes → Bytes) (honest : PublicationFrontier left address right extra decode)
    (labels : Fin b → State) (secret : Fin n → State)
    (distinct : Function.Injective (address labels secret))
    (p : List State → Program Bytes State O) :
    let danger := Round167.boundaryDanger labels secret decode
    lazyMean (Round170.readFrontier (List.ofFn (address labels secret))) emptyTable (fun v =>
      lazyMean (p (v.1.map Prod.snd))
        (Round167.cacheWrites (extra labels secret (v.1.map Prod.snd) ++ v.1) emptyTable)
        (fun s => if ∃ input answer, (input,answer) ∈ s.1 ∧ danger input then (1:ℚ) else 0)) =
    mean (fun roots : Fin r → State => lazyMean (p (List.ofFn roots)) emptyTable
      (fun s => if ∃ input answer, (input,answer) ∈ s.1 ∧ danger input then (1:ℚ) else 0)) := by
  intro danger
  calc
    _ = lazyMean (Round170.readFrontier (List.ofFn (address labels secret))) emptyTable
        (fun v => lazyMean (p (v.1.map Prod.snd)) emptyTable
          (fun s => if ∃ input answer, (input,answer) ∈ s.1 ∧ danger input then (1:ℚ) else 0)) := by
      apply OracleProgramLawExt.lazyMean_eq_of_eval
      intro H
      exact Round167.cache_first_bad_law danger _ emptyTable
        (publication_frontier_write_shape left address right extra decode honest labels secret H) _
    _ = _ := Round170.finite_fresh_roots r (address labels secret) distinct
      (fun roots => lazyMean (p roots) emptyTable
        (fun s => if ∃ input answer, (input,answer) ∈ s.1 ∧ danger input then (1:ℚ) else 0))

/-- Equality for every stopped observable, with published roots retained.
The arbitrary suffix is stopped only by the honest-write boundary grammar. -/
theorem publication_frontier_stopped_law {O : Type} {b n r : Nat}
    (left : Fin r → Fin b)
    (address : (Fin b → State) → (Fin n → State) → Fin r → Bytes)
    (right : (Fin b → State) → (Fin n → State) → Fin r → State)
    (extra : (Fin b → State) → (Fin n → State) → List State → List (Bytes × State))
    (decode : Bytes → Bytes) (honest : PublicationFrontier left address right extra decode)
    (labels : Fin b → State) (secret : Fin n → State)
    (distinct : Function.Injective (address labels secret))
    (p : List State → Program Bytes State O)
    (score : List State → View Bytes State (Option O) → ℚ) :
    let danger := Round167.boundaryDanger labels secret decode
    lazyMean (Round170.readFrontier (List.ofFn (address labels secret))) emptyTable (fun v =>
      lazyMean (Round167.stopBefore danger (p (v.1.map Prod.snd)))
        (Round167.cacheWrites (extra labels secret (v.1.map Prod.snd) ++ v.1) emptyTable)
        (score (v.1.map Prod.snd))) =
    mean (fun roots : Fin r → State =>
      lazyMean (Round167.stopBefore danger (p (List.ofFn roots))) emptyTable
        (score (List.ofFn roots))) := by
  intro danger
  calc
    _ = lazyMean (Round170.readFrontier (List.ofFn (address labels secret))) emptyTable
        (fun v => lazyMean (Round167.stopBefore danger (p (v.1.map Prod.snd))) emptyTable
          (score (v.1.map Prod.snd))) := by
      apply OracleProgramLawExt.lazyMean_eq_of_eval
      intro H
      exact Round167.boundary_observation_blindness danger _ emptyTable
        (publication_frontier_write_shape left address right extra decode honest labels secret H) _ _
    _ = _ := Round170.finite_fresh_roots r (address labels secret) distinct
      (fun roots => lazyMean (Round167.stopBefore danger (p roots)) emptyTable (score roots))

/-- Terminal-boundary estimate for EVERY suffix of this honest frontier.
The alias branch has mass zero in the left subdistribution; it receives no
additional birthday charge here. Connecting its exclusion to the campaign's
Collision event is a separate event inclusion, not posterior uniformity. -/
theorem publication_frontier_bound {O : Type} (b n r W Q : Nat)
    (left : Fin r → Fin b)
    (address : (Fin b → State) → (Fin n → State) → Fin r → Bytes)
    (right : (Fin b → State) → (Fin n → State) → Fin r → State)
    (extra : (Fin b → State) → (Fin n → State) → List State → List (Bytes × State))
    (decode : Bytes → Bytes) (honest : PublicationFrontier left address right extra decode)
    (p : List State → Program Bytes State O)
    (windows : ∀ (roots : Fin r → State) H,
      Round133.W (Round167.inputReads (eval H (p (List.ofFn roots))).1) ≤ W)
    (queries : ∀ (roots : Fin r → State) H, (eval H (p (List.ofFn roots))).1.length ≤ Q) :
    mean (fun labels : Fin b → State => mean (fun secret : Fin n → State =>
      if Function.Injective (address labels secret) then
        lazyMean (Round170.readFrontier (List.ofFn (address labels secret))) emptyTable (fun v =>
          lazyMean (p (v.1.map Prod.snd))
            (Round167.cacheWrites (extra labels secret (v.1.map Prod.snd) ++ v.1) emptyTable)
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
            (Round167.cacheWrites (extra labels secret (v.1.map Prod.snd) ++ v.1) emptyTable)
            (fun s => if ∃ input answer, (input,answer) ∈ s.1 ∧
              Round167.boundaryDanger labels secret decode input then (1:ℚ) else 0))
      else 0) ≤ reference labels secret := by
    by_cases good : Function.Injective (address labels secret)
    · rw [if_pos good]
      exact le_of_eq (publication_frontier_first_bad_law left address right extra decode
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

/-- Honest parent encoders with no extra writes belong to this class.
This membership theorem does not identify an entire campaign with a frontier. -/
theorem parent_frontier_membership (b n r : Nat) (left : Fin r → Fin b)
    (right : (Fin b → State) → (Fin n → State) → Fin r → State)
    (decode : Bytes → Bytes) :
    PublicationFrontier left
      (fun labels secret i => Fixed.nodeAddress (labels (left i)) (right labels secret i))
      right (fun _ _ _ => []) decode := by
  exact ⟨fun _ _ _ => rfl,by intros; simp_all⟩

#print axioms publication_frontier_write_shape
#print axioms publication_frontier_first_bad_law
#print axioms publication_frontier_stopped_law
#print axioms publication_frontier_bound
#print axioms parent_frontier_membership
end AspisRR.Round171
end
