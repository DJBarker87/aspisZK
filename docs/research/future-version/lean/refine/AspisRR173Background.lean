import AspisRR173Phases

set_option autoImplicit false
noncomputable section
namespace AspisRR.Round173
open FS FS2 AspisV8PairedCommitment AspisR1
open AspisV8R19.DuplexFrames AspisV8R19.SourceDuplexStep
open AspisV8R19.MemoizedProgramLaw AspisV8R19.OracleProgramOps
open AspisV8R19.OracleResampling
attribute [local instance] Classical.propDecidable
attribute [local irreducible] mean Round168.Fixed.sampleLog Round168.Fixed.inputs
  Round168.Fixed.sample Round168.Fixed.readAll

/-- Corrected structural form with a public background, fixed independently
of hidden labels and seeds after the root list is fixed. The original class
and every earlier theorem are unchanged. This has no adversary or event field. -/
def BackgroundFrontier {B S R : Nat} (left : Fin R → Fin B)
    (address : (Fin B → State) → (Fin S → State) → Fin R → Bytes)
    (right : (Fin B → State) → (Fin S → State) → Fin R → State)
    (base : List State → Table Bytes State)
    (reads : (Fin B → State) → (Fin S → State) → List State → List (Bytes × State))
    (decode : Bytes → Bytes) : Prop :=
  (∀ labels secret, Round170.ParentFrontier (address labels secret)
    (fun i => labels (left i)) (right labels secret)) ∧
  ∀ labels secret roots, Round172.GuardedReads (Round167.boundaryDanger labels secret decode)
    (Round167.cacheWrites (Round172.frontierEntries address labels secret roots) (base roots))
    (reads labels secret roots)

/-- The public background survives exact stopped-cache projection. -/
theorem background_cache_safe {B S R : Nat} (left : Fin R → Fin B)
    (address : (Fin B → State) → (Fin S → State) → Fin R → Bytes)
    (right : (Fin B → State) → (Fin S → State) → Fin R → State)
    (base : List State → Table Bytes State)
    (reads : (Fin B → State) → (Fin S → State) → List State → List (Bytes × State))
    (decode : Bytes → Bytes) (honest : BackgroundFrontier left address right base reads decode)
    (labels : Fin B → State) (secret : Fin S → State) (H : Bytes → State)
    (input : Bytes) (safe : ¬ Round167.boundaryDanger labels secret decode input) :
    let v := eval H (Round170.readFrontier (List.ofFn (address labels secret)))
    Round167.cacheWrites (reads labels secret (v.1.map Prod.snd))
      (Round167.cacheWrites v.1 (base (v.1.map Prod.snd))) input =
        base (v.1.map Prod.snd) input := by
  intro v
  have shape := honest.2 labels secret (v.1.map Prod.snd)
  have entries : Round172.frontierEntries address labels secret (v.1.map Prod.snd) = v.1 :=
    (Round172.read_frontier_entries _ H).symm
  rw [entries] at shape
  rw [Round172.guarded_reads_safe _ _ _ shape input safe]
  apply Round167.cacheWrites_safe _ _ _ _ input safe
  intro entry mem
  obtain ⟨i,window⟩ := Round170.frontier_write_shape R (address labels secret)
    (fun i => labels (left i)) (right labels secret) (honest.1 labels secret) H entry mem
  exact Or.inl ⟨left i,window⟩

/-- Corrected first-bad law with the public background retained. -/
theorem background_first_bad_law {O : Type} {B S R : Nat}
    (left : Fin R → Fin B)
    (address : (Fin B → State) → (Fin S → State) → Fin R → Bytes)
    (right : (Fin B → State) → (Fin S → State) → Fin R → State)
    (base : List State → Table Bytes State)
    (reads : (Fin B → State) → (Fin S → State) → List State → List (Bytes × State))
    (decode : Bytes → Bytes) (honest : BackgroundFrontier left address right base reads decode)
    (labels : Fin B → State) (secret : Fin S → State)
    (distinct : Function.Injective (address labels secret))
    (p : List State → Program Bytes State O) :
    let danger := Round167.boundaryDanger labels secret decode
    lazyMean (Round170.readFrontier (List.ofFn (address labels secret))) emptyTable (fun v =>
      lazyMean (p (v.1.map Prod.snd))
        (Round167.cacheWrites (reads labels secret (v.1.map Prod.snd))
          (Round167.cacheWrites v.1 (base (v.1.map Prod.snd))))
        (fun s => if ∃ input answer, (input,answer) ∈ s.1 ∧ danger input then (1:ℚ) else 0)) =
    mean (fun roots : Fin R → State => lazyMean (p (List.ofFn roots)) (base (List.ofFn roots))
      (fun s => if ∃ input answer, (input,answer) ∈ s.1 ∧ danger input then (1:ℚ) else 0)) := by
  intro danger
  calc
    _ = lazyMean (Round170.readFrontier (List.ofFn (address labels secret))) emptyTable
        (fun v => lazyMean (p (v.1.map Prod.snd)) (base (v.1.map Prod.snd))
          (fun s => if ∃ input answer, (input,answer) ∈ s.1 ∧ danger input then (1:ℚ) else 0)) := by
      apply OracleProgramLawExt.lazyMean_eq_of_eval
      intro H
      rw [Round167.firstUnsafe_detect_law,Round167.firstUnsafe_detect_law]
      apply Round167.firstUnsafe_lazyMean_eq
      exact background_cache_safe left address right base reads decode honest labels secret H
    _ = _ := Round170.finite_fresh_roots R (address labels secret) distinct
      (fun roots => lazyMean (p roots) (base roots)
        (fun s => if ∃ input answer, (input,answer) ∈ s.1 ∧ danger input then (1:ℚ) else 0))

/-- The sampler's public empty read refutes membership in the original
class with a root-independent sampler list, for every parent frontier. -/
theorem sampler_not_publication_frontier {B S R : Nat} (left : Fin R → Fin B)
    (address : (Fin B → State) → (Fin S → State) → Fin R → Bytes)
    (right : (Fin B → State) → (Fin S → State) → Fin R → State)
    (tape : Nat → State) (H : Bytes → State) (a : Nat) :
    ¬ Round172.PublicationFrontier left address right
      (fun _ _ _ => Round168.Fixed.sampleLog tape H a) Round168.seedCandidate := by
  intro membership
  have shape := membership.2 (fun _ => 0) (fun _ => 0) []
  simp only [Round172.frontierEntries,List.zip_nil_right,Round167.cacheWrites,List.foldl_nil] at shape
  exact sampler_not_guarded (fun _ => 0) (fun _ => 0) tape H a shape

/-- An initially cached public cell and guarded private writes form a valid
chronological phase. Later re-reads retain their existing answers. -/
theorem guarded_public_cell (danger : Bytes → Prop) (publicKey : Bytes)
    (H : Bytes → State) (t : Table Bytes State) (tr : List (Bytes × State))
    (valid : Round172.ReadLog t tr)
    (consistent : ∀ e ∈ tr, e.2 = H e.1)
    (publicHit : t publicKey = some (H publicKey))
    (shape : ∀ e ∈ tr, e.1 = publicKey ∨ danger e.1) :
    Round172.GuardedReads danger t tr := by
  induction tr generalizing t with
  | nil => trivial
  | cons e rest ih =>
    have head := consistent e List.mem_cons_self
    refine ⟨?_,ih (put t e.1 e.2) valid.2
      (fun q mem => consistent q (List.mem_cons_of_mem _ mem)) ?_
      (fun q mem => shape q (List.mem_cons_of_mem _ mem))⟩
    · rcases shape e List.mem_cons_self with publicCell | privateCell
      · left
        rw [publicCell,head,publicCell]
        exact publicHit
      · exact valid.1.elim (fun fresh => Or.inr ⟨fresh,privateCell⟩) Or.inl
    · by_cases eq : publicKey = e.1
      · simp only [put,if_pos eq,head,eq]
      · simp only [put,if_neg eq,publicHit]

/-- Concrete corrected sampler phase. The public cell is retained as public
background; every private miss has the existing secret-seed guard. -/
theorem sampler_guarded_background {B : Nat} (labels : Fin B → State)
    (seeds : Round168.SeedTape) (H : Bytes → State) (a : Nat) :
    Round172.GuardedReads (Round167.boundaryDanger labels seeds Round168.seedCandidate)
      (put emptyTable [] (H [])) (Round168.Fixed.sampleLog (Round168.expand seeds) H a) := by
  have completeEq : complete (put emptyTable [] (H [])) H = H := by
    funext key
    by_cases eq : key = [] <;> simp [complete,put,emptyTable,eq]
  have valid := Round172.eval_read_log (Round168.Fixed.sample (Round168.expand seeds) a 0)
    (put emptyTable [] (H [])) H
  rw [completeEq,Round168.Fixed.sample_eval,← Round168.Fixed.sampleLog] at valid
  have consistent := FS.eval_consistent H (Round168.Fixed.sample (Round168.expand seeds) a 0)
  rw [Round168.Fixed.sample_eval,← Round168.Fixed.sampleLog] at consistent
  apply guarded_public_cell _ [] H _ _ valid consistent (by simp [put])
  intro entry mem
  exact (sampler_write_classification seeds H a entry mem).elim Or.inl
    (fun privateCell => Or.inr (Or.inr privateCell))

#print axioms guarded_public_cell
#print axioms sampler_guarded_background
#print axioms background_cache_safe
#print axioms background_first_bad_law
#print axioms sampler_not_publication_frontier
end AspisRR.Round173
end
