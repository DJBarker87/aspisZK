import AspisRR172CampaignReads

set_option autoImplicit false
noncomputable section
namespace AspisRR.Round172
open FS FS2 AspisV8PairedCommitment AspisR1
open AspisV8R19.DuplexFrames AspisV8R19.SourceDuplexStep
open AspisV8R19.MemoizedProgramLaw AspisV8R19.OracleProgramOps
open AspisV8R19.OracleResampling AspisRR.Repaired AspisRR.VisitTrace
open PVSim.Round23 PVSim.Round23.Provenance
attribute [local instance] Classical.propDecidable
attribute [local irreducible] mean Round163Core.indexedLog Round163Core.indexedValue

/-- A valid cache log whose inputs all have guards meets the relaxed grammar.
This conversion is used only on honest code. -/
theorem guarded_of_read_log {I A : Type} [DecidableEq I]
    (danger : I → Prop) (t : Table I A) (tr : List (I × A))
    (valid : ReadLog t tr) (shape : ∀ entry ∈ tr, danger entry.1) :
    GuardedReads danger t tr := by
  induction tr generalizing t with
  | nil => trivial
  | cons entry rest ih =>
    refine ⟨?_,ih _ valid.2 (fun e he => shape e (List.mem_cons_of_mem _ he))⟩
    exact valid.1.elim (fun h => Or.inr ⟨h,shape entry List.mem_cons_self⟩) Or.inl

/-- Only the new logical writes need guards. Hits contribute no new cell. -/
theorem guarded_logical_writes {I A : Type} [DecidableEq I]
    (danger : I → Prop) (t : Table I A) (tr : List (I × A))
    (shape : GuardedReads danger t tr) :
    ∀ entry ∈ logicalWrites t tr, danger entry.1 := by
  induction tr generalizing t with
  | nil => simp only [logicalWrites,List.not_mem_nil,false_implies,implies_true]
  | cons entry rest ih =>
    rcases entry with ⟨input,answer⟩
    rcases shape.1 with hit | ⟨fresh,guard⟩
    · have same : put t input answer = t := by
        funext key
        by_cases eq : key = input
        · subst key; simp only [put,ite_true,hit]
        · simp only [put,if_neg eq]
      simp only [logicalWrites,hit,Option.some_ne_none,ite_false]
      apply ih
      simpa only [same] using shape.2
    · simp only [logicalWrites,fresh,ite_true]
      intro e mem
      rcases List.mem_cons.mp mem with eq | tail
      · cases eq; exact guard
      · exact ih _ shape.2 e tail

/-- Every actual salted-tree read is classified in the relaxed grammar,
including any accidental address repetitions. This uses salt/internal-child
windows, explicitly not a leaf-only eligibility census. -/
theorem round168_tree_guarded (tape : Nat → State) (h : History) (b : Leaf)
    (n i : Nat) (t : Table Bytes State) (H : Bytes → State) :
    let σ := Round168.Fixed.salts tape h
    let K := complete t H
    GuardedReads (fun input => ∃ label ∈ Round170.treeGuards σ b K n i,
      Round56.SuppliedLabel input label) t (Round163Core.indexedLog σ b K n i) := by
  intro σ K
  apply guarded_of_read_log
  · have valid := eval_read_log (Round163Core.indexedProgram σ b n i) t H
    rwa [Round163Core.indexed_eval] at valid
  · exact Round170.tree_write_shape σ b K n i

/-- The terminal replay of the two opening addresses meets the hit clause
for ANY guard predicate. In particular it needs no additional hidden cells. -/
theorem opening_replay_guarded (danger : Bytes → Prop) (t : Table Bytes State)
    (a b : Bytes) (u v : State) (first : t a = some u) (second : t b = some v) :
    GuardedReads danger t [(a,u),(b,v)] := by
  refine ⟨Or.inl first,?_⟩
  rw [put_hit t a u first]
  exact ⟨Or.inl second,True.intro⟩

/-- Full joint stopped law for the cache-aware publication class. -/
theorem publication_frontier_stopped_law {O : Type} {B S R : Nat}
    (left : Fin R → Fin B)
    (address : (Fin B → State) → (Fin S → State) → Fin R → Bytes)
    (right : (Fin B → State) → (Fin S → State) → Fin R → State)
    (reads : (Fin B → State) → (Fin S → State) → List State → List (Bytes × State))
    (decode : Bytes → Bytes) (honest : PublicationFrontier left address right reads decode)
    (labels : Fin B → State) (secret : Fin S → State)
    (distinct : Function.Injective (address labels secret))
    (p : List State → Program Bytes State O)
    (score : List State → View Bytes State (Option O) → ℚ) :
    let danger := Round167.boundaryDanger labels secret decode
    lazyMean (Round170.readFrontier (List.ofFn (address labels secret))) emptyTable (fun v =>
      lazyMean (Round167.stopBefore danger (p (v.1.map Prod.snd)))
        (Round167.cacheWrites (reads labels secret (v.1.map Prod.snd))
          (Round167.cacheWrites v.1 emptyTable)) (score (v.1.map Prod.snd))) =
    mean (fun roots : Fin R → State =>
      lazyMean (Round167.stopBefore danger (p (List.ofFn roots))) emptyTable
        (score (List.ofFn roots))) := by
  intro danger
  calc
    _ = lazyMean (Round170.readFrontier (List.ofFn (address labels secret))) emptyTable
        (fun v => lazyMean (Round167.stopBefore danger (p (v.1.map Prod.snd))) emptyTable
          (score (v.1.map Prod.snd))) := by
      apply OracleProgramLawExt.lazyMean_eq_of_eval
      intro H
      exact Round167.stopBefore_lazyMean_eq danger _ _ emptyTable
        (publication_cache_safe left address right reads decode honest labels secret H) _
    _ = _ := Round170.finite_fresh_roots R (address labels secret) distinct
      (fun roots => lazyMean (Round167.stopBefore danger (p roots)) emptyTable (score roots))

/-- The cache-hit extension retains round171's exact window/seed epsilon.
The suffix remains arbitrary; the budgets quantify over its executions. -/
theorem frontier_work_bound {O : Type} (B S R C_H k Q : Nat)
    (left : Fin R → Fin B)
    (address : (Fin B → State) → (Fin S → State) → Fin R → Bytes)
    (right : (Fin B → State) → (Fin S → State) → Fin R → State)
    (reads : (Fin B → State) → (Fin S → State) → List State → List (Bytes × State))
    (decode : Bytes → Bytes) (honest : PublicationFrontier left address right reads decode)
    (p : List State → Program Bytes State O)
    (windows : ∀ (roots : Fin R → State) H,
      Round133.W (Round167.inputReads (eval H (p (List.ofFn roots))).1) ≤
        64*(C_H+k*Round133.C_V))
    (queries : ∀ (roots : Fin R → State) H, (eval H (p (List.ofFn roots))).1.length ≤ Q) :
    mean (fun labels : Fin B → State => mean (fun secret : Fin S → State =>
      if Function.Injective (address labels secret) then
        lazyMean (Round170.readFrontier (List.ofFn (address labels secret))) emptyTable (fun v =>
          lazyMean (p (v.1.map Prod.snd))
            (Round167.cacheWrites (reads labels secret (v.1.map Prod.snd))
              (Round167.cacheWrites v.1 emptyTable))
            (fun s => if ∃ input answer, (input,answer) ∈ s.1 ∧
              Round167.boundaryDanger labels secret decode input then (1:ℚ) else 0))
      else 0)) ≤ Round171.terminalEps B C_H k Q S := by
  simpa only [Round171.terminalEps,Round164.missingEps,Nat.cast_mul,Nat.cast_add,Nat.cast_ofNat] using
    publication_frontier_bound B S R (64*(C_H+k*Round133.C_V)) Q left address right reads
      decode honest p windows queries

/-- Two private seed coordinates, in the sense used by terminalEps. -/
theorem round168_seed_coordinate_count : Fintype.card (Fin 2) = 2 := Fintype.card_fin 2

#print axioms guarded_of_read_log
#print axioms guarded_logical_writes
#print axioms round168_tree_guarded
#print axioms opening_replay_guarded
#print axioms publication_frontier_stopped_law
#print axioms frontier_work_bound
#print axioms round168_seed_coordinate_count
end AspisRR.Round172
end
