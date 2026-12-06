import AspisRR169FreshRoots

set_option autoImplicit false
noncomputable section
namespace AspisRR.Round170
open FS FS2 AspisV8PairedCommitment AspisR1
open AspisV8R19.DuplexFrames AspisV8R19.SourceDuplexStep
open AspisV8R19.MemoizedProgramLaw AspisV8R19.OracleProgramOps
open AspisV8R19.OracleResampling
attribute [local instance] Classical.propDecidable
attribute [local irreducible] mean Round102.install

/-- A finite honest publication frontier; only the addresses are fixed here.
The roots are the actual oracle answers, returned in the observation log. -/
abbrev readFrontier := Round168.Fixed.readAll

/-- Structural honest-code condition: each published root hashes its two
honest child values. It contains no suffix, probability or blindness premise. -/
def ParentFrontier {R : Nat} (address : Fin R → Bytes)
    (left right : Fin R → State) : Prop :=
  ∀ i, address i = Fixed.nodeAddress (left i) (right i)

theorem parent_left_window (left right : State) :
    Round56.SuppliedLabel (Fixed.nodeAddress left right) left := by
  refine ⟨1,?_,?_⟩
  · simp only [Fixed.nodeAddress,List.length_append,List.length_singleton,bytes_length]
    omega
  · change (bytes left ++ bytes right).take 32 = bytes left
    rw [List.take_append,bytes_length,Nat.sub_self,List.take_zero,List.append_nil,
      ← bytes_length left,List.take_length]

/-- Reading an installed frontier is a deterministic cache replay. -/
theorem cached_frontier (addresses : List Bytes) (t : Table Bytes State)
    (H : Bytes → State) (cached : ∀ a ∈ addresses, t a = some (H a))
    (score : View Bytes State Unit → ℚ) :
    lazyMean (readFrontier addresses) t score =
      score (addresses.map (fun a => (a,H a)),()) := by
  induction addresses generalizing score with
  | nil => rfl
  | cons a rest ih =>
    simp only [readFrontier,Round168.Fixed.readAll,lazyMean,cached a List.mem_cons_self]
    exact ih (fun a mem => cached a (List.mem_cons_of_mem _ mem)) _

/-- Any finite frontier of fresh distinct honest inputs has the full product
root law. This is an unconditional law after the inputs have been fixed. -/
theorem finite_fresh_roots (R : Nat) (address : Fin R → Bytes)
    (distinct : Function.Injective address) (score : List State → ℚ) :
    lazyMean (readFrontier (List.ofFn address)) emptyTable (fun r => score (r.1.map Prod.snd)) =
      mean (fun roots : Fin R → State => score (List.ofFn roots)) := by
  rw [Round102.presample_distinct address distinct _ emptyTable (fun _ => rfl)]
  apply mean_congr
  intro roots
  let t := Round102.install address roots emptyTable
  let H := complete t (fun _ => 0)
  have atRoot (i : Fin R) : H (address i) = roots i :=
    complete_cached t _ _ _ (Round102.install_at address distinct roots emptyTable i)
  rw [cached_frontier (List.ofFn address) t H (by
    intro a mem
    obtain ⟨i,rfl⟩ := List.mem_ofFn.mp mem
    rw [atRoot]
    exact Round102.install_at address distinct roots emptyTable i)]
  simp only [List.map_map,List.map_ofFn,Function.comp_def,atRoot]

/-- Every actual frontier cache write contains an honest child window.
This certificate concerns only the honest parent code. -/
theorem frontier_write_shape (R : Nat) (address : Fin R → Bytes)
    (left right : Fin R → State) (shape : ParentFrontier address left right)
    (H : Bytes → State) (entry : Bytes × State)
    (mem : entry ∈ (eval H (readFrontier (List.ofFn address))).1) :
    ∃ i, Round56.SuppliedLabel entry.1 (left i) := by
  rw [Round168.Fixed.readAll_eval] at mem
  obtain ⟨a,mem,eq⟩ := List.mem_map.mp mem
  obtain ⟨i,rfl⟩ := List.mem_ofFn.mp mem
  subst entry
  exact ⟨i,shape i ▸ parent_left_window (left i) (right i)⟩

/-- Publication factorization for an arbitrary finite parent frontier and
ANY suffix, including the terminal verifier. Actual retained frontier writes
are removed only until an honest child window is supplied. -/
theorem finite_frontier_terminal_boundary {O : Type} (R : Nat)
    (address : Fin R → Bytes) (left right : Fin R → State)
    (shape : ParentFrontier address left right) (distinct : Function.Injective address)
    (p : List State → Program Bytes State O)
    (score : List State → View Bytes State (Option O) → ℚ) :
    let danger := fun input => ∃ i, Round56.SuppliedLabel input (left i)
    lazyMean (readFrontier (List.ofFn address)) emptyTable (fun r =>
      lazyMean (Round167.stopBefore danger (p (r.1.map Prod.snd)))
        (Round167.cacheWrites r.1 emptyTable) (score (r.1.map Prod.snd))) =
      mean (fun roots : Fin R → State =>
        lazyMean (Round167.stopBefore danger (p (List.ofFn roots))) emptyTable
          (score (List.ofFn roots))) := by
  intro danger
  have eraseCache : lazyMean (readFrontier (List.ofFn address)) emptyTable (fun r =>
      lazyMean (Round167.stopBefore danger (p (r.1.map Prod.snd)))
        (Round167.cacheWrites r.1 emptyTable) (score (r.1.map Prod.snd))) =
    lazyMean (readFrontier (List.ofFn address)) emptyTable (fun r =>
      lazyMean (Round167.stopBefore danger (p (r.1.map Prod.snd))) emptyTable
        (score (r.1.map Prod.snd))) := by
    apply OracleProgramLawExt.lazyMean_eq_of_eval
    intro H
    exact Round167.boundary_observation_blindness danger _ emptyTable
      (frontier_write_shape R address left right shape H) _ _
  exact eraseCache.trans (finite_fresh_roots R address distinct
    (fun roots => lazyMean (Round167.stopBefore danger (p roots)) emptyTable (score roots)))

#print axioms parent_left_window
#print axioms cached_frontier
#print axioms finite_fresh_roots
#print axioms frontier_write_shape
#print axioms finite_frontier_terminal_boundary
end AspisRR.Round170
end
