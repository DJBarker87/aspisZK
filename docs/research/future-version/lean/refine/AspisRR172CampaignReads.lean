import AspisRR172Frontier
import AspisRR168Operational

set_option autoImplicit false
noncomputable section
namespace AspisRR.Round172
open FS FS2 AspisV8PairedCommitment AspisR1
open AspisV8R19.DuplexFrames AspisV8R19.SourceDuplexStep
open AspisV8R19.MemoizedProgramLaw AspisV8R19.OracleProgramOps
open AspisV8R19.OracleResampling AspisRR.Repaired AspisRR.VisitTrace
open PVSim.Round23 PVSim.Round23.Provenance
open OraclePortStoredExperimentC4
attribute [local instance] Classical.propDecidable
attribute [local irreducible] Round163Core.indexedValue Round163Core.indexedLog
  Round163Core.jointLog Round168.Fixed.callCode Round168.campaign

/-- Every earlier read is present in the honest cache after any consistent
finite continuation. This covers semantic and packing replays as well as
openings, without an address-distinctness premise. -/
theorem earlier_read_cached (H : Bytes → State) (before : List (Bytes × State))
    (t : Table Bytes State) (input : Bytes)
    (consistent : ∀ entry ∈ before, entry.2 = H entry.1)
    (seen : (input,H input) ∈ before) :
    Round167.cacheWrites before t input = some (H input) :=
  Round168.Fixed.fold_cached H before t input consistent (Or.inr seen)

/-- Both opening reads in the actual honest joint code are hits of the tree
build, even after the complete transcript and challenge have been read. -/
theorem opening_replays_hit (σ : Leaf → Nat → State) (b : Leaf)
    (H : Bytes → State) (n : Nat) (x : Public) (t : Table Bytes State) :
    let prefix := Round163Core.indexedLog σ b H (n+1) 0 ++
      Round77.buildLog H x (Round163Core.indexedValue σ b H (n+1) 0) Round87.payload 71 ++
      [(Fixed.challengeInput (Round77.buildState H x
        (Round163Core.indexedValue σ b H (n+1) 0) Round87.payload 71),
        H (Fixed.challengeInput (Round77.buildState H x
          (Round163Core.indexedValue σ b H (n+1) 0) Round87.payload 71))) ]
    let cache := Round167.cacheWrites prefix t
    cache (Round163Core.indexedAddress σ b 0) = some (H (Round163Core.indexedAddress σ b 0)) ∧
    cache (Round163Core.indexedAddress σ b 1) = some (H (Round163Core.indexedAddress σ b 1)) := by
  intro prefix cache
  have consistent : ∀ entry ∈ prefix, entry.2 = H entry.1 := by
    intro entry mem
    rcases List.mem_append.mp mem with old | last
    · rcases List.mem_append.mp old with tree | chain
      · exact Round163Core.indexed_log_consistent σ b H (n+1) 0 entry tree
      · have full := FS.eval_consistent H
          (Round77.buildProgram x (Round163Core.indexedValue σ b H (n+1) 0) Round87.payload 71)
        rw [Round77.build_eval] at full
        exact full entry chain
    · cases List.mem_singleton.mp last
      rfl
  constructor
  · exact earlier_read_cached H prefix t _ consistent
      (List.mem_append_left _ (List.mem_append_left _ (Round163Core.indexed_leaf_mem σ b H (n+1))))
  · exact earlier_read_cached H prefix t _ consistent
      (List.mem_append_left _ (List.mem_append_left _ (Round163Core.indexed_second_mem σ b H n)))

/-- The actual two opening addresses are not logical writes. This is a
chronological cache assertion, not an omitted-query change to the experiment. -/
theorem cached_pair_no_writes (t : Table Bytes State) (a b : Bytes) (u v : State)
    (first : t a = some u) (second : t b = some v) :
    logicalWrites t [(a,u),(b,v)] = [] ∧
      Round167.cacheWrites [(a,u),(b,v)] t = t := by
  have pa := put_hit t a u first
  have pb := put_hit t b v second
  simp only [logicalWrites,first,second,Option.some_ne_none,ite_false,
    Round167.cacheWrites,List.foldl_cons,List.foldl_nil,pa,pb,and_self]

/-- The real honest call, including semantic reads and publication packing,
has the exact logical-cell law on its whole emitted domain. -/
theorem round168_call_logical_law (coins : Fin Round168.coinCount)
    (x : Public) (h : History)
    (score : View Bytes State (JointCall SRun) → ℚ) :
    lazyMean (Round168.code coins x h) h.table score =
      Round171.renewalMean (logicalReads h.table (Round168.code coins x h))
        (fun r => score r.2) :=
  logical_reads_law _ _ _

/-- Honest hits are validated for every history, including rejection inputs.
There is no condition on the adversary that created the history. -/
theorem round168_call_read_log (coins : Fin Round168.coinCount)
    (x : Public) (h : History) (H : Bytes → State) :
    ReadLog h.table (eval (complete h.table H) (Round168.code coins x h)).1 :=
  eval_read_log _ _ _

/-- Exact END-experiment law for every adversary and complete observation.
The output reconstructs every issued read, visit, reply and final decision;
only the sampling program's cache-hit nodes are factored out. -/
theorem round168_END_logical_law (coins : Fin Round168.coinCount)
    (adv : Adversary) (D : LiteralByteProtocol.Decoder)
    (score : View Bytes State Round56.Observation → ℚ) :
    let T := VisitTrace.experiment D AspisR33.dV_aspisR33
      (VisitTrace.game Round168.sample Round168.code (fun _ => coins) (fun _ => coins)
        adv 0 [] [] 0 Round168.Fixed.initial)
    lazyMean (Round104.materialize T) emptyTable score =
      Round171.renewalMean (logicalReads emptyTable (Round104.materialize T))
        (fun r => score r.2) := by
  intro T
  exact logical_reads_law _ _ _

/-- Any repeated address in any actual END prefix is already a cache hit.
This includes the terminal verifier and all honest semantic replays. -/
theorem round168_END_repeat_hit (coins : Fin Round168.coinCount)
    (adv : Adversary) (D : LiteralByteProtocol.Decoder) (H : Bytes → State)
    (before after : List (Bytes × State)) (input : Bytes)
    (split :
      let T := VisitTrace.experiment D AspisR33.dV_aspisR33
        (VisitTrace.game Round168.sample Round168.code (fun _ => coins) (fun _ => coins)
          adv 0 [] [] 0 Round168.Fixed.initial)
      (run H T).1 = before ++ (input,H input)::after)
    (seen : (input,H input) ∈ before) :
    Round167.cacheWrites before emptyTable input = some (H input) := by
  apply earlier_read_cached H before emptyTable input _ seen
  intro entry mem
  have full := FS.eval_consistent H (erase (VisitTrace.experiment D AspisR33.dV_aspisR33
    (VisitTrace.game Round168.sample Round168.code (fun _ => coins) (fun _ => coins)
      adv 0 [] [] 0 Round168.Fixed.initial)))
  rw [← congrArg Prod.fst (run_projection H _),split] at full
  exact full entry (List.mem_append_left _ mem)

/-- Keep any good-branch indicator while transporting; discard it only in
this nonnegative domination. No division by the good branch mass occurs. -/
theorem logical_reads_unnormalized {I A O : Type} [DecidableEq I]
    [Fintype A] [Nonempty A] (p : Program I A O) (t : Table I A)
    (good : View I A O → Prop) (score : View I A O → ℚ)
    (positive : ∀ r, 0 ≤ score r) :
    lazyMean p t (fun r => if good r then score r else 0) ≤
      Round171.renewalMean (logicalReads t p) (fun r => score r.2) := by
  rw [logical_reads_law]
  apply Round171.renewalMean_mono
  intro r
  split
  · exact le_rfl
  · exact positive r.2

#print axioms earlier_read_cached
#print axioms opening_replays_hit
#print axioms cached_pair_no_writes
#print axioms round168_call_logical_law
#print axioms round168_call_read_log
#print axioms round168_END_logical_law
#print axioms round168_END_repeat_hit
#print axioms logical_reads_unnormalized
end AspisRR.Round172
end
