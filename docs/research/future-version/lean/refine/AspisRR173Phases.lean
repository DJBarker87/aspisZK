import AspisRR172Terminal

set_option autoImplicit false
noncomputable section
namespace AspisRR.Round173
open FS FS2 AspisV8PairedCommitment AspisR1
open AspisV8R19.DuplexFrames AspisV8R19.SourceDuplexStep
open AspisV8R19.MemoizedProgramLaw AspisV8R19.OracleProgramOps
open AspisV8R19.OracleResampling AspisRR.Repaired AspisRR.VisitTrace
open PVSim.Round23 PVSim.Round23.Provenance
attribute [local instance] Classical.propDecidable
attribute [local irreducible] Round163Core.indexedLog Round163Core.indexedValue
  Round168.Fixed.inputs Round168.Fixed.sampleLog

/-- The public sampler cell is outside the existing boundary, for every tape. -/
theorem empty_safe {B S : Nat} (labels : Fin B → State) (secret : Fin S → State) :
    ¬ Round167.boundaryDanger labels secret Round168.seedCandidate [] := by
  rintro (⟨i,offset,bound,_⟩ | ⟨i,eq⟩)
  · simp only [List.length_nil] at bound; omega
  · have len := congrArg List.length eq
    simp [Round168.seedCandidate,Round123.seedSuffix,bytes_length] at len

/-- A chronological guarded log cannot first write a safe public cell. -/
theorem guarded_safe_absent {I A : Type} [DecidableEq I]
    (danger : I → Prop) (t : Table I A) (tr : List (I × A))
    (valid : Round172.GuardedReads danger t tr) (a : I) (v : A)
    (safe : ¬ danger a) (absent : t a = none) : (a,v) ∉ tr := by
  induction tr generalizing t with
  | nil => simp
  | cons entry rest ih =>
    intro member
    rcases List.mem_cons.mp member with eq | mem
    · cases eq
      rcases valid.1 with hit | guarded
      · rw [absent] at hit; cases hit
      · exact safe guarded.2
    · apply ih (put t entry.1 entry.2) valid.2 ?_ mem
      by_cases same : a = entry.1
      · rcases valid.1 with hit | guarded
        · rw [← same,absent] at hit; cases hit
        · exact False.elim (safe (same ▸ guarded.2))
      · simpa only [put,if_neg same] using absent

/-- Counterexample on the actual sampler, not a fabricated honest program.
The existing class cannot classify this full read list from an empty cache. -/
theorem sampler_not_guarded {B S : Nat} (labels : Fin B → State)
    (secret : Fin S → State) (tape : Nat → State) (H : Bytes → State) (a : Nat) :
    ¬ Round172.GuardedReads (Round167.boundaryDanger labels secret Round168.seedCandidate)
      emptyTable (Round168.Fixed.sampleLog tape H a) := by
  intro shape
  have mem : ([],H []) ∈ Round168.Fixed.sampleLog tape H a := by
    rw [Round168.Fixed.sampleLog]
    exact List.mem_append_right _ List.mem_cons_self
  exact guarded_safe_absent _ _ _ shape [] (H []) (empty_safe labels secret) rfl mem

/-- Public-background cache projection. Its premise is an honest read
classification; it does not constrain any continuation or its queries. -/
theorem public_background_safe {I A : Type} [DecidableEq I]
    (danger : I → Prop) (background : Table I A) (tr : List (I × A))
    (shape : Round172.GuardedReads danger background tr)
    (a : I) (safe : ¬ danger a) :
    Round167.cacheWrites tr background a = background a :=
  Round172.guarded_reads_safe danger background tr shape a safe

/-- A public program may be retained in the reference execution. Its full
view and subsequent cache are preserved exactly, including all replays. -/
theorem public_phase_logical_law {I A O : Type} [DecidableEq I]
    [Fintype A] [Nonempty A] (p : Program I A O) (t : Table I A)
    (score : View I A O → ℚ) :
    lazyMean p t score =
      Round171.renewalMean (Round172.logicalReads t p) (fun r => score r.2) :=
  Round172.logical_reads_law p t score

/-- Derivation reads have the secret guard. Only the public empty read
requires the background phase; this holds for the second sampler as well. -/
theorem sampler_write_classification (seeds : Round168.SeedTape)
    (H : Bytes → State) (a : Nat) (entry : Bytes × State)
    (mem : entry ∈ Round168.Fixed.sampleLog (Round168.expand seeds) H a) :
    entry.1 = [] ∨ Round167.secretInput seeds Round168.seedCandidate entry.1 := by
  rw [Round168.Fixed.sampleLog] at mem
  rcases List.mem_append.mp mem with derivation | publicCell
  · obtain ⟨input,hi,eq⟩ := List.mem_map.mp derivation
    subst entry
    rw [Round168.Fixed.inputs] at hi
    obtain ⟨i,rfl⟩ := List.mem_ofFn.mp hi
    exact Or.inr (Round168.derivation_is_seed_guess seeds a i.val)
  · cases List.mem_singleton.mp publicCell
    exact Or.inl rfl

/-- The semantic rows and challenge are a public oracle program once the
published tree root is fixed. No secret tape or hidden label is an argument. -/
def semanticPhase (x : Public) (root : State) : Program Bytes State Unit :=
  bind (Round77.buildProgram x root Round87.payload 71) fun s =>
    .ask (Fixed.challengeInput s) fun _ => .done ()

def semanticLog (H : Bytes → State) (x : Public) (root : State) :=
  Round77.buildLog H x root Round87.payload 71 ++
    [(Fixed.challengeInput (Round77.buildState H x root Round87.payload 71),
      H (Fixed.challengeInput (Round77.buildState H x root Round87.payload 71)))]

theorem semantic_phase_eval (H : Bytes → State) (x : Public) (root : State) :
    eval H (semanticPhase x root) = (semanticLog H x root,()) := by
  simp only [semanticPhase,eval_bind,Round77.build_eval,eval,semanticLog]

theorem semantic_phase_reads (H : Bytes → State) (x : Public) (root : State) :
    (semanticLog H x root).length = 73 := by
  simp only [semanticLog,List.length_append,Round77.build_length,List.length_singleton]

/-- Exact three-phase honest read list, at arbitrary height: tree,
public semantics, cached opening replays. -/
theorem joint_phase_factorization (σ : Leaf → Nat → State) (b : Leaf)
    (H : Bytes → State) (n : Nat) (x : Public) :
    Round163Core.jointLog σ b n H x =
      Round163Core.indexedLog σ b H n 0 ++
      semanticLog H x (Round163Core.indexedValue σ b H n 0) ++
      [(Round163Core.indexedAddress σ b 0,H (Round163Core.indexedAddress σ b 0)),
       (Round163Core.indexedAddress σ b 1,H (Round163Core.indexedAddress σ b 1))] := by
  simp only [Round163Core.jointLog,semanticLog,List.append_assoc,List.cons_append,List.nil_append]

/-- Both replays are hits after the public semantic phase, at every height
where both leaves exist, for any prior cache. -/
theorem joint_openings_no_writes (σ : Leaf → Nat → State) (b : Leaf)
    (H : Bytes → State) (n : Nat) (x : Public) (t : Table Bytes State) :
    let pre := Round163Core.indexedLog σ b H (n+1) 0 ++
      semanticLog H x (Round163Core.indexedValue σ b H (n+1) 0)
    Round172.logicalWrites (Round167.cacheWrites pre t)
      [(Round163Core.indexedAddress σ b 0,H (Round163Core.indexedAddress σ b 0)),
       (Round163Core.indexedAddress σ b 1,H (Round163Core.indexedAddress σ b 1))] = [] := by
  intro pre
  have hits := Round172.opening_replays_hit σ b H n x t
  simpa only [pre,semanticLog,List.append_assoc] using
    (Round172.cached_pair_no_writes _ _ _ _ _ hits.1 hits.2).1

/-- Packing is a pure return and creates no oracle cell on any branch. -/
theorem pack_no_reads (σ : Leaf → Nat → State) (n : Nat) (x : Public)
    (c : JointCall SRun) (H : Bytes → State) :
    (eval H (.done (Round163Core.publish σ n x c) :
      Program Bytes State (JointCall SRun))).1 = [] := rfl

/-- The actual two calls retain the same phase split, with each call's own
root, history-dependent salts, and cache. -/
theorem campaign_call_phases (tape : Nat → State) (H : Bytes → State) :
    (Round168.Fixed.firstTrack tape H).1 =
      Round163Core.indexedLog (Round168.Fixed.saltAt tape H (Round156.base 0))
        (Round156.base 0) H 18 0 ++
      semanticLog H Round155.fixedPublic
        (Round168.Fixed.indexedValue tape (Round156.base 0) H 18 0) ++
      [(Round168.Fixed.indexedAddress tape (Round156.base 0) H 0,
        H (Round168.Fixed.indexedAddress tape (Round156.base 0) H 0)),
       (Round168.Fixed.indexedAddress tape (Round156.base 0) H 1,
        H (Round168.Fixed.indexedAddress tape (Round156.base 0) H 1))] ∧
    (Round168.Fixed.secondTrack tape H).1 =
      Round163Core.indexedLog (Round168.Fixed.saltAt tape H (Round156.base 1))
        (Round156.base 1) H 18 0 ++
      semanticLog H Round155.fixedPublic
        (Round168.Fixed.indexedValue tape (Round156.base 1) H 18 0) ++
      [(Round168.Fixed.indexedAddress tape (Round156.base 1) H 0,
        H (Round168.Fixed.indexedAddress tape (Round156.base 1) H 0)),
       (Round168.Fixed.indexedAddress tape (Round156.base 1) H 1,
        H (Round168.Fixed.indexedAddress tape (Round156.base 1) H 1))] := by
  rw [(Round168.Fixed.tracked_source tape H).1,(Round168.Fixed.tracked_source tape H).2.1]
  constructor <;> exact joint_phase_factorization _ _ _ _ _

#print axioms empty_safe
#print axioms guarded_safe_absent
#print axioms sampler_not_guarded
#print axioms public_background_safe
#print axioms public_phase_logical_law
#print axioms sampler_write_classification
#print axioms semantic_phase_eval
#print axioms semantic_phase_reads
#print axioms joint_phase_factorization
#print axioms joint_openings_no_writes
#print axioms pack_no_reads
#print axioms campaign_call_phases
end AspisRR.Round173
end
