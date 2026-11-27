import AspisRR181Budgets

set_option autoImplicit false
noncomputable section
namespace AspisRR.Round181
open FS FS2 AspisV8PairedCommitment AspisR1
open AspisV8R19.DuplexFrames AspisV8R19.SourceDuplexStep
open AspisV8R19.MemoizedProgramLaw AspisV8R19.OracleProgramOps
open AspisV8R19.OracleResampling
open PVSim.Round23 AspisRR.Repaired
attribute [local instance] Classical.propDecidable
attribute [local irreducible] Round163Core.indexedValue Round163Core.indexedLog
  Round168.Fixed.saltAt Round168.Fixed.sampleLog Round174.pairLog

/-- The reference background is a function of the two published roots and
the public oracle only. It has no private-tape or salt-vector parameter. -/
def publicEntries (H : Bytes → State) (roots : Fin 2 → State) : List (Bytes × State) :=
  [([],H [])] ++ Round173.semanticLog H Round155.fixedPublic (roots 0) ++
    Round173.semanticLog H Round155.fixedPublic (roots 1)

def publicBackground (H : Bytes → State) (roots : Fin 2 → State) : Table Bytes State :=
  Round167.cacheWrites (publicEntries H roots) emptyTable

def actualRoots (seeds : Round168.SeedTape) (H : Bytes → State) (a : Fin 2) : State :=
  Round168.Fixed.indexedValue (Round168.expand seeds) (Round156.base a.val) H 18 0

/-- Full single-candidate guard grammar: two seed tests, both trees' salt
and left-child tests, and the eligible label windows. -/
def fullDanger (seeds : Round168.SeedTape) (H : Bytes → State)
    (labels : Fin Round174.B → State) (input : Bytes) : Prop :=
  (∃ j, Round56.SuppliedLabel input (labels j)) ∨
    Round167.secretInput seeds Round168.seedCandidate input ∨
    ∃ a : Fin 2, Round176.treeTouch
      (Round168.Fixed.saltAt (Round168.expand seeds) H (Round156.base a.val))
      (Round156.base a.val) H 18 0 input

/-- Consistent logs are determined, as caches, by their address supports. -/
theorem cache_lookup (H : Bytes → State) (log : List (Bytes × State))
    (consistent : ∀ e ∈ log, e.2 = H e.1) (input : Bytes) :
    Round167.cacheWrites log emptyTable input =
      if input ∈ log.map Prod.fst then some (H input) else none := by
  by_cases mem : input ∈ log.map Prod.fst
  · rw [if_pos mem]
    obtain ⟨e,he,same⟩ := List.mem_map.mp mem
    apply Round172.earlier_read_cached H log emptyTable input consistent
    have eq : e = (input,H input) := Prod.ext same ((consistent e he).trans (congrArg H same))
    exact eq ▸ he
  · rw [if_neg mem]
    apply Round180.cache_absent log emptyTable input rfl
    intro e he same
    exact mem (List.mem_map.mpr ⟨e,he,same.symm⟩)

theorem project_consistent_cache (H : Bytes → State) (danger : Bytes → Prop)
    (full shownLog : List (Bytes × State))
    (consistent : ∀ e ∈ full, e.2 = H e.1)
    (subset : ∀ e ∈ shownLog, e ∈ full)
    (shape : ∀ e ∈ full, e ∈ shownLog ∨ danger e.1) :
    ∀ input, ¬ danger input →
      Round167.cacheWrites full emptyTable input =
        Round167.cacheWrites shownLog emptyTable input := by
  intro input safe
  rw [cache_lookup H full consistent,cache_lookup H shownLog (fun e he => consistent e (subset e he))]
  have support : input ∈ full.map Prod.fst ↔ input ∈ shownLog.map Prod.fst := by
    constructor
    · intro mem
      obtain ⟨e,he,same⟩ := List.mem_map.mp mem
      rcases shape e he with shown | guarded
      · exact List.mem_map.mpr ⟨e,shown,same⟩
      · exact False.elim (safe (same ▸ guarded))
    · intro mem
      obtain ⟨e,he,same⟩ := List.mem_map.mp mem
      exact List.mem_map.mpr ⟨e,subset e he,same⟩
  simp only [support]

theorem public_entries_in_pair (seeds : Round168.SeedTape) (H : Bytes → State) :
    ∀ e ∈ publicEntries H (actualRoots seeds H),
      e ∈ Round174.pairLog (Round168.expand seeds) H := by
  intro e mem
  rw [Round174.honest_pair_phases]
  simp only [publicEntries,List.mem_append,List.mem_singleton] at mem
  rcases mem with (empty | left) | right
  · subst e
    have seen : ([],H []) ∈ Round168.Fixed.sampleLog (Round168.expand seeds) H 0 := by
      rw [Round168.Fixed.sampleLog]
      exact List.mem_append_right _ List.mem_cons_self
    simp only [List.mem_append]
    exact Or.inl (Or.inl (Or.inl seen))
  · have seen : e ∈ Round173.semanticLog H Round155.fixedPublic
        (Round168.Fixed.indexedValue (Round168.expand seeds) (Round156.base 0) H 18 0) := left
    simp only [List.mem_append]
    exact Or.inl (Or.inl (Or.inr (Or.inl (Or.inr seen))))
  · have seen : e ∈ Round173.semanticLog H Round155.fixedPublic
        (Round168.Fixed.indexedValue (Round168.expand seeds) (Round156.base 1) H 18 0) := right
    simp only [List.mem_append]
    exact Or.inr (Or.inl (Or.inr seen))

theorem opening_touch (σ : Leaf → Nat → State) (b : Leaf) (H : Bytes → State)
    (e : Bytes × State)
    (mem : e ∈ [(Round163Core.indexedAddress σ b 0,H (Round163Core.indexedAddress σ b 0)),
      (Round163Core.indexedAddress σ b 1,H (Round163Core.indexedAddress σ b 1))]) :
    Round176.treeTouch σ b H 18 0 e.1 := by
  apply Round176.tree_touch_shape σ b H 18 0 e
  rcases List.mem_cons.mp mem with same | rest
  · cases same
    exact Round163Core.indexed_leaf_mem σ b H 18
  · cases List.mem_singleton.mp rest
    exact Round163Core.indexed_second_mem σ b H 17

/-- Every nonpublic honest read is guarded. Both samplers, all tree writes
and both opening replays are included; no Collision premise is needed. -/
theorem pair_write_classification (seeds : Round168.SeedTape) (H : Bytes → State)
    (labels : Fin Round174.B → State) :
    ∀ e ∈ Round174.pairLog (Round168.expand seeds) H,
      e ∈ publicEntries H (actualRoots seeds H) ∨ fullDanger seeds H labels e.1 := by
  have sample (call : Nat) (e : Bytes × State)
      (mem : e ∈ Round168.Fixed.sampleLog (Round168.expand seeds) H call) :
      e ∈ publicEntries H (actualRoots seeds H) ∨ fullDanger seeds H labels e.1 := by
    rcases Round173.sampler_write_classification seeds H call e mem with empty | secret
    · have consistent := FS.eval_consistent H (Round168.Fixed.sample (Round168.expand seeds) call 0)
      rw [Round168.Fixed.sample_eval,← Round168.Fixed.sampleLog] at consistent
      have eq : e = ([],H []) := Prod.ext empty ((consistent e mem).trans (congrArg H empty))
      left
      rw [eq,publicEntries]
      exact List.mem_append_left _ (List.mem_append_left _ List.mem_cons_self)
    · exact Or.inr (Or.inr (Or.inl secret))
  have call (a : Fin 2) (e : Bytes × State)
      (mem : e ∈ Round163Core.indexedLog
        (Round168.Fixed.saltAt (Round168.expand seeds) H (Round156.base a.val))
        (Round156.base a.val) H 18 0 ++
        Round173.semanticLog H Round155.fixedPublic (actualRoots seeds H a) ++
        [(Round168.Fixed.indexedAddress (Round168.expand seeds) (Round156.base a.val) H 0,
            H (Round168.Fixed.indexedAddress (Round168.expand seeds) (Round156.base a.val) H 0)),
          (Round168.Fixed.indexedAddress (Round168.expand seeds) (Round156.base a.val) H 1,
            H (Round168.Fixed.indexedAddress (Round168.expand seeds) (Round156.base a.val) H 1))]) :
      e ∈ publicEntries H (actualRoots seeds H) ∨ fullDanger seeds H labels e.1 := by
    rcases List.mem_append.mp mem with old | opening
    · rcases List.mem_append.mp old with tree | semantic
      · exact Or.inr (Or.inr (Or.inr ⟨a,Round176.tree_touch_shape _ _ H 18 0 e tree⟩))
      · left
        have either : a = 0 ∨ a = 1 := by fin_cases a <;> simp
        rcases either with rfl | rfl
        · exact List.mem_append_left _ (List.mem_append_right _ semantic)
        · exact List.mem_append_right _ semantic
    · exact Or.inr (Or.inr (Or.inr ⟨a,opening_touch _ _ H e opening⟩))
  intro e mem
  rw [Round174.honest_pair_phases] at mem
  rcases List.mem_append.mp mem with before | last
  · rcases List.mem_append.mp before with before | sample1
    · rcases List.mem_append.mp before with sample0 | call0
      · exact sample 0 e sample0
      · exact call 0 e call0
    · exact sample 1 e sample1
  · exact call 1 e last

/-- Concrete public-background projection at the actual two-call suffix cut.
The public cache retains the empty cell and both full semantic transcripts. -/
theorem terminal_background_agreement (seeds : Round168.SeedTape) (H : Bytes → State)
    (labels : Fin Round174.B → State) :
    ∀ input, ¬ fullDanger seeds H labels input →
      Round167.cacheWrites (Round174.pairLog (Round168.expand seeds) H) emptyTable input =
        publicBackground H (actualRoots seeds H) input := by
  apply project_consistent_cache H (fullDanger seeds H labels)
  · have consistent := FS.eval_consistent H (Round174.honestPair (Round168.expand seeds))
    rw [Round174.honest_pair_eval] at consistent
    exact consistent
  · exact public_entries_in_pair seeds H
  · exact pair_write_classification seeds H labels

#print axioms cache_lookup
#print axioms project_consistent_cache
#print axioms public_entries_in_pair
#print axioms opening_touch
#print axioms pair_write_classification
#print axioms terminal_background_agreement
end AspisRR.Round181
end
