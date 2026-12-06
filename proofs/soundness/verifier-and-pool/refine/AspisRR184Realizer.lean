import AspisRR183Reference

set_option autoImplicit false
noncomputable section
namespace AspisRR.Round184
open FS FS2 AspisV8PairedCommitment AspisR1
open AspisV8R19.DuplexFrames AspisV8R19.SourceDuplexStep
open AspisV8R19.MemoizedProgramLaw AspisV8R19.OracleProgramOps
open AspisV8R19.OracleResampling
open PVSim.Round23
attribute [local instance] Classical.propDecidable

/-- A tree evaluated under `K` is unchanged under any `K'` that agrees with `K`
on the tree's own read log: values, log and the child-guard list. -/
theorem indexed_congr (σ : Leaf → Nat → State) (b : Leaf) (K K' : Bytes → State) (n : Nat) :
    ∀ i, (∀ e ∈ Round163Core.indexedLog σ b K n i, K' e.1 = e.2) →
      Round163Core.indexedValue σ b K' n i = Round163Core.indexedValue σ b K n i ∧
      Round174.childGuards σ b K' n i = Round174.childGuards σ b K n i := by
  induction n with
  | zero =>
    intro i h
    refine ⟨?_, rfl⟩
    simp only [Round163Core.indexedValue]
    exact h (Round163Core.indexedAddress σ b i, K (Round163Core.indexedAddress σ b i))
      (by simp only [Round163Core.indexedLog, List.mem_singleton])
  | succ n ih =>
    intro i h
    have left := ih (2*i) (fun e he => h e (by
      simp only [Round163Core.indexedLog, List.mem_append]; exact Or.inl (Or.inl he)))
    have right := ih (2*i+1) (fun e he => h e (by
      simp only [Round163Core.indexedLog, List.mem_append]; exact Or.inl (Or.inr he)))
    refine ⟨?_, ?_⟩
    · have last := h (Fixed.nodeAddress (Round163Core.indexedValue σ b K n (2*i))
          (Round163Core.indexedValue σ b K n (2*i+1)),
          Round163Core.indexedValue σ b K (n+1) i) (by
        simp only [Round163Core.indexedLog, List.mem_append, List.mem_singleton, or_true])
      simp only [Round163Core.indexedValue, left.1, right.1] at last ⊢
      exact last
    · simp only [Round174.childGuards, left.1, left.2, right.2]

/-- Entries of a sampler log are a function of the oracle on the logged inputs. -/
theorem sample_log_congr (tape : Nat → State) (K K' : Bytes → State) (a : Nat)
    (h : ∀ e ∈ Round168.Fixed.sampleLog tape K a, K' e.1 = e.2) :
    Round168.Fixed.sampleLog tape K' a = Round168.Fixed.sampleLog tape K a := by
  unfold Round168.Fixed.sampleLog at h ⊢
  have top : K' [] = K [] := h ([], K []) (by simp only [List.mem_append, List.mem_singleton, or_true])
  have inner : ∀ z ∈ Round168.Fixed.inputs tape a, K' z = K z := by
    intro z hz
    exact h (z, K z) (by
      simp only [List.mem_append, List.mem_map]
      exact Or.inl ⟨z, hz, rfl⟩)
  have same : (Round168.Fixed.inputs tape a).map (fun z => (z, K' z)) =
      (Round168.Fixed.inputs tape a).map (fun z => (z, K z)) :=
    List.map_congr_left (fun z hz => by rw [inner z hz])
  rw [top, same]

/-- If `K'` agrees with `K` on the whole honest-pair log of `K`, both calls'
tracks and histories at `K'` are those at `K`. -/
theorem histories_congr (tape : Nat → State) (K K' : Bytes → State)
    (h : ∀ e ∈ Round174.pairLog tape K, K' e.1 = e.2) :
    Round168.Fixed.firstHistory tape K' = Round168.Fixed.firstHistory tape K ∧
    Round168.Fixed.firstTrack tape K' = Round168.Fixed.firstTrack tape K ∧
    Round168.Fixed.nextHistory tape K' = Round168.Fixed.nextHistory tape K ∧
    Round168.Fixed.secondTrack tape K' = Round168.Fixed.secondTrack tape K := by
  have mem0 : ∀ e ∈ Round168.Fixed.sampleLog tape K 0, e ∈ Round174.pairLog tape K := by
    intro e he
    unfold Round174.pairLog
    simp only [List.mem_append]
    exact Or.inl (Or.inl (Or.inl he))
  have mem1 : ∀ e ∈ Round168.Fixed.sampleLog tape K 1, e ∈ Round174.pairLog tape K := by
    intro e he
    unfold Round174.pairLog
    simp only [List.mem_append]
    exact Or.inl (Or.inr he)
  have s0 := sample_log_congr tape K K' 0 (fun e he => h e (mem0 e he))
  have s1 := sample_log_congr tape K K' 1 (fun e he => h e (mem1 e he))
  have fh : Round168.Fixed.firstHistory tape K' = Round168.Fixed.firstHistory tape K := by
    simp only [Round168.Fixed.firstHistory, Round168.Fixed.sampled, s0]
  have ft : Round168.Fixed.firstTrack tape K' = Round168.Fixed.firstTrack tape K := by
    unfold Round168.Fixed.firstTrack
    rw [fh]
    apply Round182.eval_agrees_on_log
    intro e he
    have inLog : e ∈ Round174.pairLog tape K := by
      unfold Round174.pairLog
      simp only [List.mem_append]
      exact Or.inl (Or.inl (Or.inr he))
    rw [h e inLog]
    exact FS.eval_consistent K _ e he
  have af : Round168.Fixed.afterFirst tape K' = Round168.Fixed.afterFirst tape K := by
    simp only [Round168.Fixed.afterFirst, ft]
  have nh : Round168.Fixed.nextHistory tape K' = Round168.Fixed.nextHistory tape K := by
    simp only [Round168.Fixed.nextHistory, Round168.Fixed.sampled, s1, af]
  have st : Round168.Fixed.secondTrack tape K' = Round168.Fixed.secondTrack tape K := by
    unfold Round168.Fixed.secondTrack
    rw [nh]
    apply Round182.eval_agrees_on_log
    intro e he
    have inLog : e ∈ Round174.pairLog tape K := by
      unfold Round174.pairLog
      simp only [List.mem_append]
      exact Or.inr he
    rw [h e inLog]
    exact FS.eval_consistent K _ e he
  exact ⟨fh, ft, nh, st⟩

theorem salt_at_congr (tape : Nat → State) (K K' : Bytes → State)
    (h : ∀ e ∈ Round174.pairLog tape K, K' e.1 = e.2) (b : Leaf) :
    Round168.Fixed.saltAt tape K' b = Round168.Fixed.saltAt tape K b := by
  obtain ⟨fh, _, nh, _⟩ := histories_congr tape K K' h
  simp only [Round168.Fixed.saltAt, Round168.Fixed.historyFor, fh, nh]

theorem tree_log_in_pair (tape : Nat → State) (K : Bytes → State) (a : Fin 2) :
    ∀ e ∈ Round163Core.indexedLog (Round168.Fixed.saltAt tape K (Round156.base a.val))
      (Round156.base a.val) K 18 0, e ∈ Round174.pairLog tape K := by
  intro e he
  rw [Round174.honest_pair_phases]
  fin_cases a
  · simp only [List.mem_append]
    exact Or.inl (Or.inl (Or.inr (Or.inl (Or.inl he))))
  · simp only [List.mem_append]
    exact Or.inr (Or.inl (Or.inl he))

theorem semantic_congr (K K' : Bytes → State) (x : Public) (r : State)
    (h : ∀ e ∈ Round173.semanticLog K x r, K' e.1 = e.2) :
    Round173.semanticLog K' x r = Round173.semanticLog K x r := by
  have agree := Round182.eval_agrees_on_log (Round173.semanticPhase x r) K K' (by
    intro e he
    rw [Round173.semantic_phase_eval] at he
    rw [h e he]
    exact FS.eval_consistent K (Round173.semanticPhase x r) e (by
      rw [Round173.semantic_phase_eval]; exact he))
  have l := congrArg Prod.fst agree
  rw [Round173.semantic_phase_eval, Round173.semantic_phase_eval] at l
  exact l

/-- Everything the public reference reads from the oracle at a completion is
determined by the honest-pair view: the two roots, the public background and
the full guard grammar agree at any two completions with the same view log. -/
theorem reference_data_congr (seeds : Round168.SeedTape) (K K' : Bytes → State)
    (labels : Fin Round174.B → State)
    (h : ∀ e ∈ Round174.pairLog (Round168.expand seeds) K, K' e.1 = e.2) :
    Round181.actualRoots seeds K' = Round181.actualRoots seeds K ∧
    Round181.publicBackground K' (Round181.actualRoots seeds K') =
      Round181.publicBackground K (Round181.actualRoots seeds K) ∧
    ∀ input, Round181.fullDanger seeds K' labels input ↔ Round181.fullDanger seeds K labels input := by
  have hsalt := salt_at_congr (Round168.expand seeds) K K' h
  have hroot : ∀ a : Fin 2, Round181.actualRoots seeds K' a = Round181.actualRoots seeds K a := by
    intro a
    unfold Round181.actualRoots Round168.Fixed.indexedValue
    rw [hsalt]
    exact (indexed_congr _ _ K K' 18 0 (fun e he => h e (tree_log_in_pair _ K a e he))).1
  have hroots : Round181.actualRoots seeds K' = Round181.actualRoots seeds K := funext hroot
  have pub := Round181.public_entries_in_pair seeds K
  have sem : ∀ a : Fin 2, Round173.semanticLog K' Round155.fixedPublic (Round181.actualRoots seeds K a) =
      Round173.semanticLog K Round155.fixedPublic (Round181.actualRoots seeds K a) := by
    intro a
    apply semantic_congr
    intro e he
    apply h
    apply pub
    unfold Round181.publicEntries
    simp only [List.mem_append]
    fin_cases a
    · exact Or.inl (Or.inr he)
    · exact Or.inr he
  have top : K' [] = K [] := by
    have mem : ([], K []) ∈ Round174.pairLog (Round168.expand seeds) K := by
      apply pub
      unfold Round181.publicEntries
      simp only [List.mem_append, List.mem_singleton, true_or]
    exact h _ mem
  refine ⟨hroots, ?_, ?_⟩
  · unfold Round181.publicBackground Round181.publicEntries
    rw [hroots, top, sem 0, sem 1]
  · intro input
    unfold Round181.fullDanger
    simp only [Round176.treeTouch, hsalt]
    constructor
    · rintro (a | a | ⟨a, value, hv, hb⟩)
      · exact Or.inl a
      · exact Or.inr (Or.inl a)
      · refine Or.inr (Or.inr ⟨a, value, ?_, hb⟩)
        have cg := (indexed_congr _ _ K K' 18 0 (fun e he => h e (tree_log_in_pair _ K a e he))).2
        rw [cg] at hv
        exact hv
    · rintro (a | a | ⟨a, value, hv, hb⟩)
      · exact Or.inl a
      · exact Or.inr (Or.inl a)
      · refine Or.inr (Or.inr ⟨a, value, ?_, hb⟩)
        have cg := (indexed_congr _ _ K K' 18 0 (fun e he => h e (tree_log_in_pair _ K a e he))).2
        rw [cg]
        exact hv

/-- Realizer independence of `referenceAt` (obligation 1 of round 183): two
completions of the staged table that give the same honest-pair view give the same
reference. No premise on the salt vector, labels, suffix or budgets. -/
theorem reference_realizer_independent {O : Type} (coins : Fin Round168.coinCount)
    (salt : Fin Round168.Fixed.N → State) (labels : Fin Round174.B → State)
    (post : Reply → Reply → Program Bytes State O) (Q W : Nat) (H H' : Bytes → State)
    (same : eval (complete (Round174.stagedTable coins salt labels) H')
        (Round174.honestPair (Round168.expand (Round168.decodeCoins coins))) =
      eval (complete (Round174.stagedTable coins salt labels) H)
        (Round174.honestPair (Round168.expand (Round168.decodeCoins coins)))) :
    Round183.referenceAt coins salt labels post Q W H' =
      Round183.referenceAt coins salt labels post Q W H := by
  set K := complete (Round174.stagedTable coins salt labels) H with hK
  set K' := complete (Round174.stagedTable coins salt labels) H' with hK'
  have logs : Round174.pairLog (Round168.expand (Round168.decodeCoins coins)) K' =
      Round174.pairLog (Round168.expand (Round168.decodeCoins coins)) K := by
    rw [Round174.honest_pair_eval, Round174.honest_pair_eval] at same
    exact (Prod.mk.inj same).1
  have agree : ∀ e ∈ Round174.pairLog (Round168.expand (Round168.decodeCoins coins)) K,
      K' e.1 = e.2 := by
    intro e he
    rw [← logs] at he
    have consistent := FS.eval_consistent K' (Round174.honestPair
      (Round168.expand (Round168.decodeCoins coins))) e (by
        rw [Round174.honest_pair_eval]; exact he)
    exact consistent.symm
  obtain ⟨hroots, hback, hdanger⟩ :=
    reference_data_congr (Round168.decodeCoins coins) K K' labels agree
  unfold Round183.referenceAt
  simp only []
  rw [← hK, ← hK', hback, hroots]
  simp only [hdanger]

/-- The honest-pair view reference is the reference at any realizing completion. -/
theorem view_reference_eq {O : Type} (coins : Fin Round168.coinCount)
    (salt : Fin Round168.Fixed.N → State) (labels : Fin Round174.B → State)
    (post : Reply → Reply → Program Bytes State O) (Q W : Nat) (H : Bytes → State) :
    Round183.viewReference coins salt labels post Q W
      (eval (complete (Round174.stagedTable coins salt labels) H)
        (Round174.honestPair (Round168.expand (Round168.decodeCoins coins)))) =
      Round183.referenceAt coins salt labels post Q W H := by
  have realized : ∃ H', eval (complete (Round174.stagedTable coins salt labels) H')
      (Round174.honestPair (Round168.expand (Round168.decodeCoins coins))) =
      eval (complete (Round174.stagedTable coins salt labels) H)
      (Round174.honestPair (Round168.expand (Round168.decodeCoins coins))) := ⟨H, rfl⟩
  unfold Round183.viewReference
  rw [dif_pos realized]
  exact reference_realizer_independent coins salt labels post Q W _ _ realized.choose_spec

#print axioms indexed_congr
#print axioms histories_congr
#print axioms reference_data_congr
#print axioms reference_realizer_independent
#print axioms view_reference_eq
end AspisRR.Round184
end
