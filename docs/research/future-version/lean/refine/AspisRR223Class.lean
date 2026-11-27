import AspisRR215Count
import AspisRR216Count

/-! Round 223, item 2: the classification of the entries of the `genN` log by origin, down to the
shape of every honest-origin address.

Round 193's `entry_ownerN` (in its Round 196 form, the fixture of the endpoint) places each entry of the log of `genN tape C D` in an adversary block,
in the sampler segment or the simulator segment of one honest call `m < n`, or in the terminal
verifier's tail.  This module adds the shape of the address of an honest-origin entry:

* sampler segment: the address is not live (`liveB`), that is it has `SamplerShape` or
  `LeafShape` (`sampler_live`); `decFinal` rejects it at every table;
* simulator segment of call `m` (history `h`, root `c1 = indexedValue (saltsN tape h) (baseN m) H 18 0`,
  public data `Round155.fixedPublic`): the address is a leaf address (`LeafShape`), a tree-node
  address whose left child is the answer of an entry of the log (`NodeAddr`), a challenge input
  (`ChalShape`), or the read at index `i` of the WHOLE log
  is the step of a chain `ChainAt Round155.fixedPublic log c1 Round87.payload k i u` at a phase
  `k <= 71`: the honest chain, in the same log as the forged chain of
  `genN_forged_rows_chained_PL`.

Nothing here constrains what the adversary submits or queries; the adversary's entries are
classified by origin only.  No probability is bounded. -/
set_option autoImplicit false
noncomputable section
namespace AspisRR.Round223
open FS FS2 AspisV8PairedCommitment AspisR1
open AspisV8R19.DuplexFrames AspisV8R19.SourceDuplexStep
open AspisV8R19.MemoizedProgramLaw AspisV8R19.OracleProgramOps
open AspisV8R19.OracleResampling AspisRR.Repaired AspisRR.Operational AspisRR.VisitTrace
open PVSim.Round23 PVSim.Round23.Provenance
open OraclePortStoredExperimentC4
open AspisRR.Round215 AspisRR.Round216
attribute [local instance] Classical.propDecidable

/-- A tree-node address whose left child is the answer of an entry of the log `L`. -/
def NodeAddr (L : List (Bytes × State)) (b : Bytes) : Prop :=
  ∃ (l r : State) (c : Bytes), b = Fixed.nodeAddress l r ∧ (c, l) ∈ L

theorem NodeAddr.mono {L L' : List (Bytes × State)} (h : ∀ q ∈ L, q ∈ L') {b : Bytes}
    (n : NodeAddr L b) : NodeAddr L' b := by
  obtain ⟨l, r, c, e, m⟩ := n
  exact ⟨l, r, c, e, h _ m⟩

theorem indexedLog_class (σ : Leaf → Nat → State) (b : Leaf) (K : Bytes → State) :
    ∀ n i, ∀ q ∈ Round163Core.indexedLog σ b K n i,
      LeafShape q.1 ∨ NodeAddr (Round163Core.indexedLog σ b K n i) q.1 := by
  intro n
  induction n with
  | zero =>
    intro i q hq
    simp only [Round163Core.indexedLog, List.mem_singleton] at hq
    subst hq
    exact Or.inl (indexedAddress_leafShape σ b i)
  | succ n ih =>
    intro i q hq
    simp only [Round163Core.indexedLog, List.mem_append, List.mem_singleton] at hq
    rcases hq with (hq | hq) | hq
    · rcases ih _ q hq with h | h
      · exact Or.inl h
      · refine Or.inr (h.mono ?_)
        intro x hx
        simp only [Round163Core.indexedLog, List.mem_append]
        exact Or.inl (Or.inl hx)
    · rcases ih _ q hq with h | h
      · exact Or.inl h
      · refine Or.inr (h.mono ?_)
        intro x hx
        simp only [Round163Core.indexedLog, List.mem_append]
        exact Or.inl (Or.inr hx)
    · subst hq
      obtain ⟨c, hc⟩ := indexedValue_mem σ b K n (2 * i)
      refine Or.inr ⟨_, _, c, rfl, ?_⟩
      simp only [Round163Core.indexedLog, List.mem_append]
      exact Or.inl (Or.inl hc)

/-- The chain of the honest call, embedded in a larger log at the index of its read. -/
theorem joint_chain_embed (σ : Leaf → Nat → State) (b : Leaf) (K : Bytes → State) (x : Public)
    (A B : List (Bytes × State)) (k : Nat) (hk : k ≤ 71) :
    Round77.ChainAt x ((A ++ Round163Core.jointLog σ b 18 K x) ++ B)
      (Round163Core.indexedValue σ b K 18 0) Round87.payload k
      (A.length + ((Round163Core.indexedLog σ b K 18 0).length + k))
      (Round77.buildState K x (Round163Core.indexedValue σ b K 18 0) Round87.payload k) := by
  have ch := Round87.build_chain_prefix K x (Round163Core.indexedValue σ b K 18 0)
    Round87.payload k 71 hk (by omega)
  have c1 := Round87.chain_prepend x (Round163Core.indexedLog σ b K 18 0) _
    (Round163Core.indexedValue σ b K 18 0) Round87.payload k k _ ch
  have c2 := Round77.chain_append x
    (Round163Core.indexedLog σ b K 18 0 ++
      Round77.buildLog K x (Round163Core.indexedValue σ b K 18 0) Round87.payload 71)
    [(Fixed.challengeInput (Round77.buildState K x (Round163Core.indexedValue σ b K 18 0)
        Round87.payload 71),
      K (Fixed.challengeInput (Round77.buildState K x (Round163Core.indexedValue σ b K 18 0)
        Round87.payload 71))),
     (Round163Core.indexedAddress σ b 0, K (Round163Core.indexedAddress σ b 0)),
     (Round163Core.indexedAddress σ b 1, K (Round163Core.indexedAddress σ b 1))]
    _ Round87.payload k _ _ c1
  have c3 := Round87.chain_prepend x A _ (Round163Core.indexedValue σ b K 18 0)
    Round87.payload k _ _ c2
  have c4 := Round77.chain_append x (A ++ Round163Core.jointLog σ b 18 K x) B _ Round87.payload k _ _ c3
  simpa only [Round163Core.jointLog] using c4

theorem mem_whole {α : Type} (I Bd T A B : List α) (x : α) (hx : x ∈ I) :
    x ∈ (A ++ ((I ++ Bd) ++ T)) ++ B := by simp [hx]

/-- The shape of the address of an entry of one honest call's simulator log, placed in a larger
log. -/
theorem joint_class (σ : Leaf → Nat → State) (b : Leaf) (K : Bytes → State) (x : Public)
    (A B : List (Bytes × State)) (j : Nat) (a : Bytes) (u : State)
    (hit : (Round163Core.jointLog σ b 18 K x)[j]? = some (a, u)) :
    LeafShape a ∨ NodeAddr ((A ++ Round163Core.jointLog σ b 18 K x) ++ B) a ∨ ChalShape a ∨
      ∃ k, k ≤ 71 ∧
        Round77.ChainAt x ((A ++ Round163Core.jointLog σ b 18 K x) ++ B)
          (Round163Core.indexedValue σ b K 18 0) Round87.payload k (A.length + j) u := by
  have midlen := Round77.build_length K x (Round163Core.indexedValue σ b K 18 0) Round87.payload 71
  simp only [Round163Core.jointLog, List.append_assoc] at hit
  generalize hL : (Round163Core.indexedLog σ b K 18 0).length = L at hit
  by_cases pre : j < L
  · rw [List.getElem?_append_left (by rw [hL]; exact pre)] at hit
    rcases indexedLog_class σ b K 18 0 _ (List.mem_of_getElem? hit) with h | h
    · exact Or.inl h
    · refine Or.inr (Or.inl (h.mono ?_))
      intro x hx
      exact mem_whole _ _ _ _ _ x hx
  · have h1 : L ≤ j := by omega
    rw [List.getElem?_append_right (by rw [hL]; exact h1)] at hit
    rw [hL] at hit
    by_cases mid : j - L < 72
    · have h2 : j - L < (Round77.buildLog K x (Round163Core.indexedValue σ b K 18 0)
          Round87.payload 71).length := by rw [midlen]; omega
      rw [List.getElem?_append_left h2] at hit
      obtain ⟨le, value, -⟩ := Round87.build_read K x (Round163Core.indexedValue σ b K 18 0)
        Round87.payload 71 _ a u hit
      refine Or.inr (Or.inr (Or.inr ⟨j - L, le, ?_⟩))
      have emb := joint_chain_embed σ b K x A B (j - L) le
      rw [hL] at emb
      have e : A.length + j = A.length + (L + (j - L)) := by omega
      rw [e, value]
      exact emb
    · have h2 : (Round77.buildLog K x (Round163Core.indexedValue σ b K 18 0)
          Round87.payload 71).length ≤ j - L := by rw [midlen]; omega
      rw [List.getElem?_append_right h2] at hit
      simp only [midlen] at hit
      have bound := (List.getElem?_eq_some_iff.mp hit).1
      simp only [List.length_cons, List.length_nil] at bound
      have casesI : j - L - (71 + 1) = 0 ∨ j - L - (71 + 1) = 1 ∨ j - L - (71 + 1) = 2 := by
        omega
      rcases casesI with e | e | e
      · rw [e] at hit
        cases Option.some.inj hit
        exact Or.inr (Or.inr (Or.inl ⟨_, rfl⟩))
      · rw [e] at hit
        cases Option.some.inj hit
        exact Or.inl (indexedAddress_leafShape σ b 0)
      · rw [e] at hit
        cases Option.some.inj hit
        exact Or.inl (indexedAddress_leafShape σ b 1)

#print axioms indexedLog_class
#print axioms joint_chain_embed
#print axioms joint_class
end AspisRR.Round223
end
