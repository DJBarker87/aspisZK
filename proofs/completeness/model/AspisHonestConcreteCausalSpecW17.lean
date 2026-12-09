import AspisHonestConcreteCausalW17

/-! W17, part 5b (2 December 2026):
Phase 1, Phase 2a, and Phase 2b causal reply & erased-event invariants for `wAttempt`. -/
set_option autoImplicit false
noncomputable section
namespace AspisRefine.HonestConcreteCompleteW17
open Aeneas Aeneas.Std AspisX1 AspisV8R15.ExactTowerBase AspisWideTower
open AspisPool.AlgorithmicCircleDecoderV7 AspisWide.InitialEncoder
open aspis_statement.pool_v1.pair_forest_semantic_terminal
open AspisRefine.Semantic AspisR1
open FS FS2 FS2.Duplex
open AspisV8R19.SourceDuplexStep AspisV8R19.DuplexFrames
open AspisV8R19.MemoizedProgramLaw AspisV8R19.OracleProgramOps
open AspisR1.OraclePortCompactDraft AspisR1.OraclePortSelectedDraft
open AspisR1.OraclePortStoredDecisionDraftC4 AspisR1.OraclePortStoredExperimentC4
open AspisAcceptance (EW KQ natVec uvecg)
open PVSim.Round23.Provenance
open AspisRR.Repaired
open HonestTranscriptW5 HonestFieldsW5 HonestFinalRowsW5 HonestSemanticReadW5
open HonestOpeningReadW5 HonestStoredW5 HonestRunW5 HonestExistsW5 HonestFrontW5
open HonestMerkleSlotW5 HonestMerkleWireW5 HonestFrontCausalW13
open AspisRefine.IdentifyW6 AspisRefine.ComposeW8 AspisRefine.NonVacuityW12
open AspisRefine.HonestOpeningClaims AspisRefine.HonestOpeningFolds
open AspisRefine.OpeningW10 AspisRefine.OpeningRustW12
open AspisRefine.HonestOpeningCausalW13
open AspisRefine.NodeMerkleW14
open AspisRefine.PublicWitnessW14
open AspisRefine.HonestOpeningCausalW14
open AspisRefine.HonestOpeningCausalW15
open AspisRefine.CompleteV2
open AspisRefine.HonestProviderW15
open AspisRefine.HonestCausalProgsW17
open AspisRefine.HonestExplicitAcceptW17
open AspisRefine.HonestConcreteAttemptW17
open MixedLeafEncoding FoldedLeafCodec HonestPackedOpenings
attribute [local instance] Classical.propDecidable

/-! ### 1. Generic oracle-congruence & `commitFullTreeProg` wrappers -/

theorem eval_done_w17 {α : Type} (H : Bytes → State) (a : α) :
    eval H (Program.done a) = ([], a) := rfl

theorem eval_bind_snd {α β : Type} (H : Bytes → State) (p : Program Bytes State α)
    (f : α → Program Bytes State β) {a : α} (ha : (eval H p).2 = a) :
    (eval H (bind p f)).2 = (eval H (f a)).2 := by
  rw [eval_bind]
  dsimp only
  rw [ha]

theorem prefixOf_H_congr (stored : Bytes) (H₁ H₂ : Bytes → State)
    (pub : LiteralTranscript.Public) (step₁ step₂ : Step) :
    ∀ n,
      (∀ i < n, i ≠ 33 → step₁ i (prefixOf stored H₁ pub step₁ i) = step₂ i (prefixOf stored H₁ pub step₁ i)) →
      (∀ i < n,
        (eval H₁ (LiteralByteSampler.samp i (prefixOf stored H₁ pub step₁ i)
          (rowMsg stored step₁ i (prefixOf stored H₁ pub step₁ i))).toProgram).2 =
        (eval H₂ (LiteralByteSampler.samp i (prefixOf stored H₁ pub step₁ i)
          (rowMsg stored step₁ i (prefixOf stored H₁ pub step₁ i))).toProgram).2) →
      prefixOf stored H₁ pub step₁ n = prefixOf stored H₂ pub step₂ n
  | 0, _, _ => rfl
  | n + 1, hstep, hsamp => by
      have ih := prefixOf_H_congr stored H₁ H₂ pub step₁ step₂ n
        (fun i hi hne => hstep i (by omega) hne)
        (fun i hi => hsamp i (by omega))
      simp only [prefixOf]
      have hmsg : rowMsg stored step₁ n (prefixOf stored H₁ pub step₁ n) =
          rowMsg stored step₂ n (prefixOf stored H₂ pub step₂ n) := by
        rw [← ih]
        unfold rowMsg
        by_cases h33 : n = 33
        · simp [h33]
        · simp [h33, hstep n (by omega) h33]
      have hrep := hsamp n (by omega)
      rw [← hmsg, hrep, ih]

theorem reads_sound_append {pub : AspisRR.Public} {H : Bytes → State} {l1 l2 : List SEvent}
    (h1 : ∀ kv ∈ (l1.flatMap SEvent.erase).flatMap (eventReadsNode AspisRR.RoundKS23.node pub), kv.2 = H kv.1)
    (h2 : ∀ kv ∈ (l2.flatMap SEvent.erase).flatMap (eventReadsNode AspisRR.RoundKS23.node pub), kv.2 = H kv.1) :
    ∀ kv ∈ ((l1 ++ l2).flatMap SEvent.erase).flatMap (eventReadsNode AspisRR.RoundKS23.node pub), kv.2 = H kv.1 := by
  intro kv hkv
  simp only [List.flatMap_append, List.mem_append] at hkv
  exact hkv.elim (h1 kv) (h2 kv)

theorem reads_sound_cons {pub : AspisRR.Public} {H : Bytes → State} {e : SEvent} {l : List SEvent}
    (h1 : ∀ kv ∈ e.erase.flatMap (eventReadsNode AspisRR.RoundKS23.node pub), kv.2 = H kv.1)
    (h2 : ∀ kv ∈ (l.flatMap SEvent.erase).flatMap (eventReadsNode AspisRR.RoundKS23.node pub), kv.2 = H kv.1) :
    ∀ kv ∈ ((e :: l).flatMap SEvent.erase).flatMap (eventReadsNode AspisRR.RoundKS23.node pub), kv.2 = H kv.1 := by
  intro kv hkv
  simp only [List.flatMap_cons, List.flatMap_append, List.mem_append] at hkv
  exact hkv.elim (h1 kv) (h2 kv)

theorem merkleN0_congr (H₁ H₂ : Bytes → State)
    (c1D : Nat → C1) (c2D : Nat → C2) (vD : Nat → Folded) (s : Nat → Nat → State)
    (q : Fin 22 → Fin 262144)
    (hl : ∀ l ≤ 18, ∀ j < 2 ^ (18 - l),
      layerN AspisRR.RoundKS23.node H₁ (fun i => H₁ (BinMerkle32Leaf.leafInput 0x71 (encodeC1 (c1D i)) (bytes (s 0 i)))) l j =
      layerN AspisRR.RoundKS23.node H₂ (fun i => H₂ (BinMerkle32Leaf.leafInput 0x71 (encodeC1 (c1D i)) (bytes (s 0 i)))) l j) :
    merkleN0 AspisRR.RoundKS23.node H₁ c1D c2D vD s q =
    merkleN0 AspisRR.RoundKS23.node H₂ c1D c2D vD s q := by
  unfold merkleN0
  have hsb := slotBytesN_congr AspisRR.RoundKS23.node H₁ H₂ (preimage c1D c2D vD s 0) q 0 (fun m j hm hj =>
    hl m (by omega) j hj)
  congr 1

theorem merkleN1_congr (H₁ H₂ : Bytes → State)
    (c1D : Nat → C1) (c2D : Nat → C2) (vD : Nat → Folded) (s : Nat → Nat → State)
    (q : Fin 22 → Fin 262144)
    (hl : ∀ l ≤ 18, ∀ j < 2 ^ (18 - l),
      layerN AspisRR.RoundKS23.node H₁ (fun i => H₁ (BinMerkle32Leaf.leafInput 0xf1 (encodeC2 (c2D i)) (bytes (s 1 i)))) l j =
      layerN AspisRR.RoundKS23.node H₂ (fun i => H₂ (BinMerkle32Leaf.leafInput 0xf1 (encodeC2 (c2D i)) (bytes (s 1 i)))) l j) :
    merkleN1 AspisRR.RoundKS23.node H₁ c1D c2D vD s q =
    merkleN1 AspisRR.RoundKS23.node H₂ c1D c2D vD s q := by
  unfold merkleN1
  have hsb := slotBytesN_congr AspisRR.RoundKS23.node H₁ H₂ (preimage c1D c2D vD s 1) q 1 (fun m j hm hj =>
    hl m (by omega) j hj)
  congr 1

theorem merkleN2_congr (H₁ H₂ : Bytes → State)
    (c1D : Nat → C1) (c2D : Nat → C2) (vD : Nat → Folded) (s : Nat → Nat → State)
    (q : Fin 22 → Fin 262144)
    (hl : ∀ l ≤ 18, ∀ j < 2 ^ (18 - l),
      layerN AspisRR.RoundKS23.node H₁ (fun i => H₁ (BinMerkle32Leaf.leafInput 0x72 (encodeFolded (vD i)) (bytes (s 2 i)))) l j =
      layerN AspisRR.RoundKS23.node H₂ (fun i => H₂ (BinMerkle32Leaf.leafInput 0x72 (encodeFolded (vD i)) (bytes (s 2 i)))) l j) :
    merkleN2 AspisRR.RoundKS23.node H₁ c1D c2D vD s q =
    merkleN2 AspisRR.RoundKS23.node H₂ c1D c2D vD s q := by
  unfold merkleN2
  have hsb := slotBytesN_congr AspisRR.RoundKS23.node H₁ H₂ (preimage c1D c2D vD s 2) q 2 (fun m j hm hj =>
    hl m (by omega) j hj)
  congr 1

theorem commitFullTreeProg_no_start (node : AspisRR.RoundKS14.Node) (pub : AspisRR.Public)
    (H : Bytes → State) (iid : CommitmentId) (tree : Tree) (tag : Fin 256)
    (payloadFn : Nat → Bytes) (saltFn : Nat → State) :
    findStartRoot ((eval H (commitFullTreeProg node pub iid tree tag payloadFn saltFn)).2.2.flatMap SEvent.erase) = none := by
  have h := commitTreeProg_no_start node pub H iid tree tag payloadFn saltFn 18 0
  unfold commitFullTreeProg
  rw [eval_bind]
  generalize eval H (commitTreeProg node pub iid tree tag payloadFn saltFn 18 0) = t at h ⊢
  simp only [eval_done_w17, List.flatMap_append, List.flatMap_cons, List.flatMap_nil, List.append_nil, SEvent.erase]
  exact h

theorem commitFullTreeProg_findLeaf (node : AspisRR.RoundKS14.Node) (pub : AspisRR.Public)
    (H : Bytes → State) (iid : CommitmentId) (tree : Tree) (tag : Fin 256)
    (payloadFn : Nat → Bytes) (saltFn : Nat → State) (pos : Nat) (hpos : pos < 2 ^ 18) :
    findLeaf tag pos ((eval H (commitFullTreeProg node pub iid tree tag payloadFn saltFn)).2.2.flatMap SEvent.erase) =
      some (payloadFn pos) := by
  have h := commitTreeProg_findLeaf node pub H iid tree tag payloadFn saltFn 18 0 pos (by omega) (by simpa using hpos)
  unfold commitFullTreeProg
  rw [eval_bind]
  generalize eval H (commitTreeProg node pub iid tree tag payloadFn saltFn 18 0) = t at h ⊢
  simp only [eval_done_w17, List.flatMap_append, List.flatMap_cons, List.flatMap_nil, List.append_nil, SEvent.erase]
  exact h

theorem commitFullTreeProg_findLeaf_other (node : AspisRR.RoundKS14.Node) (pub : AspisRR.Public)
    (H : Bytes → State) (iid : CommitmentId) (tree : Tree) (tag tag' : Fin 256)
    (hne : tag ≠ tag') (payloadFn : Nat → Bytes) (saltFn : Nat → State) (pos : Nat) :
    findLeaf tag' pos ((eval H (commitFullTreeProg node pub iid tree tag payloadFn saltFn)).2.2.flatMap SEvent.erase) = none := by
  have h := commitTreeProg_findLeaf_other node pub H iid tree tag tag' hne payloadFn saltFn 18 0 pos
  unfold commitFullTreeProg
  rw [eval_bind]
  generalize eval H (commitTreeProg node pub iid tree tag payloadFn saltFn 18 0) = t at h ⊢
  simp only [eval_done_w17, List.flatMap_append, List.flatMap_cons, List.flatMap_nil, List.append_nil, SEvent.erase]
  exact h

theorem commitFullTreeProg_no_row (node : AspisRR.RoundKS14.Node) (pub : AspisRR.Public)
    (H : Bytes → State) (iid : CommitmentId) (tree : Tree) (tag : Fin 256)
    (payloadFn : Nat → Bytes) (saltFn : Nat → State) (row : Nat) :
    findRowBytes row ((eval H (commitFullTreeProg node pub iid tree tag payloadFn saltFn)).2.2.flatMap SEvent.erase) = none := by
  have h := commitTreeProg_no_row node pub H iid tree tag payloadFn saltFn row 18 0
  unfold commitFullTreeProg
  rw [eval_bind]
  generalize eval H (commitTreeProg node pub iid tree tag payloadFn saltFn 18 0) = t at h ⊢
  simp only [eval_done_w17, List.flatMap_append, List.flatMap_cons, List.flatMap_nil, List.append_nil, SEvent.erase]
  exact h

theorem commitFullTreeProg_eq (node : AspisRR.RoundKS14.Node) (pub : AspisRR.Public)
    (iid : CommitmentId) (tree : Tree) (tag : Fin 256)
    (payloadFn : Nat → Bytes) (saltFn : Nat → State) :
    commitFullTreeProg node pub iid tree tag payloadFn saltFn =
      bind (commitTreeProg node pub iid tree tag payloadFn saltFn 18 0) (fun r =>
        Program.done (r.1, r.2 ++ [SEvent.treeBuilt iid tree 18 0 r.1])) := rfl

theorem commitFullTreeProg_root_eq (node : AspisRR.RoundKS14.Node) (pub : AspisRR.Public)
    (H : Bytes → State) (iid : CommitmentId) (tree : Tree) (tag : Fin 256)
    (payloadFn : Nat → Bytes) (saltFn : Nat → State) :
    (eval H (commitFullTreeProg node pub iid tree tag payloadFn saltFn)).2.1 =
      layerN node H (fun j => H (AspisR1.BinMerkle32Leaf.leafInput tag (payloadFn j) (bytes (saltFn j)))) 18 0 := by
  have heq : ∀ (p : Program Bytes State (State × List SEvent)),
      (eval H (bind p fun r => Program.done (r.1, r.2 ++ [SEvent.treeBuilt iid tree 18 0 r.1]))).2.1 =
      (eval H p).2.1 := fun p => by rw [eval_bind]; rfl
  rw [commitFullTreeProg_eq]
  exact (heq _).trans (commitTreeProg_root_eq node pub H iid tree tag payloadFn saltFn 18 0)

theorem root0OfN_eq (node : AspisRR.RoundKS14.Node) (H : Bytes → State)
    (c1D : Nat → C1) (salts : Nat → Nat → State) :
    root0OfN node H c1D salts =
      layerN node H (fun i => H (BinMerkle32Leaf.leafInput 0x71 (encodeC1 (c1D i)) (bytes (salts 0 i)))) 18 0 := rfl

theorem root1OfN_eq (node : AspisRR.RoundKS14.Node) (H : Bytes → State)
    (c2D : Nat → C2) (salts : Nat → Nat → State) :
    root1OfN node H c2D salts =
      layerN node H (fun i => H (BinMerkle32Leaf.leafInput 0xf1 (encodeC2 (c2D i)) (bytes (salts 1 i)))) 18 0 := rfl

theorem root2OfN_eq (node : AspisRR.RoundKS14.Node) (H : Bytes → State)
    (vD : Nat → Folded) (salts : Nat → Nat → State) :
    root2OfN node H vD salts =
      layerN node H (fun i => H (BinMerkle32Leaf.leafInput 0x72 (encodeFolded (vD i)) (bytes (salts 2 i)))) 18 0 := rfl

theorem layerN_congr_fn (node : AspisRR.RoundKS14.Node) (H : Bytes → State)
    (f g : Nat → State) (hfg : ∀ i, f i = g i) (n j : Nat) :
    layerN node H f n j = layerN node H g n j := by
  induction n generalizing j with
  | zero => exact hfg j
  | succ n ih => simp only [layerN, ih]

theorem commitFullTreeProg_root0 (node : AspisRR.RoundKS14.Node) (pub : AspisRR.Public)
    (H : Bytes → State) (k : Nat) (c1D : Nat → C1) (salts : Nat → Nat → State) :
    (eval H (commitFullTreeProg node pub ⟨k, 0⟩ .C1 0x71
      (fun i => encodeC1 (c1D i)) (salts 0))).2.1 =
      root0OfN node H c1D salts := by
  rw [commitFullTreeProg_root_eq, root0OfN_eq]

theorem commitFullTreeProg_root1 (node : AspisRR.RoundKS14.Node) (pub : AspisRR.Public)
    (H : Bytes → State) (k : Nat) (c2D : Nat → C2) (salts : Nat → Nat → State) :
    (eval H (commitFullTreeProg node pub ⟨k, 1⟩ .C2 0xf1
      (fun i => encodeC2 (c2D i)) (salts 1))).2.1 =
      root1OfN node H c2D salts := by
  rw [commitFullTreeProg_root_eq, root1OfN_eq]

theorem commitFullTreeProg_root2 (node : AspisRR.RoundKS14.Node) (pub : AspisRR.Public)
    (H : Bytes → State) (k : Nat) (vD : Nat → Folded) (salts : Nat → Nat → State) :
    (eval H (commitFullTreeProg node pub ⟨k, 2⟩ .folded 0x72
      (fun i => encodeFolded (vD i)) (salts 2))).2.1 =
      root2OfN node H vD salts := by
  rw [commitFullTreeProg_root_eq, root2OfN_eq]

/-! ### 2. Phase 1 causal spec -/


end AspisRefine.HonestConcreteCompleteW17
