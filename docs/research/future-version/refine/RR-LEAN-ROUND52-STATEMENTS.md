# Round 52 full source statements

All are model theorems, not Rust refinement or a security endpoint.
The surrounding namespace, opens and implicit variables are retained below.

## AspisRR52FirstDefiner.lean (complete source with line numbers)

```lean
   1 import AspisRR51AuthenticationInstance
   2 
   3 /-! First-definer audit. Ordinary prover queries are retained explicitly.
   4 The diagnostic below is not a counterexample to accepted verifier soundness. -/
   5 set_option autoImplicit false
   6 noncomputable section
   7 namespace AspisRR.Round52
   8 open FS FS2 AspisV8PairedCommitment
   9 open AspisV8R19.DuplexFrames AspisV8R19.SourceDuplexStep
  10 open AspisV8R19.MemoizedProgramLaw AspisV8R19.OracleProgramOps
  11 open AspisV8R19.AdaptiveFirstReadLaw AspisV8R19.OracleResampling
  12 open AspisV8R19.UniformStateFirstHit
  13 open AspisRR.Repaired PVSim.Round23 PVSim.Round23.Provenance
  14 open AspisR1
  15 attribute [local instance] Classical.propDecidable
  16 
  17 /-- The first definer is the one classified by the node receipt, not the
  18 current build's annotation. No earlier occurrence reads the same address. -/
  19 theorem node_first_definer (x : Public) (os : List Occurrence) (q : NodeReceipt)
  20     (atReceipt : q.at os) :
  21     ∃ r, FirstAt (runPrefix x os).ledger (q.address x) r ∧
  22       origins (runPrefix x os) (q.address x) = some r.origin ∧
  23       (Owned q.owner r.origin ∨ Reuse q.owner r.origin ∨ Outside r.origin) := by
  24   obtain ⟨found,reported,casesFound,_⟩ := node_receipt_classification x os q atReceipt
  25   have origin : origins (runPrefix x os) (q.address x) = some found := reported
  26   obtain ⟨r,firstAt,same⟩ := (origin_first x os (q.address x) found).mp origin
  27   refine ⟨r,firstAt,?_,?_⟩
  28   · simpa [same] using origin
  29   · simpa [same] using casesFound
  30 
  31 /-- Table presence also recovers this exact first read, independently of tags. -/
  32 theorem table_first_definer (x : Public) (os : List Occurrence) (a : Bytes)
  33     (present : (runPrefix x os).history.table a ≠ none) :
  34     ∃ r, FirstAt (runPrefix x os).ledger a r ∧
  35       origins (runPrefix x os) a = some r.origin :=
  36   table_origin_first x os a present
  37 
  38 /-- A single ordinary node query is legal even under the v2 tree predicate. -/
  39 theorem ordinary_wellformed (x : Public) (h : History) (a b v : State) :
  40     Round49.WellFormedCommit x h (Round49.nodeOnly a b v) ∧
  41       Round50.WellFormedTree x h (Round49.nodeOnly a b v) := by
  42   refine ⟨(Round49.node_only_wellformed x h a b v).1,?_,?_,?_⟩
  43   · intro t l saved
  44     exact False.elim ((Round49.node_only_wellformed x h a b v).2.2 t l saved)
  45   · intro j id t level index le re left right answer pole commit origin hit
  46     cases j with
  47     | zero => simp [SRun.eventAt,Round49.nodeOnly] at hit
  48     | succ j => simp [SRun.eventAt,Round49.nodeOnly] at hit
  49   · intro done id t n rootEvent root hit
  50     cases done with
  51     | zero => simp [SRun.eventAt,Round49.nodeOnly] at hit
  52     | succ j => simp [SRun.eventAt,Round49.nodeOnly] at hit
  53 
  54 /-- Six forbidden outputs cannot cover the 256^32 state space. -/
  55 theorem safe_answer (iv : State) (address : Bytes) :
  56     ∃ v : State, v ≠ iv ∧ ∀ j : Fin 5,
  57       BinRawByteCollisionTargets.pred j address ≠ some v := by
  58   let s : Finset State := insert iv (Finset.univ.image fun j : Fin 5 =>
  59     (BinRawByteCollisionTargets.pred j address).getD iv)
  60   have small : s.card ≤ 6 := by
  61     have h := Finset.card_insert_le iv (Finset.univ.image fun j : Fin 5 =>
  62       (BinRawByteCollisionTargets.pred j address).getD iv)
  63     have h' := Finset.card_image_le (s := (Finset.univ : Finset (Fin 5)))
  64       (f := fun j => (BinRawByteCollisionTargets.pred j address).getD iv)
  65     simp only [Finset.card_univ, Fintype.card_fin] at h'
  66     dsimp [s]
  67     omega
  68   have existsMissing : ∃ v : State, v ∉ s := by
  69     by_contra! allPresent
  70     have sub : (Finset.univ : Finset State) ⊆ s := by
  71       intro v _; exact allPresent v
  72     have bound := Finset.card_le_card sub
  73     rw [Finset.card_univ,state_card] at bound
  74     have large : 6 < 256^32 := by norm_num
  75     omega
  76   obtain ⟨v,missing⟩ := existsMissing
  77   refine ⟨v,?_,?_⟩
  78   · intro eq; subst v; exact missing (Finset.mem_insert_self _ _)
  79   · intro j eq
  80     apply missing
  81     apply Finset.mem_insert_of_mem
  82     exact Finset.mem_image.mpr ⟨j,Finset.mem_univ _,by simp [eq]⟩
  83 
  84 /-- Counterexample to an OWNED-NODE / OUTSIDE / COLLISION exhaustive
  85 first-definer claim under the retained well-formedness predicates. The exact
  86 unrestricted-byte collision event is false; no output-injectivity shortcut. -/
  87 theorem ordinary_first_without_collision (x : Public) (iv a b : State) :
  88     ∃ v : State,
  89       let r := Round49.nodeOnly a b v
  90       let os := [Occurrence.call r]
  91       Round49.WellFormedCommit x Provenance.empty.history r ∧
  92       Round50.WellFormedTree x Provenance.empty.history r ∧
  93       (Round47.drawn x Provenance.empty.history
  94         (Round47.replay x Provenance.empty.history r)).roots = [v] ∧
  95       FirstAt (runPrefix x os).ledger (Fixed.nodeAddress a b)
  96         ⟨Fixed.nodeAddress a b,v,.ordinary 0 0⟩ ∧
  97       origins (runPrefix x os) (Fixed.nodeAddress a b) = some (.ordinary 0 0) ∧
  98       ¬ Outside (.ordinary 0 0) ∧
  99       (∀ k j id t level index, Origin.ordinary 0 0 ≠
 100         .ownedNode k j id t level index) ∧
 101       (∀ t l, ¬ Round49.Saved r t l) ∧
 102       ¬ BinCombinedMerkleCollision.Coll iv 1
 103         ((runPrefix x os).history.log, ()) := by
 104   obtain ⟨v,notIV,notPred⟩ := safe_answer iv (Fixed.nodeAddress a b)
 105   refine ⟨v,(ordinary_wellformed x Provenance.empty.history a b v).1,
 106     (ordinary_wellformed x Provenance.empty.history a b v).2,
 107     Round49.node_only_received x a b v,?_,?_,?_,?_,
 108     (Round49.node_only_wellformed x Provenance.empty.history a b v).2.2,?_⟩
 109   · exact ⟨[],[],rfl,rfl,by simp⟩
 110   · apply (origin_first x _ _ _).mpr
 111     exact ⟨_,⟨[],[],rfl,rfl,by simp⟩,rfl⟩
 112   · simp [Outside]
 113   · intro k j id t level index; simp
 114   · change ¬ FS.hitsBad
 115       (AllAddressCollision.bad iv BinRawByteCollisionTargets.pred 1)
 116       FS.emptyTable [(Fixed.nodeAddress a b,v)]
 117     simp only [FS.hitsBad,FS.emptyTable,true_and,or_false]
 118     rintro ⟨_,eq | old | parsed⟩
 119     · exact notIV eq
 120     · obtain ⟨_,impossible⟩ := old; cases impossible
 121     · obtain ⟨j,address,eq | impossible,hit⟩ := parsed
 122       · subst address; exact notPred j hit
 123       · exact impossible rfl
 124 
 125 #print axioms node_first_definer
 126 #print axioms table_first_definer
 127 #print axioms ordinary_wellformed
 128 #print axioms safe_answer
 129 #print axioms ordinary_first_without_collision
 130 end AspisRR.Round52
 131 end
```
