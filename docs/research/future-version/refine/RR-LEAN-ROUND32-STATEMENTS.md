# Round 32 complete source statements and definitions

All results below are mathematical/model theorems. None is an emitted-source refinement or an RR_honest endpoint. Every theorem, including its complete hypothesis list, is reproduced with original file line numbers; definitions used by the new statements are included. Imported contracts are classified in RR-LEAN-ROUND21.md, Round 32.

## AspisRR32CompletionCounterexample.lean

SHA256 `67d6dcdb2c3320e9c987d9f4a4fdcb97602361d745f43d467863204626edb50b`. Clean X20 attempt `RR32-save-counterexample-2`.

Declaration locations:

- `old_allows_root_label_change`: `docs/research/future-version/lean/refine/AspisRR32CompletionCounterexample.lean:13`. Model/data interface only; its specific scope and exclusions are described in the source and the round record.
- `repaired_rejects_root_change`: `docs/research/future-version/lean/refine/AspisRR32CompletionCounterexample.lean:39`. Model/data interface only; its specific scope and exclusions are described in the source and the round record.

```lean
  1 import AspisRR32ImmutableCompletion
  2 
  3 /-! Save-only witness for the old interface defect. The simulator retains
  4 its incoming table and has no oracle/programming/installation activity. -/
  5 set_option autoImplicit false
  6 noncomputable section
  7 namespace AspisRR.Repaired
  8 open AspisV8R19.DuplexFrames AspisV8R19.SourceDuplexStep
  9 variable {Tape : Type}
 10 
 11 /-- The OLD interface permits different roots AND labels under one id.
 12 This is a counterexample to the old implication, not to the repaired law. -/
 13 theorem old_allows_root_label_change (tape : Tape) (id : CommitmentId)
 14     (r s v w : State) (i j : Nat) (different : r ≠ s) :
 15     ImmutableCompletion (abortSimulator tape)
 16       (fun _ _ _ => [.save id r i v, .save id s j w]) := by
 17   intro x h ow member positive
 18   simp only [abortSimulator, List.mem_singleton] at member
 19   subst ow
 20   refine ⟨?_, ?_, ?_, ?_, ?_⟩
 21   · intro pre post id' root pos a value eq
 22     dsimp only at eq
 23     have hm : CompletionEvent.install id' root pos a value ∈
 24         [CompletionEvent.save id r i v, CompletionEvent.save id s j w] := by
 25       rw [eq]
 26       simp
 27     simp at hm
 28   · intro id' root pos value value' first second
 29     dsimp only at first second
 30     simp only [List.mem_cons, List.mem_singleton, CompletionEvent.save.injEq] at first second
 31     rcases first with first | first <;> rcases second with second | second <;> aesop
 32 
 33   · simp [installed]
 34   · intro av hm
 35     simp [AspisRR.Repaired.abortRecord, AspisRR.Fixed.abortRecord] at hm
 36   · simp [AspisRR.Repaired.abortRecord, AspisRR.Fixed.abortRecord, completionStep]
 37 
 38 /-- The new root guard excludes the SAME simulator and save trace. -/
 39 theorem repaired_rejects_root_change (tape : Tape) (x : Public) (h : History)
 40     (id : CommitmentId) (r s v w : State) (i j : Nat) (different : r ≠ s) :
 41     ¬ ImmutableCompletion32 (abortSimulator tape)
 42       (fun _ _ _ => [.save id r i v, .save id s j w]) := by
 43   intro good
 44   have roots := (good.2 x h (AspisRR.Repaired.abortRecord tape h,1) (by simp [abortSimulator]) (by norm_num)).1
 45   exact changed_root_fails id r s v w i j different roots
 46 
 47 #check @old_allows_root_label_change
 48 #print axioms old_allows_root_label_change
 49 #print axioms repaired_rejects_root_change
 50 end AspisRR.Repaired
 51 end
```

## AspisRR32CoreRegion.lean

SHA256 `b962eb7c652b8014fcb76dfdddc9d5fedef5d71798e38561364776fe40cbb3ab`. Clean X20 attempt `RR32-region-3`.

Declaration locations:

- `coreTerms`: `docs/research/future-version/lean/refine/AspisRR32CoreRegion.lean:13`. Model/data interface only; its specific scope and exclusions are described in the source and the round record.
- `coreBound`: `docs/research/future-version/lean/refine/AspisRR32CoreRegion.lean:17`. Model/data interface only; its specific scope and exclusions are described in the source and the round record.
- `coreMargin`: `docs/research/future-version/lean/refine/AspisRR32CoreRegion.lean:21`. Model/data interface only; its specific scope and exclusions are described in the source and the round record.
- `campaignPoleFactor_positive`: `docs/research/future-version/lean/refine/AspisRR32CoreRegion.lean:24`. Model/data interface only; its specific scope and exclusions are described in the source and the round record.
- `core_region_iff`: `docs/research/future-version/lean/refine/AspisRR32CoreRegion.lean:31`. Model/data interface only; its specific scope and exclusions are described in the source and the round record.
- `core_normalised_iff`: `docs/research/future-version/lean/refine/AspisRR32CoreRegion.lean:42`. Model/data interface only; its specific scope and exclusions are described in the source and the round record.
- `core_collision_iff`: `docs/research/future-version/lean/refine/AspisRR32CoreRegion.lean:51`. Model/data interface only; its specific scope and exclusions are described in the source and the round record.

```lean
  1 import AspisRR32PoleCap
  2 import AspisRowStarts40
  3 import BinCombinedMerkleCollision
  4 
  5 /-! Exact ARITHMETIC domain for the known KS component. This is NOT the
  6 RR_honest region: reuse, WH and hybrid errors must still be subtracted.
  7 No probability/event inequality is a hypothesis or a conclusion here. -/
  8 set_option autoImplicit false
  9 noncomputable section
 10 namespace AspisRR.Round32
 11 open AspisR1
 12 
 13 def coreTerms (Q_H : Nat) : ℚ :=
 14   (Q_H : ℚ) * AspisPerStep.RowStarts.capMax + AspisRowStarts40.verifierCharge40 +
 15     1/(2:ℚ)^126 + 1/(2:ℚ)^454
 16 
 17 def coreBound (Q_H Q_P c poleCap : Nat) : ℚ :=
 18   campaignPoleFactor poleCap Q_P *
 19     (coreTerms Q_H + BinCombinedMerkleCollision.kappa (Q_H + Q_P*c + 1111))
 20 
 21 def coreMargin (Q_H Q_P poleCap : Nat) : ℚ :=
 22   (((Q_H : ℚ) + 1) / (2:ℚ)^100) / campaignPoleFactor poleCap Q_P - coreTerms Q_H
 23 
 24 theorem campaignPoleFactor_positive (poleCap Q_P : Nat)
 25     (range : poleCap * AspisRR.Fixed.reductionMultiplicity < AspisRR.Fixed.rawChallengeCount) :
 26     0 < campaignPoleFactor poleCap Q_P := by
 27   unfold campaignPoleFactor AspisRR.poleFactor
 28   exact pow_pos (inv_pos.mpr (sub_pos.mpr ((deltaBar_lt_one_iff poleCap).2 range))) _
 29 
 30 /-- Every known term is subtracted BEFORE assigning the collision share. -/
 31 theorem core_region_iff (Q_H Q_P c poleCap : Nat)
 32     (range : poleCap * AspisRR.Fixed.reductionMultiplicity < AspisRR.Fixed.rawChallengeCount) :
 33     coreBound Q_H Q_P c poleCap ≤ ((Q_H : ℚ)+1)/(2:ℚ)^100 ↔
 34       BinCombinedMerkleCollision.kappa (Q_H + Q_P*c + 1111) ≤
 35         coreMargin Q_H Q_P poleCap := by
 36   have positive := campaignPoleFactor_positive poleCap Q_P range
 37   unfold coreBound coreMargin
 38   rw [le_sub_iff_add_le, le_div_iff₀ positive]
 39   constructor <;> intro h <;> nlinarith only [h]
 40 
 41 /-- Exact normalisation, including Q_H = 0. -/
 42 theorem core_normalised_iff (Q_H Q_P c poleCap : Nat) :
 43     coreBound Q_H Q_P c poleCap / ((Q_H : ℚ)+1) ≤ 1/(2:ℚ)^100 ↔
 44       coreBound Q_H Q_P c poleCap ≤ ((Q_H : ℚ)+1)/(2:ℚ)^100 := by
 45   have positive : (0 : ℚ) < (Q_H : ℚ)+1 := by positivity
 46   rw [div_le_iff₀ positive]
 47   constructor <;> intro h <;> nlinarith only [h]
 48 
 49 /-- No square-root rounding: this integer/rational inequality is the exact
 50 four-parameter test for the KS component, not for the unfinished endpoint. -/
 51 theorem core_collision_iff (Q_H Q_P c poleCap : Nat) :
 52     BinCombinedMerkleCollision.kappa (Q_H + Q_P*c + 1111) ≤
 53         coreMargin Q_H Q_P poleCap ↔
 54       6 * (((Q_H + Q_P*c + 1111 : Nat) : ℚ))^2 ≤
 55         (2:ℚ)^256 * coreMargin Q_H Q_P poleCap := by
 56   unfold BinCombinedMerkleCollision.kappa
 57   have eq : (256:ℚ)^32 = (2:ℚ)^256 := by norm_num
 58   rw [eq, div_le_iff₀ (by positivity)]
 59   simp only [mul_comm]
 60 
 61 #print axioms campaignPoleFactor_positive
 62 #print axioms core_region_iff
 63 #print axioms core_normalised_iff
 64 #print axioms core_collision_iff
 65 #check @core_region_iff
 66 end AspisRR.Round32
 67 end
```

## AspisRR32ImmutableCompletion.lean

SHA256 `f95f32edbefb99be21b48ce26a9c71789e131ab9d424a7f575f16ba6cf54bbf8`. Clean X20 attempt `RR32-immutable-2`.

Declaration locations:

- `SavedRootUnique`: `docs/research/future-version/lean/refine/AspisRR32ImmutableCompletion.lean:12`. Model/data interface only; its specific scope and exclusions are described in the source and the round record.
- `SavedLabelUnique`: `docs/research/future-version/lean/refine/AspisRR32ImmutableCompletion.lean:16`. Model/data interface only; its specific scope and exclusions are described in the source and the round record.
- `ImmutableCompletion32`: `docs/research/future-version/lean/refine/AspisRR32ImmutableCompletion.lean:19`. Model/data interface only; its specific scope and exclusions are described in the source and the round record.
- `S2Plus32`: `docs/research/future-version/lean/refine/AspisRR32ImmutableCompletion.lean:24`. Model/data interface only; its specific scope and exclusions are described in the source and the round record.
- `S2Plus32_old`: `docs/research/future-version/lean/refine/AspisRR32ImmutableCompletion.lean:30`. Model/data interface only; its specific scope and exclusions are described in the source and the round record.
- `label_unique_of_root_and_old`: `docs/research/future-version/lean/refine/AspisRR32ImmutableCompletion.lean:38`. Model/data interface only; its specific scope and exclusions are described in the source and the round record.
- `changed_root_fails`: `docs/research/future-version/lean/refine/AspisRR32ImmutableCompletion.lean:47`. Model/data interface only; its specific scope and exclusions are described in the source and the round record.
- `changed_label_fails`: `docs/research/future-version/lean/refine/AspisRR32ImmutableCompletion.lean:53`. Model/data interface only; its specific scope and exclusions are described in the source and the round record.
- `source_changed_root_fails`: `docs/research/future-version/lean/refine/AspisRR32ImmutableCompletion.lean:59`. Model/data interface only; its specific scope and exclusions are described in the source and the round record.
- `source_changed_label_fails`: `docs/research/future-version/lean/refine/AspisRR32ImmutableCompletion.lean:73`. Model/data interface only; its specific scope and exclusions are described in the source and the round record.
- `abort_ImmutableCompletion32`: `docs/research/future-version/lean/refine/AspisRR32ImmutableCompletion.lean:87`. Model/data interface only; its specific scope and exclusions are described in the source and the round record.

```lean
  1 import AspisRR23CompletionGuards
  2 
  3 /-! Repair save uniqueness without requiring distinct roots for distinct ids.
  4 The two new laws concern source events, not a security conclusion. -/
  5 set_option autoImplicit false
  6 noncomputable section
  7 namespace AspisRR.Repaired
  8 open AspisV8R19.DuplexFrames AspisV8R19.SourceDuplexStep
  9 variable {Tape : Type}
 10 
 11 /-- One commitment instance fixes one root, across ALL saved positions. -/
 12 def SavedRootUnique (tr : CompletionTrace) : Prop :=
 13   ∀ id r s i j v w, .save id r i v ∈ tr → .save id s j w ∈ tr → r = s
 14 
 15 /-- One position within an instance fixes one label, regardless of root. -/
 16 def SavedLabelUnique (tr : CompletionTrace) : Prop :=
 17   ∀ id r s i v w, .save id r i v ∈ tr → .save id s i w ∈ tr → v = w
 18 
 19 def ImmutableCompletion32 (S : Simulator Tape) (trace : CompletionObserver Tape) : Prop :=
 20   ImmutableCompletion S trace ∧
 21     ∀ x h ow, ow ∈ S x h → 0 < ow.2 →
 22       SavedRootUnique (trace x h ow.1) ∧ SavedLabelUnique (trace x h ow.1)
 23 
 24 def S2Plus32 (S : Simulator Tape)
 25     (spec : Public → History → Law (List (Bytes × State)))
 26     (opened : OpenedObserver Tape) (trace : CompletionObserver Tape) : Prop :=
 27   LeafOnlyProgramming S spec opened trace ∧ OpenedSetBound S opened 22 3 ∧
 28     ImmutableCompletion32 S trace
 29 
 30 theorem S2Plus32_old (S : Simulator Tape)
 31     (spec : Public → History → Law (List (Bytes × State)))
 32     (opened : OpenedObserver Tape) (trace : CompletionObserver Tape)
 33     (good : S2Plus32 S spec opened trace) : S2PlusFixed S spec opened trace :=
 34   ⟨good.1, good.2.1, good.2.2.1⟩
 35 
 36 /-- The label repair follows from the root repair and the old save law.
 37 Consequently an independent label violator satisfying BOTH is impossible. -/
 38 theorem label_unique_of_root_and_old (tr : CompletionTrace)
 39     (roots : SavedRootUnique tr)
 40     (old : ∀ id root pos v w, .save id root pos v ∈ tr →
 41       .save id root pos w ∈ tr → v = w) : SavedLabelUnique tr := by
 42   intro id r s i v w first second
 43   have same := roots id r s i i v w first second
 44   subst s
 45   exact old id r i v w first second
 46 
 47 theorem changed_root_fails (id : CommitmentId) (r s v w : State) (i j : Nat)
 48     (different : r ≠ s) :
 49     ¬ SavedRootUnique [.save id r i v, .save id s j w] := by
 50   intro good
 51   exact different (good id r s i j v w (by simp) (by simp))
 52 
 53 theorem changed_label_fails (id : CommitmentId) (r s v w : State) (i : Nat)
 54     (different : v ≠ w) :
 55     ¬ SavedLabelUnique [.save id r i v, .save id s i w] := by
 56   intro good
 57   exact different (good id r s i v w (by simp) (by simp))
 58 
 59 theorem source_changed_root_fails (source : SourceObserver Tape)
 60     (trace : CompletionObserver Tape) (opened : OpenedObserver Tape)
 61     (attached : CompletionAdmissible source trace opened)
 62     (x : Public) (h : History) (call : JointCall Tape)
 63     (id : CommitmentId) (r s v w : State) (i j : Nat)
 64     (first : .save id r i v ∈ (source x h call).completion)
 65     (second : .save id s j w ∈ (source x h call).completion)
 66     (different : r ≠ s) :
 67     ¬ ImmutableCompletion32 (singletonSimulator call) trace := by
 68   intro good
 69   have unique := (good.2 x h (call,1) (List.mem_singleton_self _) (by norm_num)).1
 70   rw [attached.1] at unique
 71   exact different (unique id r s i j v w first second)
 72 
 73 theorem source_changed_label_fails (source : SourceObserver Tape)
 74     (trace : CompletionObserver Tape) (opened : OpenedObserver Tape)
 75     (attached : CompletionAdmissible source trace opened)
 76     (x : Public) (h : History) (call : JointCall Tape)
 77     (id : CommitmentId) (r s v w : State) (i : Nat)
 78     (first : .save id r i v ∈ (source x h call).completion)
 79     (second : .save id s i w ∈ (source x h call).completion)
 80     (different : v ≠ w) :
 81     ¬ ImmutableCompletion32 (singletonSimulator call) trace := by
 82   intro good
 83   have unique := (good.2 x h (call,1) (List.mem_singleton_self _) (by norm_num)).2
 84   rw [attached.1] at unique
 85   exact different (unique id r s i v w first second)
 86 
 87 theorem abort_ImmutableCompletion32 (tape : Tape) :
 88     ImmutableCompletion32 (abortSimulator tape) (fun _ _ _ => []) := by
 89   refine ⟨(abort_completion_components tape).2.2.2, ?_⟩
 90   intro x h ow member positive
 91   constructor <;> intro id r s i <;> simp [SavedRootUnique, SavedLabelUnique] at *
 92 
 93 #print axioms S2Plus32_old
 94 #print axioms label_unique_of_root_and_old
 95 #print axioms changed_root_fails
 96 #print axioms changed_label_fails
 97 #print axioms source_changed_root_fails
 98 #print axioms source_changed_label_fails
 99 #print axioms abort_ImmutableCompletion32
100 end AspisRR.Repaired
101 end
```

## AspisRR32PoleCap.lean

SHA256 `f8a5a7b531b352193d8952711ea69250d3bc85146d6e18d23d07a68854182f01`. Clean X20 attempt `RR32-pole-2`.

Declaration locations:

- `deltaBar`: `docs/research/future-version/lean/refine/AspisRR32PoleCap.lean:13`. Model/data interface only; its specific scope and exclusions are described in the source and the round record.
- `PoleSetBound`: `docs/research/future-version/lean/refine/AspisRR32PoleCap.lean:16`. Model/data interface only; its specific scope and exclusions are described in the source and the round record.
- `S1Fixed`: `docs/research/future-version/lean/refine/AspisRR32PoleCap.lean:20`. Model/data interface only; its specific scope and exclusions are described in the source and the round record.
- `deltaBar_856`: `docs/research/future-version/lean/refine/AspisRR32PoleCap.lean:24`. Model/data interface only; its specific scope and exclusions are described in the source and the round record.
- `poles_856`: `docs/research/future-version/lean/refine/AspisRR32PoleCap.lean:26`. Model/data interface only; its specific scope and exclusions are described in the source and the round record.
- `S1_856`: `docs/research/future-version/lean/refine/AspisRR32PoleCap.lean:29`. Model/data interface only; its specific scope and exclusions are described in the source and the round record.
- `deltaBar_nonneg`: `docs/research/future-version/lean/refine/AspisRR32PoleCap.lean:33`. Model/data interface only; its specific scope and exclusions are described in the source and the round record.
- `deltaBar_lt_one_iff`: `docs/research/future-version/lean/refine/AspisRR32PoleCap.lean:38`. Model/data interface only; its specific scope and exclusions are described in the source and the round record.
- `deltaBar_1088_range`: `docs/research/future-version/lean/refine/AspisRR32PoleCap.lean:44`. Model/data interface only; its specific scope and exclusions are described in the source and the round record.
- `abort_satisfies_S1`: `docs/research/future-version/lean/refine/AspisRR32PoleCap.lean:50`. Model/data interface only; its specific scope and exclusions are described in the source and the round record.
- `empty_simulator_fails_S1`: `docs/research/future-version/lean/refine/AspisRR32PoleCap.lean:70`. Model/data interface only; its specific scope and exclusions are described in the source and the round record.
- `excess_poles_fail`: `docs/research/future-version/lean/refine/AspisRR32PoleCap.lean:77`. Model/data interface only; its specific scope and exclusions are described in the source and the round record.
- `empty_poles_satisfy`: `docs/research/future-version/lean/refine/AspisRR32PoleCap.lean:87`. Model/data interface only; its specific scope and exclusions are described in the source and the round record.
- `fresh_chi_pole_mass`: `docs/research/future-version/lean/refine/AspisRR32PoleCap.lean:92`. Model/data interface only; its specific scope and exclusions are described in the source and the round record.
- `campaignPoleFactor`: `docs/research/future-version/lean/refine/AspisRR32PoleCap.lean:102`. Model/data interface only; its specific scope and exclusions are described in the source and the round record.

```lean
  1 import AspisRR23TargetGuards
  2 import AspisRRPublicErasureCut
  3 
  4 /-! Parameterised pole allowance. The pole observer still requires the existing
  5 source admissibility contract. No cardinality claim about the client is made. -/
  6 set_option autoImplicit false
  7 noncomputable section
  8 namespace AspisRR.Round32
  9 open AspisRR AspisRR.Fixed AspisRR.Repaired
 10 open AspisV8R19.DuplexFrames AspisV8R19.SourceDuplexStep
 11 open AspisV8R19.MemoizedProgramLaw
 12 
 13 def deltaBar (poleCap : Nat) : ℚ :=
 14   (poleCap : ℚ) * reductionMultiplicity / rawChallengeCount
 15 
 16 def PoleSetBound {K : Type} (poleCap : Nat) (poles : AspisRR.Repaired.PoleObserver K) : Prop :=
 17   ∀ x w h lambda, AspisR1.LiteralProtocol.relation x w →
 18     (poles w h lambda).card ≤ poleCap
 19 
 20 def S1Fixed (poleCap : Nat) (S : AspisRR.Simulator) (real : RealCall)
 21     (reachable : History → Prop) (εSim : Nat → ℚ) : Prop :=
 22   S1 S real reachable (deltaBar poleCap) εSim
 23 
 24 theorem deltaBar_856 : deltaBar 856 = AspisRR.Fixed.deltaBar := rfl
 25 
 26 theorem poles_856 {K : Type} (poles : AspisRR.Repaired.PoleObserver K) :
 27     PoleSetBound 856 poles ↔ AspisRR.Repaired.PoleSetBoundFixed poles := Iff.rfl
 28 
 29 theorem S1_856 (S : AspisRR.Simulator) (real : RealCall)
 30     (reachable : History → Prop) (εSim : Nat → ℚ) :
 31     S1Fixed 856 S real reachable εSim ↔ AspisRR.Fixed.S1Fixed S real reachable εSim := Iff.rfl
 32 
 33 theorem deltaBar_nonneg (poleCap : Nat) : 0 ≤ deltaBar poleCap := by
 34   unfold deltaBar
 35   positivity
 36 
 37 /-- Exact domain, rather than assuming every Nat allowance is a probability. -/
 38 theorem deltaBar_lt_one_iff (poleCap : Nat) :
 39     deltaBar poleCap < 1 ↔ poleCap * reductionMultiplicity < rawChallengeCount := by
 40   have hn : (0 : ℚ) < rawChallengeCount := by norm_num [rawChallengeCount]
 41   rw [deltaBar, div_lt_one hn]
 42   exact_mod_cast (Iff.rfl : poleCap * reductionMultiplicity < rawChallengeCount ↔ _)
 43 
 44 theorem deltaBar_1088_range : 0 ≤ deltaBar 1088 ∧ deltaBar 1088 < 1 := by
 45   constructor
 46   · exact deltaBar_nonneg _
 47   · rw [deltaBar_lt_one_iff]
 48     norm_num [reductionMultiplicity, rawChallengeCount, fieldChallengeCount]
 49 
 50 theorem abort_satisfies_S1 (poleCap : Nat)
 51     (range : poleCap * reductionMultiplicity < rawChallengeCount) :
 52     S1Fixed poleCap abortSimulator abortReal (fun _ => True) (fun _ => 0) := by
 53   have hd := (deltaBar_lt_one_iff poleCap).2 range
 54   refine ⟨deltaBar_nonneg _, hd, ?_⟩
 55   intro h hh x w valid
 56   have factor : 1 ≤ poleFactor (deltaBar poleCap) := by
 57     have positive : 0 < 1 - deltaBar poleCap := by linarith
 58     have inverse := mul_inv_cancel₀ (ne_of_gt positive)
 59     have nonnegative : 0 ≤ (1 - deltaBar poleCap)⁻¹ := le_of_lt (inv_pos.mpr positive)
 60     unfold poleFactor
 61     nlinarith [deltaBar_nonneg poleCap]
 62   refine ⟨?_, ?_, ?_⟩
 63   · simp [abortReal, IsLaw]
 64   · simp [abortSimulator, IsLaw]
 65   · intro E
 66     by_cases he : E (abortRecord h)
 67     · simpa [abortReal, abortSimulator, probability, he] using factor
 68     · simp [abortReal, abortSimulator, probability, he]
 69 
 70 theorem empty_simulator_fails_S1 (poleCap : Nat) (x : Public) (w : Witness)
 71     (valid : AspisR1.LiteralProtocol.relation x w) (h : History) :
 72     ¬ S1Fixed poleCap (fun _ _ => []) abortReal (fun _ => True) (fun _ => 0) := by
 73   intro density
 74   have normalized := (density.2.2 h trivial x w valid).2.1.2
 75   simp at normalized
 76 
 77 theorem excess_poles_fail {K : Type} (poleCap : Nat) (emitted poles : AspisRR.Repaired.PoleObserver K)
 78     (admissible : AspisRR.Repaired.PoleSetAdmissible emitted poles)
 79     (x : Public) (w : Witness) (h : History) (lambda : K)
 80     (valid : AspisR1.LiteralProtocol.relation x w)
 81     (excess : poleCap < (emitted w h lambda).card) : ¬ PoleSetBound poleCap poles := by
 82   intro good
 83   have bound := good x w h lambda valid
 84   rw [admissible] at bound
 85   exact (not_le_of_gt excess) bound
 86 
 87 theorem empty_poles_satisfy {K : Type} (poleCap : Nat) :
 88     PoleSetBound poleCap (fun (_ : Witness) (_ : History) (_ : K) => ∅) := by
 89   intro x w h lambda valid
 90   simp
 91 
 92 theorem fresh_chi_pole_mass {A : Type} [Fintype A] (poleCap : Nat)
 93     (μ : A → ℚ) (poles : Finset A) (atom : ℚ) (ha : 0 ≤ atom)
 94     (fresh : ∀ a, μ a ≤ atom) (cap : poles.card ≤ poleCap) :
 95     (∑ a ∈ poles, μ a) ≤ (poleCap : ℚ) * atom := by
 96   calc
 97     _ ≤ ∑ _a ∈ poles, atom := Finset.sum_le_sum (fun a _ => fresh a)
 98     _ = (poles.card : ℚ) * atom := by simp
 99     _ ≤ _ := mul_le_mul_of_nonneg_right (by exact_mod_cast cap) ha
100 
101 /-- The factor stays explicit, with eight attempted cuts per observed call. -/
102 def campaignPoleFactor (poleCap Q_P : Nat) : ℚ :=
103   poleFactor (deltaBar poleCap) ^ (8 * Q_P)
104 
105 #print axioms deltaBar_856
106 #print axioms poles_856
107 #print axioms S1_856
108 #print axioms deltaBar_nonneg
109 #print axioms deltaBar_lt_one_iff
110 #print axioms deltaBar_1088_range
111 #print axioms abort_satisfies_S1
112 #print axioms empty_simulator_fails_S1
113 #print axioms excess_poles_fail
114 #print axioms empty_poles_satisfy
115 #print axioms fresh_chi_pole_mass
116 end AspisRR.Round32
117 end
```

## AspisRR32ReuseSchedule.lean

SHA256 `d6d25c9f35ab2fd180e8ef22d36fa6a5317b3123a9898c24f64215af3fda20ea`. Clean X20 attempt `RR32-reuse-1`.

Declaration locations:

- `treePositions`: `docs/research/future-version/lean/refine/AspisRR32ReuseSchedule.lean:12`. Model/data interface only; its specific scope and exclusions are described in the source and the round record.
- `originalPositions`: `docs/research/future-version/lean/refine/AspisRR32ReuseSchedule.lean:15`. Model/data interface only; its specific scope and exclusions are described in the source and the round record.
- `treePositions_card`: `docs/research/future-version/lean/refine/AspisRR32ReuseSchedule.lean:18`. Model/data interface only; its specific scope and exclusions are described in the source and the round record.
- `originalPositions_card`: `docs/research/future-version/lean/refine/AspisRR32ReuseSchedule.lean:24`. Model/data interface only; its specific scope and exclusions are described in the source and the round record.
- `folded_range`: `docs/research/future-version/lean/refine/AspisRR32ReuseSchedule.lean:31`. Model/data interface only; its specific scope and exclusions are described in the source and the round record.
- `total66_not_m88`: `docs/research/future-version/lean/refine/AspisRR32ReuseSchedule.lean:42`. Model/data interface only; its specific scope and exclusions are described in the source and the round record.

```lean
  1 import AspisRRCampaignAccounting
  2 
  3 /-! One Q22 opening schedule, in the ORIGINAL index space. This does not
  4 identify a historical union of simulator openings with one schedule. The
  5 counterexample below prevents deriving that join from a total bound of 66. -/
  6 set_option autoImplicit false
  7 noncomputable section
  8 namespace AspisRR.Round32
  9 open AspisRR.CampaignAccounting
 10 
 11 /-- C1/C2 use the selected index; the folded tree uses its quarter index. -/
 12 def treePositions (q : Fin 22 → Fin 262144) (tree : Fin 3) : Finset Nat :=
 13   Finset.univ.image fun i => if tree.val = 2 then (q i).val / 4 else (q i).val
 14 
 15 def originalPositions (q : Fin 22 → Fin 262144) (tree : Fin 3) : Finset Nat :=
 16   if tree.val = 2 then foldedPullback (treePositions q tree) else treePositions q tree
 17 
 18 theorem treePositions_card (q : Fin 22 → Fin 262144) (tree : Fin 3) :
 19     (treePositions q tree).card ≤ 22 := by
 20   exact Finset.card_image_le.trans (by simp)
 21 
 22 /-- ONE count, 88, uniformly covering all three tree kinds. No factor 3 or
 23 Q_P is inserted here, and exactly 88 distinct positions is not asserted. -/
 24 theorem originalPositions_card (q : Fin 22 → Fin 262144) (tree : Fin 3) :
 25     (originalPositions q tree).card ≤ 88 := by
 26   unfold originalPositions
 27   split_ifs
 28   · exact (foldedPullback_card _).trans (Nat.mul_le_mul_right 4 (treePositions_card q tree))
 29   · exact (treePositions_card q tree).trans (by omega)
 30 
 31 theorem folded_range (n : Nat) : foldedPullback (Finset.range n) = Finset.range (4*n) := by
 32   ext x
 33   simp only [foldedPullback, Finset.mem_biUnion, Finset.mem_range, Finset.mem_image]
 34   constructor
 35   · rintro ⟨u,hu,r,hr,eq⟩
 36     omega
 37   · intro hx
 38     exact ⟨x / 4, by omega, x % 4, by omega, by omega⟩
 39 
 40 /-- A total 66-leaf bound alone allows 264 original folded indices. Thus it
 41 cannot discharge the per-tree Q22 schedule attachment needed for m = 88. -/
 42 theorem total66_not_m88 :
 43     (Finset.range 66).card ≤ 22*3 ∧
 44     88 < (foldedPullback (Finset.range 66)).card := by
 45   rw [folded_range]
 46   simp
 47 
 48 #print axioms treePositions_card
 49 #print axioms originalPositions_card
 50 #print axioms folded_range
 51 #print axioms total66_not_m88
 52 #check @originalPositions_card
 53 end AspisRR.Round32
 54 end
```

## AspisRR32VerifierLedger.lean

SHA256 `06c357e7ead92ea4068113a1c2259c61e48092065507e26dfadb4802dbaa0685`. Clean X20 attempt `RR32-ledger-3`.

Declaration locations:

- `verifierRows`: `docs/research/future-version/lean/refine/AspisRR32VerifierLedger.lean:20`. Model/data interface only; its specific scope and exclusions are described in the source and the round record.
- `terminalReads`: `docs/research/future-version/lean/refine/AspisRR32VerifierLedger.lean:25`. Model/data interface only; its specific scope and exclusions are described in the source and the round record.
- `terminalLedger`: `docs/research/future-version/lean/refine/AspisRR32VerifierLedger.lean:33`. Model/data interface only; its specific scope and exclusions are described in the source and the round record.
- `terminalRepeated`: `docs/research/future-version/lean/refine/AspisRR32VerifierLedger.lean:40`. Model/data interface only; its specific scope and exclusions are described in the source and the round record.
- `full_weight_exact`: `docs/research/future-version/lean/refine/AspisRR32VerifierLedger.lean:45`. Model/data interface only; its specific scope and exclusions are described in the source and the round record.
- `cached_read_zero`: `docs/research/future-version/lean/refine/AspisRR32VerifierLedger.lean:62`. Model/data interface only; its specific scope and exclusions are described in the source and the round record.
- `full_weight_sharp_residual`: `docs/research/future-version/lean/refine/AspisRR32VerifierLedger.lean:71`. Model/data interface only; its specific scope and exclusions are described in the source and the round record.

```lean
  1 import AspisRR31VerifierCharge
  2 
  3 /-! Exact terminal ledger, with the KS library's own gate and before-tables.
  4 This does not assert that the ledger is empty, or charge 975 calls as starts.
  5 It exposes precisely the remaining deterministic reduction obligation. -/
  6 set_option autoImplicit false
  7 noncomputable section
  8 namespace AspisRR.Round32
  9 open FS FS2 R0C.V3 AspisV8PairedCommitment
 10 open AspisV8R19.DuplexFrames AspisV8R19.SourceDuplexStep
 11 open AspisV8R19.MemoizedProgramLaw AspisV8R19.OracleProgramOps
 12 open AspisV8R19.AdaptiveFirstReadLaw
 13 open AspisV8R19.CausalFirstHitUnionBound
 14 open AspisR1.DecodedFirstReadUnionBound
 15 open AspisR1 OraclePortStoredExperimentC4
 16 open AspisPerStep.WeightedFirstRead
 17 open AspisRR.KSSelectedScan
 18 attribute [local instance] Classical.propDecidable
 19 
 20 def verifierRows (D : LiteralByteProtocol.Decoder) (input : Input)
 21     (H : Bytes → State) :=
 22   eval H (AspisR33.rowsR33 (AspisR33.pr D) input.stored input.proof 40 0
 23     ⟨input.statement,[]⟩)
 24 
 25 def terminalReads (D : LiteralByteProtocol.Decoder) (input : Input) (H : Bytes → State) :
 26     List (Bytes × State) :=
 27   (eval H (AspisR33.dV_aspisR33 input.stored
 28     (LiteralTranscript.erasePrefix (verifierRows D input H).2)
 29     (LiteralTranscript.erase (input.proof 40)))).1
 30 
 31 /-- EXACT list of extra decoder starts, not the 975 issued-call upper bound.
 32 index is relative to the terminal suffix. Each site retains its before-table. -/
 33 def terminalLedger (D : LiteralByteProtocol.Decoder) (input : Input)
 34     (H : Bytes → State) (T : Table Bytes State) : List (Site Bytes State) :=
 35   scan AspisRows40.FinalStarts.decFinal 0
 36     (applyTrace T (verifierRows D input H).1) (terminalReads D input H)
 37 
 38 /-- The terminal reads that a blanket per-call cap would charge again despite
 39 being already cached at the row boundary. These are NOT extra KS starts. -/
 40 def terminalRepeated (D : LiteralByteProtocol.Decoder) (input : Input)
 41     (H : Bytes → State) (T : Table Bytes State) : List (Bytes × State) :=
 42   (terminalReads D input H).filter fun av =>
 43     decide ((applyTrace T (verifierRows D input H).1) av.1 ≠ none)
 44 
 45 theorem full_weight_exact (D : LiteralByteProtocol.Decoder) (input : Input)
 46     (H : Bytes → State) (T : Table Bytes State) :
 47     decoderFirstWeight AspisRows40.FinalStarts.decFinal AspisCharge40.charge40 T
 48       (eval H (AspisR33.HitMass.verifier D AspisR33.dV_aspisR33 input)).1 =
 49       decoderFirstWeight AspisRows40.FinalStarts.decFinal AspisCharge40.charge40 T
 50         (verifierRows D input H).1 +
 51       ((terminalLedger D input H T).map
 52         (fun s => AspisCharge40.charge40 s.address s.before)).sum := by
 53   simp only [AspisR33.HitMass.verifier, AspisR33.Decision.verifier, eval_bind]
 54   change decoderFirstWeight _ _ T
 55     ((verifierRows D input H).1 ++ terminalReads D input H) = _
 56   rw [decoderFirstWeight_append]
 57   congr 1
 58   exact (ledger_eq AspisRows40.FinalStarts.decFinal AspisCharge40.charge40 0
 59     (applyTrace T (verifierRows D input H).1) (terminalReads D input H)).symm
 60 
 61 /-- The charge of a repeated read is zero for ANY table and decoder. -/
 62 theorem cached_read_zero {X M C Y : Type}
 63     (dec : Dec X M C Bytes State Y) (wt : Bytes → Table Bytes State → ℚ)
 64     (T : Table Bytes State) (a : Bytes) (v : State) (rest : List (Bytes × State))
 65     (cached : T a ≠ none) :
 66     decoderFirstWeight dec wt T ((a,v)::rest) =
 67       decoderFirstWeight dec wt (put T a v) rest := by
 68   simp only [decoderFirstWeight, cached, false_and, if_false, zero_add]
 69 
 70 /-- No guessed zero-tail premise: the remaining sum is stated exactly. -/
 71 theorem full_weight_sharp_residual (D : LiteralByteProtocol.Decoder) (input : Input)
 72     (H : Bytes → State) (T : Table Bytes State) :
 73     decoderFirstWeight AspisRows40.FinalStarts.decFinal AspisCharge40.charge40 T
 74       (eval H (AspisR33.HitMass.verifier D AspisR33.dV_aspisR33 input)).1 ≤
 75       AspisRowStarts40.verifierCharge40 +
 76       ((terminalLedger D input H T).map
 77         (fun s => AspisCharge40.charge40 s.address s.before)).sum := by
 78   rw [full_weight_exact]
 79   apply add_le_add _ (le_refl _)
 80   simpa only [verifierRows, AspisR33.Starts.verifier, eval_bind, eval, List.append_nil] using
 81     AspisR33.RowStarts40.verifier_weight40 D input.stored (fun _ _ => true)
 82       H input.statement input.proof T
 83 
 84 #check @terminalLedger
 85 #check @terminalRepeated
 86 #print axioms full_weight_exact
 87 #print axioms cached_read_zero
 88 #print axioms full_weight_sharp_residual
 89 end AspisRR.Round32
 90 end
```

## AspisRR32VerifierReduction.lean

SHA256 `d498330dd77287ea13489bb1b724d2e938f68405bbcde94dd0bf79ba4a9e85d5`. Clean X20 attempt `RR32-reduction-3`.

Declaration locations:

- `rowCampaign`: `docs/research/future-version/lean/refine/AspisRR32VerifierReduction.lean:19`. Model/data interface only; its specific scope and exclusions are described in the source and the round record.
- `rowCampaign_trace`: `docs/research/future-version/lean/refine/AspisRR32VerifierReduction.lean:23`. Model/data interface only; its specific scope and exclusions are described in the source and the round record.
- `verifierRowScore`: `docs/research/future-version/lean/refine/AspisRR32VerifierReduction.lean:32`. Model/data interface only; its specific scope and exclusions are described in the source and the round record.
- `verifier_one_charge`: `docs/research/future-version/lean/refine/AspisRR32VerifierReduction.lean:38`. Model/data interface only; its specific scope and exclusions are described in the source and the round record.
- `accepted_hit_in_prefix`: `docs/research/future-version/lean/refine/AspisRR32VerifierReduction.lean:62`. Model/data interface only; its specific scope and exclusions are described in the source and the round record.

```lean
  1 import AspisRR28VerifierPrefixMass
  2 import AspisR33CleanJoin
  3 
  4 /-! The accepted-failure reduction uses the recovered CHARGED PREFIX, not
  5 all starts in the terminal Merkle completion. Its verifier arm has ONE row
  6 charge. All actual terminal reads remain in projected and in kappa's budget.
  7 This is a model reduction, not source refinement or a FreshKS bound. -/
  8 set_option autoImplicit false
  9 noncomputable section
 10 namespace AspisRR.Round32
 11 open FS FS2 AspisV8PairedCommitment
 12 open AspisV8R19.DuplexFrames AspisV8R19.SourceDuplexStep
 13 open AspisV8R19.MemoizedProgramLaw AspisV8R19.OracleProgramOps
 14 open AspisV8R19.AdaptiveFirstReadLaw AspisV8R19.CausalFirstHitUnionBound
 15 open AspisR1 OraclePortStoredExperimentC4 OraclePortStoredAdmissionC4
 16 open AspisRR.VerifierPrefix
 17 attribute [local instance] Classical.propDecidable
 18 
 19 def rowCampaign (D : LiteralByteProtocol.Decoder) (P : Prover) :=
 20   campaign D (canon P) (fun _ _ => (Program.done () : Program Bytes State Unit))
 21 
 22 /-- Exact prefix trace: both programs retain every prior occurrence. -/
 23 theorem rowCampaign_trace (D : LiteralByteProtocol.Decoder) (P : Prover)
 24     (H : Bytes → State) :
 25     (eval H (rowCampaign D P)).1 = (eval H (AspisR33.ChargePrefix.charged D P)).1 := by
 26   simp only [rowCampaign, campaign, suffix, VerifierPrefix.rows, eval_bind, AspisRR.Operational.track_eval,
 27     eval, List.append_nil, AspisR33.ChargePrefix.charged_eval,
 28     AspisR33.ChargePrefix.base_trace]
 29 
 30 /-- Reconstruct only public oracle reads from the full actual recorded run.
 31 No private tape or future-event budget enters this definition. -/
 32 def verifierRowScore (D : LiteralByteProtocol.Decoder) (P : Prover)
 33     (r : RawCutProverCompiler.RunView) : ℚ :=
 34   score (eval (OracleProgramReplay.oracleOf r.1) (rowCampaign D P)).2
 35 
 36 /-- All 975 potential terminal reads remain in the experiment. They do not
 37 start another scan in the recovered-prefix verifier observable. -/
 38 theorem verifier_one_charge (D : LiteralByteProtocol.Decoder) (P : Prover)
 39     (d : Decision) :
 40     lazyMean (AspisR33.HitMass.projected D d P) emptyTable (verifierRowScore D P) ≤
 41       AspisRowStarts40.verifierCharge40 := by
 42   have law : lazyMean (AspisR33.HitMass.projected D d P) emptyTable (verifierRowScore D P) =
 43       lazyMean (rowCampaign D P) emptyTable (fun r => score r.2) := by
 44     apply OracleProgramLawExt.lazyMean_eq_of_eval
 45     intro H
 46     unfold verifierRowScore
 47     have replay := OracleProgramReplay.eval_oracleOf H
 48       (rowCampaign D P) (eval H (AspisR33.HitMass.projected D d P)).1
 49       (FS.eval_consistent H _) (by
 50         intro a ha
 51         rw [rowCampaign_trace] at ha
 52         obtain ⟨tail, eq⟩ := AspisR33.HitMass.chronological_prefix D d P H
 53         rw [eq, List.map_append]
 54         exact List.mem_append_left _ ha)
 55     rw [replay]
 56   rw [law]
 57   exact campaign_mass D (canon P) _
 58 
 59 /-- The actual accepted clean transcript hit is reduced to this charged
 60 prefix by the library theorem, with its final decoding already discharged.
 61 The total-work budget is used for the collision-clean domain, not as Q_H. -/
 62 theorem accepted_hit_in_prefix (D : LiteralByteProtocol.Decoder) (P : Prover) (B : Nat)
 63     (budget : ∀ H : Bytes → State, (eval H P).1.length ≤ B) :
 64     AspisR33.FailureBound.HitInPrefix40 D P B :=
 65   (AspisR33.CleanJoin.no_third_route D P B budget).1
 66 
 67 #check @verifier_one_charge
 68 #check @accepted_hit_in_prefix
 69 #print axioms rowCampaign_trace
 70 #print axioms verifier_one_charge
 71 #print axioms accepted_hit_in_prefix
 72 end AspisRR.Round32
 73 end
```

## Imported conclusion expansion

`accepted_hit_in_prefix` concludes the existing `AspisR33.FailureBound.HitInPrefix40`. Its complete definition from AspisR33FailureBound.lean is:

```lean
def HitInPrefix40 (D : LiteralByteProtocol.Decoder) (P : Prover) (Q : Nat) : Prop :=
  ∀ H : Bytes → State,
    (eval H (expE D P)).2.2 = true →
    ¬ RecordedBinaryExperimentBin.binaryCollision (Q+1111) (eval H (expE D P)) →
    GenericNoHit.hitFrom (AspisAcceptance.bad AspisOneTx.decodePairS) (eval H (expE D P)).2.1.1 []
      (rounds40 D P H (eval H (expE D P))) →
    AspisR33.HitMass.prefixHit (classifier40 AspisOneTx.decodePairS) D P (eval H (expE D P))

```
