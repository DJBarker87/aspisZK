import AspisRRKS8Trace

/-! RR-KS round 8, step 2: how many node reads of a pass can consume only cached digests.

`C` is any predicate on reads (in the application, "the address was already in the table when the
pass started", a function of the read once the starting table is fixed).  Call a node read of a
slot TYPE A for `C` when it is not itself a `C`-read and every digest it consumes is the answer of a
`C`-read.  The hypothesis `NCall` says that a `C`-read consumes only answers of `C`-reads (a read at
a cached address does not take a fresh digest; the exceptional event is a collision of a fresh
digest with a child of an address already in the table, which is a probability statement and is NOT
treated here).

* `level_count`: one level: `#C-reads of the level + #typeA reads of the level <= #C-digests it was
  given` (each given digest is consumed at most once, each read consumes at least one).
* `chain_count`: along a whole chain, `#typeA reads <= #C-reads of the source`.
* `verifyMerged_typeA`: for a merged slot, at most `22` type-A reads (the source is a sublist of at
  most 22 leaf reads).
* `verifyMergedAll_shape`, `verifyMergedAll_typeA`: the three short-circuited slots: at most three
  slot blocks, at most `66` type-A reads in all.

Counting statements about the trace of the slot program, under `NCall`.  They do not weigh a read,
do not mention the oracle law, and say nothing about which reads decode. -/
set_option autoImplicit false
noncomputable section
namespace AspisRR.RoundKS8
open FS FS2 R0C.V3 AspisV8PairedCommitment
open AspisV8R19.DuplexFrames AspisV8R19.SourceDuplexStep
open AspisV8R19.MemoizedProgramLaw AspisV8R19.OracleProgramOps
open AspisR1 AspisR1.OraclePortFrozenOrder AspisR1.OracleDecisionMultiTree
open AspisOneTx
open AspisR1.OraclePortCompactDraft AspisR1.OraclePortSelectedDraft
attribute [local instance] Classical.propDecidable

abbrev Rd := Bytes × State

/-- The number of type-A reads of one level (given the groups the reads consumed). -/
def cntA (C : Rd → Prop) : List (List Rd) → List Rd → Nat
  | g :: gs, x :: tr => (if ¬ C x ∧ ∀ e ∈ g, C e then 1 else 0) + cntA C gs tr
  | _, _ => 0

/-- The number of type-A reads along a chain of levels. -/
def chainA (C : Rd → Prop) : List (List Rd) → List (List (List Rd)) → Nat
  | tr :: ls, gs :: gss => cntA C gs tr + chainA C ls gss
  | _, _ => 0

/-- A `C`-read consumes only answers of `C`-reads, at every level. -/
def NCall (C : Rd → Prop) : List (List Rd) → List (List (List Rd)) → Prop
  | tr :: ls, gs :: gss =>
      List.Forall₂ (fun g x => C x → ∀ e ∈ g, C e) gs tr ∧ NCall C ls gss
  | _, _ => True

theorem level_count (C : Rd → Prop) : ∀ (gs : List (List Rd)) (tr : List Rd),
    List.Forall₂ ConsumedBy gs tr →
    List.Forall₂ (fun g x => C x → ∀ e ∈ g, C e) gs tr →
    tr.countP (fun x => decide (C x)) + cntA C gs tr ≤ gs.flatten.countP (fun x => decide (C x)) := by
  intro gs tr h1
  induction h1 with
  | nil => intro _; simp [cntA]
  | @cons g x gs' tr' hg _ ih =>
    intro h2
    cases h2 with
    | cons hnc hrest =>
      have ih' := ih hrest
      have e1 : (x :: tr').countP (fun x => decide (C x)) =
          tr'.countP (fun x => decide (C x)) + (if C x then 1 else 0) := by
        simp [List.countP_cons]
      rw [e1]
      simp only [cntA, List.flatten_cons, List.countP_append]
      have key : (if C x then 1 else 0) + (if ¬ C x ∧ ∀ e ∈ g, C e then 1 else 0) ≤
          g.countP (fun x => decide (C x)) := by
        rcases hg with ⟨e, w, rfl, _⟩ | ⟨e, e', rfl, _⟩
        · by_cases hx : C x
          · have := hnc hx e (by simp)
            simp [hx, this]
          · by_cases he : C e <;> simp [hx, he]
        · by_cases hx : C x
          · have h1 := hnc hx e (by simp)
            have h2 := hnc hx e' (by simp)
            simp [hx, h1, h2]
          · by_cases he : C e <;> by_cases he' : C e' <;> simp [hx, he, he']
      omega

theorem chain_count (C : Rd → Prop) : ∀ {src levels gss}, ChainG src levels gss →
    NCall C levels gss → chainA C levels gss ≤ src.countP (fun x => decide (C x)) := by
  intro src levels gss h
  induction h with
  | nil _ => intro _; simp [chainA]
  | @cons src tr levels gs gss hsub hf hc ih =>
    intro hn
    simp only [NCall] at hn
    obtain ⟨hn1, hn2⟩ := hn
    have l1 := level_count C gs tr hf hn1
    have l2 := ih hn2
    have l3 : gs.flatten.countP (fun x => decide (C x)) ≤ src.countP (fun x => decide (C x)) :=
      hsub.countP_le
    simp only [chainA]
    omega

theorem verifyMerged_typeA (H : Bytes → State) (p : Parsed) (q : Fin 22 → Fin 262144)
    (kind : Nat) (C : Rd → Prop) :
    ∃ (leafTr src : List Rd) (levels : List (List Rd)) (gss : List (List (List Rd))),
      (eval H (verifyMerged p q kind)).1 = leafTr ++ levels.flatten ∧ leafTr.length ≤ 22 ∧
      src.Sublist leafTr ∧ ChainG src levels gss ∧
      (NCall C levels gss → chainA C levels gss ≤ 22) := by
  obtain ⟨leafTr, src, levels, gss, h1, h2, _, h4, h5⟩ := verifyMerged_shape H p q kind
  refine ⟨leafTr, src, levels, gss, h1, h2, h4, h5, ?_⟩
  intro hn
  have a := chain_count C h5 hn
  have b := List.countP_le_length (l := src) (p := fun x => decide (C x))
  have c := h4.length_le
  omega

/-- A slot block of a pass: `ok` says the block satisfies `NCall`, `a` is its type-A count, which is
at most `22` when `ok` holds. -/
def SlotTyp (C : Rd → Prop) (tr : List Rd) (ok : Prop) (a : Nat) : Prop :=
  ∃ (leafTr src : List Rd) (levels : List (List Rd)) (gss : List (List (List Rd))),
    tr = leafTr ++ levels.flatten ∧ leafTr.length ≤ 22 ∧ src.Sublist leafTr ∧
    ChainG src levels gss ∧ ok = NCall C levels gss ∧ a = chainA C levels gss ∧ (ok → a ≤ 22)

theorem short_segs (H : Bytes → State) (Q : List Rd → Prop → Nat → Prop) :
    ∀ ps : List (Program Bytes State Bool), (∀ x ∈ ps, ∃ ok a, Q (eval H x).1 ok a) →
    ∃ blocks : List (List Rd × Prop × Nat),
      (eval H (OraclePortShortCircuit.short ps)).1 = (blocks.map Prod.fst).flatten ∧
      blocks.length ≤ ps.length ∧ ∀ b ∈ blocks, Q b.1 b.2.1 b.2.2 := by
  intro ps
  induction ps with
  | nil => intro _; exact ⟨[], by simp [OraclePortShortCircuit.short, eval], by simp, by simp⟩
  | cons x xs ih =>
    intro hq
    obtain ⟨blocks, h1, h2, h3⟩ := ih (fun y hy => hq y (List.mem_cons_of_mem _ hy))
    obtain ⟨ok, a, hx⟩ := hq x (List.mem_cons_self ..)
    simp only [OraclePortShortCircuit.short, eval_bind]
    cases hb : (eval H x).2
    · refine ⟨[((eval H x).1, ok, a)], by simp [eval], by simp, ?_⟩
      intro s hs; simp at hs; subst hs; exact hx
    · refine ⟨((eval H x).1, ok, a) :: blocks, by simp [h1], by simp; omega, ?_⟩
      intro s hs
      rcases List.mem_cons.mp hs with h | h
      · subst h; exact hx
      · exact h3 s h

/-- THE SLOT BLOCKS OF A PASS: the three short-circuited merged multiproofs issue at most three
slot blocks, each of the shape of `verifyMerged_typeA`. -/
theorem verifyMergedAll_typeA (H : Bytes → State) (p : Parsed) (q : Fin 22 → Fin 262144)
    (C : Rd → Prop) :
    ∃ blocks : List (List Rd × Prop × Nat),
      (eval H (verifyMergedAll p q)).1 = (blocks.map Prod.fst).flatten ∧
      blocks.length ≤ 3 ∧ ∀ b ∈ blocks, SlotTyp C b.1 b.2.1 b.2.2 := by
  have := short_segs H (SlotTyp C) (mergedPrograms p q) (by
    intro x hx
    simp only [mergedPrograms, List.map_cons, List.map_nil, List.mem_cons, List.not_mem_nil,
      or_false] at hx
    rcases hx with rfl | rfl | rfl <;>
    · obtain ⟨leafTr, src, levels, gss, h1, h2, h3, h4, h5⟩ := verifyMerged_typeA H p q _ C
      exact ⟨NCall C levels gss, chainA C levels gss, leafTr, src, levels, gss, h1, h2, h3, h4,
        rfl, rfl, h5⟩)
  simpa [verifyMergedAll, mergedPrograms] using this

/-- The decision of the Aspis verifier: either no reads, or the slot blocks of
`verifyMergedAll`. -/
theorem dV_typeA (stored : Bytes) (tr : RawCutTranscriptRun.ErasedPrefix)
    (m : RawCutTranscriptRun.ErasedMessage) (H : Bytes → State) (C : Rd → Prop) :
    ∃ blocks : List (List Rd × Prop × Nat),
      (eval H (AspisR33.dV_aspisR33 stored tr m)).1 = (blocks.map Prod.fst).flatten ∧
      blocks.length ≤ 3 ∧ ∀ b ∈ blocks, SlotTyp C b.1 b.2.1 b.2.2 := by
  unfold AspisR33.dV_aspisR33
  split
  · split
    · rename_i p q hp hq
      simp only [eval_bind, eval, List.append_nil]
      exact verifyMergedAll_typeA H p q C
    · exact ⟨[], by simp [eval], by simp, by simp⟩
  · exact ⟨[], by simp [eval], by simp, by simp⟩

/-- ONE VERIFIER PASS: its reads are the reads of the 40 transcript rows, then at most three slot
blocks.  Every node read of a block consumes an answer of an earlier read of the same block, each
answer at most once (`ChainG`), and a block that satisfies `NCall C` holds at most `22` type-A
reads. -/
theorem pass_typeA (D : LiteralByteProtocol.Decoder) (input : AspisR1.OraclePortStoredExperimentC4.Input)
    (H : Bytes → State) (C : Rd → Prop) :
    ∃ (rowTr : List Rd) (blocks : List (List Rd × Prop × Nat)),
      (eval H (AspisR33.HitMass.verifier D AspisR33.dV_aspisR33 input)).1 =
        rowTr ++ (blocks.map Prod.fst).flatten ∧
      blocks.length ≤ 3 ∧ ∀ b ∈ blocks, SlotTyp C b.1 b.2.1 b.2.2 := by
  let row := eval H (AspisR33.rowsR33 (AspisR33.pr D) input.stored input.proof 40 0
    ⟨input.statement, []⟩)
  obtain ⟨blocks, h1, h2, h3⟩ := dV_typeA input.stored (LiteralTranscript.erasePrefix row.2)
    (LiteralTranscript.erase (input.proof 40)) H C
  refine ⟨row.1, blocks, ?_, h2, h3⟩
  rw [AspisR33.HitMass.verifier, AspisR33.Decision.verifier, eval_bind]
  change row.1 ++ _ = _
  rw [h1]

/-- The type-A reads of a pass number at most `66`, when every block satisfies `NCall`. -/
theorem blocks_typeA_total (C : Rd → Prop) (blocks : List (List Rd × Prop × Nat))
    (hl : blocks.length ≤ 3) (hs : ∀ b ∈ blocks, SlotTyp C b.1 b.2.1 b.2.2)
    (hok : ∀ b ∈ blocks, b.2.1) : (blocks.map fun b => b.2.2).sum ≤ 66 := by
  have h : ∀ b ∈ blocks, b.2.2 ≤ 22 := by
    intro b hb
    obtain ⟨_, _, _, _, _, _, _, _, _, _, hh⟩ := hs b hb
    exact hh (hok b hb)
  have := List.sum_le_length_nsmul (blocks.map fun b => b.2.2) 22 (by
    intro x hx
    obtain ⟨b, hb, rfl⟩ := List.mem_map.mp hx
    exact h b hb)
  simp only [List.length_map, smul_eq_mul] at this
  omega

#print axioms level_count
#print axioms chain_count
#print axioms verifyMerged_typeA
#print axioms short_segs
#print axioms verifyMergedAll_typeA
#print axioms dV_typeA
#print axioms pass_typeA
#print axioms blocks_typeA_total
end AspisRR.RoundKS8
end
