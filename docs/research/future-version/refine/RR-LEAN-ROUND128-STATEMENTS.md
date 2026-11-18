# Round 128 — complete source statements and definitions

All results are model theorems. Read the record for retained hypotheses and limitations.

## AspisRR128ExactLeafSubstitution.lean

SHA256: f3eb195edc52636309fb4c7214fc17ab80e671507c60cbea6e34542f50c27fb0

```lean
   1: import AspisRR128HonestLeafInstance
   2: 
   3: set_option autoImplicit false
   4: noncomputable section
   5: namespace AspisRR.Round128
   6: open FS FS2 AspisV8PairedCommitment AspisR1
   7: open AspisV8R19.MemoizedProgramLaw AspisV8R19.OracleProgramOps
   8: open AspisV8R19.OracleResampling AspisV8R19.DuplexFrames AspisV8R19.SourceDuplexStep
   9: open AspisRR.Repaired AspisRR.Operational
  10: open PVSim.Round23 PVSim.Round23.Provenance AspisRR.VisitTrace
  11: attribute [local instance] Classical.propDecidable
  12: 
  13: /-- Identity outside D. D is exactly a changed bottom-parent input obtained
  14: by substituting the historical leaf array. All later parent answers are
  15: coupled identically, so no higher input needs changing. Coverage still checks
  16: all later reads against BOTH full tables. -/
  17: def LeafSubstitution (l m : Nat → State) (i j : Bytes) (e : State ≃ State) : Prop :=
  18:   e = Equiv.refl State ∧ (i = j ∨ ∃ pos,
  19:     i = Fixed.nodeAddress (l (2*pos)) (l (2*pos+1)) ∧
  20:     j = Fixed.nodeAddress (m (2*pos)) (m (2*pos+1)) ∧ i ≠ j)
  21: 
  22: theorem exact_tree_control (n : Nat) (l m : Nat → State) (pos : Nat) :
  23:     ControlOblivious (LeafSubstitution l m) (nodes (n+1) l pos) (nodes (n+1) m pos) := by
  24:   induction n generalizing pos with
  25:   | zero =>
  26:       apply ControlOblivious.ask _ _ (Equiv.refl State)
  27:       · refine ⟨rfl,?_⟩
  28:         by_cases eq : Fixed.nodeAddress (l (2*pos)) (l (2*pos+1)) =
  29:             Fixed.nodeAddress (m (2*pos)) (m (2*pos+1))
  30:         · exact Or.inl eq
  31:         · exact Or.inr ⟨pos,rfl,rfl,eq⟩
  32:       · intro a; exact .done a
  33:   | succ n ih =>
  34:       apply control_bind (LeafSubstitution l m) _ _ (ih (2*pos))
  35:       intro a
  36:       apply control_bind (LeafSubstitution l m) _ _ (ih (2*pos+1))
  37:       intro b
  38:       apply ControlOblivious.ask _ _ (Equiv.refl State)
  39:       · exact ⟨rfl,Or.inl rfl⟩
  40:       · intro root; exact .done root
  41: 
  42: /-- Only a bottom parent containing the selected occurrence can change. -/
  43: theorem unaffected_parent (old : Nat → State) (position pos : Nat) (v w : State)
  44:     (left : 2*pos ≠ position) (right : 2*pos+1 ≠ position) :
  45:     Fixed.nodeAddress (replaceLeaf old position v (2*pos))
  46:       (replaceLeaf old position v (2*pos+1)) =
  47:     Fixed.nodeAddress (replaceLeaf old position w (2*pos))
  48:       (replaceLeaf old position w (2*pos+1)) := by
  49:   simp only [replaceLeaf,Function.update_of_ne left,Function.update_of_ne right]
  50: 
  51: /-- Precise conditional leaf-label instance: the input substitution is the
  52: literal change of the selected historical label in its parent bytes. The
  53: honest owning read samples v and stores it in the full table. No law for the
  54: whole honest call, or satisfaction of the coverage premise, is claimed. -/
  55: theorem exact_honest_leaf_transport (kind : Tree) (own : Leaf)
  56:     (_source : Round84.SourceLeaf kind own) (old : Nat → State)
  57:     (t : Table Bytes State) (first : t own.address = none)
  58:     (coverage : ∀ v w, FreshCoverage
  59:       (LeafSubstitution (replaceLeaf old own.position v) (replaceLeaf old own.position w))
  60:       (nodes (Round89.treeHeight kind) (replaceLeaf old own.position v) 0)
  61:       (nodes (Round89.treeHeight kind) (replaceLeaf old own.position w) 0)
  62:       (put t own.address v) (put t own.address w))
  63:     (f : State → State → ℚ) :
  64:     lazyMean (.ask own.address (fun v =>
  65:       nodes (Round89.treeHeight kind) (replaceLeaf old own.position v) 0)) t
  66:       (fun r => match r.1 with | [] => 0 | (_,v)::_ => f r.2 v) =
  67:     lazyMean (.ask own.address (fun v =>
  68:       nodes (Round89.treeHeight kind) (replaceLeaf old own.position v) 0)) t
  69:       (fun r => mean (f r.2)) := by
  70:   convert sampled_hidden_transport own.address t first
  71:     (fun v w => LeafSubstitution (replaceLeaf old own.position v) (replaceLeaf old own.position w))
  72:     (fun v => nodes (Round89.treeHeight kind) (replaceLeaf old own.position v) 0)
  73:     (fun v w => by rw [Round89.height_eq]; exact exact_tree_control 17 _ _ 0) coverage f using 1
  74:   congr 1
  75:   funext r
  76:   rcases r with ⟨log,o⟩
  77:   cases log with
  78:   | nil => rfl
  79:   | cons a rest => cases a; rfl
  80: 
  81: #print axioms exact_tree_control
  82: #print axioms unaffected_parent
  83: #print axioms exact_honest_leaf_transport
  84: end AspisRR.Round128
```

## AspisRR128HiddenHistoryTransport.lean

SHA256: 386af0e6e1deb5d55a78c2ee554c6bd2cca7ea78eee44a148dd0ea3e6d4dce61

```lean
   1: import AspisV8R19.MemoizedProgramLaw
   2: 
   3: /-! A syntactic, cache-aware re-randomisation coupling. Public transcripts,
   4: including baseline adversarial answers, belong in O. Honest addresses belong
   5: only in the erased interpreter log. No RR carrier occurs in this interface. -/
   6: set_option autoImplicit false
   7: noncomputable section
   8: namespace AspisV8R19.MemoizedProgramLaw
   9: open OracleResampling AspisV8PairedCommitment
  10: variable {I A O V : Type}
  11: 
  12: /-- A read substitution specifies the two actual input byte strings and a
  13: bijection of answers. Outside D the permitted substitution must be identity.
  14: The constructors match control and publications, rather than assuming a law. -/
  15: inductive ControlOblivious (D : I → I → (A ≃ A) → Prop) :
  16:     Program I A O → Program I A O → Prop where
  17:   | done (o : O) : ControlOblivious D (.done o) (.done o)
  18:   | ask (i j : I) (e : A ≃ A) (p q : A → Program I A O)
  19:       (input : D i j e)
  20:       (next : ∀ a, ControlOblivious D (p a) (q (e a))) :
  21:       ControlOblivious D (.ask i p) (.ask j q)
  22: 
  23: /-- Exact executed-read coverage and full-cache compatibility of a control
  24: substitution. A changed read uses a fresh cell in BOTH runs, and inserts only
  25: that actually executed cell. Retained reads use the same address and answer;
  26: in particular an adversarial baseline answer is never repaired/resampled.
  27: Unchanged cached reads, including repetitions, are allowed. -/
  28: inductive FreshCoverage [DecidableEq I] (D : I → I → (A ≃ A) → Prop) :
  29:     Program I A O → Program I A O → Table I A → Table I A → Prop where
  30:   | done (o : O) (t u : Table I A) : FreshCoverage D (.done o) (.done o) t u
  31:   | retained (i : I) (a : A) (p q : A → Program I A O) (t u : Table I A)
  32:       (input : D i i (Equiv.refl A)) (left : t i = some a) (right : u i = some a)
  33:       (next : FreshCoverage D (p a) (q a) t u) :
  34:       FreshCoverage D (.ask i p) (.ask i q) t u
  35:   | fresh (i j : I) (e : A ≃ A) (p q : A → Program I A O) (t u : Table I A)
  36:       (input : D i j e) (left : t i = none) (right : u j = none)
  37:       (next : ∀ a, FreshCoverage D (p a) (q (e a)) (put t i a) (put u j (e a))) :
  38:       FreshCoverage D (.ask i p) (.ask j q) t u
  39: 
  40: /-- Fresh-cell answer re-randomisation, with cached answers held fixed. -/
  41: theorem fresh_coupling [Fintype A] [DecidableEq I]
  42:     (D : I → I → (A ≃ A) → Prop) (p q : Program I A O) (t u : Table I A)
  43:     (fresh : FreshCoverage D p q t u) (f : O → ℚ) :
  44:     lazyMean p t (fun r => f r.2) = lazyMean q u (fun r => f r.2) := by
  45:   induction fresh with
  46:   | done o t u => rfl
  47:   | retained i a p q t u input left right next ih =>
  48:       simpa only [lazyMean,left,right] using ih
  49:   | fresh i j e p q t u input left right next ih =>
  50:       simp only [lazyMean,left,right]
  51:       calc
  52:         mean (fun a => lazyMean (p a) (put t i a) (fun r => f r.2)) =
  53:             mean (fun a => lazyMean (q (e a)) (put u j (e a)) (fun r => f r.2)) :=
  54:               mean_congr ih
  55:         _ = _ := mean_equiv e (fun a => lazyMean (q a) (put u j a) (fun r => f r.2))
  56: 
  57: /-- HiddenHistoryTransport: every rational joint test agrees with independent
  58: resampling of the hidden coordinate after the public transcript. The initial
  59: tables may contain the hidden honest history. Control is syntactic; coverage
  60: is about both FULL memo tables, never just the adversary-visible table. -/
  61: theorem HiddenHistoryTransport [Fintype A] [Fintype V] [Nonempty V]
  62:     [DecidableEq I] (D : V → V → I → I → (A ≃ A) → Prop)
  63:     (p : V → Program I A O) (t : V → Table I A)
  64:     (_control : ∀ v w, ControlOblivious (D v w) (p v) (p w))
  65:     (coverage : ∀ v w, FreshCoverage (D v w) (p v) (p w) (t v) (t w))
  66:     (f : O → V → ℚ) :
  67:     mean (fun v => lazyMean (p v) (t v) (fun r => f r.2 v)) =
  68:     mean (fun v => mean (fun w => lazyMean (p v) (t v) (fun r => f r.2 w))) := by
  69:   let v₀ : V := Classical.choice inferInstance
  70:   have same : ∀ v w, lazyMean (p v) (t v) (fun r => f r.2 w) =
  71:       lazyMean (p v₀) (t v₀) (fun r => f r.2 w) :=
  72:     fun v w => fresh_coupling (D v v₀) _ _ _ _ (coverage v v₀) (fun o => f o w)
  73:   calc
  74:     _ = mean (fun w => lazyMean (p v₀) (t v₀) (fun r => f r.2 w)) :=
  75:       mean_congr (fun v => same v v)
  76:     _ = mean (fun _ : V => mean (fun w =>
  77:         lazyMean (p v₀) (t v₀) (fun r => f r.2 w))) := (mean_const _).symm
  78:     _ = _ := mean_congr (fun v => mean_congr (fun w => (same v w).symm))
  79: 
  80: #print axioms fresh_coupling
  81: #print axioms HiddenHistoryTransport
  82: end AspisV8R19.MemoizedProgramLaw
```

## AspisRR128HonestLeafInstance.lean

SHA256: 4f2e70f9d2270348da7a0c8d754292eedfa723da5cd2283714f9bfd587c4cb8e

```lean
   1: import AspisRR128TreeControl
   2: 
   3: set_option autoImplicit false
   4: noncomputable section
   5: namespace AspisV8R19.MemoizedProgramLaw
   6: open OracleResampling AspisV8PairedCommitment
   7: variable {I A O V : Type}
   8: 
   9: /-- Finite averaging commutes with the memoised interpreter, including hits. -/
  10: theorem lazyMean_mean [Fintype A] [Fintype V] [DecidableEq I]
  11:     (p : Program I A O) (t : Table I A) (f : V → View I A O → ℚ) :
  12:     lazyMean p t (fun r => mean (fun v => f v r)) =
  13:       mean (fun v => lazyMean p t (f v)) := by
  14:   induction p generalizing t f with
  15:   | done o => rfl
  16:   | ask i next ih =>
  17:       cases ht : t i with
  18:       | some a =>
  19:           simpa only [lazyMean,ht] using
  20:             ih a t (fun v r => f v ((i,a)::r.1,r.2))
  21:       | none =>
  22:           simp only [lazyMean,ht]
  23:           calc
  24:             _ = mean (fun a => mean (fun v => lazyMean (next a) (put t i a)
  25:                 (fun r => f v ((i,a)::r.1,r.2)))) :=
  26:               mean_congr (fun a => ih a (put t i a) (fun v r => f v ((i,a)::r.1,r.2)))
  27:             _ = _ := mean_comm _
  28: 
  29: /-- The hidden value is the ACTUAL answer of the first honest read. Its full
  30: cache entry is retained in the continuation tables. The joint test may inspect
  31: that answer mathematically; the public test inspects only the outcome O. -/
  32: theorem sampled_hidden_transport [Fintype A] [Nonempty A] [DecidableEq I]
  33:     (leaf : I) (t : Table I A) (first : t leaf = none)
  34:     (D : A → A → I → I → (A ≃ A) → Prop) (p : A → Program I A O)
  35:     (control : ∀ v w, ControlOblivious (D v w) (p v) (p w))
  36:     (coverage : ∀ v w, FreshCoverage (D v w) (p v) (p w)
  37:       (put t leaf v) (put t leaf w)) (f : O → A → ℚ) :
  38:     lazyMean (.ask leaf p) t
  39:       (fun r => match r.1 with | [] => 0 | (_,v)::_ => f r.2 v) =
  40:     lazyMean (.ask leaf p) t (fun r => mean (f r.2)) := by
  41:   simp only [lazyMean,first]
  42:   calc
  43:     _ = mean (fun v => mean (fun w =>
  44:         lazyMean (p v) (put t leaf v) (fun r => f r.2 w))) :=
  45:       HiddenHistoryTransport D p (fun v => put t leaf v) control coverage f
  46:     _ = _ := mean_congr (fun v =>
  47:       (lazyMean_mean (p v) (put t leaf v) (fun w r => f r.2 w)).symm)
  48: 
  49: #print axioms lazyMean_mean
  50: #print axioms sampled_hidden_transport
  51: end AspisV8R19.MemoizedProgramLaw
  52: 
  53: namespace AspisRR.Round128
  54: open FS FS2 AspisV8PairedCommitment AspisR1
  55: open AspisV8R19.MemoizedProgramLaw AspisV8R19.OracleResampling
  56: open AspisV8R19.DuplexFrames AspisV8R19.SourceDuplexStep
  57: open AspisRR.Repaired AspisRR.Operational
  58: open PVSim.Round23 PVSim.Round23.Provenance AspisRR.VisitTrace
  59: attribute [local instance] Classical.propDecidable
  60: 
  61: /-- Substitute only the selected honest leaf occurrence in the historical
  62: label array. All other supplied historical labels remain unchanged. -/
  63: def replaceLeaf (old : Nat → State) (position : Nat) (v : State) : Nat → State :=
  64:   Function.update old position v
  65: 
  66: /-- Honest leaf-label instance at the source height and source leaf frame.
  67: FreshCoverage is a named, retained full-cache precondition, not an inferred
  68: consequence of SourceLeaf or source heights. It covers the two coupled runs,
  69: all later cache hits, exact executed D-reads and baseline retention. -/
  70: theorem honest_leaf_transport (kind : Tree) (own : Leaf)
  71:     (_source : Round84.SourceLeaf kind own) (old : Nat → State)
  72:     (t : Table Bytes State) (first : t own.address = none)
  73:     (coverage : ∀ v w, FreshCoverage NodeSubstitution
  74:       (nodes (Round89.treeHeight kind) (replaceLeaf old own.position v) 0)
  75:       (nodes (Round89.treeHeight kind) (replaceLeaf old own.position w) 0)
  76:       (put t own.address v) (put t own.address w))
  77:     (f : State → State → ℚ) :
  78:     lazyMean (.ask own.address (fun v =>
  79:       nodes (Round89.treeHeight kind) (replaceLeaf old own.position v) 0)) t
  80:       (fun r => match r.1 with | [] => 0 | (_,v)::_ => f r.2 v) =
  81:     lazyMean (.ask own.address (fun v =>
  82:       nodes (Round89.treeHeight kind) (replaceLeaf old own.position v) 0)) t
  83:       (fun r => mean (f r.2)) := by
  84:   convert sampled_hidden_transport own.address t first (fun _ _ => NodeSubstitution)
  85:     (fun v => nodes (Round89.treeHeight kind) (replaceLeaf old own.position v) 0)
  86:     (fun v w => source_height_control kind _ _ 0) coverage f using 1
  87:   congr 1
  88:   funext r
  89:   rcases r with ⟨log,o⟩
  90:   cases log with
  91:   | nil => rfl
  92:   | cons a rest => cases a; rfl
  93: 
  94: /-- Actual owning address has the retained round84 leaf framing. -/
  95: theorem owning_frame (x : Public) (kind : Tree) (own : Leaf)
  96:     (source : Round84.SourceLeaf kind own) : Round84.Frame x .leaf own.address :=
  97:   .leaf kind own source
  98: 
  99: #print axioms honest_leaf_transport
 100: #print axioms owning_frame
 101: end AspisRR.Round128
```

## AspisRR128TransportExamples.lean

SHA256: 88c9d21d031ef440fedb89c4ad0ccff1904314eaab1745ff59f6c20b22dad287

```lean
   1: import AspisRR128HiddenHistoryTransport
   2: import AspisRR127HistoryObstruction
   3: 
   4: set_option autoImplicit false
   5: noncomputable section
   6: namespace AspisV8R19.HiddenHistoryExamples
   7: open MemoizedProgramLaw OracleResampling AspisV8PairedCommitment
   8: open HiddenHistoryObstruction
   9: attribute [local instance] Classical.propDecidable
  10: 
  11: /-- D consists exactly of the one parent read, with identity answer transport.
  12: Only its hidden-operand byte changes. No baseline coordinate is in D. -/
  13: def substitution (v w : Bool) (i j : Address) (e : Bool ≃ Bool) : Prop :=
  14:   i = parent v false ∧ j = parent w false ∧ e = Equiv.refl Bool
  15: 
  16: def family (b v : Bool) : Program Address Bool (Bool × List Bool) :=
  17:   .ask (parent v false) fun a => .done (b,[a])
  18: 
  19: def history (b v : Bool) : Table Address Bool :=
  20:   put (put (fun _ => none) baseline b) leaf v
  21: 
  22: theorem control (b v w : Bool) :
  23:     ControlOblivious (substitution v w) (family b v) (family b w) := by
  24:   apply ControlOblivious.ask _ _ (Equiv.refl Bool)
  25:   · exact ⟨rfl,rfl,rfl⟩
  26:   · intro a; exact .done _
  27: 
  28: theorem coverage (b v w : Bool) :
  29:     FreshCoverage (substitution v w) (family b v) (family b w)
  30:       (history b v) (history b w) := by
  31:   apply FreshCoverage.fresh _ _ (Equiv.refl Bool)
  32:   · exact ⟨rfl,rfl,rfl⟩
  33:   · simp [history,put,parent,baseline,leaf]
  34:   · simp [history,put,parent,baseline,leaf]
  35:   · intro a; exact .done _ _ _
  36: 
  37: /-- Nonempty satisfier, conditional on EACH actual retained adversarial answer,
  38: with the honest leaf already in the full table; no baseline repair. -/
  39: theorem satisfier (b : Bool) (f : (Bool × List Bool) → Bool → ℚ) :
  40:     mean (fun v => lazyMean (family b v) (history b v) (fun r => f r.2 v)) =
  41:     mean (fun v => mean (fun w =>
  42:       lazyMean (family b v) (history b v) (fun r => f r.2 w))) :=
  43:   HiddenHistoryTransport substitution (family b) (history b) (control b) (coverage b) f
  44: 
  45: theorem baseline_unchanged (b v a : Bool) :
  46:     put (history b v) (parent v false) a baseline = some b := by
  47:   simp [history,put,parent,baseline,leaf]
  48: 
  49: /-- Round127's post-leaf continuations, with the private label erased from
  50: outcomes. The obstruction is a CONTROL violation even with arbitrary input
  51: substitutions and arbitrary answer bijections. -/
  52: def varying (v : Bool) : Program Address Bool (List Bool) :=
  53:   .ask (parent v false) fun a =>
  54:     if v then .done [a] else .ask (parent v true) fun c => .done [a,c]
  55: 
  56: theorem violator (D : Address → Address → (Bool ≃ Bool) → Prop) :
  57:     ¬ ControlOblivious D (varying false) (varying true) := by
  58:   intro h
  59:   cases h with
  60:   | ask i j e p q input next =>
  61:     have bad := next false
  62:     cases bad
  63: 
  64: #print axioms control
  65: #print axioms coverage
  66: #print axioms satisfier
  67: #print axioms baseline_unchanged
  68: #print axioms violator
  69: end AspisV8R19.HiddenHistoryExamples
```

## AspisRR128TreeControl.lean

SHA256: 007485f1d6f88dbfe11cb1bc3f61b3942306266d0c3d1c369974f3a027f374a6

```lean
   1: import AspisRR128HiddenHistoryTransport
   2: import AspisRR89SymbolicTree
   3: 
   4: /-! Fixed-height node-building from historical honest leaf labels. This is an
   5: oracle-program model, not a source conformance theorem. Only parent input
   6: bytes contain leaf labels; every positive-height build returns its root. -/
   7: set_option autoImplicit false
   8: noncomputable section
   9: namespace AspisRR.Round128
  10: open FS FS2 AspisV8PairedCommitment AspisR1
  11: open AspisV8R19.MemoizedProgramLaw AspisV8R19.OracleProgramOps
  12: open AspisV8R19.OracleResampling
  13: open AspisV8R19.DuplexFrames AspisV8R19.SourceDuplexStep
  14: open AspisRR.Repaired AspisRR.Operational
  15: open PVSim.Round23 PVSim.Round23.Provenance
  16: open AspisRR.VisitTrace
  17: attribute [local instance] Classical.propDecidable
  18: 
  19: /-- Substitution is restricted to source-framed parent inputs. Answers retain
  20: identity under this tree coupling. No leaf/baseline address is rewritten. -/
  21: def NodeSubstitution (i j : Bytes) (e : State ≃ State) : Prop :=
  22:   (∃ a b, i = Fixed.nodeAddress a b) ∧
  23:   (∃ a b, j = Fixed.nodeAddress a b) ∧ e = Equiv.refl State
  24: 
  25: def nodes : Nat → (Nat → State) → Nat → Program Bytes State State
  26:   | 0, labels, pos => .done (labels pos)
  27:   | n+1, labels, pos => bind (nodes n labels (2*pos)) fun a =>
  28:       bind (nodes n labels (2*pos+1)) fun b =>
  29:         .ask (Fixed.nodeAddress a b) fun root => .done root
  30: 
  31: theorem control_bind {I A B O : Type}
  32:     (D : I → I → (A ≃ A) → Prop) (p q : Program I A B)
  33:     (h : ControlOblivious D p q) (k l : B → Program I A O)
  34:     (next : ∀ b, ControlOblivious D (k b) (l b)) :
  35:     ControlOblivious D (bind p k) (bind q l) := by
  36:   induction h with
  37:   | done b => exact next b
  38:   | ask i j e p q input h ih =>
  39:       exact .ask i j e _ _ input ih
  40: 
  41: /-- Positive height ensures the publication is a received parent answer,
  42: never the hidden historical leaf itself. There is no label-dependent abort,
  43: retry, publication decision, or read-count branch. -/
  44: theorem tree_control (n : Nat) (l m : Nat → State) (pos : Nat) :
  45:     ControlOblivious NodeSubstitution (nodes (n+1) l pos) (nodes (n+1) m pos) := by
  46:   induction n generalizing pos with
  47:   | zero =>
  48:       apply ControlOblivious.ask _ _ (Equiv.refl State)
  49:       · exact ⟨⟨_,_,rfl⟩,⟨_,_,rfl⟩,rfl⟩
  50:       · intro a; exact .done a
  51:   | succ n ih =>
  52:       apply control_bind NodeSubstitution _ _ (ih (2*pos))
  53:       intro a
  54:       apply control_bind NodeSubstitution _ _ (ih (2*pos+1))
  55:       intro b
  56:       apply ControlOblivious.ask _ _ (Equiv.refl State)
  57:       · exact ⟨⟨a,b,rfl⟩,⟨a,b,rfl⟩,rfl⟩
  58:       · intro root; exact .done root
  59: 
  60: def nodeCount : Nat → Nat
  61:   | 0 => 0
  62:   | n+1 => nodeCount n + nodeCount n + 1
  63: 
  64: theorem read_count (H : Bytes → State) (n : Nat) (labels : Nat → State) (pos : Nat) :
  65:     (eval H (nodes n labels pos)).1.length = nodeCount n := by
  66:   induction n generalizing pos with
  67:   | zero => rfl
  68:   | succ n ih =>
  69:       simp only [nodes,eval_bind,eval,List.length_append,List.length_cons,
  70:         List.length_nil,ih,nodeCount]
  71:       omega
  72: 
  73: theorem source_frame (x : Public) (a b : State) :
  74:     Round84.Frame x .node (Fixed.nodeAddress a b) := .node a b
  75: 
  76: theorem source_height_control (kind : Tree) (l m : Nat → State) (pos : Nat) :
  77:     ControlOblivious NodeSubstitution
  78:       (nodes (Round89.treeHeight kind) l pos) (nodes (Round89.treeHeight kind) m pos) := by
  79:   rw [Round89.height_eq]
  80:   exact tree_control 17 l m pos
  81: 
  82: /-- A CONDITIONAL historical-label instance. The cache-coverage premise is
  83: explicit and is not proved by heights, framing, or tree_control. It must hold
  84: in both runs, including every retained subsequent read after a moved parent.
  85: This theorem does not attach the historical-label sampler to the honest call. -/
  86: theorem historical_labels_transport {V : Type} [Fintype V] [Nonempty V]
  87:     (kind : Tree) (labels : V → Nat → State) (t : V → Table Bytes State)
  88:     (coverage : ∀ v w, FreshCoverage NodeSubstitution
  89:       (nodes (Round89.treeHeight kind) (labels v) 0)
  90:       (nodes (Round89.treeHeight kind) (labels w) 0) (t v) (t w))
  91:     (f : State → V → ℚ) :
  92:     mean (fun v => lazyMean (nodes (Round89.treeHeight kind) (labels v) 0)
  93:       (t v) (fun r => f r.2 v)) =
  94:     mean (fun v => mean (fun w => lazyMean
  95:       (nodes (Round89.treeHeight kind) (labels v) 0) (t v) (fun r => f r.2 w))) :=
  96:   HiddenHistoryTransport (fun _ _ => NodeSubstitution) _ t
  97:     (fun v w => source_height_control kind (labels v) (labels w) 0) coverage f
  98: 
  99: #print axioms control_bind
 100: #print axioms tree_control
 101: #print axioms read_count
 102: #print axioms source_frame
 103: #print axioms source_height_control
 104: #print axioms historical_labels_transport
 105: end AspisRR.Round128
```
