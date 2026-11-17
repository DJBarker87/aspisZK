# Round 71 complete statements and hypothesis audit

All statements below are model theorems. No emitted-code refinement, client conformance, conditional Q22 law, probability bound, join or endpoint is established.

All hypotheses are explicit in the full sources below. OpeningBudget counts opening EVENT occurrences in the entire erased SRun, not a coverage-set cardinality. It is the brief-named source-envelope precondition in newly explicit syntactic form, retained for client attachment. SourceOpeningBudget universally applies it to the same code on completed histories. This is stronger than the distinct-address S2+ bound and not a consequence of HonestCodeWellFormed3; the local diagnostic establishes that the address bound alone does not imply the occurrence budget. BudgetVisits is a proof-local traversal derived by operational_budgets. historical_cap and historical_counting take the per-run syntactic budget and no other Prop premise. policy_cap/query42/target8/policy_counting additionally take the numeric ownership policy explicitly named in the brief, solely as an implication, not a discharged wallet fact. union_exact/raw_union_exact/position_mem have no Prop premise. per_call_positions/per_call_raw take the local syntactic budget. accepted_cap retains all accepted_carrier premises (honest source, provider, conditional table law, total-first-read budget, reused acceptance, and exclusions of MissingLabelSHA2, Collision and DuplicateHonestLeaf) and adds only the newly explicit brief-named SourceOpeningBudget. No Reuse/Outside exclusion is added. budget traversal lemmas take the shown head/tail traversal or TableAgrees induction inputs, all discharged by operational_budgets. No uniformity, freshness, metadata association, no-conflict or root/instance uniqueness premise is added. No actual sampler law, wallet k bound, or probability mass law is claimed.

## AspisRR71AcceptedCap.lean

```lean
   1 import AspisRR71SourceEnvelope
   2 
   3 /-! Obligation 7 on the SAME obligation-5/6 accepted witness. -/
   4 set_option autoImplicit false
   5 noncomputable section
   6 namespace AspisRR.Round71
   7 open FS FS2 AspisV8PairedCommitment AspisRR.RootCoverage
   8 open AspisV8R19.DuplexFrames AspisV8R19.SourceDuplexStep
   9 open AspisV8R19.MemoizedProgramLaw AspisV8R19.OracleProgramOps
  10 open AspisRR.Repaired PVSim.Round23 PVSim.Round23.Provenance
  11 open AspisR1 BinMerkle32Path OraclePortStoredExperimentC4
  12 open OraclePortCompactDraft OraclePortSelectedDraft OraclePortBatchDraft
  13 open OraclePortAllSelectedRecoveryC6
  14 open AspisRR.Operational VisitTrace Round50 Round51 AspisOneTx
  15 attribute [local instance] Classical.propDecidable
  16 
  17 open AspisRR.RootCoverage
  18 attribute [local irreducible] Nat.choose
  19 
  20 theorem accepted_cap (H : Bytes → State) (iv : State) (n c Q : Nat)
  21     (sample : Nat → Fin n → Program Bytes State Public)
  22     (runs : Public → History → Law SRun)
  23     (code : Fin n → Public → History → Program Bytes State (JointCall SRun))
  24     (honest : Round68.HonestCodeWellFormed3 code)
  25     (sourceBudget : SourceOpeningBudget code)
  26     (provider : ChronologicalProviderFixed n c code)
  27     (law : ConditionalTableLawFixed (Round47.simulator runs) n code)
  28     (nc pc : Nat → Fin n) (adv : Adversary) (D : LiteralByteProtocol.Decoder)
  29     (coins : HonestIdeal.Coins) :
  30     let G := VisitTrace.game sample code nc pc adv 0 [] [] 0 ⟨emptyTable,[],[]⟩
  31     let T := VisitTrace.experiment D AspisR33.dV_aspisR33 G
  32     let z := VisitTrace.run H T
  33     (∀ H', firstReads emptyTable (eval H' (VisitTrace.erase T)).1 ≤ Q) →
  34     RootSplit.ReusedAccept (Round47.own T) (eval H (VisitTrace.erase T)) coins →
  35     ¬ Round64.MissingLabelSHA2 D z → ¬ Round56.Collision iv Q z →
  36     ¬ Round67.DuplicateHonestLeaf z →
  37     ∃ (p : Parsed) (q : Fin 22 → Fin 262144) (kind k : Nat) (v : Invocation SRun),
  38       Round56.Candidate D z p q kind k v ∧
  39       ∃ (id : CommitmentId) (t : Tree),
  40         Round56.Instance v id t (committedRoot p kind) ∧
  41           Round70.choice q ∈ covered 22 (Round70.pullback kind
  42             (Round69.openedPositions z.2.2.2 z.2.2.2.length id)) ∧
  43       (Round70.pullback kind (Round69.openedPositions z.2.2.2 z.2.2.2.length id)).card ≤
  44         264 * Round71.k z.2.2.2 z.2.2.2.length id ∧
  45       ((covered 22 (Round70.pullback kind
  46         (Round69.openedPositions z.2.2.2 z.2.2.2.length id))).card : ℚ) /
  47         (choices (Pos := Round70.Raw) 22).card ≤
  48           Round44.coverage (Round71.k z.2.2.2 z.2.2.2.length id) := by
  49   intro G T z budget accepted noMissing noCollision noDuplicate
  50   obtain ⟨p,q,kind,k,v,candidate,id,t,inst,positions⟩ :=
  51     Round69.accepted_positions H iv n c Q sample runs code honest provider law
  52       nc pc adv D coins budget accepted noMissing noCollision noDuplicate
  53   have budgets := operational_budgets H sample code sourceBudget nc pc adv D
  54   exact ⟨p,q,kind,k,v,candidate,id,t,inst,
  55     (Round70.candidate_transport D z p q kind k v id candidate).2.mp positions,
  56     historical_cap z.2.2.2 z.2.2.2.length id kind budgets,
  57     historical_counting z.2.2.2 z.2.2.2.length id kind budgets⟩
  58 
  59 /-- Same deterministic kernel at either named numeric policy. No statement
  60 that the wallet satisfies the policy and no actual probability law is made. -/
  61 theorem policy_counting (calls : List (Invocation SRun)) (cut : Nat)
  62     (id : CommitmentId) (kind K : Nat)
  63     (budget : ∀ v ∈ calls, OpeningBudget v.call.privateRun)
  64     (ownership : Round71.k calls cut id ≤ K) :
  65     ((covered 22 (Round70.pullback kind
  66       (Round69.openedPositions calls cut id))).card : ℚ) /
  67         (choices (Pos := Round70.Raw) 22).card ≤ Round44.coverage K :=
  68   Round44.coverage_le K _ (policy_cap calls cut id kind K budget ownership)
  69 
  70 #print axioms accepted_cap
  71 #print axioms policy_counting
  72 end AspisRR.Round71
  73 end
```

## AspisRR71HistoricalCap.lean

```lean
   1 import AspisRR70AcceptedCarrier
   2 
   3 /-! The brief's fixed honest-call source envelope is stated syntactically:
   4 at most 22*3 opening events in the entire returned run, including refused
   5 work and internal retries. This is not inferred from S2+'s ADDRESS bound.
   6 Its client attachment and W-INSTANCE-OWNERSHIP remain source obligations. -/
   7 set_option autoImplicit false
   8 noncomputable section
   9 namespace AspisRR.Round71
  10 open AspisV8R19.DuplexFrames AspisV8R19.SourceDuplexStep
  11 open AspisRR.Repaired PVSim.Round23 PVSim.Round23.Provenance
  12 open AspisRR.VisitTrace
  13 attribute [local instance] Classical.propDecidable
  14 
  15 /-- All opening occurrences, before the saved-observer filter. -/
  16 def openings (r : SRun) : List Leaf :=
  17   r.erase.events.filterMap fun e => match e with | .opening l => some l | _ => none
  18 
  19 /-- Syntactic source-envelope precondition named in obligation 7. Counts
  20 occurrences, not distinct addresses, and imposes no instance/root agreement. -/
  21 def OpeningBudget (r : SRun) : Prop := (openings r).length ≤ 22*3
  22 
  23 def positions (v : Invocation SRun) (id : CommitmentId) : Finset Nat :=
  24   ((Round58.visibleLeaves v.publicInput v.history v.call).filter
  25     (fun l => l.instanceId = id)).toFinset.image Leaf.position
  26 
  27 def traceAt (calls : List (Invocation SRun)) (i : Nat) : AspisRR.Repaired.CompletionTrace :=
  28   match calls[i]? with
  29   | none => []
  30   | some v => Round47.trace v.publicInput v.history v.call
  31 
  32 def positionsAt (calls : List (Invocation SRun)) (id : CommitmentId) (i : Nat) : Finset Nat :=
  33   match calls[i]? with | none => ∅ | some v => positions v id
  34 
  35 /-- Exactly Round42's saving-call occurrence count, clipped at this cut.
  36 Private saves count; an opening without a save cannot contribute. -/
  37 def savingCalls (calls : List (Invocation SRun)) (cut : Nat) (id : CommitmentId) : Finset Nat :=
  38   Round42.savingCalls (Finset.range (min cut calls.length)) (traceAt calls) id
  39 
  40 def k (calls : List (Invocation SRun)) (cut : Nat) (id : CommitmentId) : Nat :=
  41   (savingCalls calls cut id).card
  42 
  43 theorem position_mem (v : Invocation SRun) (id : CommitmentId) (p : Nat) :
  44     p ∈ positions v id ↔ ∃ l, Round56.Visible v l ∧ l.instanceId = id ∧ l.position = p := by
  45   simp only [positions,Finset.mem_image,List.mem_toFinset,List.mem_filter,
  46     decide_eq_true_eq]
  47   constructor
  48   · rintro ⟨l,⟨vis,hi⟩,hp⟩
  49     exact ⟨l,(Round58.visible_exact _ _ _ l).mp vis,hi,hp⟩
  50   · rintro ⟨l,vis,hi,hp⟩
  51     exact ⟨l,⟨(Round58.visible_exact _ _ _ l).mpr vis,hi⟩,hp⟩
  52 
  53 theorem per_call_positions (v : Invocation SRun) (id : CommitmentId)
  54     (budget : OpeningBudget v.call.privateRun) : (positions v id).card ≤ 66 := by
  55   calc
  56     _ ≤ ((Round58.visibleLeaves v.publicInput v.history v.call).filter
  57         (fun l => l.instanceId = id)).toFinset.card := Finset.card_image_le
  58     _ ≤ ((Round58.visibleLeaves v.publicInput v.history v.call).filter
  59         (fun l => l.instanceId = id)).length := List.toFinset_card_le _
  60     _ ≤ (Round58.visibleLeaves v.publicInput v.history v.call).length := List.length_filter_le _ _
  61     _ ≤ (openings v.call.privateRun).length := List.length_filter_le _ _
  62     _ ≤ 66 := budget
  63 
  64 /-- Uniform across kinds; kind 2 pays its four raw preimages. -/
  65 theorem per_call_raw (v : Invocation SRun) (id : CommitmentId) (kind : Nat)
  66     (budget : OpeningBudget v.call.privateRun) :
  67     (Round70.pullback kind (positions v id)).card ≤ 264 := by
  68   have h := Round70.pullback_card kind (positions v id)
  69   have b := per_call_positions v id budget
  70   split_ifs at h <;> omega
  71 
  72 /-- Exact union, preserving repeated calls/roots, all kinds and refused work.
  73 No metadata association, uniqueness or successful-reply premise is needed. -/
  74 theorem union_exact (calls : List (Invocation SRun)) (cut : Nat) (id : CommitmentId) :
  75     Round69.openedPositions calls cut id =
  76       (savingCalls calls cut id).biUnion (positionsAt calls id) := by
  77   ext p
  78   rw [← Round69.available_exact]
  79   simp only [Finset.mem_biUnion]
  80   constructor
  81   · rintro ⟨i,v,l,prior,hit,vis,hi,hp⟩
  82     have ilt : i < calls.length := List.getElem?_eq_some_iff.mp hit |>.1
  83     refine ⟨i,?_,?_⟩
  84     · simp only [savingCalls,Round42.savingCalls,Finset.mem_filter,Finset.mem_range]
  85       refine ⟨by omega,?_⟩
  86       rw [traceAt,hit]
  87       exact ⟨l.root,l.position,l.label,by simpa only [Leaf.saved,hi] using vis.2.2⟩
  88     · rw [positionsAt,hit,position_mem]
  89       exact ⟨l,vis,hi,hp⟩
  90   · rintro ⟨i,mem,hp⟩
  91     have prior : i < min cut calls.length := Finset.mem_range.mp (Finset.mem_filter.mp mem).1
  92     have ilt : i < calls.length := by omega
  93     let v := calls[i]
  94     have hit : calls[i]? = some v := by simp [v]
  95     rw [positionsAt,hit,position_mem] at hp
  96     obtain ⟨l,vis,hi,hp⟩ := hp
  97     exact ⟨i,v,l,by omega,hit,vis,hi,hp⟩
  98 
  99 /-- Pullback commutes with the union on the actual raw carrier. -/
 100 theorem raw_union_exact (calls : List (Invocation SRun)) (cut : Nat)
 101     (id : CommitmentId) (kind : Nat) :
 102     Round70.pullback kind (Round69.openedPositions calls cut id) =
 103       (savingCalls calls cut id).biUnion
 104         (fun i => Round70.pullback kind (positionsAt calls id i)) := by
 105   rw [union_exact]
 106   ext u
 107   simp [Round70.pullback]
 108 
 109 /-- m <= 264*k, with k the SAME actual saving-call count as Round42.
 110 The only source envelope is a count of syntactic opening occurrences. -/
 111 theorem historical_cap (calls : List (Invocation SRun)) (cut : Nat)
 112     (id : CommitmentId) (kind : Nat)
 113     (budget : ∀ v ∈ calls, OpeningBudget v.call.privateRun) :
 114     (Round70.pullback kind (Round69.openedPositions calls cut id)).card ≤
 115       264 * k calls cut id := by
 116   rw [raw_union_exact]
 117   calc
 118     _ ≤ ∑ i ∈ savingCalls calls cut id,
 119         (Round70.pullback kind (positionsAt calls id i)).card := Finset.card_biUnion_le
 120     _ ≤ ∑ _i ∈ savingCalls calls cut id, 264 := by
 121       apply Finset.sum_le_sum
 122       intro i mem
 123       have ilt : i < calls.length := by
 124         have h : i < min cut calls.length := Finset.mem_range.mp (Finset.mem_filter.mp mem).1
 125         omega
 126       let v := calls[i]
 127       have hit : calls[i]? = some v := by simp [v]
 128       rw [positionsAt,hit]
 129       exact per_call_raw v id kind (budget v (List.mem_of_getElem? hit))
 130     _ = 264 * k calls cut id := by simp [k,Nat.mul_comm]
 131 
 132 /-- Direct input to obligation 9's unchanged counting kernel. No Q22 law. -/
 133 theorem historical_counting (calls : List (Invocation SRun)) (cut : Nat)
 134     (id : CommitmentId) (kind : Nat)
 135     (budget : ∀ v ∈ calls, OpeningBudget v.call.privateRun) :
 136     ((AspisRR.RootCoverage.covered 22
 137       (Round70.pullback kind (Round69.openedPositions calls cut id))).card : ℚ) /
 138       (AspisRR.RootCoverage.choices (Pos := Round70.Raw) 22).card ≤
 139         Round44.coverage (k calls cut id) :=
 140   Round44.coverage_le _ _ (historical_cap calls cut id kind budget)
 141 
 142 /-- Numeric policies are implications, not wallet source discharge. -/
 143 theorem policy_cap (calls : List (Invocation SRun)) (cut : Nat)
 144     (id : CommitmentId) (kind K : Nat)
 145     (budget : ∀ v ∈ calls, OpeningBudget v.call.privateRun)
 146     (ownership : k calls cut id ≤ K) :
 147     (Round70.pullback kind (Round69.openedPositions calls cut id)).card ≤ 264*K :=
 148   (historical_cap calls cut id kind budget).trans (Nat.mul_le_mul_left 264 ownership)
 149 
 150 theorem query42 (calls : List (Invocation SRun)) (cut : Nat)
 151     (id : CommitmentId) (kind : Nat)
 152     (budget : ∀ v ∈ calls, OpeningBudget v.call.privateRun)
 153     (ownership : k calls cut id ≤ 42) :
 154     (Round70.pullback kind (Round69.openedPositions calls cut id)).card ≤ 11088 :=
 155   policy_cap calls cut id kind 42 budget ownership
 156 
 157 theorem target8 (calls : List (Invocation SRun)) (cut : Nat)
 158     (id : CommitmentId) (kind : Nat)
 159     (budget : ∀ v ∈ calls, OpeningBudget v.call.privateRun)
 160     (ownership : k calls cut id ≤ 8) :
 161     (Round70.pullback kind (Round69.openedPositions calls cut id)).card ≤ 2112 :=
 162   policy_cap calls cut id kind 8 budget ownership
 163 
 164 #print axioms position_mem
 165 #print axioms per_call_positions
 166 #print axioms per_call_raw
 167 #print axioms union_exact
 168 #print axioms raw_union_exact
 169 #print axioms historical_cap
 170 #print axioms historical_counting
 171 #print axioms policy_cap
 172 #print axioms query42
 173 #print axioms target8
 174 end AspisRR.Round71
 175 end
```

## AspisRR71SourceEnvelope.lean

```lean
   1 import AspisRR71HistoricalCap
   2 
   3 /-! Propagation of the brief's named syntactic honest-call envelope, not
   4 source conformance. It covers the whole returned SRun even on refusal. -/
   5 set_option autoImplicit false
   6 noncomputable section
   7 namespace AspisRR.Round71
   8 open FS FS2 AspisV8PairedCommitment
   9 open AspisV8R19.DuplexFrames AspisV8R19.SourceDuplexStep
  10 open AspisV8R19.MemoizedProgramLaw AspisV8R19.OracleProgramOps
  11 open AspisR1 AspisRR.Repaired AspisRR.Operational
  12 open PVSim.Round23 PVSim.Round23.Provenance AspisRR.VisitTrace
  13 
  14 /-- Explicit formulation of obligation 7's fixed honest-call source envelope.
  15 This is retained for client attachment, NOT derived from HonestCodeWellFormed3
  16 or S2+'s distinct-address cap. No cardinality of a coverage set is a premise. -/
  17 def SourceOpeningBudget {Seed : Type}
  18     (code : Seed → Public → History → Program Bytes State (JointCall SRun)) : Prop :=
  19   ∀ seed x h H,
  20     OpeningBudget (eval (complete h.table H) (code seed x h)).2.privateRun
  21 
  22 /-- Proof-local traversal; operational exports derive it from source budget. -/
  23 def BudgetVisits (H : Bytes → State) {O : Type} : VisitTrace.Trace SRun O → Prop
  24   | .done _ => True
  25   | .ask _ a next => BudgetVisits H (next (H a))
  26   | .visit _ _ call next => OpeningBudget call.privateRun ∧ BudgetVisits H next
  27 
  28 variable {Seed O R : Type}
  29 
  30 theorem budget_lift (H : Bytes → State) (origin : VisitTrace.Origin)
  31     (P : Program Bytes State O) (k : O → VisitTrace.Trace SRun R)
  32     (tail : BudgetVisits H (k (eval H P).2)) :
  33     BudgetVisits H (seq (lift origin P) k) := by
  34   induction P with
  35   | done o => exact tail
  36   | ask a next ih => exact ih (H a) tail
  37 
  38 theorem budget_seq (H : Bytes → State) (P : VisitTrace.Trace SRun O)
  39     (k : O → VisitTrace.Trace SRun R) (head : BudgetVisits H P)
  40     (tail : BudgetVisits H (k (eval H (VisitTrace.erase P)).2)) :
  41     BudgetVisits H (seq P k) := by
  42   induction P with
  43   | done o => exact tail
  44   | ask origin a next ih => exact ih (H a) head tail
  45   | visit x h call next ih => exact ⟨head.1,ih head.2 tail⟩
  46 
  47 theorem budget_invoke (H : Bytes → State)
  48     (code : Seed → Public → History → Program Bytes State (JointCall SRun))
  49     (honest : SourceOpeningBudget code) (seed : Seed) (x : Public) (h : History)
  50     (agree : TableAgrees H h.table) (k : Reply → History → VisitTrace.Trace SRun O)
  51     (tail : ∀ reply hh, TableAgrees H hh.table → BudgetVisits H (k reply hh)) :
  52     BudgetVisits H (invoke (code seed) x h k) := by
  53   unfold invoke
  54   apply budget_lift
  55   have good := track_agrees H (code seed x h) h agree
  56   have roots := honest seed x h H
  57   rw [complete_agrees H h.table agree] at roots
  58   rw [track_eval] at good ⊢
  59   exact ⟨roots,tail _ _ good⟩
  60 
  61 theorem budget_game (H : Bytes → State)
  62     (sample : Nat → Seed → Program Bytes State Public)
  63     (code : Seed → Public → History → Program Bytes State (JointCall SRun))
  64     (honest : SourceOpeningBudget code) (nc pc : Nat → Seed) (adv : Adversary)
  65     (j : Nat) (xs hs : List Public) (q : Nat) (h : History)
  66     (agree : TableAgrees H h.table) :
  67     BudgetVisits H (VisitTrace.game sample code nc pc adv j xs hs q h) := by
  68   induction adv generalizing j xs hs q h with
  69   | output f => trivial
  70   | hash a k ih =>
  71     exact ih (H a) j xs hs (q+1)
  72       ⟨put h.table a (H a),h.log++[(a,H a)],h.replies⟩ (agrees_put H h.table agree a)
  73   | prove x w k ih =>
  74     by_cases rel : LiteralProtocol.relation x w
  75     · rw [VisitTrace.game,if_pos rel]
  76       apply budget_invoke H code honest (pc j) x h agree
  77       intro reply hh good
  78       exact ih reply (j+1) (x::xs) hs q ⟨hh.table,hh.log,hh.replies++[reply]⟩ good
  79     · rw [VisitTrace.game,if_neg rel]
  80       exact ih none (j+1) (x::xs) hs q ⟨h.table,h.log,h.replies++[none]⟩ agree
  81   | prove_h i k ih =>
  82     unfold VisitTrace.game
  83     apply budget_lift
  84     have good := track_agrees H (sample i (nc j)) h agree
  85     rw [track_eval] at good ⊢
  86     apply budget_invoke H code honest (pc j) _ _ good
  87     intro reply hh good'
  88     exact ih reply (j+1) _ _ q ⟨hh.table,hh.log,hh.replies++[reply]⟩ good'
  89 
  90 theorem budget_member (H : Bytes → State) (T : VisitTrace.Trace SRun O)
  91     (good : BudgetVisits H T) (v : Invocation SRun)
  92     (member : v ∈ (VisitTrace.run H T).2.2.2) :
  93     OpeningBudget v.call.privateRun := by
  94   induction T with
  95   | done o => cases member
  96   | ask origin a next ih => exact ih (H a) good member
  97   | visit x h call next ih =>
  98     rcases List.mem_cons.mp member with eq | mem
  99     · subst v; exact good.1
 100     · exact ih good.2 mem
 101 
 102 /-- Source envelope transported to exactly the experiment invocation list. -/
 103 theorem operational_budgets (H : Bytes → State)
 104     (sample : Nat → Seed → Program Bytes State Public)
 105     (code : Seed → Public → History → Program Bytes State (JointCall SRun))
 106     (sourceBudget : SourceOpeningBudget code) (nc pc : Nat → Seed)
 107     (adv : Adversary) (D : LiteralByteProtocol.Decoder) :
 108     let G := VisitTrace.game sample code nc pc adv 0 [] [] 0 ⟨emptyTable,[],[]⟩
 109     let T := VisitTrace.experiment D AspisR33.dV_aspisR33 G
 110     ∀ v ∈ (VisitTrace.run H T).2.2.2, OpeningBudget v.call.privateRun := by
 111   intro G T v mem
 112   apply budget_member H T _ v mem
 113   apply budget_seq H _ _ (budget_game H sample code sourceBudget nc pc adv
 114     0 [] [] 0 ⟨emptyTable,[],[]⟩ (by intro a v hv; cases hv))
 115   apply budget_lift
 116   trivial
 117 
 118 /-- Non-vacuous compatibility with the existing all-history honest clauses. -/
 119 theorem budget_satisfier : SourceOpeningBudget Round49.emptyCode := by
 120   intro seed x h H
 121   simp [Round49.emptyCode,eval,Round47.replay,OpeningBudget,openings,SRun.erase]
 122 
 123 /-- Distinct-address accounting alone is weaker than an occurrence budget.
 124 This is a local observer diagnostic, not an accepted-context counterexample. -/
 125 def repeatedOpenings (l : Leaf) : SRun :=
 126   ⟨[],(List.range 67).map fun i => .ordinary (.opening {l with position := i}),none⟩
 127 
 128 theorem address_bound_insufficient (x : Public) (h : History) (l : Leaf) :
 129     (Round47.opened x h (Round47.replay x h (repeatedOpenings l))).card ≤ 66 ∧
 130       ¬ OpeningBudget (repeatedOpenings l) := by
 131   constructor
 132   · have eq : Round47.opened x h (Round47.replay x h (repeatedOpenings l)) =
 133         {l.address} := by
 134       ext a
 135       simp [Round47.opened,Round47.eraseCall,PVSim.Round23.openedObserver,
 136         Round47.replay,PVSim.Round23.replay,PVSim.Round23.opened,repeatedOpenings,
 137         SRun.erase,List.flatMap_map,SEvent.erase,Leaf.address,
 138         show ∃ i : Nat, i < 67 from ⟨0,by omega⟩,eq_comm]
 139     rw [eq]
 140     simp
 141   · simp [OpeningBudget,openings,repeatedOpenings,SRun.erase,List.flatMap_map,SEvent.erase,← List.map_eq_flatMap]
 142 
 143 #print axioms budget_lift
 144 #print axioms budget_seq
 145 #print axioms budget_invoke
 146 #print axioms budget_game
 147 #print axioms budget_member
 148 #print axioms operational_budgets
 149 #print axioms budget_satisfier
 150 #print axioms address_bound_insufficient
 151 end AspisRR.Round71
 152 end
```

