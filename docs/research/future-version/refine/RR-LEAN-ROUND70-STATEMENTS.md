# Round 70 complete statements and hypothesis audit

All statements below are model theorems. No emitted-code refinement, client conformance, conditional Q22 law, probability bound, join or endpoint is established.

All full statements, including implicit namespace context and explicit Prop premises, follow. accepted_carrier retains exactly round69 accepted_positions premises: honest code, provider, conditional table law, universal first-read budget, reused acceptance, and exclusion of MissingLabelSHA2, Collision and DuplicateHonestLeaf. These are inherited named operational premises and charged events; no new premise is added. Source attachment remains pending. Auxiliary query injectivity is derived from successful strict decoding, not assumed for actual candidates. Generic choice_legal and covered_exact use injectivity, discharged by candidate_transport. Generic pullback and counting statements have no Prop premise. No actual uniformity or historical cap is claimed.

## AspisRR70AcceptedCarrier.lean

```lean
   1 import AspisRR70CarrierTransport
   2 
   3 /-! The obligation-5 accepted witness on the raw coverage carrier. -/
   4 set_option autoImplicit false
   5 noncomputable section
   6 namespace AspisRR.Round70
   7 open FS FS2 AspisV8PairedCommitment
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
  20 theorem accepted_carrier (H : Bytes → State) (iv : State) (n c Q : Nat)
  21     (sample : Nat → Fin n → Program Bytes State Public)
  22     (runs : Public → History → Law SRun)
  23     (code : Fin n → Public → History → Program Bytes State (JointCall SRun))
  24     (honest : Round68.HonestCodeWellFormed3 code)
  25     (provider : ChronologicalProviderFixed n c code)
  26     (law : ConditionalTableLawFixed (Round47.simulator runs) n code)
  27     (nc pc : Nat → Fin n) (adv : Adversary) (D : LiteralByteProtocol.Decoder)
  28     (coins : HonestIdeal.Coins) :
  29     let G := VisitTrace.game sample code nc pc adv 0 [] [] 0 ⟨emptyTable,[],[]⟩
  30     let T := VisitTrace.experiment D AspisR33.dV_aspisR33 G
  31     let z := VisitTrace.run H T
  32     (∀ H', firstReads emptyTable (eval H' (VisitTrace.erase T)).1 ≤ Q) →
  33     RootSplit.ReusedAccept (Round47.own T) (eval H (VisitTrace.erase T)) coins →
  34     ¬ Round64.MissingLabelSHA2 D z → ¬ Round56.Collision iv Q z →
  35     ¬ Round67.DuplicateHonestLeaf z →
  36     ∃ (p : Parsed) (q : Fin 22 → Fin 262144) (kind k : Nat) (v : Invocation SRun),
  37       Round56.Candidate D z p q kind k v ∧
  38       ∃ (id : CommitmentId) (t : Tree),
  39         Round56.Instance v id t (committedRoot p kind) ∧
  40           choice q ∈ covered 22 (pullback kind
  41             (Round69.openedPositions z.2.2.2 z.2.2.2.length id)) := by
  42   intro G T z budget accepted noMissing noCollision noDuplicate
  43   obtain ⟨p,q,kind,k,v,candidate,id,t,inst,positions⟩ :=
  44     Round69.accepted_positions H iv n c Q sample runs code honest provider law
  45       nc pc adv D coins budget accepted noMissing noCollision noDuplicate
  46   exact ⟨p,q,kind,k,v,candidate,id,t,inst,
  47     (candidate_transport D z p q kind k v id candidate).2.mp positions⟩
  48 
  49 /-- Finite envelope only, before the obligation-7 historical union cap. -/
  50 theorem counting_envelope (kind : Nat) (opened : Finset Nat) :
  51     ((covered 22 (pullback kind opened)).card : ℚ) /
  52         (choices (Pos := Raw) 22).card ≤
  53       (Nat.choose (if kind = 2 then opened.card * 4 else opened.card) 22 : ℚ) /
  54         Nat.choose 262144 22 := by
  55   rw [counting]
  56   apply div_le_div_of_nonneg_right _ (by positivity)
  57   exact_mod_cast Nat.choose_le_choose 22 (pullback_card kind opened)
  58 
  59 #print axioms accepted_carrier
  60 #print axioms counting_envelope
  61 end AspisRR.Round70
  62 end
```

## AspisRR70CarrierTransport.lean

```lean
   1 import AspisRR69AcceptedPositions
   2 import AspisRR32ReuseSchedule
   3 
   4 /-! Deterministic carrier transport only; no sampler law or historical cap. -/
   5 set_option autoImplicit false
   6 noncomputable section
   7 namespace AspisRR.Round70
   8 open AspisR1 AspisRR.RootCoverage
   9 attribute [local instance] Classical.propDecidable
  10 attribute [local irreducible] Nat.choose
  11 
  12 abbrev Raw := Fin 262144
  13 
  14 def checked (kind : Nat) (u : Raw) : Nat :=
  15   if kind = 2 then u.val / 4 else u.val
  16 
  17 def pullback (kind : Nat) (opened : Finset Nat) : Finset Raw :=
  18   Finset.univ.filter fun u => checked kind u ∈ opened
  19 
  20 def choice (q : Fin 22 → Raw) : Finset Raw := Finset.univ.image q
  21 
  22 theorem index_exact (q : Fin 22 → Raw) (kind : Nat) (pos : Fin 22) :
  23     OraclePortSelectedDraft.index q kind pos.val = checked kind (q pos) := by
  24   simp [OraclePortSelectedDraft.index,checked,Nat.mod_eq_of_lt pos.isLt]
  25 
  26 theorem queries_injective (tr : RawCutTranscriptRun.ErasedPrefix)
  27     (q : Fin 22 → Raw) (h : OraclePortSelectedDraft.queries tr = some q) :
  28     Function.Injective q := by
  29   unfold OraclePortSelectedDraft.queries at h
  30   cases he : tr.rounds[31]? with
  31   | none => simp [he] at h
  32   | some mc =>
  33     rcases mc with ⟨m,c⟩
  34     rw [he] at h
  35     change (match c.1 with
  36       | .queries (.ok xs) => LiteralQueryRead.decode xs
  37       | _ => none) = some q at h
  38     cases hc : c.1 <;> rw [hc] at h
  39     all_goals try contradiction
  40     case queries result =>
  41       cases result with
  42       | error e => contradiction
  43       | ok xs => exact (LiteralQueryRead.decode_success xs q h).2
  44 
  45 theorem choice_legal (q : Fin 22 → Raw) (hq : Function.Injective q) :
  46     choice q ∈ choices 22 := by
  47   simp [choices,choice,Finset.mem_powersetCard,Finset.card_image_of_injective _ hq]
  48 
  49 theorem subset_exact (q : Fin 22 → Raw) (kind : Nat) (opened : Finset Nat) :
  50     choice q ⊆ pullback kind opened ↔
  51       ∀ pos : Fin 22, OraclePortSelectedDraft.index q kind pos.val ∈ opened := by
  52   simp [choice,pullback,Finset.image_subset_iff,index_exact]
  53 
  54 theorem folded_exact (opened : Finset Nat) (u : Raw) :
  55     u ∈ pullback 2 opened ↔ u.val ∈ CampaignAccounting.foldedPullback opened := by
  56   simp only [pullback,Finset.mem_filter,Finset.mem_univ,true_and,checked,ite_true,
  57     CampaignAccounting.foldedPullback,Finset.mem_biUnion,Finset.mem_image,Finset.mem_range]
  58   constructor
  59   · intro h
  60     exact ⟨u.val/4,h,u.val%4,by omega,by omega⟩
  61   · rintro ⟨x,hx,r,hr,eq⟩
  62     have : u.val/4 = x := by omega
  63     simpa [this] using hx
  64 
  65 /-- Duplicated checked parents are retained, never declared distinct. -/
  66 theorem folded_duplicates (u v : Raw) :
  67     checked 2 u = checked 2 v ↔ u.val/4 = v.val/4 := by rfl
  68 
  69 theorem pullback_card (kind : Nat) (opened : Finset Nat) :
  70     (pullback kind opened).card ≤ if kind = 2 then opened.card * 4 else opened.card := by
  71   have inj : Function.Injective (fun u : Raw => u.val) := Fin.val_injective
  72   have card : ((pullback kind opened).image (fun u => u.val)).card =
  73       (pullback kind opened).card := Finset.card_image_of_injective _ inj
  74   rw [← card]
  75   split_ifs with h
  76   · subst kind
  77     exact (Finset.card_le_card (by
  78       intro x hx
  79       obtain ⟨u,hu,rfl⟩ := Finset.mem_image.mp hx
  80       exact (folded_exact opened u).mp hu)).trans
  81         (CampaignAccounting.foldedPullback_card opened)
  82   · apply Finset.card_le_card
  83     intro x hx
  84     obtain ⟨u,hu,rfl⟩ := Finset.mem_image.mp hx
  85     simpa [pullback,checked,h] using hu
  86 
  87 /-- Exact finite counting envelope on raw challenges, including folded fibres. -/
  88 theorem counting (kind : Nat) (opened : Finset Nat) :
  89     ((covered 22 (pullback kind opened)).card : ℚ) /
  90         (choices (Pos := Raw) 22).card =
  91       (Nat.choose (pullback kind opened).card 22 : ℚ) / Nat.choose 262144 22 := by
  92   have h := reused_root_coverage 22 (pullback kind opened)
  93   rw [Fintype.card_fin] at h
  94   exact h
  95 
  96 /-- Obligation 5's exact output becomes coverage of the RAW 22-choice.
  97 The injectivity premise here is derived from Candidate below. -/
  98 theorem covered_exact (z : Round56.Observation) (q : Fin 22 → Raw)
  99     (kind : Nat) (id : Repaired.CommitmentId) (hq : Function.Injective q) :
 100     Round69.Covered' z q kind id ↔
 101       choice q ∈ covered 22 (pullback kind
 102         (Round69.openedPositions z.2.2.2 z.2.2.2.length id)) := by
 103   rw [Round69.kernel_covered_iff]
 104   have legal := choice_legal q hq
 105   simp only [legal,true_and,subset_exact,Round69.Covered',Round69.available_exact]
 106 
 107 /-- The SAME accepted candidate supplies the strict decoder rule, without a
 108 new distinctness, freshness, uniformity or folded-parent premise. -/
 109 theorem candidate_transport (D : LiteralByteProtocol.Decoder) (z : Round56.Observation)
 110     (p : OraclePortCompactDraft.Parsed) (q : Fin 22 → Raw) (kind k : Nat)
 111     (v : VisitTrace.Invocation PVSim.Round23.Provenance.SRun) (id : Repaired.CommitmentId)
 112     (candidate : Round56.Candidate D z p q kind k v) :
 113     choice q ∈ choices 22 ∧
 114       (Round69.Covered' z q kind id ↔
 115         choice q ∈ covered 22 (pullback kind
 116           (Round69.openedPositions z.2.2.2 z.2.2.2.length id))) := by
 117   have hq := queries_injective _ q candidate.2.1
 118   exact ⟨choice_legal q hq,covered_exact z q kind id hq⟩
 119 
 120 #print axioms index_exact
 121 #print axioms queries_injective
 122 #print axioms choice_legal
 123 #print axioms subset_exact
 124 #print axioms folded_exact
 125 #print axioms folded_duplicates
 126 #print axioms pullback_card
 127 #print axioms counting
 128 #print axioms covered_exact
 129 #print axioms candidate_transport
 130 end AspisRR.Round70
 131 end
```

