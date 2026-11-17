# Round 77 full source statements

All are model theorems, not Rust refinement or a security endpoint.
The surrounding namespace, opens and implicit variables are retained below.

## AspisRR77AcceptedPrefix.lean (complete source with line numbers)

```lean
   1 import AspisRR77CanonicalRecorded
   2 
   3 set_option autoImplicit false
   4 noncomputable section
   5 namespace AspisRR.Round77
   6 open FS FS2 FS2.Duplex
   7 open AspisV8R19.DuplexFrames AspisV8R19.SourceDuplexStep
   8 open AspisV8R19.MemoizedProgramLaw AspisV8R19.OracleProgramOps
   9 open AspisRR.Repaired PVSim.Round23 PVSim.Round23.Provenance
  10 open AspisR1 OraclePortStoredExperimentC4 AspisOneTx
  11 
  12 theorem actual_row_inclusion (D : LiteralByteProtocol.Decoder) (P : Prover)
  13     (H : Bytes → State) (r : Nat) (hr : r < 33) (av : Bytes × State)
  14     (mem : av ∈ (eval H ((LiteralByteProtocol.protocol D).chain H
  15       (AspisR33.Run.input P H).statement (AspisR33.Run.input P H).proof r).toProgram).1) :
  16     av ∈ (AspisR33.Run.run40 D P H).1 := by
  17   have read := AspisR33.Run.chain_reads40 D P H r hr av.1 (List.mem_map.mpr ⟨av,mem,rfl⟩)
  18   have pair := pair_of_read H (AspisR33.HitMass.original D AspisR33.dV_aspisR33 P) av.1 read
  19   have value := FS.eval_consistent H
  20     ((LiteralByteProtocol.protocol D).chain H (AspisR33.Run.input P H).statement
  21       (AspisR33.Run.input P H).proof r).toProgram av mem
  22   simpa only [← value,Prod.mk.eta] using pair
  23 
  24 /-- Every canonical row receipt is in the actual accepted run's shared log.
  25 The message-shape witnesses are obtained from its accepted parser, not supplied
  26 by a source contract. -/
  27 theorem accepted_prefix (D : LiteralByteProtocol.Decoder) (P : Prover)
  28     (H : Bytes → State) (accepted : (AspisR33.Run.run40 D P H).2.2 = true) :
  29     ∃ (c1 : State) (word : LiteralTranscript.C1Word) (b : Nat → SelectedTranscriptParams.Message),
  30       (AspisR33.Run.input P H).proof 0 = .initial c1 word ∧
  31       (∀ r, 0 < r → r ≤ 31 → LiteralTranscript.erase ((AspisR33.Run.input P H).proof r) = .payload (b r)) ∧
  32       BuildRecorded H (AspisR33.Run.run40 D P H).1
  33         (AspisR33.Run.input P H).statement c1 (fun r => (b r).val) 64 := by
  34   classical
  35   obtain ⟨_,_,parsed,q,i,hp,_,_,_,_⟩ := AspisR33.accepted_detailsSR33 _ _ _ H
  36     (AspisR33.Run.accepted40 D P H accepted)
  37   have aligned := (AspisOneTx.parsedS _ _ parsed hp).2.2.1
  38   rw [AspisR33.Run.reached_take33] at aligned
  39   obtain ⟨_,_,_,⟨root,c,row0,bytes0⟩,rows⟩ := aligned
  40   obtain ⟨c0,at0⟩ := OraclePortReachedRootsC6.erased_index D P H 0 (by omega)
  41   have erase0 := congrArg Prod.fst (Option.some.inj (at0.symm.trans row0))
  42   have initial : ∃ word, (AspisR33.Run.input P H).proof 0 = .initial root word := by
  43     cases eq : (AspisR33.Run.input P H).proof 0 with
  44     | initial r w =>
  45       simp only [eq,LiteralTranscript.erase,TranscriptView.Message.initial.injEq] at erase0
  46       subst r
  47       exact ⟨w,rfl⟩
  48     | payload b => simp [eq,LiteralTranscript.erase] at erase0
  49     | c2 b w => simp [eq,LiteralTranscript.erase] at erase0
  50     | second b w => simp [eq,LiteralTranscript.erase] at erase0
  51   obtain ⟨word,initial⟩ := initial
  52   have payloads (r : Nat) (valid : 0 < r ∧ r ≤ 31) :
  53       ∃ b : SelectedTranscriptParams.Message,
  54         LiteralTranscript.erase ((AspisR33.Run.input P H).proof r) = .payload b := by
  55     obtain ⟨b,c,row,_⟩ := rows r valid.1 (by omega)
  56     obtain ⟨c',atRow⟩ := OraclePortReachedRootsC6.erased_index D P H r (by omega)
  57     exact ⟨b,congrArg Prod.fst (Option.some.inj (atRow.symm.trans row))⟩
  58   let b : Nat → SelectedTranscriptParams.Message := fun r =>
  59     if valid : 0 < r ∧ r ≤ 31 then Classical.choose (payloads r valid)
  60     else ⟨[],by simp⟩
  61   have payload (r : Nat) (lo : 0 < r) (hi : r ≤ 31) :
  62       LiteralTranscript.erase ((AspisR33.Run.input P H).proof r) = .payload (b r) := by
  63     dsimp only [b]
  64     rw [dif_pos (show 0 < r ∧ r ≤ 31 from ⟨lo,hi⟩)]
  65     exact Classical.choose_spec (payloads r ⟨lo,hi⟩)
  66   refine ⟨root,word,b,initial,payload,?_⟩
  67   apply canonical_recorded64 D H _ _ root word b _ initial payload
  68   intro r hr av mem
  69   exact actual_row_inclusion D P H r (by omega) av mem
  70 
  71 #print axioms actual_row_inclusion
  72 #print axioms accepted_prefix
  73 end AspisRR.Round77
  74 end
```

## AspisRR77ActualCalls.lean (complete source with line numbers)

```lean
   1 import AspisRR77TranscriptChained
   2 import AspisRR26VisitSupport
   3 
   4 set_option autoImplicit false
   5 noncomputable section
   6 namespace AspisRR.Round77
   7 open FS FS2
   8 open AspisV8R19.DuplexFrames AspisV8R19.SourceDuplexStep
   9 open AspisV8R19.MemoizedProgramLaw AspisV8R19.OracleProgramOps
  10 open AspisRR.Repaired AspisRR.Operational AspisRR.VisitTrace
  11 open AspisR1 OraclePortStoredExperimentC4
  12 open PVSim.Round23 PVSim.Round23.Provenance
  13 variable {Seed O R : Type}
  14 attribute [local instance] Classical.propDecidable
  15 
  16 /-- Derived interpreter invariant: all visited statements are retained by the
  17 terminal names projection. Not a hypothesis on code or on the experiment. -/
  18 def Named (H : Bytes → State) (names : O → List Public) : List Public → Trace SRun O → Prop
  19   | xs,.done o => ∀ x ∈ xs, x ∈ names o
  20   | xs,.ask _ a next => Named H names xs (next (H a))
  21   | xs,.visit x _ _ next => Named H names (x::xs) next
  22 
  23 theorem named_weaken (H : Bytes → State) (names : O → List Public)
  24     (xs ys : List Public) (sub : ∀ x ∈ xs, x ∈ ys) (T : Trace SRun O)
  25     (good : Named H names ys T) : Named H names xs T := by
  26   induction T generalizing xs ys with
  27   | done o => exact fun x hx => good x (sub x hx)
  28   | ask origin a next ih => exact ih (H a) xs ys sub good
  29   | visit x h c next ih =>
  30     apply ih (x::xs) (x::ys) _ good
  31     intro y hy
  32     rcases List.mem_cons.mp hy with eq | mem
  33     · exact List.mem_cons.mpr (Or.inl eq)
  34     · exact List.mem_cons_of_mem _ (sub y mem)
  35 
  36 theorem named_lift (H : Bytes → State) (names : R → List Public) (origin : VisitTrace.Origin)
  37     (P : Program Bytes State O) (k : O → Trace SRun R) (xs : List Public)
  38     (tail : Named H names xs (k (eval H P).2)) : Named H names xs (seq (lift origin P) k) := by
  39   induction P with
  40   | done o => exact tail
  41   | ask a next ih => exact ih (H a) tail
  42 
  43 theorem named_retained (H : Bytes → State) (names : O → List Public)
  44     (xs : List Public) (T : Trace SRun O) (good : Named H names xs T) :
  45     ∀ x ∈ xs, x ∈ names (VisitTrace.run H T).2.1 := by
  46   induction T generalizing xs with
  47   | done o => exact good
  48   | ask origin a next ih => exact ih (H a) xs good
  49   | visit y h c next ih => exact fun x hx => ih (y::xs) good x (List.mem_cons_of_mem _ hx)
  50 
  51 theorem named_member (H : Bytes → State) (names : O → List Public)
  52     (xs : List Public) (T : Trace SRun O) (good : Named H names xs T)
  53     (v : Invocation SRun) (member : v ∈ (VisitTrace.run H T).2.2.2) :
  54     v.publicInput ∈ names (VisitTrace.run H T).2.1 := by
  55   induction T generalizing xs with
  56   | done o => cases member
  57   | ask origin a next ih => exact ih (H a) xs good member
  58   | visit x h c next ih =>
  59     rcases List.mem_cons.mp member with eq | mem
  60     · subst v
  61       exact named_retained H names (x::xs) next good x (by simp)
  62     · exact ih (x::xs) good mem
  63 
  64 theorem named_game (H : Bytes → State)
  65     (sample : Nat → Seed → Program Bytes State Public)
  66     (code : Seed → Public → History → Program Bytes State (JointCall SRun))
  67     (nc pc : Nat → Seed) (adv : Adversary) (j : Nat)
  68     (xs hs : List Public) (q : Nat) (h : History) :
  69     Named H Outcome.queried xs (VisitTrace.game sample code nc pc adv j xs hs q h) := by
  70   induction adv generalizing j xs hs q h with
  71   | output f => exact fun x hx => hx
  72   | hash a k ih => exact ih (H a) j xs hs (q+1) _
  73   | prove x w k ih =>
  74     by_cases rel : LiteralProtocol.relation x w
  75     · rw [VisitTrace.game,if_pos rel,VisitTrace.invoke]
  76       apply named_lift
  77       exact ih _ (j+1) (x::xs) hs q _
  78     · rw [VisitTrace.game,if_neg rel]
  79       exact named_weaken H Outcome.queried xs (x::xs) (by intro y hy; simp [hy]) _
  80         (ih none (j+1) (x::xs) hs q _)
  81   | prove_h i k ih =>
  82     unfold VisitTrace.game
  83     apply named_lift
  84     unfold VisitTrace.invoke
  85     apply named_lift
  86     exact ih _ (j+1) _ _ q _
  87 
  88 theorem named_experiment (H : Bytes → State) (D : LiteralByteProtocol.Decoder)
  89     (d : Decision) (T : Trace SRun Outcome) (xs : List Public)
  90     (good : Named H Outcome.queried xs T) :
  91     Named H (fun o : Outcome × Bool => o.1.queried) xs (VisitTrace.experiment D d T) := by
  92   induction T generalizing xs with
  93   | done o =>
  94     apply named_lift
  95     exact good
  96   | ask origin a next ih => exact ih (H a) xs good
  97   | visit x h c next ih => exact ih (x::xs) good
  98 
  99 def Executed (H : Bytes → State)
 100     (code : Seed → Public → History → Program Bytes State (JointCall SRun)) : Trace SRun O → Prop
 101   | .done _ => True
 102   | .ask _ a next => Executed H code (next (H a))
 103   | .visit x h c next =>
 104       (∃ seed, TableAgrees H h.table ∧ (eval H (code seed x h)).2 = c ∧
 105         (eval H (code seed x h)).1 = c.log) ∧ Executed H code next
 106 
 107 theorem executed_lift (H : Bytes → State)
 108     (code : Seed → Public → History → Program Bytes State (JointCall SRun))
 109     (origin : VisitTrace.Origin) (P : Program Bytes State O) (k : O → Trace SRun R)
 110     (tail : Executed H code (k (eval H P).2)) : Executed H code (seq (lift origin P) k) := by
 111   induction P with
 112   | done o => exact tail
 113   | ask a next ih => exact ih (H a) tail
 114 
 115 theorem executed_invoke (H : Bytes → State) (n c : Nat)
 116     (code : Fin n → Public → History → Program Bytes State (JointCall SRun))
 117     (provider : ChronologicalProviderFixed n c code) (t : Fin n) (x : Public) (h : History)
 118     (agree : TableAgrees H h.table) (k : Reply → History → Trace SRun O)
 119     (tail : ∀ reply hh, TableAgrees H hh.table → Executed H code (k reply hh)) :
 120     Executed H code (VisitTrace.invoke (code t) x h k) := by
 121   unfold VisitTrace.invoke
 122   apply executed_lift
 123   have logged := (provider.2 t x h H).1
 124   rw [complete_agrees H h.table agree] at logged
 125   have good := track_agrees H (code t x h) h agree
 126   rw [track_eval] at good ⊢
 127   exact ⟨⟨t,agree,rfl,logged.symm⟩,tail _ _ good⟩
 128 
 129 theorem executed_game (H : Bytes → State) (n c : Nat)
 130     (sample : Nat → Fin n → Program Bytes State Public)
 131     (code : Fin n → Public → History → Program Bytes State (JointCall SRun))
 132     (provider : ChronologicalProviderFixed n c code) (nc pc : Nat → Fin n)
 133     (adv : Adversary) (j : Nat) (xs hs : List Public) (q : Nat) (h : History)
 134     (agree : TableAgrees H h.table) :
 135     Executed H code (VisitTrace.game sample code nc pc adv j xs hs q h) := by
 136   induction adv generalizing j xs hs q h with
 137   | output f => trivial
 138   | hash a k ih => exact ih (H a) j xs hs (q+1) _ (agrees_put H h.table agree a)
 139   | prove x w k ih =>
 140     by_cases rel : LiteralProtocol.relation x w
 141     · rw [VisitTrace.game,if_pos rel]
 142       apply executed_invoke H n c code provider (pc j) x h agree
 143       intro reply hh good
 144       exact ih reply (j+1) (x::xs) hs q _ good
 145     · rw [VisitTrace.game,if_neg rel]
 146       exact ih none (j+1) (x::xs) hs q _ agree
 147   | prove_h i k ih =>
 148     unfold VisitTrace.game
 149     apply executed_lift
 150     have good := track_agrees H (sample i (nc j)) h agree
 151     rw [track_eval] at good ⊢
 152     apply executed_invoke H n c code provider (pc j) _ _ good
 153     intro reply hh good'
 154     exact ih reply (j+1) _ _ q _ good'
 155 
 156 theorem executed_experiment (H : Bytes → State)
 157     (code : Seed → Public → History → Program Bytes State (JointCall SRun))
 158     (D : LiteralByteProtocol.Decoder) (d : Decision) (T : Trace SRun Outcome)
 159     (good : Executed H code T) : Executed H code (VisitTrace.experiment D d T) := by
 160   induction T with
 161   | done o => apply executed_lift; trivial
 162   | ask origin a next ih => exact ih (H a) good
 163   | visit x h c next ih => exact ⟨good.1,ih good.2⟩
 164 
 165 theorem executed_member (H : Bytes → State)
 166     (code : Seed → Public → History → Program Bytes State (JointCall SRun))
 167     (T : Trace SRun O) (good : Executed H code T)
 168     (v : Invocation SRun) (member : v ∈ (VisitTrace.run H T).2.2.2) :
 169     ∃ seed, TableAgrees H v.history.table ∧
 170       (eval H (code seed v.publicInput v.history)).2 = v.call ∧
 171       (eval H (code seed v.publicInput v.history)).1 = v.call.log := by
 172   induction T with
 173   | done o => cases member
 174   | ask origin a next ih => exact ih (H a) good member
 175   | visit x h c next ih =>
 176     rcases List.mem_cons.mp member with eq | mem
 177     · subst v; exact good.1
 178     · exact ih good.2 mem
 179 
 180 #print axioms named_weaken
 181 #print axioms named_lift
 182 #print axioms named_retained
 183 #print axioms named_member
 184 #print axioms named_game
 185 #print axioms named_experiment
 186 #print axioms executed_lift
 187 #print axioms executed_invoke
 188 #print axioms executed_game
 189 #print axioms executed_experiment
 190 #print axioms executed_member
 191 end AspisRR.Round77
 192 end
```

## AspisRR77CanonicalReads.lean (complete source with line numbers)

```lean
   1 import AspisRR77CanonicalState
   2 
   3 set_option autoImplicit false
   4 noncomputable section
   5 namespace AspisRR.Round77
   6 open FS FS2 FS2.Duplex
   7 open AspisV8R19.DuplexFrames AspisV8R19.SourceDuplexStep
   8 open AspisV8R19.MemoizedProgramLaw AspisV8R19.OracleProgramOps
   9 open AspisRR.Repaired PVSim.Round23 PVSim.Round23.Provenance
  10 open AspisR1
  11 
  12 /-- An address receipt is lifted using the evaluated Program's consistency. -/
  13 theorem pair_of_read {O : Type} (H : Bytes → State) (P : Program Bytes State O)
  14     (a : Bytes) (read : a ∈ (eval H P).1.map Prod.fst) : (a,H a) ∈ (eval H P).1 := by
  15   obtain ⟨av,mem,addr⟩ := List.mem_map.mp read
  16   have value := FS.eval_consistent H P av mem
  17   have eq : av = (a,H a) := Prod.ext addr (value.trans (congrArg H addr))
  18   rwa [← eq]
  19 
  20 theorem row_reads (D : LiteralByteProtocol.Decoder) (H : Bytes → State)
  21     (x : Public) (pf : LiteralProtocol.Proof) (r : Nat)
  22     (nonzero : r ≠ 0) (notQuery : r ≠ 31)
  23     (b : SelectedTranscriptParams.Message)
  24     (shape : LiteralTranscript.erase (pf r) = .payload b) :
  25     let a := RawTranscriptFrameBytes.absorb (actualState D H x pf r) r b.val
  26     let tr := (eval H ((LiteralByteProtocol.protocol D).chain H x pf r).toProgram).1
  27     (a,H a) ∈ tr ∧
  28       (Fixed.advanceInput (H a),H (Fixed.advanceInput (H a))) ∈ tr ∧
  29       (r = 26 → (RawTranscriptFrameBytes.reseed x.tag (H (Fixed.advanceInput (H a))),
  30         H (RawTranscriptFrameBytes.reseed x.tag (H (Fixed.advanceInput (H a))))) ∈ tr) := by
  31   intro a tr
  32   have hs := actual_statement D H x pf r
  33   have chain : (LiteralByteProtocol.protocol D).chain H x pf r =
  34       LiteralByteSampler.samp r ((LiteralByteProtocol.protocol D).transcript H x pf r) (pf r) := rfl
  35   have erased := sampler_erased r ((LiteralByteProtocol.protocol D).transcript H x pf r) (pf r) b shape
  36   simp only [tr,chain,erased,LiteralByteSampler.eval_eq,LiteralTranscript.samp,LiteralTranscript.erase]
  37   by_cases reseed : r = 26
  38   · subst r
  39     simp only [UnifiedSampler.row_reseed,DuplexSamplers.reseeded_eval,mapView,
  40       List.map_cons,List.map_nil,List.mem_cons,List.not_mem_nil]
  41     simp only [advanceA,Addr.toBytes_ofBytes,OraclePortFrameShapesC6.absorb_bytes]
  42     refine ⟨Or.inl rfl,Or.inr (Or.inr (Or.inl rfl)),?_⟩
  43     intro _
  44     simp only [OpeningReseedFrame.addr_bytes,hs]
  45     exact Or.inr (Or.inr (Or.inr (Or.inl rfl)))
  46   · simp only [UnifiedSampler.row_ordinary _ _ r nonzero reseed notQuery,
  47       DuplexSamplers.plain_eval,mapView,List.map_cons,List.map_nil,List.mem_cons,List.not_mem_nil]
  48     simp only [advanceA,Addr.toBytes_ofBytes,OraclePortFrameShapesC6.absorb_bytes]
  49     exact ⟨Or.inl rfl,Or.inr (Or.inr (Or.inl rfl)),fun eq => False.elim (reseed eq)⟩
  50 
  51 theorem initial_reads (D : LiteralByteProtocol.Decoder) (H : Bytes → State)
  52     (x : Public) (pf : LiteralProtocol.Proof) (c1 : State) (word : LiteralTranscript.C1Word)
  53     (shape : pf 0 = .initial c1 word) (p : Nat → Bytes) :
  54     ∀ av ∈ buildLog H x c1 p 2,
  55       av ∈ (eval H ((LiteralByteProtocol.protocol D).chain H x pf 0).toProgram).1 := by
  56   intro av mem
  57   have chain : (LiteralByteProtocol.protocol D).chain H x pf 0 =
  58       LiteralByteSampler.samp 0 ((LiteralByteProtocol.protocol D).transcript H x pf 0) (pf 0) := rfl
  59   simp only [chain,shape,LiteralByteSampler.eval_eq,LiteralTranscript.samp,LiteralTranscript.erase,
  60     UnifiedSampler.row_zero,DuplexSamplers.initial_eval,mapView,List.map_cons,List.map_nil,
  61     List.mem_cons,List.not_mem_nil,PublicInitFrame.addr_bytes,PublicInitFrame.row0_bytes,advanceA,Addr.toBytes_ofBytes]
  62   simp only [buildLog,List.mem_append,List.mem_singleton] at mem
  63   rcases mem with (eq | eq) | eq
  64   · subst av; exact Or.inl rfl
  65   · subst av; exact Or.inr (Or.inl rfl)
  66   · subst av; exact Or.inr (Or.inr (Or.inr (Or.inl rfl)))
  67 
  68 theorem query_absorb_read (D : LiteralByteProtocol.Decoder) (H : Bytes → State)
  69     (x : Public) (pf : LiteralProtocol.Proof) (b : SelectedTranscriptParams.Message)
  70     (shape : LiteralTranscript.erase (pf 31) = .payload b) :
  71     let a := RawTranscriptFrameBytes.absorb (actualState D H x pf 31) 31 b.val
  72     (a,H a) ∈ (eval H ((LiteralByteProtocol.protocol D).chain H x pf 31).toProgram).1 := by
  73   intro a
  74   have chain : (LiteralByteProtocol.protocol D).chain H x pf 31 =
  75       LiteralByteSampler.samp 31 ((LiteralByteProtocol.protocol D).transcript H x pf 31) (pf 31) := rfl
  76   simp only [chain,sampler_erased 31 _ _ b shape,LiteralByteSampler.eval_eq,
  77     LiteralTranscript.samp,LiteralTranscript.erase,UnifiedSampler.row_query,
  78     QuerySamplerBridge.sampler,Sampler.toProgram,eval,mapView,List.map_cons,List.mem_cons]
  79   left
  80   simp only [OraclePortFrameShapesC6.absorb_bytes]
  81   rfl
  82 
  83 #print axioms pair_of_read
  84 #print axioms row_reads
  85 #print axioms initial_reads
  86 #print axioms query_absorb_read
  87 end AspisRR.Round77
  88 end
```

## AspisRR77CanonicalRecorded.lean (complete source with line numbers)

```lean
   1 import AspisRR77CanonicalReads
   2 
   3 set_option autoImplicit false
   4 noncomputable section
   5 namespace AspisRR.Round77
   6 open FS FS2 FS2.Duplex
   7 open AspisV8R19.DuplexFrames AspisV8R19.SourceDuplexStep
   8 open AspisV8R19.MemoizedProgramLaw AspisV8R19.OracleProgramOps
   9 open AspisRR.Repaired PVSim.Round23 PVSim.Round23.Provenance
  10 open AspisR1
  11 
  12 def BuildRecorded (H : Bytes → State) (log : List (Bytes × State)) (x : Public)
  13     (c1 : State) (p : Nat → Bytes) (n : Nat) : Prop :=
  14   ∀ av ∈ buildLog H x c1 p n, av ∈ log
  15 
  16 theorem recorded_next (H : Bytes → State) (log : List (Bytes × State)) (x : Public)
  17     (c1 : State) (p : Nat → Bytes) (n : Nat) (good : BuildRecorded H log x c1 p n)
  18     (read : (producingInput x c1 p (n+1) (buildState H x c1 p n),
  19       H (producingInput x c1 p (n+1) (buildState H x c1 p n))) ∈ log) :
  20     BuildRecorded H log x c1 p (n+1) := by
  21   intro av mem
  22   rcases List.mem_append.mp mem with old | last
  23   · exact good av old
  24   · have eq := List.mem_singleton.mp last
  25     subst av
  26     exact read
  27 
  28 theorem semantic_input (x : Public) (c s : State) (p : Nat → Bytes)
  29     (r : Nat) (lo : 1 ≤ r) (hi : r ≤ 26) :
  30     producingInput x c p (2*r+1) s = RawTranscriptFrameBytes.absorb s r (p r) ∧
  31     producingInput x c p (2*r+2) s = Fixed.advanceInput s := by
  32   simp [producingInput,show r ≠ 0 by omega,show 2*r+1 ≠ 55 by omega,
  33     show 2*r+1 ≤ 54 by omega,show (2*r+1)%2 = 1 by omega,
  34     show (2*r+1-1)/2 = r by omega,
  35     show 2*r+2 ≠ 0 by omega,show 2*r+2 ≠ 1 by omega,
  36     show 2*r+2 ≠ 55 by omega,show 2*r+2 ≤ 54 by omega,
  37     show (2*r+2)%2 ≠ 1 by omega]
  38 
  39 theorem opening_input (x : Public) (c s : State) (p : Nat → Bytes)
  40     (r : Nat) (lo : 27 ≤ r) (hi : r ≤ 30) :
  41     producingInput x c p (2*r+2) s = RawTranscriptFrameBytes.absorb s r (p r) ∧
  42     producingInput x c p (2*r+3) s = Fixed.advanceInput s := by
  43   simp [producingInput,show 2*r+2 ≠ 0 by omega,show 2*r+2 ≠ 1 by omega,
  44     show 2*r+2 ≠ 55 by omega,show ¬ 2*r+2 ≤ 54 by omega,
  45     show 2*r+2 ≤ 64 by omega,show (2*r+2)%2 = 0 by omega,
  46     show (2*r-54)/2+27 = r by omega,
  47     show 2*r+3 ≠ 0 by omega,show 2*r+3 ≠ 1 by omega,
  48     show 2*r+3 ≠ 55 by omega,show ¬ 2*r+3 ≤ 54 by omega,
  49     show 2*r+3 ≤ 64 by omega,show (2*r+3)%2 ≠ 0 by omega]
  50 
  51 theorem recorded_two (H : Bytes → State) (log : List (Bytes × State)) (x : Public)
  52     (c1 : State) (p : Nat → Bytes) (n r : Nat)
  53     (first : ∀ s, producingInput x c1 p (n+1) s = RawTranscriptFrameBytes.absorb s r (p r))
  54     (second : ∀ s, producingInput x c1 p (n+2) s = Fixed.advanceInput s)
  55     (good : BuildRecorded H log x c1 p n)
  56     (read : let a := RawTranscriptFrameBytes.absorb (buildState H x c1 p n) r (p r)
  57       (a,H a) ∈ log ∧ (Fixed.advanceInput (H a),H (Fixed.advanceInput (H a))) ∈ log) :
  58     BuildRecorded H log x c1 p (n+2) := by
  59   apply recorded_next H log x c1 p (n+1)
  60   · apply recorded_next H log x c1 p n good
  61     simpa only [first] using read.1
  62   · rw [show n+1+1 = n+2 by omega,second]
  63     simpa only [buildState,first] using read.2
  64 
  65 /-- Canonical sampler prefix receipts are generated from its actual evaluated
  66 row logs. These helper premises are instantiated from chain_reads40, not
  67 added to HonestCodeWellFormed4. -/
  68 theorem canonical_recorded_before (D : LiteralByteProtocol.Decoder) (H : Bytes → State)
  69     (x : Public) (pf : LiteralProtocol.Proof) (c1 : State) (word : LiteralTranscript.C1Word)
  70     (b : Nat → SelectedTranscriptParams.Message) (log : List (Bytes × State))
  71     (initial : pf 0 = .initial c1 word)
  72     (payload : ∀ r, 0 < r → r ≤ 31 → LiteralTranscript.erase (pf r) = .payload (b r))
  73     (rows : ∀ r, r ≤ 31 → ∀ av ∈
  74       (eval H ((LiteralByteProtocol.protocol D).chain H x pf r).toProgram).1, av ∈ log)
  75     (r : Nat) (lo : 1 ≤ r) (hi : r ≤ 31) :
  76     BuildRecorded H log x c1 (fun r => (b r).val) (beforePhase r) := by
  77   induction r with
  78   | zero => omega
  79   | succ r ih =>
  80     by_cases zero : r = 0
  81     · subst r
  82       intro av mem
  83       exact rows 0 (by omega) av (initial_reads D H x pf c1 word initial _ av mem)
  84     have previous := ih (by omega) (by omega)
  85     have rr := row_reads D H x pf r zero (by omega) (b r) (payload r (by omega) (by omega))
  86     dsimp only at rr
  87     have state := actual_before D H x pf c1 word b initial payload r (by omega) (by omega)
  88     simp only [state] at rr
  89     have reads := And.intro (rows r (by omega) _ rr.1) (rows r (by omega) _ rr.2.1)
  90     by_cases reseed : r = 26
  91     · subst r
  92       have good := recorded_two H log x c1 (fun r => (b r).val) 52 26
  93         (fun s => (semantic_input x c1 s _ 26 (by omega) (by omega)).1)
  94         (fun s => (semantic_input x c1 s _ 26 (by omega) (by omega)).2) previous reads
  95       change BuildRecorded H log x c1 _ 55
  96       apply recorded_next H log x c1 _ 54 good
  97       change (RawTranscriptFrameBytes.reseed x.tag (buildState H x c1 (fun r => (b r).val) 54),_) ∈ log
  98       rw [semantic_build_step H x c1 _ 26 (by omega) (by omega)]
  99       exact rows 26 (by omega) _ (rr.2.2 rfl)
 100     · by_cases semantic : r ≤ 25
 101       · have good := recorded_two H log x c1 (fun r => (b r).val) (2*r) r
 102           (fun s => (semantic_input x c1 s _ r (by omega) (by omega)).1)
 103           (fun s => (semantic_input x c1 s _ r (by omega) (by omega)).2)
 104           (by simpa [beforePhase,show r ≤ 26 by omega] using previous)
 105           (by simpa [beforePhase,show r ≤ 26 by omega] using reads)
 106         simpa [beforePhase,show r+1 ≤ 26 by omega,Nat.mul_add,Nat.add_assoc] using good
 107       · have good := recorded_two H log x c1 (fun r => (b r).val) (2*r+1) r
 108           (fun s => (opening_input x c1 s _ r (by omega) (by omega)).1)
 109           (fun s => (opening_input x c1 s _ r (by omega) (by omega)).2)
 110           (by simpa [beforePhase,show ¬ r ≤ 26 by omega] using previous)
 111           (by simpa [beforePhase,show ¬ r ≤ 26 by omega] using reads)
 112         simpa [beforePhase,show ¬ r+1 ≤ 26 by omega,Nat.mul_add,Nat.add_assoc] using good
 113 
 114 theorem canonical_recorded64 (D : LiteralByteProtocol.Decoder) (H : Bytes → State)
 115     (x : Public) (pf : LiteralProtocol.Proof) (c1 : State) (word : LiteralTranscript.C1Word)
 116     (b : Nat → SelectedTranscriptParams.Message) (log : List (Bytes × State))
 117     (initial : pf 0 = .initial c1 word)
 118     (payload : ∀ r, 0 < r → r ≤ 31 → LiteralTranscript.erase (pf r) = .payload (b r))
 119     (rows : ∀ r, r ≤ 31 → ∀ av ∈
 120       (eval H ((LiteralByteProtocol.protocol D).chain H x pf r).toProgram).1, av ∈ log) :
 121     BuildRecorded H log x c1 (fun r => (b r).val) 64 := by
 122   apply recorded_next H log x c1 _ 63
 123     (canonical_recorded_before D H x pf c1 word b log initial payload rows 31 (by omega) (by omega))
 124   have read := query_absorb_read D H x pf (b 31) (payload 31 (by omega) (by omega))
 125   have state := actual_before D H x pf c1 word b initial payload 31 (by omega) (by omega)
 126   dsimp only at read
 127   simp only [state] at read
 128   exact rows 31 (by omega) _ read
 129 
 130 #print axioms recorded_next
 131 #print axioms semantic_input
 132 #print axioms opening_input
 133 #print axioms recorded_two
 134 #print axioms canonical_recorded_before
 135 #print axioms canonical_recorded64
 136 end AspisRR.Round77
 137 end
```

## AspisRR77CanonicalState.lean (complete source with line numbers)

```lean
   1 import AspisRR77ChallengeBinding
   2 import RawCutLiteralStateSuccessor
   3 import RawCutLiteralTranscriptSuccessor
   4 import AspisRR73TranscriptQueries
   5 
   6 set_option autoImplicit false
   7 noncomputable section
   8 namespace AspisRR.Round77
   9 open FS FS2 FS2.Duplex
  10 open AspisV8R19.DuplexFrames AspisV8R19.SourceDuplexStep
  11 open AspisV8R19.MemoizedProgramLaw AspisV8R19.OracleProgramOps
  12 open AspisRR.Repaired PVSim.Round23 PVSim.Round23.Provenance
  13 open AspisR1
  14 
  15 def actualState (D : LiteralByteProtocol.Decoder) (H : Bytes → State)
  16     (x : Public) (pf : LiteralProtocol.Proof) (r : Nat) : State :=
  17   UnifiedSampler.stateOf SelectedTranscriptParams.params
  18     (LiteralTranscript.erasePrefix ((LiteralByteProtocol.protocol D).transcript H x pf r))
  19 
  20 theorem sampler_erased (i : Nat) (P : LiteralTranscript.Prefix)
  21     (m : LiteralTranscript.Message) (b : SelectedTranscriptParams.Message)
  22     (shape : LiteralTranscript.erase m = .payload b) :
  23     LiteralByteSampler.samp i P m = LiteralByteSampler.samp i P (.payload b) := by
  24   unfold LiteralByteSampler.samp LiteralTranscript.samp
  25   rw [shape]
  26   rfl
  27 
  28 theorem actual_ordinary (D : LiteralByteProtocol.Decoder) (H : Bytes → State)
  29     (x : Public) (pf : LiteralProtocol.Proof) (r : Nat)
  30     (hr0 : r ≠ 0) (hr26 : r ≠ 26) (hr31 : r ≠ 31)
  31     (b : SelectedTranscriptParams.Message)
  32     (shape : LiteralTranscript.erase (pf r) = .payload b) :
  33     actualState D H x pf (r+1) = H (Fixed.advanceInput
  34       (H (RawTranscriptFrameBytes.absorb (actualState D H x pf r) r b.val))) := by
  35   rw [actualState,RawCutLiteralTranscriptSuccessor.actual_successor_state]
  36   change (eval H (LiteralByteSampler.samp r _ (pf r)).toProgram).2.2 = _
  37   rw [sampler_erased r _ _ b shape,
  38     RawCutLiteralStateSuccessor.ordinary_payload_state H _ b r hr0 hr26 hr31]
  39   simp only [UnifiedSampler.absorb,absorbA,advanceA,Addr.toBytes_ofBytes]
  40   rfl
  41 
  42 theorem actual_statement (D : LiteralByteProtocol.Decoder) (H : Bytes → State)
  43     (x : Public) (pf : LiteralProtocol.Proof) (r : Nat) :
  44     (LiteralTranscript.erasePrefix ((LiteralByteProtocol.protocol D).transcript H x pf r)).statement = x := by
  45   change ((LiteralByteProtocol.protocol D).transcript H x pf r).statement = x
  46   exact AspisRows40.Literal.transcript_statement _ H x pf r
  47 
  48 theorem actual_reseed (D : LiteralByteProtocol.Decoder) (H : Bytes → State)
  49     (x : Public) (pf : LiteralProtocol.Proof) (b : SelectedTranscriptParams.Message)
  50     (shape : LiteralTranscript.erase (pf 26) = .payload b) :
  51     actualState D H x pf 27 = H (RawTranscriptFrameBytes.reseed x.tag
  52       (H (Fixed.advanceInput
  53         (H (RawTranscriptFrameBytes.absorb (actualState D H x pf 26) 26 b.val))))) := by
  54   rw [actualState,RawCutLiteralTranscriptSuccessor.actual_successor_state]
  55   change (eval H (LiteralByteSampler.samp 26 _ (pf 26)).toProgram).2.2 = _
  56   rw [sampler_erased 26 _ _ b shape,
  57     RawCutLiteralStateSuccessor.reseed_payload_state H _ b]
  58   have statement : (LiteralTranscript.erasePrefix
  59       ((LiteralByteProtocol.protocol D).transcript H x pf 26)).statement = x := by
  60     exact actual_statement D H x pf 26
  61   rw [statement]
  62   simp only [OpeningReseedFrame.addr,UnifiedSampler.absorb,absorbA,advanceA,Addr.toBytes_ofBytes]
  63   rfl
  64 
  65 /-- The byte recurrence used by the predicate is the semantic recurrence,
  66 including the tag reseed, not a statement-binding assumption. -/
  67 theorem semantic_build_step (H : Bytes → State) (x : Public) (c1 : State)
  68     (p : Nat → Bytes) (r : Nat) (lo : 1 ≤ r) (hi : r ≤ 26) :
  69     buildState H x c1 p (2*r+2) = H (Fixed.advanceInput
  70       (H (RawTranscriptFrameBytes.absorb (buildState H x c1 p (2*r)) r (p r)))) := by
  71   have odd : (2*r+1) % 2 = 1 := by omega
  72   have div : (2*r+1-1)/2 = r := by omega
  73   rw [show 2*r+2 = (2*r+1)+1 by omega,buildState,
  74     show 2*r+1 = (2*r)+1 by omega,buildState]
  75   simp [producingInput,show r ≠ 0 by omega,show 2*r+1 ≠ 0 by omega,show 2*r+1 ≠ 1 by omega,
  76     show 2*r+1 ≠ 55 by omega,show 2*r+1 ≤ 54 by omega,odd,div,
  77     show 2*r+2 ≠ 0 by omega,show 2*r+2 ≠ 1 by omega,
  78     show 2*r+2 ≠ 55 by omega,show 2*r+2 ≤ 54 by omega,
  79     show (2*r+2)%2 ≠ 1 by omega]
  80 
  81 theorem opening_build_step (H : Bytes → State) (x : Public) (c1 : State)
  82     (p : Nat → Bytes) (r : Nat) (lo : 27 ≤ r) (hi : r ≤ 30) :
  83     buildState H x c1 p (2*r+3) = H (Fixed.advanceInput
  84       (H (RawTranscriptFrameBytes.absorb (buildState H x c1 p (2*r+1)) r (p r)))) := by
  85   have even : (2*r+2) % 2 = 0 := by omega
  86   have div : (2*r-54)/2+27 = r := by omega
  87   rw [show 2*r+3 = (2*r+2)+1 by omega,buildState,
  88     show 2*r+2 = (2*r+1)+1 by omega,buildState]
  89   simp [producingInput,show 2*r+2 ≠ 0 by omega,show 2*r+2 ≠ 1 by omega,
  90     show 2*r+2 ≠ 55 by omega,show ¬ 2*r+2 ≤ 54 by omega,
  91     show 2*r+2 ≤ 64 by omega,even,div,
  92     show 2*r+3 ≠ 0 by omega,show 2*r+3 ≠ 1 by omega,
  93     show 2*r+3 ≠ 55 by omega,show ¬ 2*r+3 ≤ 54 by omega,
  94     show 2*r+3 ≤ 64 by omega,show (2*r+3)%2 ≠ 0 by omega]
  95 
  96 def beforePhase (r : Nat) : Nat := if r ≤ 26 then 2*r else 2*r+1
  97 
  98 theorem actual_initial (D : LiteralByteProtocol.Decoder) (H : Bytes → State)
  99     (x : Public) (pf : LiteralProtocol.Proof) (c1 : State) (word : LiteralTranscript.C1Word)
 100     (shape : pf 0 = .initial c1 word) (p : Nat → Bytes) :
 101     actualState D H x pf 1 = buildState H x c1 p 2 := by
 102   rw [actualState,RawCutLiteralTranscriptSuccessor.actual_successor_state]
 103   change (eval H (LiteralByteSampler.samp 0 _ (pf 0)).toProgram).2.2 = _
 104   rw [shape,RawCutLiteralStateSuccessor.initial_state]
 105   simp only [PublicInitFrame.addr_bytes,PublicInitFrame.row0_bytes,
 106     advanceA,Addr.toBytes_ofBytes]
 107   rfl
 108 
 109 theorem actual_before (D : LiteralByteProtocol.Decoder) (H : Bytes → State)
 110     (x : Public) (pf : LiteralProtocol.Proof) (c1 : State) (word : LiteralTranscript.C1Word)
 111     (b : Nat → SelectedTranscriptParams.Message)
 112     (initial : pf 0 = .initial c1 word)
 113     (payload : ∀ r, 0 < r → r ≤ 31 → LiteralTranscript.erase (pf r) = .payload (b r))
 114     (r : Nat) (lo : 1 ≤ r) (hi : r ≤ 31) :
 115     actualState D H x pf r = buildState H x c1 (fun r => (b r).val) (beforePhase r) := by
 116   induction r with
 117   | zero => omega
 118   | succ r ih =>
 119     by_cases zero : r = 0
 120     · subst r
 121       exact actual_initial D H x pf c1 word initial _
 122     have previous := ih (by omega) (by omega)
 123     by_cases reseed : r = 26
 124     · subst r
 125       rw [actual_reseed D H x pf (b 26) (payload 26 (by omega) (by omega)),previous]
 126       change _ = buildState H x c1 (fun r => (b r).val) 55
 127       rw [buildState]
 128       change _ = H (RawTranscriptFrameBytes.reseed x.tag (buildState H x c1 (fun r => (b r).val) 54))
 129       rw [semantic_build_step H x c1 _ 26 (by omega) (by omega)]
 130       rfl
 131     · rw [actual_ordinary D H x pf r zero reseed (by omega) (b r)
 132         (payload r (by omega) (by omega)),previous]
 133       by_cases semantic : r ≤ 25
 134       · have step := semantic_build_step H x c1 (fun r => (b r).val) r (by omega) (by omega)
 135         simpa [beforePhase,show r ≤ 26 by omega,show r+1 ≤ 26 by omega,
 136           Nat.mul_add,Nat.add_assoc] using step.symm
 137       · have step := opening_build_step H x c1 (fun r => (b r).val) r (by omega) (by omega)
 138         simpa [beforePhase,show ¬ r ≤ 26 by omega,show ¬ r+1 ≤ 26 by omega,
 139           Nat.mul_add,Nat.add_assoc] using step.symm
 140 
 141 #print axioms sampler_erased
 142 #print axioms actual_ordinary
 143 #print axioms actual_statement
 144 #print axioms actual_reseed
 145 #print axioms semantic_build_step
 146 #print axioms opening_build_step
 147 #print axioms actual_initial
 148 #print axioms actual_before
 149 end AspisRR.Round77
 150 end
```

## AspisRR77ChainBinding.lean (complete source with line numbers)

```lean
   1 import AspisRR77ChainedGuard
   2 
   3 set_option autoImplicit false
   4 noncomputable section
   5 namespace AspisRR.Round77
   6 open AspisV8R19.DuplexFrames AspisV8R19.SourceDuplexStep
   7 open AspisV8R19.MemoizedProgramLaw AspisV8R19.OracleProgramOps
   8 open AspisRR.Repaired PVSim.Round23 PVSim.Round23.Provenance
   9 open AspisR1
  10 
  11 /-- Only byte framing is used. The two predecessor readers are already in
  12 Coll's pred family (leading duplex state and trailing reseed state). -/
  13 theorem producing_predecessor (x y : Public) (c1 c2 s t : State)
  14     (p q : Nat → Bytes) (n : Nat) (hn : n ≠ 0)
  15     (eq : producingInput x c1 p n s = producingInput y c2 q n t) : s = t := by
  16   by_cases reseed : n = 55
  17   · subst n
  18     have e := congrArg BinRawByteCollisionTargets.trailing eq
  19     simp only [producingInput, show (55:Nat) ≠ 0 by omega,
  20       show (55:Nat) ≠ 1 by omega,if_false,if_true,
  21       RawTranscriptFrameBytes.reseed,BinRawByteCollisionTargets.trailing_frame] at e
  22     exact Option.some.inj e
  23   · have e := congrArg (fun a : Bytes => a.take 32) eq
  24     simp only [producingInput,if_neg hn,if_neg reseed] at e
  25     split_ifs at e <;>
  26       simp [RawTranscriptFrameBytes.rowZero,RawTranscriptFrameBytes.absorb,
  27         Fixed.openingAbsorbAddress,Fixed.advanceInput,List.append_assoc,
  28         List.take_append,bytes_length] at e <;>
  29       exact List.ofFn_injective e
  30 
  31 theorem reseed_tag (x y : Public) (c1 c2 s t : State) (p q : Nat → Bytes)
  32     (eq : producingInput x c1 p 55 s = producingInput y c2 q 55 t) : x.tag = y.tag := by
  33   have e := congrArg (fun a : Bytes => a[29]?) eq
  34   simpa [producingInput,RawTranscriptFrameBytes.reseed,RawTranscriptFrameBytes.openingDomain] using e
  35 
  36 theorem start_public (x y : Public) (a b : State)
  37     (eq : Fixed.semanticStartAddress x a = Fixed.semanticStartAddress y b) :
  38     x.pubBytes = y.pubBytes := by
  39   have len := congrArg List.length eq
  40   have domain : RawTranscriptFrameBytes.semanticDomain.length = 38 := rfl
  41   have lengthBytes (n : Nat) : (RawTranscriptFrameBytes.lengthBytes n).length = 4 := by
  42     simp [RawTranscriptFrameBytes.lengthBytes]
  43   simp only [Fixed.semanticStartAddress,RawTranscriptFrameBytes.publicInit,
  44     List.length_append,List.length_singleton,bytes_length,domain,lengthBytes] at len
  45   have sameLen : x.pubBytes.length = y.pubBytes.length := by omega
  46   have e := congrArg (fun a : Bytes => (a.drop 43).take x.pubBytes.length) eq
  47   have preLength (z : Public) :
  48       (RawTranscriptFrameBytes.semanticDomain ++ [0] ++
  49         RawTranscriptFrameBytes.lengthBytes z.pubBytes.length).length = 43 := by
  50     simp [List.length_append,domain,lengthBytes]
  51   simp only [Fixed.semanticStartAddress,RawTranscriptFrameBytes.publicInit,
  52     List.append_assoc] at e
  53   change (((RawTranscriptFrameBytes.semanticDomain ++ [0] ++
  54     RawTranscriptFrameBytes.lengthBytes x.pubBytes.length) ++ (x.pubBytes ++ bytes a)).drop 43).take _ =
  55     (((RawTranscriptFrameBytes.semanticDomain ++ [0] ++
  56     RawTranscriptFrameBytes.lengthBytes y.pubBytes.length) ++ (y.pubBytes ++ bytes b)).drop 43).take _ at e
  57   have dropPre (z : Public) (tail : Bytes) :
  58       ((RawTranscriptFrameBytes.semanticDomain ++ [0] ++
  59         RawTranscriptFrameBytes.lengthBytes z.pubBytes.length) ++ tail).drop 43 = tail := by
  60     rw [← preLength z,List.drop_left]
  61   rw [dropPre x,dropPre y] at e
  62   simpa [List.take_append,sameLen] using e
  63 
  64 /-- Comparing equally phased producing chains uses the actual containing
  65 log and the unchanged Coll event. In particular it recovers the statement's
  66 public bytes and, after row 26, its tag. -/
  67 theorem chain_binding {O : Type} (iv : State) (Q : Nat)
  68     (H : Bytes → State) (v : View Bytes State O)
  69     (consistent : ∀ q ∈ v.1, q.2 = H q.1)
  70     (budget : FS.firstReads (fun _ => none) v.1 ≤ Q)
  71     (x y : Public) (L R : List (Bytes × State))
  72     (leftMem : ∀ a ∈ L, a ∈ v.1) (rightMem : ∀ a ∈ R, a ∈ v.1)
  73     (c1 c2 : State) (p q : Nat → Bytes) (n j k : Nat) (s t : State)
  74     (hn : n ≤ 64) (leftChain : ChainAt x L c1 p n j s)
  75     (rightChain : ChainAt y R c2 q n k t) (same : s = t) :
  76     (x.pubBytes = y.pubBytes ∧ (55 ≤ n → x.tag = y.tag)) ∨
  77       BinCombinedMerkleCollision.Coll iv Q v := by
  78   by_cases coll : BinCombinedMerkleCollision.Coll iv Q v
  79   · exact Or.inr coll
  80   left
  81   have inject (a b : Bytes) (u w : State)
  82       (ha : (a,u) ∈ L) (hb : (b,w) ∈ R) (eq : u = w) : a = b := by
  83     have va : u = H a := consistent (a,u) (leftMem _ ha)
  84     have vb : w = H b := consistent (b,w) (rightMem _ hb)
  85     have ea : (a,H a) ∈ v.1 := by simpa [va] using leftMem _ ha
  86     have eb : (b,H b) ∈ v.1 := by simpa [vb] using rightMem _ hb
  87     exact (Round50.recorded_equal_or_collision iv Q H v consistent budget
  88       a b ea eb (va.symm.trans (eq.trans vb))).resolve_right coll
  89   induction leftChain generalizing k t with
  90   | start j s read =>
  91     cases rightChain with
  92     | start k t other =>
  93       have eq := inject _ _ _ _ (List.mem_of_getElem? read) (List.mem_of_getElem? other) same
  94       exact ⟨start_public x y c1 c2 eq,by omega⟩
  95   | step n j a s u prior earlier bound read ih =>
  96     cases rightChain with
  97     | step n k b t w other earlierR boundR readR =>
  98       have eq := inject _ _ _ _ (List.mem_of_getElem? read) (List.mem_of_getElem? readR) same
  99       have prev := producing_predecessor x y c1 c2 s t p q (n+1) (by omega) eq
 100       have past := ih k t (by omega) other prev
 101       refine ⟨past.1,?_⟩
 102       intro hn
 103       by_cases atTag : n+1 = 55
 104       · rw [atTag] at eq
 105         exact reseed_tag x y c1 c2 s t p q eq
 106       · exact past.2 (by omega)
 107     | resume32 n k b t w other selectedR earlierR readR => omega
 108   | resume32 n j k s t prior selected earlier read ih => omega
 109 
 110 #print axioms producing_predecessor
 111 #print axioms reseed_tag
 112 #print axioms start_public
 113 #print axioms chain_binding
 114 end AspisRR.Round77
 115 end
```

## AspisRR77ChainedGuard.lean (complete source with line numbers)

```lean
   1 import AspisRR77TranscriptChained
   2 
   3 set_option autoImplicit false
   4 noncomputable section
   5 namespace AspisRR.Round77
   6 open AspisV8R19.DuplexFrames AspisV8R19.SourceDuplexStep
   7 open AspisV8R19.MemoizedProgramLaw AspisV8R19.OracleProgramOps
   8 open AspisRR.Repaired PVSim.Round23 PVSim.Round23.Provenance
   9 
  10 /-- Shape fact only; no concrete oracle values are normalized. -/
  11 theorem producing_ne_challenge (x : Public) (c1 s t : State)
  12     (payload : Nat → Bytes) (n : Nat) :
  13     producingInput x c1 payload n s ≠ Fixed.challengeInput t := by
  14   unfold producingInput
  15   split
  16   · exact Round76.start_ne_challenge x c1 t
  17   · split
  18     · intro eq
  19       have len := congrArg List.length eq
  20       simp [AspisR1.RawTranscriptFrameBytes.rowZero,Fixed.challengeInput,bytes_length] at len
  21     · split
  22       · intro eq
  23         have len := congrArg List.length eq
  24         simp [AspisR1.RawTranscriptFrameBytes.reseed,
  25           AspisR1.RawTranscriptFrameBytes.openingDomain,Fixed.challengeInput,bytes_length] at len
  26       · all_goals
  27           repeat' first | split
  28           all_goals
  29             intro eq
  30             first
  31             | have len := congrArg List.length eq
  32               simp [AspisR1.RawTranscriptFrameBytes.absorb,Fixed.openingAbsorbAddress,
  33                 Fixed.challengeInput,bytes_length] at len
  34               omega
  35             | have tail := congrArg (fun a : Bytes => a.drop 32) eq
  36               simp [Fixed.advanceInput,Fixed.challengeInput,List.drop_append,bytes_length] at tail
  37 
  38 def buildProgram (x : Public) (c1 : State) (payload : Nat → Bytes) :
  39     Nat → Program Bytes State State
  40   | 0 => .ask (Fixed.semanticStartAddress x c1) fun s => .done s
  41   | n+1 => bind (buildProgram x c1 payload n) fun s =>
  42       .ask (producingInput x c1 payload (n+1) s) fun t => .done t
  43 
  44 def buildState (H : Bytes → State) (x : Public) (c1 : State)
  45     (payload : Nat → Bytes) : Nat → State
  46   | 0 => H (Fixed.semanticStartAddress x c1)
  47   | n+1 => H (producingInput x c1 payload (n+1) (buildState H x c1 payload n))
  48 
  49 def buildLog (H : Bytes → State) (x : Public) (c1 : State)
  50     (payload : Nat → Bytes) : Nat → List (Bytes × State)
  51   | 0 => [(Fixed.semanticStartAddress x c1,buildState H x c1 payload 0)]
  52   | n+1 => buildLog H x c1 payload n ++
  53       [(producingInput x c1 payload (n+1) (buildState H x c1 payload n),
  54         buildState H x c1 payload (n+1))]
  55 
  56 theorem build_eval (H : Bytes → State) (x : Public) (c1 : State)
  57     (payload : Nat → Bytes) (n : Nat) :
  58     eval H (buildProgram x c1 payload n) =
  59       (buildLog H x c1 payload n,buildState H x c1 payload n) := by
  60   induction n with
  61   | zero => rfl
  62   | succ n ih => simp only [buildProgram,eval_bind,ih,eval,buildLog,buildState]
  63 
  64 theorem build_length (H : Bytes → State) (x : Public) (c1 : State)
  65     (payload : Nat → Bytes) (n : Nat) :
  66     (buildLog H x c1 payload n).length = n+1 := by
  67   induction n with
  68   | zero => rfl
  69   | succ n ih => simp [buildLog,ih]
  70 
  71 theorem chain_append (x : Public) (log tail : List (Bytes × State))
  72     (c1 : State) (payload : Nat → Bytes) (n j : Nat) (s : State)
  73     (chain : ChainAt x log c1 payload n j s) :
  74     ChainAt x (log ++ tail) c1 payload n j s := by
  75   induction chain with
  76   | start j s read =>
  77     exact .start j s (by rw [List.getElem?_append_left (List.getElem?_eq_some_iff.mp read).1]; exact read)
  78   | step n j k s t prior earlier bound read ih =>
  79     exact .step n j k s t ih earlier bound
  80       (by rw [List.getElem?_append_left (List.getElem?_eq_some_iff.mp read).1]; exact read)
  81   | resume32 n j k s t prior selected earlier read ih =>
  82     exact .resume32 n j k s t ih selected earlier
  83       (by rw [List.getElem?_append_left (List.getElem?_eq_some_iff.mp read).1]; exact read)
  84 
  85 theorem build_chain (H : Bytes → State) (x : Public) (c1 : State)
  86     (payload : Nat → Bytes) (n : Nat) (hn : n ≤ 88) :
  87     ChainAt x (buildLog H x c1 payload n) c1 payload n n (buildState H x c1 payload n) := by
  88   induction n with
  89   | zero => exact .start 0 _ rfl
  90   | succ n ih =>
  91     apply ChainAt.step n n (n+1) _ _
  92       (chain_append x _ _ c1 payload n n _ (ih (by omega))) (by omega) (by omega)
  93     simp [buildLog,List.getElem?_append,build_length]
  94 
  95 theorem build_no_challenge (H : Bytes → State) (x : Public) (c1 : State)
  96     (payload : Nat → Bytes) (n : Nat) (s v : State) :
  97     (Fixed.challengeInput s,v) ∉ buildLog H x c1 payload n := by
  98   induction n with
  99   | zero =>
 100     simp only [buildLog,List.mem_singleton]
 101     intro eq
 102     exact Round76.start_ne_challenge x c1 s (congrArg Prod.fst eq).symm
 103   | succ n ih =>
 104     simp only [buildLog,List.mem_append,List.mem_singleton,not_or]
 105     refine ⟨ih,?_⟩
 106     intro eq
 107     exact producing_ne_challenge x c1 _ s payload (n+1) (congrArg Prod.fst eq).symm
 108 
 109 /-- A genuine nonempty full chain through row 31 and all eight Q22 states.
 110 Its returned private run is empty, so this guards satisfiability of the code
 111 predicate; it does not claim provider conformance or acceptance. -/
 112 def chainedCode (c1 : State) (payload : Nat → Bytes) :
 113     Unit → Public → History → Program Bytes State (JointCall SRun) :=
 114   fun _ x h => bind (buildProgram x c1 payload 71) fun s =>
 115     .ask (Fixed.challengeInput s) fun _ => .done (Round47.replay x h ⟨[],[],none⟩)
 116 
 117 theorem chained_satisfier (c1 : State) (payload : Nat → Bytes) :
 118     HonestCodeWellFormed4 (chainedCode c1 payload) := by
 119   constructor
 120   · refine ⟨⟨?_,?_⟩,?_⟩
 121     · intro seed x h H
 122       simpa [chainedCode,Round49.emptyCode,eval_bind,build_eval,eval] using Round54.honest_satisfier.1 seed x h H
 123     · intro seed x h H
 124       simpa [chainedCode,Round49.emptyCode,eval_bind,build_eval,eval] using Round54.honest_satisfier.2 seed x h H
 125     · intro seed x h H
 126       simpa [chainedCode,Round49.emptyCode,eval_bind,build_eval,eval] using Round68.honest_satisfier.2 seed x h H
 127   · intro seed x h H i s v hit
 128     let K := complete h.table H
 129     have he : (eval K (chainedCode c1 payload seed x h)).1 =
 130         buildLog K x c1 payload 71 ++
 131           [(Fixed.challengeInput (buildState K x c1 payload 71),
 132             K (Fixed.challengeInput (buildState K x c1 payload 71)))] := by
 133       simp [chainedCode,eval_bind,build_eval,eval]
 134     rw [he] at hit
 135     have mem := List.mem_of_getElem? hit
 136     rcases List.mem_append.mp mem with old | last
 137     · exact False.elim (build_no_challenge K x c1 payload 71 s v old)
 138     · have eq := congrArg Prod.fst (List.mem_singleton.mp last)
 139       have states : s = buildState K x c1 payload 71 := by
 140         have take := congrArg (fun a : Bytes => a.take 32) eq
 141         simp [Fixed.challengeInput,List.take_append,bytes_length] at take
 142         exact List.ofFn_injective take
 143       subst s
 144       have hi : i = 72 := by
 145         by_contra ne
 146         have before : i < (buildLog K x c1 payload 71).length := by
 147           have bound := (List.getElem?_eq_some_iff.mp hit).1
 148           simp only [List.length_append,List.length_singleton,build_length] at bound
 149           rw [build_length]
 150           omega
 151         rw [List.getElem?_append_left before] at hit
 152         exact build_no_challenge K x c1 payload 71 _ _ (List.mem_of_getElem? hit)
 153       subst i
 154       refine ⟨c1,payload,71,71,Or.inr (Or.inr (Or.inl ⟨by omega,by omega⟩)),by omega,?_⟩
 155       rw [he]
 156       exact chain_append x _ _ c1 payload 71 71 _ (build_chain K x c1 payload 71 (by omega))
 157 
 158 theorem satisfier_nonempty (H : Bytes → State) (c1 : State)
 159     (payload : Nat → Bytes) (x : Public) (h : History) :
 160     (eval H (chainedCode c1 payload () x h)).1.length = 73 := by
 161   simp [chainedCode,eval_bind,build_eval,eval,build_length]
 162 
 163 #print axioms producing_ne_challenge
 164 #print axioms build_eval
 165 #print axioms build_length
 166 #print axioms chain_append
 167 #print axioms build_chain
 168 #print axioms build_no_challenge
 169 #print axioms chained_satisfier
 170 #print axioms satisfier_nonempty
 171 end AspisRR.Round77
 172 end
```

## AspisRR77ChallengeBinding.lean (complete source with line numbers)

```lean
   1 import AspisRR77ChainBinding
   2 
   3 set_option autoImplicit false
   4 noncomputable section
   5 namespace AspisRR.Round77
   6 open AspisV8R19.DuplexFrames AspisV8R19.SourceDuplexStep
   7 open AspisV8R19.MemoizedProgramLaw AspisV8R19.OracleProgramOps
   8 open AspisRR.Repaired PVSim.Round23 PVSim.Round23.Provenance
   9 open AspisR1
  10 
  11 /-- Row-31 absorb cannot be confused with a different squeeze-producing
  12 phase. This is byte framing and arithmetic, independent of hash values. -/
  13 theorem phase64 (x y : Public) (c1 c2 s t : State) (p q : Nat → Bytes)
  14     (n : Nat) (hn : ChallengePhase n)
  15     (eq : producingInput x c1 p 64 s = producingInput y c2 q n t) : n = 64 := by
  16   change RawTranscriptFrameBytes.absorb s 31 (p 31) = producingInput y c2 q n t at eq
  17   unfold producingInput at eq
  18   split_ifs at eq <;> simp only [ChallengePhase] at hn
  19   all_goals first | omega | skip
  20   all_goals
  21     have marker := congrArg (fun a : Bytes => (a.drop 32).take 2) eq
  22     simp [RawTranscriptFrameBytes.absorb,RawTranscriptFrameBytes.rowZero,
  23       Fixed.advanceInput,RawTranscriptFrameBytes.label,List.append_assoc,
  24       List.drop_append,bytes_length] at marker <;>
  25       simp only [Fin.ext_iff] at marker <;> omega
  26 
  27 /-- The first Q22 squeeze binds against ANY squeeze in an honest chained
  28 call, not a caller-assumed matching phase. Both actual local logs must be
  29 included in the same consistent, bounded shared view. -/
  30 theorem first_query_binding {O : Type} (iv : State) (Q : Nat)
  31     (H : Bytes → State) (v : View Bytes State O)
  32     (consistent : ∀ q ∈ v.1, q.2 = H q.1)
  33     (budget : FS.firstReads (fun _ => none) v.1 ≤ Q)
  34     (x y : Public) (L R : List (Bytes × State))
  35     (leftMem : ∀ a ∈ L, a ∈ v.1) (rightMem : ∀ a ∈ R, a ∈ v.1)
  36     (c1 c2 : State) (p q : Nat → Bytes) (j k n : Nat) (s t : State)
  37     (leftChain : ChainAt x L c1 p 64 j s)
  38     (rightChain : ChainAt y R c2 q n k t)
  39     (phase : ChallengePhase n) (same : Fixed.challengeInput s = Fixed.challengeInput t) :
  40     x = y ∨ BinCombinedMerkleCollision.Coll iv Q v := by
  41   by_cases coll : BinCombinedMerkleCollision.Coll iv Q v
  42   · exact Or.inr coll
  43   have states : s = t := by
  44     have take := congrArg (fun a : Bytes => a.take 32) same
  45     simp [Fixed.challengeInput,bytes_length] at take
  46     exact List.ofFn_injective take
  47   have phaseEq : n = 64 := by
  48     cases leftChain with
  49     | step m a b u s prior earlier bound read =>
  50       cases rightChain with
  51       | start k t readR => simp [ChallengePhase] at phase
  52       | step n a b w t priorR earlierR boundR readR =>
  53         have va : s = H (producingInput x c1 p 64 u) :=
  54           consistent _ (leftMem _ (List.mem_of_getElem? read))
  55         have vb : t = H (producingInput y c2 q (n+1) w) :=
  56           consistent _ (rightMem _ (List.mem_of_getElem? readR))
  57         have ha : (producingInput x c1 p 64 u,H (producingInput x c1 p 64 u)) ∈ v.1 := by
  58           simpa [va] using leftMem _ (List.mem_of_getElem? read)
  59         have hb : (producingInput y c2 q (n+1) w,H (producingInput y c2 q (n+1) w)) ∈ v.1 := by
  60           simpa [vb] using rightMem _ (List.mem_of_getElem? readR)
  61         have eq := (Round50.recorded_equal_or_collision iv Q H v consistent budget
  62           _ _ ha hb (va.symm.trans (states.trans vb))).resolve_right coll
  63         exact phase64 x y c1 c2 u w p q (n+1) phase eq
  64       | resume32 n a b w t priorR selected earlierR readR =>
  65         have va : s = H (producingInput x c1 p 64 u) :=
  66           consistent _ (leftMem _ (List.mem_of_getElem? read))
  67         have vb : t = H (producingInput y c2 q 73 w) :=
  68           consistent _ (rightMem _ (List.mem_of_getElem? readR))
  69         have eq := (Round50.recorded_equal_or_collision iv Q H v consistent budget
  70           _ _ (by simpa [va] using leftMem _ (List.mem_of_getElem? read))
  71           (by simpa [vb] using rightMem _ (List.mem_of_getElem? readR))
  72           (va.symm.trans (states.trans vb))).resolve_right coll
  73         have impossible := phase64 x y c1 c2 u w p q 73 phase eq
  74         omega
  75   subst n
  76   have bound := chain_binding iv Q H v consistent budget x y L R leftMem rightMem
  77     c1 c2 p q 64 j k s t (by omega) leftChain rightChain states
  78   rcases bound with ⟨pub,tag⟩ | collision
  79   · left
  80     cases x
  81     cases y
  82     simp only [UnifiedSampler.Public.mk.injEq]
  83     exact ⟨pub,tag (by omega)⟩
  84   · exact False.elim (coll collision)
  85 
  86 theorem phase_advance (y : Public) (c2 s t : State) (q : Nat → Bytes)
  87     (n : Nat) (hn : ChallengePhase n)
  88     (eq : Fixed.advanceInput s = producingInput y c2 q n t) : 65 ≤ n ∧ n ≤ 71 := by
  89   unfold producingInput at eq
  90   split_ifs at eq <;> simp only [ChallengePhase] at hn
  91   all_goals first | omega | skip
  92   all_goals
  93     have marker := congrArg (fun a : Bytes => (a.drop 32).take 2) eq
  94     simp [RawTranscriptFrameBytes.absorb,RawTranscriptFrameBytes.rowZero,
  95       Fixed.advanceInput,List.append_assoc,bytes_length] at marker
  96 
  97 theorem query_advance (x : Public) (c s : State) (p : Nat → Bytes)
  98     (n : Nat) (lo : 65 ≤ n) (hi : n ≤ 72) :
  99     producingInput x c p n s = Fixed.advanceInput s := by
 100   simp [producingInput,show n ≠ 0 by omega,show n ≠ 1 by omega,
 101     show n ≠ 55 by omega,show ¬ n ≤ 54 by omega,show ¬ n ≤ 64 by omega,
 102     show ¬ (73 ≤ n ∧ n % 2 = 1) by omega]
 103 
 104 theorem linear_predecessor (x : Public) (L : List (Bytes × State))
 105     (c : State) (p : Nat → Bytes) (n k : Nat) (t : State)
 106     (nonzero : n ≠ 0) (notResume : n ≠ 73) (chain : ChainAt x L c p n k t) :
 107     ∃ j s, ChainAt x L c p (n-1) j s ∧ L[k]? = some (producingInput x c p n s,t) := by
 108   cases chain with
 109   | start j s read => contradiction
 110   | step n j k s t prior earlier bound read =>
 111     exact ⟨j,s,by simpa using prior,read⟩
 112   | resume32 n j k s t prior selected earlier read => contradiction
 113 
 114 /-- All eight possible Q22 squeezes, against every honest challenge phase.
 115 No assumption of phase equality, identical prefixes or queried is made. -/
 116 theorem query_binding {O : Type} (iv : State) (Q : Nat)
 117     (H : Bytes → State) (v : View Bytes State O)
 118     (consistent : ∀ q ∈ v.1, q.2 = H q.1)
 119     (budget : FS.firstReads (fun _ => none) v.1 ≤ Q)
 120     (x y : Public) (L R : List (Bytes × State))
 121     (leftMem : ∀ a ∈ L, a ∈ v.1) (rightMem : ∀ a ∈ R, a ∈ v.1)
 122     (c1 c2 : State) (p q : Nat → Bytes) (d j k n : Nat) (s t : State)
 123     (hd : d ≤ 7) (leftChain : ChainAt x L c1 p (64+d) j s)
 124     (rightChain : ChainAt y R c2 q n k t)
 125     (phase : ChallengePhase n) (same : Fixed.challengeInput s = Fixed.challengeInput t) :
 126     x = y ∨ BinCombinedMerkleCollision.Coll iv Q v := by
 127   by_cases coll : BinCombinedMerkleCollision.Coll iv Q v
 128   · exact Or.inr coll
 129   induction d generalizing j k n s t with
 130   | zero =>
 131     exact first_query_binding iv Q H v consistent budget x y L R
 132       leftMem rightMem c1 c2 p q j k n s t leftChain rightChain phase same
 133   | succ d ih =>
 134     have states : s = t := by
 135       have take := congrArg (fun a : Bytes => a.take 32) same
 136       simp [Fixed.challengeInput,bytes_length] at take
 137       exact List.ofFn_injective take
 138     obtain ⟨a,u,prior,read⟩ := linear_predecessor x L c1 p (64+(d+1)) j s
 139       (by omega) (by omega) leftChain
 140     have endEq (addr : Bytes) (w : State) (readR : (addr,w) ∈ R)
 141         (st : s = w) : Fixed.advanceInput u = addr := by
 142       have va : s = H (producingInput x c1 p (64+(d+1)) u) :=
 143         consistent _ (leftMem _ (List.mem_of_getElem? read))
 144       have vb : w = H addr := consistent _ (rightMem _ readR)
 145       have eq := (Round50.recorded_equal_or_collision iv Q H v consistent budget
 146         _ _ (by simpa [va,Nat.add_assoc] using leftMem _ (List.mem_of_getElem? read))
 147         (by simpa [vb] using rightMem _ readR) (va.symm.trans (st.trans vb))).resolve_right coll
 148       rwa [query_advance x c1 u p _ (by omega) (by omega)] at eq
 149     have rightInput : ∃ w, (producingInput y c2 q n w,t) ∈ R := by
 150       cases rightChain with
 151       | start k t readR => simp [ChallengePhase] at phase
 152       | step m a b w t priorR earlierR boundR readR =>
 153         exact ⟨w,List.mem_of_getElem? readR⟩
 154       | resume32 m a b w t priorR selectedR earlierR readR =>
 155         exact ⟨w,List.mem_of_getElem? readR⟩
 156     obtain ⟨w,hit⟩ := rightInput
 157     have limits := phase_advance y c2 u w q n phase (endEq _ t hit states)
 158     obtain ⟨b,w,priorR,readR⟩ := linear_predecessor y R c2 q n k t
 159       (by omega) (by omega) rightChain
 160     have eq := endEq _ t (List.mem_of_getElem? readR) states
 161     rw [query_advance y c2 w q n limits.1 (by omega)] at eq
 162     have prev : u = w := by
 163       have take := congrArg (fun a : Bytes => a.take 32) eq
 164       simp [Fixed.advanceInput,bytes_length] at take
 165       exact List.ofFn_injective take
 166     have previousPhase : ChallengePhase (n-1) := by
 167       unfold ChallengePhase
 168       by_cases h : n-1 = 64
 169       · rw [h]; omega
 170       · omega
 171     apply ih a b (n-1) u w (by omega) _ priorR previousPhase (congrArg Fixed.challengeInput prev)
 172     rw [show 64+(d+1)-1 = 64+d by omega] at prior
 173     exact prior
 174 
 175 #print axioms phase64
 176 #print axioms first_query_binding
 177 #print axioms phase_advance
 178 #print axioms query_advance
 179 #print axioms linear_predecessor
 180 #print axioms query_binding
 181 end AspisRR.Round77
 182 end
```

## AspisRR77QueriedOrCollision.lean (complete source with line numbers)

```lean
   1 import AspisRR77QueryReceipts
   2 import AspisRR77ActualCalls
   3 
   4 /-! Obligation 8's honest/simulator input-binding exclusion on the actual
   5 experiment. This is conditional operational-model mathematics; client
   6 conformance, the pre-answer selector and prior-cut coverage remain open. -/
   7 set_option autoImplicit false
   8 noncomputable section
   9 namespace AspisRR.Round77
  10 open FS FS2 FS2.Duplex
  11 open AspisV8R19.DuplexFrames AspisV8R19.SourceDuplexStep
  12 open AspisV8R19.MemoizedProgramLaw AspisV8R19.OracleProgramOps
  13 open AspisRR.Repaired AspisRR.Operational AspisRR.VisitTrace
  14 open PVSim.Round23 PVSim.Round23.Provenance
  15 open AspisR1 OraclePortStoredExperimentC4
  16 open AspisRR.Round51
  17 
  18 /-- For every actual completed honest/simulator call, every one of the eight
  19 accepted Q22 operands, and every matching challenge read in that call, the
  20 accepted statement is queried or the EXISTING shared-log Coll occurs.
  21 Call membership and the matching read are the antecedent being classified;
  22 no prefix, matching phase, queried membership or injection fact is assumed. -/
  23 theorem queried_or_collision (H : Bytes → State) (iv : State) (n c Q : Nat)
  24     (sample : Nat → Fin n → Program Bytes State Public)
  25     (code : Fin n → Public → History → Program Bytes State (JointCall SRun))
  26     (provider : ChronologicalProviderFixed n c code)
  27     (honest : HonestCodeWellFormed4 code)
  28     (nc pc : Nat → Fin n) (adv : Adversary) (D : LiteralByteProtocol.Decoder) :
  29     let G := VisitTrace.game sample code nc pc adv 0 [] [] 0 ⟨(fun _ => none),[],[]⟩
  30     let T := VisitTrace.experiment D AspisR33.dV_aspisR33 G
  31     let r := eval H (VisitTrace.erase T)
  32     (∀ K, FS.firstReads (fun _ => none) (eval K (VisitTrace.erase T)).1 ≤ Q) →
  33     r.2.2 = true →
  34     ∀ (v : Invocation SRun), v ∈ (VisitTrace.run H T).2.2.2 →
  35     ∀ (d : Nat), d < 8 → ∀ (i : Nat) (answer : State),
  36       v.call.log[i]? = some (actualQueryInput D H r.2.1.forgery d,answer) →
  37       r.2.1.forgery.statement ∈ r.2.1.queried ∨ BinCombinedMerkleCollision.Coll iv Q r := by
  38   intro G T r budget accepted v member d hd i answer read
  39   have projection := VisitTrace.run_projection H T
  40   have whole : (VisitTrace.run H T).1 = r.1 := congrArg Prod.fst projection
  41   have output : (VisitTrace.run H T).2.1 = r.2 := congrArg Prod.snd projection
  42   have initialAgree : TableAgrees H (fun _ : Bytes => (none : Option State)) := by
  43     intro a w hit; cases hit
  44   have named := named_experiment H D AspisR33.dV_aspisR33 G []
  45     (named_game H sample code nc pc adv 0 [] [] 0 ⟨(fun _ => none),[],[]⟩)
  46   have served := named_member H (fun o : Outcome × Bool => o.1.queried) [] T named v member
  47   rw [output] at served
  48   have executed := executed_experiment H code D AspisR33.dV_aspisR33 G
  49     (executed_game H n c sample code provider nc pc adv 0 [] [] 0 ⟨(fun _ => none),[],[]⟩ initialAgree)
  50   obtain ⟨seed,agree,callEq,logEq⟩ := executed_member H code T executed v member
  51   have chained := honest.2 seed v.publicInput v.history H
  52   rw [complete_agrees H v.history.table agree,logEq] at chained
  53   let s := queryState D H r.2.1.forgery.statement r.2.1.forgery.proof
  54     (queryPayload r.2.1.forgery.proof) d
  55   change v.call.log[i]? = some (Fixed.challengeInput s,answer) at read
  56   obtain ⟨c2,q,m,k,phase,earlier,rightChain⟩ := chained i s answer read
  57   have aligned := aligned_experiment H D AspisR33.dV_aspisR33 G []
  58     (aligned_game H n c sample code provider nc pc adv 0 [] [] 0 ⟨(fun _ => none),[],[]⟩ initialAgree)
  59   have split := invocation_decomposition H T [] aligned v member
  60   have rightMem : ∀ av ∈ v.call.log, av ∈ r.1 := by
  61     intro av mem
  62     rw [← whole]
  63     have eq : (VisitTrace.run H T).1 = v.history.log ++ v.call.log ++ v.after := by
  64       simpa only [List.nil_append] using split
  65     rw [eq]
  66     simp only [List.mem_append]
  67     exact Or.inl (Or.inr mem)
  68   let P := VisitTrace.erase G
  69   let F := forgeryProgram P
  70   have runEq : r = eval H (AspisRR.experiment D AspisR33.dV_aspisR33 P) := by
  71     change eval H (VisitTrace.erase (VisitTrace.experiment D AspisR33.dV_aspisR33 G)) = _
  72     rw [VisitTrace.erase_experiment]
  73   have full : AspisR33.Run.run40 D F H = (r.1,(r.2.1.forgery,r.2.2)) := by
  74     rw [accepted_projection]
  75     rw [← runEq]
  76   have outcome : r.2.1 = (eval H P).2 := by
  77     rw [runEq]
  78     simp only [AspisRR.experiment,eval_bind,eval]
  79   have inputEq : AspisR33.Run.input F H = r.2.1.forgery := by
  80     simp only [AspisR33.Run.input,F,forgeryProgram,eval_bind,eval]
  81     rw [← outcome]
  82   have accept40 : (AspisR33.Run.run40 D F H).2.2 = true := by
  83     rw [full]; exact accepted
  84   obtain ⟨c1,p,leftMem,operandEq⟩ := accepted_query_receipts D F H accept40 d (by omega)
  85   rw [full,inputEq] at leftMem
  86   rw [inputEq] at operandEq
  87   have consistent : ∀ av ∈ r.1, av.2 = H av.1 := FS.eval_consistent H _
  88   have leftChain := build_chain H r.2.1.forgery.statement c1 p (64+d) (by omega)
  89   have same : Fixed.challengeInput (buildState H r.2.1.forgery.statement c1 p (64+d)) =
  90       Fixed.challengeInput s := operandEq.symm
  91   have bound := query_binding iv Q H r consistent (budget H)
  92     r.2.1.forgery.statement v.publicInput
  93     (buildLog H r.2.1.forgery.statement c1 p (64+d)) v.call.log
  94     leftMem rightMem c1 c2 p q d (64+d) k m
  95     (buildState H r.2.1.forgery.statement c1 p (64+d)) s
  96     (by omega) leftChain rightChain phase same
  97   rcases bound with statements | collision
  98   · left
  99     rw [statements]
 100     exact served
 101   · exact Or.inr collision
 102 
 103 #print axioms queried_or_collision
 104 end AspisRR.Round77
 105 end
```

## AspisRR77QueryReceipts.lean (complete source with line numbers)

```lean
   1 import AspisRR77AcceptedPrefix
   2 
   3 set_option autoImplicit false
   4 noncomputable section
   5 namespace AspisRR.Round77
   6 open FS FS2 FS2.Duplex
   7 open AspisV8R19.DuplexFrames AspisV8R19.SourceDuplexStep
   8 open AspisV8R19.MemoizedProgramLaw AspisV8R19.OracleProgramOps
   9 open AspisRR.Repaired PVSim.Round23 PVSim.Round23.Provenance
  10 open AspisR1 OraclePortStoredExperimentC4
  11 
  12 def queryState (D : LiteralByteProtocol.Decoder) (H : Bytes → State)
  13     (x : Public) (pf : LiteralProtocol.Proof) (b : SelectedTranscriptParams.Message) (d : Nat) : State :=
  14   QuerySampler.state SelectedTranscriptParams.params (fun a => H a.toBytes)
  15     (H (RawTranscriptFrameBytes.absorb (actualState D H x pf 31) 31 b.val)) d
  16 
  17 theorem query_advance_read (D : LiteralByteProtocol.Decoder) (H : Bytes → State)
  18     (x : Public) (pf : LiteralProtocol.Proof) (b : SelectedTranscriptParams.Message)
  19     (shape : LiteralTranscript.erase (pf 31) = .payload b) (d : Nat) (hd : d < 8) :
  20     let a := Fixed.advanceInput (queryState D H x pf b d)
  21     (a,H a) ∈ (eval H ((LiteralByteProtocol.protocol D).chain H x pf 31).toProgram).1 := by
  22   intro a
  23   apply pair_of_read
  24   have chain : (LiteralByteProtocol.protocol D).chain H x pf 31 =
  25       LiteralByteSampler.samp 31 ((LiteralByteProtocol.protocol D).transcript H x pf 31) (pf 31) := rfl
  26   rw [chain,sampler_erased 31 _ _ b shape,LiteralByteSampler.eval_eq]
  27   simp only [mapView,List.map_map,Function.comp_def]
  28   unfold LiteralTranscript.samp
  29   simp only [LiteralTranscript.erase]
  30   rw [UnifiedSampler.row_query]
  31   let P := LiteralTranscript.erasePrefix ((LiteralByteProtocol.protocol D).transcript H x pf 31)
  32   let ab := UnifiedSampler.absorb SelectedTranscriptParams.params 31 P b
  33   have pair := (QuerySamplerBridge.reads_pairs SelectedTranscriptParams.params
  34     (fun a => H a.toBytes) ab (UnifiedSampler.liftQuery (Cv := LiteralTranscript.E)) d hd).2
  35   obtain ⟨av,mem,eq⟩ := List.mem_map.mp pair
  36   refine List.mem_map.mpr ⟨av,mem,?_⟩
  37   change av.1.toBytes = a
  38   rw [eq,advanceA,Addr.toBytes_ofBytes]
  39   simp only [ab,P,OraclePortFrameShapesC6.absorb_bytes]
  40   rfl
  41 
  42 theorem query_state_build (D : LiteralByteProtocol.Decoder) (H : Bytes → State)
  43     (x : Public) (pf : LiteralProtocol.Proof) (c1 : State) (word : LiteralTranscript.C1Word)
  44     (b : Nat → SelectedTranscriptParams.Message)
  45     (initial : pf 0 = .initial c1 word)
  46     (payload : ∀ r, 0 < r → r ≤ 31 → LiteralTranscript.erase (pf r) = .payload (b r))
  47     (d : Nat) (hd : d ≤ 7) :
  48     queryState D H x pf (b 31) d = buildState H x c1 (fun r => (b r).val) (64+d) := by
  49   induction d with
  50   | zero =>
  51     have state := actual_before D H x pf c1 word b initial payload 31 (by omega) (by omega)
  52     change H (RawTranscriptFrameBytes.absorb (actualState D H x pf 31) 31 (b 31).val) = _
  53     rw [state]
  54     rfl
  55   | succ d ih =>
  56     have step : queryState D H x pf (b 31) (d+1) =
  57         H (Fixed.advanceInput (queryState D H x pf (b 31) d)) := by
  58       change H ((advanceA _ _).toBytes) = _
  59       rw [advanceA,Addr.toBytes_ofBytes]
  60       rfl
  61     rw [step,ih (by omega)]
  62     rw [show 64+(d+1) = (64+d)+1 by omega,buildState,
  63       query_advance x c1 _ _ (64+d+1) (by omega) (by omega)]
  64 
  65 theorem canonical_recorded_queries (D : LiteralByteProtocol.Decoder) (H : Bytes → State)
  66     (x : Public) (pf : LiteralProtocol.Proof) (c1 : State) (word : LiteralTranscript.C1Word)
  67     (b : Nat → SelectedTranscriptParams.Message) (log : List (Bytes × State))
  68     (initial : pf 0 = .initial c1 word)
  69     (payload : ∀ r, 0 < r → r ≤ 31 → LiteralTranscript.erase (pf r) = .payload (b r))
  70     (rows : ∀ r, r ≤ 31 → ∀ av ∈
  71       (eval H ((LiteralByteProtocol.protocol D).chain H x pf r).toProgram).1, av ∈ log)
  72     (d : Nat) (hd : d ≤ 7) :
  73     BuildRecorded H log x c1 (fun r => (b r).val) (64+d) := by
  74   induction d with
  75   | zero => exact canonical_recorded64 D H x pf c1 word b log initial payload rows
  76   | succ d ih =>
  77     rw [show 64+(d+1) = (64+d)+1 by omega]
  78     apply recorded_next H log x c1 _ (64+d) (ih (by omega))
  79     rw [query_advance x c1 _ _ _ (by omega) (by omega)]
  80     have read := query_advance_read D H x pf (b 31) (payload 31 (by omega) (by omega)) d (by omega)
  81     dsimp only at read
  82     rw [query_state_build D H x pf c1 word b initial payload d (by omega)] at read
  83     exact rows 31 (by omega) _ read
  84 
  85 def queryPayload (pf : LiteralProtocol.Proof) : SelectedTranscriptParams.Message :=
  86   match LiteralTranscript.erase (pf 31) with
  87   | .initial _ => ⟨[],by simp⟩
  88   | .payload b => b
  89 
  90 def actualQueryInput (D : LiteralByteProtocol.Decoder) (H : Bytes → State)
  91     (f : Input) (d : Nat) : Bytes :=
  92   Fixed.challengeInput (queryState D H f.statement f.proof (queryPayload f.proof) d)
  93 
  94 theorem accepted_query_receipts (D : LiteralByteProtocol.Decoder) (P : Prover)
  95     (H : Bytes → State) (accepted : (AspisR33.Run.run40 D P H).2.2 = true)
  96     (d : Nat) (hd : d ≤ 7) :
  97     ∃ (c1 : State) (p : Nat → Bytes),
  98       BuildRecorded H (AspisR33.Run.run40 D P H).1
  99         (AspisR33.Run.input P H).statement c1 p (64+d) ∧
 100       actualQueryInput D H (AspisR33.Run.input P H) d =
 101         Fixed.challengeInput (buildState H (AspisR33.Run.input P H).statement c1 p (64+d)) := by
 102   obtain ⟨c1,word,b,initial,payload,_⟩ := accepted_prefix D P H accepted
 103   refine ⟨c1,(fun r => (b r).val),?_,?_⟩
 104   · apply canonical_recorded_queries D H _ _ c1 word b _ initial payload _ d hd
 105     exact fun r hr av mem => actual_row_inclusion D P H r (by omega) av mem
 106   · have same : queryPayload (AspisR33.Run.input P H).proof = b 31 := by
 107       simp only [queryPayload,payload 31 (by omega) (by omega)]
 108     unfold actualQueryInput
 109     rw [same,query_state_build D H _ _ c1 word b initial payload d hd]
 110 
 111 #print axioms query_advance_read
 112 #print axioms query_state_build
 113 #print axioms canonical_recorded_queries
 114 #print axioms accepted_query_receipts
 115 end AspisRR.Round77
 116 end
```

## AspisRR77TranscriptChained.lean (complete source with line numbers)

```lean
   1 import AspisRR76PrefixSourceStop
   2 import AspisRR50Authentication
   3 
   4 /-! The authorized whole producing-chain clause. The client attachment is a
   5 conformance item, not a theorem about Rust. No security event is changed. -/
   6 set_option autoImplicit false
   7 noncomputable section
   8 namespace AspisRR.Round77
   9 open AspisV8R19.DuplexFrames AspisV8R19.SourceDuplexStep
  10 open AspisV8R19.MemoizedProgramLaw AspisV8R19.OracleProgramOps
  11 open AspisRR.Repaired PVSim.Round23 PVSim.Round23.Provenance
  12 
  13 /-- State-producing inputs in source order. 0: public initialization;
  14 1/2: row 0 absorb/advance; 3..54: rows 1..26 absorb/advance;
  15 55: tag reseed of the row-26 advance answer; 56..63: rows 27..30;
  16 64: row-31 absorb; 65..72: eight Q22 advances; 73..88: rows 32..39.
  17 Squeezes do not update state. Payloads are the literal framed bytes on both semantic and opening rows. -/
  18 def producingInput (x : Public) (c1 : State) (payload : Nat → Bytes)
  19     (n : Nat) (s : State) : Bytes :=
  20   if n = 0 then Fixed.semanticStartAddress x c1
  21   else if n = 1 then AspisR1.RawTranscriptFrameBytes.rowZero s
  22   else if n = 55 then AspisR1.RawTranscriptFrameBytes.reseed x.tag s
  23   else if n ≤ 54 then
  24     if n % 2 = 1 then AspisR1.RawTranscriptFrameBytes.absorb s ((n-1)/2) (payload ((n-1)/2))
  25     else Fixed.advanceInput s
  26   else if n ≤ 64 then
  27     if n % 2 = 0 then AspisR1.RawTranscriptFrameBytes.absorb s ((n-56)/2+27) (payload ((n-56)/2+27))
  28     else Fixed.advanceInput s
  29   else if 73 ≤ n ∧ n % 2 = 1 then
  30     AspisR1.RawTranscriptFrameBytes.absorb s ((n-73)/2+32) (payload ((n-73)/2+32))
  31   else Fixed.advanceInput s
  32 
  33 /-- Exactly the phases whose state can be squeezed. Includes rejected calls,
  34 early semantic challenges, all eight Q22 blocks, and final rho. -/
  35 def ChallengePhase (n : Nat) : Prop :=
  36   (n ≤ 53 ∧ n % 2 = 1) ∨
  37   (56 ≤ n ∧ n ≤ 64 ∧ n % 2 = 0) ∨ (65 ≤ n ∧ n ≤ 71) ∨ (73 ≤ n ∧ n ≤ 87 ∧ n % 2 = 1)
  38 
  39 /-- Each edge is an indexed earlier read in THIS log. The step uses the
  40 previous edge's received answer, including cache hits. No freely supplied
  41 oracle, conclusion about queried, or collision exclusion occurs here. -/
  42 inductive ChainAt (x : Public) (log : List (Bytes × State))
  43     (c1 : State) (payload : Nat → Bytes) : Nat → Nat → State → Prop
  44   | start (j : Nat) (s : State)
  45       (read : log[j]? = some (Fixed.semanticStartAddress x c1,s)) :
  46       ChainAt x log c1 payload 0 j s
  47   | step (n j k : Nat) (s t : State)
  48       (prior : ChainAt x log c1 payload n j s)
  49       (earlier : j < k) (bound : n < 88)
  50       (read : log[k]? = some (producingInput x c1 payload (n+1) s,t)) :
  51       ChainAt x log c1 payload (n+1) k t
  52   | resume32 (n j k : Nat) (s t : State)
  53       (prior : ChainAt x log c1 payload n j s)
  54       (selected : 65 ≤ n ∧ n ≤ 71) (earlier : j < k)
  55       (read : log[k]? = some (producingInput x c1 payload 73 s,t)) :
  56       ChainAt x log c1 payload 73 k t
  57 
  58 def LogTranscriptChained (x : Public) (log : List (Bytes × State)) : Prop :=
  59   ∀ (i : Nat) (s v : State), log[i]? = some (Fixed.challengeInput s,v) →
  60     ∃ (c1 : State) (payload : Nat → Bytes) (n j : Nat),
  61       ChallengePhase n ∧ j < i ∧ ChainAt x log c1 payload n j s
  62 
  63 def TranscriptChained {Seed : Type}
  64     (code : Seed → Public → History → Program Bytes State (JointCall SRun)) : Prop :=
  65   ∀ seed x h H,
  66     LogTranscriptChained x (eval (complete h.table H) (code seed x h)).1
  67 
  68 def HonestCodeWellFormed4 {Seed : Type}
  69     (code : Seed → Public → History → Program Bytes State (JointCall SRun)) : Prop :=
  70   Round68.HonestCodeWellFormed3 code ∧ TranscriptChained code
  71 
  72 theorem chain_start_before (x : Public) (log : List (Bytes × State))
  73     (c1 : State) (payload : Nat → Bytes) (n j : Nat) (s : State)
  74     (chain : ChainAt x log c1 payload n j s) :
  75     ∃ k w, k ≤ j ∧ log[k]? = some (Fixed.semanticStartAddress x c1,w) := by
  76   induction chain with
  77   | start j s read => exact ⟨j,s,le_refl _,read⟩
  78   | step n j k s t prior earlier bound read ih =>
  79     obtain ⟨a,w,le,hit⟩ := ih
  80     exact ⟨a,w,by omega,hit⟩
  81   | resume32 n j k s t prior selected earlier read ih =>
  82     obtain ⟨a,w,le,hit⟩ := ih
  83     exact ⟨a,w,by omega,hit⟩
  84 
  85 theorem chained_implies_row0 (x : Public) (log : List (Bytes × State))
  86     (good : LogTranscriptChained x log) : Round76.Row0BeforeChallenge x log := by
  87   intro i s v hit
  88   obtain ⟨c1,payload,n,j,_,lt,chain⟩ := good i s v hit
  89   obtain ⟨k,w,le,read⟩ := chain_start_before x log c1 payload n j s chain
  90   exact ⟨k,c1,w,by omega,read⟩
  91 
  92 theorem unprefixed_violator (x : Public) (s : State) :
  93     ¬ HonestCodeWellFormed4 (Round76.unprefixedCode s) := by
  94   intro good
  95   apply Round76.code_violator x s
  96   intro seed y h H
  97   exact chained_implies_row0 y _ (good.2 seed y h H)
  98 
  99 /-- Coverage audit: SAME event, all bytes, hence also transcript-domain inputs.
 100 Consistency and the total-first-read budget are the existing Coll interface;
 101 the operational consumer must obtain both from its actual shared run. -/
 102 theorem transcript_collision_covered {O : Type} (iv : State) (Q : Nat)
 103     (H : Bytes → State) (v : View Bytes State O)
 104     (consistent : ∀ q ∈ v.1, q.2 = H q.1)
 105     (budget : FS.firstReads
 106       (fun _ => none) v.1 ≤ Q)
 107     (a b : Bytes) (ha : (a,H a) ∈ v.1) (hb : (b,H b) ∈ v.1)
 108     (different : a ≠ b) (same : H a = H b) :
 109     AspisR1.BinCombinedMerkleCollision.Coll iv Q v := by
 110   rcases Round50.recorded_equal_or_collision iv Q H v consistent budget a b ha hb same with eq | coll
 111   · exact False.elim (different eq)
 112   · exact coll
 113 
 114 #print axioms chain_start_before
 115 #print axioms chained_implies_row0
 116 #print axioms unprefixed_violator
 117 #print axioms transcript_collision_covered
 118 end AspisRR.Round77
 119 end
```
