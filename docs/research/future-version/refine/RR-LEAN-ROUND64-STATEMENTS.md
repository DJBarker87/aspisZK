# Round 64 full source statements

All are model theorems, not Rust refinement or a security endpoint.
The surrounding namespace, opens and implicit variables are retained below.

## AspisRR64MissingLabelSHA2.lean (complete source with line numbers)

```lean
   1 import AspisRR62RecoveryResidual
   2
   3 /-! Authorized event-definition revision (Round63 lead ruling). The original
   4 label-window event is retained. The added branch charges proof-preimage queries
   5 by the accepted terminal verifier; it has no probability bound here. -/
   6 set_option autoImplicit false
   7 noncomputable section
   8 namespace AspisRR.Round64
   9 open FS FS2 AspisV8PairedCommitment
  10 open AspisV8R19.DuplexFrames AspisV8R19.SourceDuplexStep
  11 open AspisV8R19.MemoizedProgramLaw AspisV8R19.OracleProgramOps
  12 open AspisRR.Repaired AspisRR.Operational
  13 open PVSim.Round23 PVSim.Round23.Provenance
  14 open AspisRR.VisitTrace Round57 Round58 Round59 Round50 Round61
  15 open AspisR1 BinMerkle32Path OraclePortStoredExperimentC4
  16 open OraclePortCompactDraft OraclePortSelectedDraft OraclePortBatchDraft OraclePortAllSelectedRecoveryC6
  17 attribute [local instance] Classical.propDecidable
  18
  19 /-- Only the terminal verifier, replayed with the observation's shared oracle.
  20 The done prefix issues no query. This includes the verifier transcript reads. -/
  21 def terminal (D : LiteralByteProtocol.Decoder) (z : Round56.Observation) :=
  22   eval (Round56.oracle z) (AspisRR.experiment D AspisR33.dV_aspisR33 (.done z.2.1.1))
  23
  24 /-- Core material test. The query list is execution DATA, not a contract.
  25 KnownLabel is exactly Round58's full-cut, all-roots same-instance union. -/
  26 def UnseenPreimage (calls : List (Invocation SRun)) (reads : List (Bytes × State))
  27     (address : Bytes) (l : Leaf) : Prop :=
  28   l.address = address ∧ (address,l.label) ∈ reads ∧
  29     ¬ KnownLabel calls l.instanceId l.label
  30
  31 /-- Candidate/instance attachment is supplied by Semantic below. ParseSummed
  32 in Candidate binds p to stored bytes: leaf p kind pos constructs the salted
  33 leaf preimage from those bytes, rather than searching for a label window.
  34 The owning historical label must be the answer to THAT terminal leaf query. -/
  35 def PreimageAt (D : LiteralByteProtocol.Decoder) (z : Round56.Observation)
  36     (p : Parsed) (kind : Nat) (v : Invocation SRun) (id : CommitmentId) (t : Tree) : Prop :=
  37   z.2.1.2 = true ∧ (terminal D z).2.2 = true ∧
  38   ∃ pos event l, pos < 22 ∧ Round56.LeafRead z v event t l ∧
  39     l.instanceId = id ∧ l.root = committedRoot p kind ∧
  40     UnseenPreimage z.2.2.2 (terminal D z).1 (leaf p kind pos) l
  41
  42 /-- BEFORE: Round56.MissingLabelSHA. AFTER: its union with the verifier's
  43 own proof-preimage recovery event. No original event definition is edited. -/
  44 def MissingLabelSHA2 (D : LiteralByteProtocol.Decoder) (z : Round56.Observation) : Prop :=
  45   Round56.MissingLabelSHA D z ∨
  46     Round56.Semantic D z (fun p _ kind v id t => PreimageAt D z p kind v id t)
  47
  48 theorem widens (D : LiteralByteProtocol.Decoder) (z : Round56.Observation) :
  49     Round56.MissingLabelSHA D z → MissingLabelSHA2 D z := Or.inl
  50
  51 /-- A nonempty query and a hidden historical label satisfy the added material
  52 body. As in Round56 diagnostics, this is not an accepted-forgery construction. -/
  53 theorem preimage_satisfier (x : Public) (l : Leaf) :
  54     UnseenPreimage [Round56.hidden x l] [(l.address,l.label)] l.address l := by
  55   refine ⟨rfl,by simp,?_⟩
  56   rintro ⟨k,v,m,_,hit,visible,_,_⟩
  57   cases k with
  58   | zero =>
  59     simp only [List.getElem?_cons_zero,Option.some.injEq] at hit
  60     subst v
  61     simp [Round56.Visible,Round56.hidden,Round47.replay,SRun.erase,SEvent.erase] at visible
  62   | succ k => simp at hit
  63
  64 /-- Reproducing a label already in the union does not satisfy the new body. -/
  65 theorem preimage_violator (x : Public) (l : Leaf) :
  66     ¬ UnseenPreimage [Round56.shown x l] [(l.address,l.label)] l.address l := by
  67   intro h
  68   exact h.2.2 ⟨0,Round56.shown x l,l,by simp,by simp,
  69     Round56.visible_satisfier x l,rfl,rfl⟩
  70
  71 /-- The terminal replay really is the accepted verifier, with the actual
  72 outcome and shared oracle; it is not an adversary or historical-prover query. -/
  73 theorem terminal_accept (H : Bytes → State) (G : Trace SRun Outcome)
  74     (D : LiteralByteProtocol.Decoder)
  75     (accepted : (eval H (VisitTrace.erase (VisitTrace.experiment D AspisR33.dV_aspisR33 G))).2.2 = true) :
  76     let z := VisitTrace.run H (VisitTrace.experiment D AspisR33.dV_aspisR33 G)
  77     z.2.1.2 = true ∧ (terminal D z).2.2 = true := by
  78   intro z
  79   let T := VisitTrace.experiment D AspisR33.dV_aspisR33 G
  80   let J := Round56.oracle z
  81   have replay : eval J (VisitTrace.erase T) = eval H (VisitTrace.erase T) := by
  82     rw [← run_projection J T,← run_projection H T]
  83     exact congrArg (fun w : Round56.Observation => Round56.view w) (Round37.replay_run T H)
  84   have out : (eval J (VisitTrace.erase G)).2 = z.2.1.1 := by
  85     have projection := congrArg (fun w : AspisRR.Run => w.2.1) (run_projection H T)
  86     have unchanged : (eval J (VisitTrace.erase T)).2.1 = (eval J (VisitTrace.erase G)).2 := by
  87       simp only [T,VisitTrace.erase_experiment,AspisRR.experiment,eval_bind,eval]
  88     rw [← unchanged,replay]
  89     exact projection.symm
  90   have ok : (eval J (VisitTrace.erase T)).2.2 = true := by rw [replay]; exact accepted
  91   have actual : z.2.1.2 = true := by
  92     exact (congrArg (fun w : AspisRR.Run => w.2.2) (run_projection H T)).trans accepted
  93   refine ⟨actual,?_⟩
  94   simpa only [T,VisitTrace.erase_experiment,AspisRR.experiment,eval_bind,eval,out,
  95     terminal,J] using ok
  96
  97 /-- Every authenticated accepted opening is either in the historical union
  98 or charged by the revised event. No first-definer type is excluded. -/
  99 theorem information_or_missing2 (H : Bytes → State) (G : Trace SRun Outcome)
 100     (D : LiteralByteProtocol.Decoder) (p : Parsed) (q : Fin 22 → Fin 262144)
 101     (kind k : Nat) (v : Invocation SRun) (id : CommitmentId) (t : Tree)
 102     (j pos : Nat) (l : Leaf)
 103     (candidate : Round56.Candidate D (VisitTrace.run H (VisitTrace.experiment D AspisR33.dV_aspisR33 G)) p q kind k v)
 104     (built : Round56.Instance v id t (committedRoot p kind))
 105     (accepted : (eval H (VisitTrace.erase (VisitTrace.experiment D AspisR33.dV_aspisR33 G))).2.2 = true)
 106     (bound : pos < 22)
 107     (read : Round56.LeafRead (VisitTrace.run H (VisitTrace.experiment D AspisR33.dV_aspisR33 G)) v j t l)
 108     (hi : l.instanceId = id) (hr : l.root = committedRoot p kind)
 109     (addr : l.address = leaf p kind pos) :
 110     let T := VisitTrace.experiment D AspisR33.dV_aspisR33 G
 111     (∃ root, l.label ∈ labels (scan H T) (scan H T).length id root) ∨
 112       MissingLabelSHA2 D (VisitTrace.run H T) := by
 113   intro T
 114   let z := VisitTrace.run H T
 115   by_cases known : KnownLabel z.2.2.2 id l.label
 116   · left; exact (known_label_exact H T id l.label).mp known
 117   right; right
 118   refine ⟨p,q,kind,k,v,id,t,candidate,built,?_⟩
 119   obtain ⟨actual,ok⟩ := terminal_accept H G D accepted
 120   refine ⟨actual,ok,pos,j,l,bound,read,hi,hr,addr,?_,?_⟩
 121   · obtain ⟨p',q',parsed,paths⟩ := Round51.accepted_paths D (.done z.2.1.1) (Round56.oracle z) ok
 122     have same : p' = p := Option.some.inj (parsed.symm.trans candidate.1)
 123     subst p'
 124     obtain ⟨path,_,reads⟩ := paths kind candidate.2.2.1 pos bound
 125     have mem := reads (leaf p kind pos) (by simp [BinMerkle32Leaf.fullTrace])
 126     have logged := List.mem_of_getElem? read.choose_spec.choose_spec.choose_spec.choose_spec.2.2
 127     have consistent : ∀ av ∈ z.1, av.2 = H av.1 := by
 128       rw [congrArg Prod.fst (run_projection H T)]
 129       exact FS.eval_consistent H _
 130     have answer : Round56.oracle z l.address = l.label :=
 131       (OracleProgramReplay.oracleOf_eq H z.1 consistent l.address
 132         (List.mem_map.mpr ⟨(l.address,l.label),logged,rfl⟩)).trans (consistent _ logged).symm
 133     rw [addr] at answer
 134     simpa only [terminal,answer] using mem
 135   · simpa only [hi] using known
 136
 137 /-- In particular the exact Round62 third arm is included; the denied literal
 138 label window is not used or silently inferred. -/
 139 theorem residual_included (H : Bytes → State) (G : Trace SRun Outcome)
 140     (D : LiteralByteProtocol.Decoder) (p : Parsed) (q : Fin 22 → Fin 262144)
 141     (kind k : Nat) (v : Invocation SRun) (id : CommitmentId) (t : Tree)
 142     (j pos : Nat) (l : Leaf)
 143     (candidate : Round56.Candidate D (VisitTrace.run H (VisitTrace.experiment D AspisR33.dV_aspisR33 G)) p q kind k v)
 144     (built : Round56.Instance v id t (committedRoot p kind))
 145     (accepted : (eval H (VisitTrace.erase (VisitTrace.experiment D AspisR33.dV_aspisR33 G))).2.2 = true)
 146     (bound : pos < 22)
 147     (read : Round56.LeafRead (VisitTrace.run H (VisitTrace.experiment D AspisR33.dV_aspisR33 G)) v j t l)
 148     (hi : l.instanceId = id) (hr : l.root = committedRoot p kind)
 149     (addr : l.address = leaf p kind pos)
 150     (residual : (∀ root, l.label ∉ labels
 151       (scan H (VisitTrace.experiment D AspisR33.dV_aspisR33 G))
 152       (scan H (VisitTrace.experiment D AspisR33.dV_aspisR33 G)).length id root) ∧
 153       ¬ Round56.SuppliedLabel (VisitTrace.run H (VisitTrace.experiment D AspisR33.dV_aspisR33 G)).2.1.1.forgery.stored l.label) :
 154     MissingLabelSHA2 D (VisitTrace.run H (VisitTrace.experiment D AspisR33.dV_aspisR33 G)) := by
 155   rcases information_or_missing2 H G D p q kind k v id t j pos l candidate built accepted bound read hi hr addr with known | missing
 156   · obtain ⟨root,mem⟩ := known
 157     exact False.elim (residual.1 root mem)
 158   · exact missing
 159
 160 /-- Obligation 4 CLOSED at the conditional operational model level: the same
 161 accepted witness, every opening and every first-definer case. Coverage and mass
 162 are not claimed. ReuseAt/OutsideAt transports remain explicitly attached. -/
 163 theorem accepted_first_definer_cases (H : Bytes → State) (x0 : Public) (iv : State) (n c Q : Nat)
 164     (sample : Nat → Fin n → Program Bytes State Public)
 165     (runs : Public → History → Law SRun)
 166     (code : Fin n → Public → History → Program Bytes State (JointCall SRun))
 167     (honest : Round54.HonestCodeWellFormed2 code)
 168     (provider : ChronologicalProviderFixed n c code)
 169     (law : ConditionalTableLawFixed (Round47.simulator runs) n code)
 170     (nc pc : Nat → Fin n) (adv : Adversary) (D : LiteralByteProtocol.Decoder)
 171     (coins : HonestIdeal.Coins) :
 172     let G := VisitTrace.game sample code nc pc adv 0 [] [] 0 ⟨emptyTable,[],[]⟩
 173     let T := VisitTrace.experiment D AspisR33.dV_aspisR33 G
 174     let z := VisitTrace.run H T
 175     (∀ H', firstReads emptyTable (eval H' (VisitTrace.erase T)).1 ≤ Q) →
 176     RootSplit.ReusedAccept (Round47.own T) (eval H (VisitTrace.erase T)) coins →
 177     ∃ (p : Parsed) (q : Fin 22 → Fin 262144) (kind k : Nat) (v : Invocation SRun),
 178       Round56.Candidate D z p q kind k v ∧
 179       (Round56.Collision iv Q z ∨
 180         ∃ (id : CommitmentId) (t : Tree) (done rootEvent : Nat) (b : TreeBuild 18),
 181           v.call.privateRun.eventAt done = some (.treeBuilt id t 18 rootEvent (committedRoot p kind)) ∧
 182           b.event = rootEvent ∧ b.root = committedRoot p kind ∧
 183           b.valid v.publicInput v.history v.call.privateRun id t (committedRoot p kind) 0 ∧
 184           (∀ pos, pos < 22 → ∃ j l, l.instanceId = id ∧ l.root = committedRoot p kind ∧
 185             l.address = leaf p kind pos ∧ (j,l) ∈ b.leaves ∧
 186             Round56.LeafRead z v j t l ∧
 187             ClassifiedLeaf x0 (scan H T) z v id t (leaf p kind pos) ∧
 188             (Round56.ReuseAt z id (leaf p kind pos) ∨
 189               Round56.OutsideAt z v id t (leaf p kind pos) ∨
 190               (∃ root, l.label ∈ labels (scan H T) (scan H T).length id root) ∨
 191               MissingLabelSHA2 D z)) ∧
 192           (∀ pos, pos < 22 → Round56.ReuseAt z id (leaf p kind pos) → Round56.Reuse D z) ∧
 193           (∀ pos, pos < 22 → Round56.OutsideAt z v id t (leaf p kind pos) → Round56.Outside D z)) := by
 194   intro G T z budget accepted
 195   obtain ⟨p,q,kind,k,v,candidate,result⟩ :=
 196     accepted_witness_composition H x0 iv n c Q sample runs code honest provider law
 197       nc pc adv D coins budget accepted
 198   refine ⟨p,q,kind,k,v,candidate,?_⟩
 199   rcases result with collision | ⟨id,t,done,rootEvent,b,marker,eventEq,rootEq,valid,leaves,reuse,outside⟩
 200   · exact Or.inl collision
 201   right
 202   refine ⟨id,t,done,rootEvent,b,marker,eventEq,rootEq,valid,?_,reuse,outside⟩
 203   intro pos bound
 204   obtain ⟨j,l,hi,hr,addr,mem,read,classified⟩ := leaves pos bound
 205   refine ⟨j,l,hi,hr,addr,mem,read,classified,?_⟩
 206   exact Or.inr (Or.inr (information_or_missing2 H G D p q kind k v id t j pos l
 207     candidate ⟨done,18,rootEvent,marker⟩ accepted.1 bound read hi hr addr))
 208
 209 #print axioms widens
 210 #print axioms preimage_satisfier
 211 #print axioms preimage_violator
 212 #print axioms terminal_accept
 213 #print axioms information_or_missing2
 214 #print axioms residual_included
 215 #print axioms accepted_first_definer_cases
 216 end AspisRR.Round64
 217 end
```
