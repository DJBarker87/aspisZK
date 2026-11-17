# Round 68 complete source statements

All theorems are model statements. None is a source refinement or accepted-game coverage theorem.

Hypotheses: erased_save takes the syntactic RunSavesStructured and actual erased-save membership. honest_satisfier, observer_violator, saved_forgets_address, diagnostic_structured, safe_second and structured_counterexample have no Prop hypotheses. diagnostic_not_available and diagnostic_log take different-address; diagnostic_wellformed takes label=root and position=0. clean_log takes different addresses, finite output/pred avoidance, all discharged by structured_counterexample. Data arguments and full statements follow. No law, association, coverage, opening-consistency or entropy hypothesis is introduced.

The newly authorized SavesStructured premise is purely syntactic; HonestCodeWellFormed3 is exactly HonestCodeWellFormed2 ∧ SavesStructured. Its source attachment is pending in structured-stream conformance. The satisfier is emptyCode and the violator is the round-67 observerCode. The concrete diagnostic is only per-call at empty history, with a complete depth-zero tree; it does not instantiate HonestCodeWellFormed3 on a full code family, provider/joint laws, accepted parse/challenges or an 18-level alignment. It does not refute the full-context obligation 5.

## AspisRR68SavesStructured.lean (complete source with line numbers)

```lean
   1 import AspisRR67DuplicateHonestLeaf
   2
   3 /-! Round 68: the authorized syntactic honest-code clause. Source attachment
   4 is owed by structured-stream conformance at client aee17fea8c4. The diagnostic
   5 below audits the remaining observer interface; it is not an accepted forgery. -/
   6 set_option autoImplicit false
   7 noncomputable section
   8 namespace AspisRR.Round68
   9 open FS FS2 AspisV8PairedCommitment AspisR1
  10 open AspisV8R19.DuplexFrames AspisV8R19.SourceDuplexStep
  11 open AspisV8R19.MemoizedProgramLaw AspisV8R19.OracleProgramOps
  12 open AspisV8R19.OracleResampling AspisV8R19.UniformStateFirstHit
  13 open AspisRR.Repaired AspisRR.Operational
  14 open PVSim.Round23 PVSim.Round23.Provenance
  15 open AspisRR.VisitTrace Round50
  16 attribute [local instance] Classical.propDecidable
  17
  18 /-- A syntactic condition, with no visibility/coverage conclusion inside it.
  19 Only commit erasure can save; ordinary saves are forbidden. -/
  20 def RunSavesStructured (r : SRun) : Prop :=
  21   ∀ l, .ordinary (.save l) ∉ r.events
  22
  23 def SavesStructured {Seed : Type}
  24     (code : Seed → Public → History → Program Bytes State (JointCall SRun)) : Prop :=
  25   ∀ seed x h H,
  26     RunSavesStructured (eval (complete h.table H) (code seed x h)).2.privateRun
  27
  28 def HonestCodeWellFormed3 {Seed : Type}
  29     (code : Seed → Public → History → Program Bytes State (JointCall SRun)) : Prop :=
  30   Round54.HonestCodeWellFormed2 code ∧ SavesStructured code
  31
  32 /-- Every erased save really comes from a commit of the EXACT leaf. -/
  33 theorem erased_save (r : SRun) (good : RunSavesStructured r) (l : Leaf)
  34     (saved : .save l ∈ r.erase.events) : ∃ t, Round49.Saved r t l := by
  35   obtain ⟨e,mem,hit⟩ := List.mem_flatMap.mp saved
  36   cases e with
  37   | ordinary e =>
  38     have eq : e = .save l := by simpa [SEvent.erase,eq_comm] using hit
  39     subst e
  40     exact False.elim (good l mem)
  41   | commit t q v p c o =>
  42     have eq : l = q := by simpa [SEvent.erase,eq_comm] using hit
  43     subst q
  44     exact ⟨t,v,p,c,o,mem⟩
  45   | buildNode id t level index le re a b v p c o => simp [SEvent.erase] at hit
  46   | treeBuilt id t n j root => simp [SEvent.erase] at hit
  47
  48 theorem honest_satisfier : HonestCodeWellFormed3 Round49.emptyCode := by
  49   refine ⟨Round54.honest_satisfier,?_⟩
  50   intro seed x h H l
  51   simp [Round49.emptyCode,eval,Round47.replay]
  52
  53 /-- The round-67 diagnostic is excluded by the new clause. -/
  54 theorem observer_violator (x : Public) (l : Leaf) : ¬ SavesStructured (Round67.observerCode l) := by
  55   intro good
  56   have bad := good () x Provenance.empty.history (fun _ => l.label) l
  57   exact bad (by simp [Round67.observerCode,eval,Round47.replay,Round67.observerRun])
  58
  59 /-- The fixed saved observer forgets address. This is an exact definitional
  60 fact, not an assumed equality of leaf records. -/
  61 theorem saved_forgets_address (l : Leaf) (payload : Bytes) :
  62     ({ l with payload := payload } : Leaf).saved = l.saved := rfl
  63
  64 /-- A completed genuine save, then two openings at the same different address.
  65 The first opening supplies w; the second annotates the owner's label. -/
  66 def diagnosticRun (l : Leaf) (payload : Bytes) (w : State) : SRun :=
  67   ⟨[],[.commit .C1 l l.label false false (l.label,[]),
  68     .treeBuilt l.instanceId .C1 0 0 l.root,
  69     .ordinary (.opening { l with payload := payload, label := w }),
  70     .ordinary (.opening { l with payload := payload })],none⟩
  71
  72 def diagnostic (x : Public) (l : Leaf) (payload : Bytes) (w : State) : Invocation SRun :=
  73   ⟨x,Provenance.empty.history,
  74     Round47.replay x Provenance.empty.history (diagnosticRun l payload w),[]⟩
  75
  76 theorem diagnostic_structured (l : Leaf) (payload : Bytes) (w : State) :
  77     RunSavesStructured (diagnosticRun l payload w) := by
  78   intro q
  79   simp [diagnosticRun]
  80
  81 /-- The requested local visible-to-owner association still fails after the
  82 ordinary-save repair. This retains the precise Visible and Available bodies.
  83 The complete replay log is specified in diagnostic_log below. -/
  84 theorem diagnostic_not_available (o : Outcome) (x : Public) (l : Leaf)
  85     (payload : Bytes) (w : State)
  86     (different : ({ l with payload := payload } : Leaf).address ≠ l.address) :
  87     let v := diagnostic x l payload w
  88     let z := Round56.testObservation o v.call.log
  89       (List.replicate v.call.log.length .simulator) [v]
  90     RunSavesStructured v.call.privateRun ∧
  91     Round67.HonestSave z.2.2.2 .C1 l ∧
  92     Round56.Visible v { l with payload := payload } ∧
  93     ¬ Round67.DuplicateHonestLeaf z ∧
  94     ¬ Round56.Available z.2.2.2 1 l.instanceId l.root l.position l.address l.label := by
  95   intro v z
  96   have structured := diagnostic_structured l payload w
  97   have save : Round67.HonestSave z.2.2.2 .C1 l := by
  98     exact ⟨v,by simp [z,Round56.testObservation],l.label,false,false,(l.label,[]),by
  99       simp [v,diagnostic,Round47.replay,diagnosticRun]⟩
 100   have visible : Round56.Visible v { l with payload := payload } := by
 101     simp [v,diagnostic,diagnosticRun,Round56.Visible,Round47.opened,Round47.trace,
 102       Round47.eraseCall,Round47.replay,SRun.erase,SEvent.erase,
 103       PVSim.Round23.openedObserver,PVSim.Round23.trace,opened,execute,
 104       PVSim.Round23.step,readOne,Provenance.empty,Repaired.completeEntry,Leaf.saved,eventReads,frameAddress,Leaf.address,
 105       show Fixed.saltedLeafAddress l.tag payload l.salt ≠ Fixed.saltedLeafAddress l.tag l.payload l.salt from different]
 106   refine ⟨structured,save,visible,?_,?_⟩
 107   · have uniqueSave (t : Tree) (q : Leaf)
 108         (saved : Round67.HonestSave z.2.2.2 t q) : t = .C1 ∧ q = l := by
 109       obtain ⟨a,mem,saved⟩ := saved
 110       have eq : a = v := by simpa [z,Round56.testObservation] using mem
 111       subst a
 112       simpa [Round49.Saved,v,diagnostic,Round47.replay,diagnosticRun] using saved
 113     rintro ⟨t,u,a,b,ha,hb,ne,_⟩
 114     obtain ⟨rfl,rfl⟩ := uniqueSave t a ha
 115     obtain ⟨rfl,rfl⟩ := uniqueSave u b hb
 116     exact ne rfl
 117   · rintro ⟨k,a,q,bound,hit,vis,_,_,_,addr,_⟩
 118     have zero : k = 0 := by omega
 119     subst k
 120     have eq : a = v := by simpa [z,Round56.testObservation] using hit.symm
 121     subst a
 122     have opening := vis.1
 123     have eq : q = { l with payload := payload, label := w } ∨
 124         q = { l with payload := payload } := by
 125       simpa [v,diagnostic,Round47.replay,diagnosticRun,SRun.erase,SEvent.erase,eq_comm] using opening
 126     rcases eq with rfl | rfl
 127     · exact different addr
 128     · exact different addr
 129
 130 /-- Exact replay log: the conflicting second opening reads the cached w.
 131 It does not read its annotated l.label. -/
 132 theorem diagnostic_log (x : Public) (l : Leaf) (payload : Bytes) (w : State)
 133     (different : ({ l with payload := payload } : Leaf).address ≠ l.address) :
 134     (diagnostic x l payload w).call.log =
 135       [(l.address,l.label),(({ l with payload := payload } : Leaf).address,w),
 136         (({ l with payload := payload } : Leaf).address,w)] := by
 137   simp [diagnostic,diagnosticRun,Round47.replay,PVSim.Round23.replay,execute,
 138     SRun.erase,SEvent.erase,PVSim.Round23.step,eventReads,readOne,Provenance.empty,
 139     Repaired.completeEntry,frameAddress,Leaf.address,
 140     show Fixed.saltedLeafAddress l.tag payload l.salt ≠
 141       Fixed.saltedLeafAddress l.tag l.payload l.salt from different]
 142
 143 /-- The diagnostic contains a complete depth-zero tree. These are the
 144 per-call bodies of the retained honest predicate and RootsBuilt at empty
 145 history; this theorem does not instantiate the accepted experiment. -/
 146 theorem diagnostic_wellformed (x : Public) (l : Leaf) (payload : Bytes) (w : State)
 147     (root : l.label = l.root) (pos : l.position = 0) :
 148     let r := diagnosticRun l payload w
 149     Round49.WellFormedCommit x Provenance.empty.history r ∧
 150     WellFormedTree x Provenance.empty.history r ∧
 151     ∀ v ∈ (Round47.drawn x Provenance.empty.history
 152       (Round47.replay x Provenance.empty.history r)).roots, Round54.BuiltRoot r v := by
 153   intro r
 154   have lookup (j : Nat) (t : Tree) (q : Leaf) :
 155       (∃ v p c o, r.eventAt j = some (.commit t q v p c o)) ↔
 156         j = 0 ∧ t = .C1 ∧ q = l := by
 157     cases j with
 158     | zero => simp [r,SRun.eventAt,diagnosticRun,eq_comm]
 159     | succ j => cases j with
 160       | zero => simp [r,SRun.eventAt,diagnosticRun]
 161       | succ j => cases j with
 162         | zero => simp [r,SRun.eventAt,diagnosticRun]
 163         | succ j => cases j <;> simp [r,SRun.eventAt,diagnosticRun]
 164   have valid : (TreeBuild.leaf 0 l).valid x Provenance.empty.history r
 165       l.instanceId .C1 l.root 0 :=
 166     ⟨rfl,rfl,pos,l.label,false,false,(l.label,[]),rfl,rfl⟩
 167   refine ⟨?_,⟨?_,?_,?_⟩,?_⟩
 168   · intro before after t q v p c o split
 169     have atEvent : r.eventAt before.length = some (.commit t q v p c o) := by
 170       simp [SRun.eventAt,split]
 171     obtain ⟨zero,_,_⟩ := (lookup before.length t q).mp ⟨v,p,c,o,atEvent⟩
 172     have beforeEq : before = [] := by simpa using zero
 173     subst before
 174     have same : t = .C1 ∧ q = l ∧ v = l.label := by
 175       have head := congrArg List.head? split
 176       have eq : t = .C1 ∧ q = l ∧ v = l.label ∧ p = false ∧ c = false ∧ o = (l.label,[]) := by
 177         simpa [r,diagnosticRun] using head.symm
 178       exact ⟨eq.1,eq.2.1,eq.2.2.1⟩
 179     obtain ⟨rfl,rfl,rfl⟩ := same
 180     rfl
 181   · intro t q saved
 182     obtain ⟨v,p,c,o,mem⟩ := saved
 183     obtain ⟨j,hit⟩ := List.mem_iff_getElem?.mp mem
 184     obtain ⟨_,ht,hq⟩ := (lookup j t q).mp ⟨v,p,c,o,hit⟩
 185     subst t; subst q
 186     refine ⟨0,.leaf 0 l,1,root,valid,by change 0 < 1; omega,rfl,?_⟩
 187     intro j q
 188     constructor
 189     · rintro ⟨v,p,c,o,hit,_⟩
 190       obtain ⟨hj,_,hq⟩ := (lookup j .C1 q).mp ⟨v,p,c,o,hit⟩
 191       subst j; subst q
 192       simp [TreeBuild.leaves]
 193     · intro mem
 194       have eq : j = 0 ∧ q = l := by simpa [TreeBuild.leaves] using mem
 195       obtain ⟨hj,hq⟩ := eq
 196       subst j; subst q
 197       exact ⟨l.label,false,false,(l.label,[]),rfl,rfl⟩
 198   · intro j id t level index le re a b v p c o hit
 199     cases j with
 200     | zero => simp [r,SRun.eventAt,diagnosticRun] at hit
 201     | succ j => cases j with
 202       | zero => simp [r,SRun.eventAt,diagnosticRun] at hit
 203       | succ j => cases j with
 204         | zero => simp [r,SRun.eventAt,diagnosticRun] at hit
 205         | succ j => cases j <;> simp [r,SRun.eventAt,diagnosticRun] at hit
 206   · intro done id t n event value hit
 207     cases done with
 208     | zero => simp [r,SRun.eventAt,diagnosticRun] at hit
 209     | succ done => cases done with
 210       | zero =>
 211         have eq : l.instanceId = id ∧ .C1 = t ∧ 0 = n ∧ 0 = event ∧ l.root = value := by
 212           simpa [r,SRun.eventAt,diagnosticRun] using hit
 213         obtain ⟨rfl,rfl,rfl,rfl,rfl⟩ := eq
 214         exact ⟨.leaf 0 l,rfl,root,valid,by omega⟩
 215       | succ done => cases done with
 216         | zero => simp [r,SRun.eventAt,diagnosticRun] at hit
 217         | succ done => cases done <;> simp [r,SRun.eventAt,diagnosticRun] at hit
 218   · intro v mem
 219     have same : v = l.label := by
 220       simpa [Round47.drawn,Round47.eraseCall,Round47.replay,PVSim.Round23.replay,
 221         PVSim.Round23.drawn,drawData,receivedRoots,r,diagnosticRun,SRun.erase,
 222         SEvent.erase,PVSim.Round23.step,eventReads,readOne,Provenance.empty] using mem
 223     subst v
 224     exact ⟨1,l.instanceId,.C1,0,0,by simpa [root] using
 225       (show r.eventAt 1 = some (.treeBuilt l.instanceId .C1 0 0 l.root) from rfl)⟩
 226
 227 /-- Cleanliness for the exact full log, including the repeated cached read.
 228 The finite avoidance premises are discharged by safe_second below. -/
 229 theorem clean_log (iv a b : State) (first second : Bytes)
 230     (different : second ≠ first) (ha : a ≠ iv) (hb : b ≠ iv) (ne : b ≠ a)
 231     (pa : ∀ j : Fin 5, BinRawByteCollisionTargets.pred j first ≠ some a)
 232     (pb : ∀ j : Fin 5, BinRawByteCollisionTargets.pred j first ≠ some b)
 233     (pc : ∀ j : Fin 5, BinRawByteCollisionTargets.pred j second ≠ some b) :
 234     ¬ FS.hitsBad (AllAddressCollision.bad iv BinRawByteCollisionTargets.pred 2)
 235       FS.emptyTable [(first,a),(second,b),(second,b)] := by
 236   simp only [FS.hitsBad,FS.emptyTable,put,different,ite_false,ite_true,
 237     Option.some_ne_none,true_and,false_and,or_false]
 238   rintro (bad | bad)
 239   · obtain ⟨_,eq | old | parsed⟩ := bad
 240     · exact ha eq
 241     · obtain ⟨_,hit⟩ := old; cases hit
 242     · obtain ⟨j,address,eq | impossible,hit⟩ := parsed
 243       · subst address; exact pa j hit
 244       · exact impossible rfl
 245   · obtain ⟨_,eq | old | parsed⟩ := bad
 246     · exact hb eq
 247     · obtain ⟨address,hit⟩ := old
 248       unfold put at hit
 249       split_ifs at hit with eq
 250       · exact ne (Option.some.inj hit).symm
 251       · cases hit
 252     · obtain ⟨j,address,eq | prior,hit⟩ := parsed
 253       · subst address; exact pc j hit
 254       · by_cases eq : address = first
 255         · subst address; exact pb j hit
 256         · simp [put,FS.emptyTable,eq] at prior
 257
 258 /-- Finite avoidance for the second address. This is no entropy claim. -/
 259 theorem safe_second (iv a : State) (first second : Bytes) :
 260     ∃ b : State, b ≠ iv ∧ b ≠ a ∧
 261       (∀ j : Fin 5, BinRawByteCollisionTargets.pred j first ≠ some b) ∧
 262       (∀ j : Fin 5, BinRawByteCollisionTargets.pred j second ≠ some b) := by
 263   let f : Finset State := Finset.univ.image fun j : Fin 5 =>
 264     (BinRawByteCollisionTargets.pred j first).getD iv
 265   let g : Finset State := Finset.univ.image fun j : Fin 5 =>
 266     (BinRawByteCollisionTargets.pred j second).getD iv
 267   let s := insert iv (insert a (f ∪ g))
 268   have hf : f.card ≤ 5 := by
 269     exact (Finset.card_image_le).trans (by simp)
 270   have hg : g.card ≤ 5 := by
 271     exact (Finset.card_image_le).trans (by simp)
 272   have small : s.card ≤ 12 := by
 273     have hu := Finset.card_union_le f g
 274     have h1 := Finset.card_insert_le a (f ∪ g)
 275     have h2 := Finset.card_insert_le iv (insert a (f ∪ g))
 276     dsimp [s]; omega
 277   have missing : ∃ b : State, b ∉ s := by
 278     by_contra! allPresent
 279     have sub : (Finset.univ : Finset State) ⊆ s := fun b _ => allPresent b
 280     have bound := Finset.card_le_card sub
 281     rw [Finset.card_univ,state_card] at bound
 282     have large : 12 < 256^32 := by norm_num
 283     omega
 284   obtain ⟨b,hb⟩ := missing
 285   have absent : b ≠ iv ∧ b ≠ a ∧ b ∉ f ∧ b ∉ g := by
 286     simpa [s,Finset.mem_union,not_or] using hb
 287   refine ⟨b,absent.1,absent.2.1,?_,?_⟩
 288   · intro j eq
 289     exact absent.2.2.1 (Finset.mem_image.mpr ⟨j,Finset.mem_univ _,by simp [eq]⟩)
 290   · intro j eq
 291     exact absent.2.2.2 (Finset.mem_image.mpr ⟨j,Finset.mem_univ _,by simp [eq]⟩)
 292
 293 /-- Concrete local obstruction with no collision-freedom assumption. Both
 294 outputs are chosen outside the finite bad targets. All saves are structured,
 295 all three retained per-call wellformedness clauses hold, and the label is
 296 visible in the same instance, but the exact Available goal is false.
 297 This is not a full accepted reused-root execution or an obligation-5 refutation. -/
 298 theorem structured_counterexample (o : Outcome) (x : Public) (iv : State) (base : Leaf) :
 299     ∃ (l : Leaf) (payload : Bytes) (w : State),
 300       let v := diagnostic x l payload w
 301       let z := Round56.testObservation o v.call.log
 302         (List.replicate v.call.log.length .simulator) [v]
 303       Round49.WellFormedCommit x Provenance.empty.history v.call.privateRun ∧
 304       WellFormedTree x Provenance.empty.history v.call.privateRun ∧
 305       (∀ value ∈ (Round47.drawn x Provenance.empty.history v.call).roots,
 306         Round54.BuiltRoot v.call.privateRun value) ∧
 307       RunSavesStructured v.call.privateRun ∧
 308       Round56.LeafRead z v 0 .C1 l ∧
 309       Round59.KnownLabel z.2.2.2 l.instanceId l.label ∧
 310       ¬ Round67.DuplicateHonestLeaf z ∧ ¬ Round56.Collision iv 2 z ∧
 311       ¬ Round56.Available z.2.2.2 1 l.instanceId l.root l.position l.address l.label := by
 312   let payload := base.payload ++ [0]
 313   have diff : ({ base with payload := payload } : Leaf).address ≠ base.address := by
 314     intro eq
 315     have len := congrArg List.length eq
 316     simp [Leaf.address,Fixed.saltedLeafAddress,BinMerkle32Leaf.leafInput,payload] at len
 317   obtain ⟨a,ha,pa⟩ := Round52.safe_answer iv base.address
 318   obtain ⟨b,hb,ne,pb,pc⟩ := safe_second iv a base.address
 319     ({ base with payload := payload } : Leaf).address
 320   let l := { base with label := a, root := a, position := 0 }
 321   let v := diagnostic x l payload b
 322   let z := Round56.testObservation o v.call.log
 323     (List.replicate v.call.log.length .simulator) [v]
 324   have different : ({ l with payload := payload } : Leaf).address ≠ l.address := diff
 325   obtain ⟨structured,save,visible,noDup,noAvailable⟩ :=
 326     diagnostic_not_available o x l payload b different
 327   obtain ⟨wf,tree,roots⟩ := diagnostic_wellformed x l payload b rfl rfl
 328   have log := diagnostic_log x l payload b different
 329   refine ⟨l,payload,b,wf,tree,roots,structured,?_,?_,noDup,?_,noAvailable⟩
 330   · refine ⟨l.label,false,false,(l.label,[]),rfl,rfl,?_⟩
 331     change v.call.log[0]? = some (l.address,l.label)
 332     rw [log]; rfl
 333   · exact ⟨0,v,{ l with payload := payload },by simp [z,Round56.testObservation],
 334       by simp [v,z,Round56.testObservation],visible,rfl,rfl⟩
 335   · change ¬ FS.hitsBad (AllAddressCollision.bad iv BinRawByteCollisionTargets.pred 2)
 336       FS.emptyTable v.call.log
 337     rw [log]
 338     exact clean_log iv a b l.address ({ l with payload := payload } : Leaf).address
 339       different ha hb ne pa pb pc
 340
 341 #print axioms structured_counterexample
 342 #print axioms diagnostic_wellformed
 343 #print axioms clean_log
 344 #print axioms safe_second
 345 #print axioms erased_save
 346 #print axioms honest_satisfier
 347 #print axioms observer_violator
 348 #print axioms saved_forgets_address
 349 #print axioms diagnostic_structured
 350 #print axioms diagnostic_not_available
 351 #print axioms diagnostic_log
 352 end AspisRR.Round68
 353 end
```
