import AspisRR67DuplicateHonestLeaf

/-! Round 68: the authorized syntactic honest-code clause. Source attachment
is owed by structured-stream conformance at client aee17fea8c4. The diagnostic
below audits the remaining observer interface; it is not an accepted forgery. -/
set_option autoImplicit false
noncomputable section
namespace AspisRR.Round68
open FS FS2 AspisV8PairedCommitment AspisR1
open AspisV8R19.DuplexFrames AspisV8R19.SourceDuplexStep
open AspisV8R19.MemoizedProgramLaw AspisV8R19.OracleProgramOps
open AspisV8R19.OracleResampling AspisV8R19.UniformStateFirstHit
open AspisRR.Repaired AspisRR.Operational
open PVSim.Round23 PVSim.Round23.Provenance
open AspisRR.VisitTrace Round50
attribute [local instance] Classical.propDecidable

/-- A syntactic condition, with no visibility/coverage conclusion inside it.
Only commit erasure can save; ordinary saves are forbidden. -/
def RunSavesStructured (r : SRun) : Prop :=
  ∀ l, .ordinary (.save l) ∉ r.events

def SavesStructured {Seed : Type}
    (code : Seed → Public → History → Program Bytes State (JointCall SRun)) : Prop :=
  ∀ seed x h H,
    RunSavesStructured (eval (complete h.table H) (code seed x h)).2.privateRun

def HonestCodeWellFormed3 {Seed : Type}
    (code : Seed → Public → History → Program Bytes State (JointCall SRun)) : Prop :=
  Round54.HonestCodeWellFormed2 code ∧ SavesStructured code

/-- Every erased save really comes from a commit of the EXACT leaf. -/
theorem erased_save (r : SRun) (good : RunSavesStructured r) (l : Leaf)
    (saved : .save l ∈ r.erase.events) : ∃ t, Round49.Saved r t l := by
  obtain ⟨e,mem,hit⟩ := List.mem_flatMap.mp saved
  cases e with
  | ordinary e =>
    have eq : e = .save l := by simpa [SEvent.erase,eq_comm] using hit
    subst e
    exact False.elim (good l mem)
  | commit t q v p c o =>
    have eq : l = q := by simpa [SEvent.erase,eq_comm] using hit
    subst q
    exact ⟨t,v,p,c,o,mem⟩
  | buildNode id t level index le re a b v p c o => simp [SEvent.erase] at hit
  | treeBuilt id t n j root => simp [SEvent.erase] at hit

theorem honest_satisfier : HonestCodeWellFormed3 Round49.emptyCode := by
  refine ⟨Round54.honest_satisfier,?_⟩
  intro seed x h H l
  simp [Round49.emptyCode,eval,Round47.replay]

/-- The round-67 diagnostic is excluded by the new clause. -/
theorem observer_violator (x : Public) (l : Leaf) : ¬ SavesStructured (Round67.observerCode l) := by
  intro good
  have bad := good () x Provenance.empty.history (fun _ => l.label) l
  exact bad (by simp [Round67.observerCode,eval,Round47.replay,Round67.observerRun])

/-- The fixed saved observer forgets address. This is an exact definitional
fact, not an assumed equality of leaf records. -/
theorem saved_forgets_address (l : Leaf) (payload : Bytes) :
    ({ l with payload := payload } : Leaf).saved = l.saved := rfl

/-- A completed genuine save, then two openings at the same different address.
The first opening supplies w; the second annotates the owner's label. -/
def diagnosticRun (l : Leaf) (payload : Bytes) (w : State) : SRun :=
  ⟨[],[.commit .C1 l l.label false false (l.label,[]),
    .treeBuilt l.instanceId .C1 0 0 l.root,
    .ordinary (.opening { l with payload := payload, label := w }),
    .ordinary (.opening { l with payload := payload })],none⟩

def diagnostic (x : Public) (l : Leaf) (payload : Bytes) (w : State) : Invocation SRun :=
  ⟨x,Provenance.empty.history,
    Round47.replay x Provenance.empty.history (diagnosticRun l payload w),[]⟩

theorem diagnostic_structured (l : Leaf) (payload : Bytes) (w : State) :
    RunSavesStructured (diagnosticRun l payload w) := by
  intro q
  simp [diagnosticRun]

/-- The requested local visible-to-owner association still fails after the
ordinary-save repair. This retains the precise Visible and Available bodies.
The complete replay log is specified in diagnostic_log below. -/
theorem diagnostic_not_available (o : Outcome) (x : Public) (l : Leaf)
    (payload : Bytes) (w : State)
    (different : ({ l with payload := payload } : Leaf).address ≠ l.address) :
    let v := diagnostic x l payload w
    let z := Round56.testObservation o v.call.log
      (List.replicate v.call.log.length .simulator) [v]
    RunSavesStructured v.call.privateRun ∧
    Round67.HonestSave z.2.2.2 .C1 l ∧
    Round56.Visible v { l with payload := payload } ∧
    ¬ Round67.DuplicateHonestLeaf z ∧
    ¬ Round56.Available z.2.2.2 1 l.instanceId l.root l.position l.address l.label := by
  intro v z
  have structured := diagnostic_structured l payload w
  have save : Round67.HonestSave z.2.2.2 .C1 l := by
    exact ⟨v,by simp [z,Round56.testObservation],l.label,false,false,(l.label,[]),by
      simp [v,diagnostic,Round47.replay,diagnosticRun]⟩
  have visible : Round56.Visible v { l with payload := payload } := by
    simp [v,diagnostic,diagnosticRun,Round56.Visible,Round47.opened,Round47.trace,
      Round47.eraseCall,Round47.replay,SRun.erase,SEvent.erase,
      PVSim.Round23.openedObserver,PVSim.Round23.trace,opened,execute,
      PVSim.Round23.step,readOne,Provenance.empty,Repaired.completeEntry,Leaf.saved,eventReads,frameAddress,Leaf.address,
      show Fixed.saltedLeafAddress l.tag payload l.salt ≠ Fixed.saltedLeafAddress l.tag l.payload l.salt from different]
  refine ⟨structured,save,visible,?_,?_⟩
  · have uniqueSave (t : Tree) (q : Leaf)
        (saved : Round67.HonestSave z.2.2.2 t q) : t = .C1 ∧ q = l := by
      obtain ⟨a,mem,saved⟩ := saved
      have eq : a = v := by simpa [z,Round56.testObservation] using mem
      subst a
      simpa [Round49.Saved,v,diagnostic,Round47.replay,diagnosticRun] using saved
    rintro ⟨t,u,a,b,ha,hb,ne,_⟩
    obtain ⟨rfl,rfl⟩ := uniqueSave t a ha
    obtain ⟨rfl,rfl⟩ := uniqueSave u b hb
    exact ne rfl
  · rintro ⟨k,a,q,bound,hit,vis,_,_,_,addr,_⟩
    have zero : k = 0 := by omega
    subst k
    have eq : a = v := by simpa [z,Round56.testObservation] using hit.symm
    subst a
    have opening := vis.1
    have eq : q = { l with payload := payload, label := w } ∨
        q = { l with payload := payload } := by
      simpa [v,diagnostic,Round47.replay,diagnosticRun,SRun.erase,SEvent.erase,eq_comm] using opening
    rcases eq with rfl | rfl
    · exact different addr
    · exact different addr

/-- Exact replay log: the conflicting second opening reads the cached w.
It does not read its annotated l.label. -/
theorem diagnostic_log (x : Public) (l : Leaf) (payload : Bytes) (w : State)
    (different : ({ l with payload := payload } : Leaf).address ≠ l.address) :
    (diagnostic x l payload w).call.log =
      [(l.address,l.label),(({ l with payload := payload } : Leaf).address,w),
        (({ l with payload := payload } : Leaf).address,w)] := by
  simp [diagnostic,diagnosticRun,Round47.replay,PVSim.Round23.replay,execute,
    SRun.erase,SEvent.erase,PVSim.Round23.step,eventReads,readOne,Provenance.empty,
    Repaired.completeEntry,frameAddress,Leaf.address,
    show Fixed.saltedLeafAddress l.tag payload l.salt ≠
      Fixed.saltedLeafAddress l.tag l.payload l.salt from different]

/-- The diagnostic contains a complete depth-zero tree. These are the
per-call bodies of the retained honest predicate and RootsBuilt at empty
history; this theorem does not instantiate the accepted experiment. -/
theorem diagnostic_wellformed (x : Public) (l : Leaf) (payload : Bytes) (w : State)
    (root : l.label = l.root) (pos : l.position = 0) :
    let r := diagnosticRun l payload w
    Round49.WellFormedCommit x Provenance.empty.history r ∧
    WellFormedTree x Provenance.empty.history r ∧
    ∀ v ∈ (Round47.drawn x Provenance.empty.history
      (Round47.replay x Provenance.empty.history r)).roots, Round54.BuiltRoot r v := by
  intro r
  have lookup (j : Nat) (t : Tree) (q : Leaf) :
      (∃ v p c o, r.eventAt j = some (.commit t q v p c o)) ↔
        j = 0 ∧ t = .C1 ∧ q = l := by
    cases j with
    | zero => simp [r,SRun.eventAt,diagnosticRun,eq_comm]
    | succ j => cases j with
      | zero => simp [r,SRun.eventAt,diagnosticRun]
      | succ j => cases j with
        | zero => simp [r,SRun.eventAt,diagnosticRun]
        | succ j => cases j <;> simp [r,SRun.eventAt,diagnosticRun]
  have valid : (TreeBuild.leaf 0 l).valid x Provenance.empty.history r
      l.instanceId .C1 l.root 0 :=
    ⟨rfl,rfl,pos,l.label,false,false,(l.label,[]),rfl,rfl⟩
  refine ⟨?_,⟨?_,?_,?_⟩,?_⟩
  · intro before after t q v p c o split
    have atEvent : r.eventAt before.length = some (.commit t q v p c o) := by
      simp [SRun.eventAt,split]
    obtain ⟨zero,_,_⟩ := (lookup before.length t q).mp ⟨v,p,c,o,atEvent⟩
    have beforeEq : before = [] := by simpa using zero
    subst before
    have same : t = .C1 ∧ q = l ∧ v = l.label := by
      have head := congrArg List.head? split
      have eq : t = .C1 ∧ q = l ∧ v = l.label ∧ p = false ∧ c = false ∧ o = (l.label,[]) := by
        simpa [r,diagnosticRun] using head.symm
      exact ⟨eq.1,eq.2.1,eq.2.2.1⟩
    obtain ⟨rfl,rfl,rfl⟩ := same
    rfl
  · intro t q saved
    obtain ⟨v,p,c,o,mem⟩ := saved
    obtain ⟨j,hit⟩ := List.mem_iff_getElem?.mp mem
    obtain ⟨_,ht,hq⟩ := (lookup j t q).mp ⟨v,p,c,o,hit⟩
    subst t; subst q
    refine ⟨0,.leaf 0 l,1,root,valid,by change 0 < 1; omega,rfl,?_⟩
    intro j q
    constructor
    · rintro ⟨v,p,c,o,hit,_⟩
      obtain ⟨hj,_,hq⟩ := (lookup j .C1 q).mp ⟨v,p,c,o,hit⟩
      subst j; subst q
      simp [TreeBuild.leaves]
    · intro mem
      have eq : j = 0 ∧ q = l := by simpa [TreeBuild.leaves] using mem
      obtain ⟨hj,hq⟩ := eq
      subst j; subst q
      exact ⟨l.label,false,false,(l.label,[]),rfl,rfl⟩
  · intro j id t level index le re a b v p c o hit
    cases j with
    | zero => simp [r,SRun.eventAt,diagnosticRun] at hit
    | succ j => cases j with
      | zero => simp [r,SRun.eventAt,diagnosticRun] at hit
      | succ j => cases j with
        | zero => simp [r,SRun.eventAt,diagnosticRun] at hit
        | succ j => cases j <;> simp [r,SRun.eventAt,diagnosticRun] at hit
  · intro done id t n event value hit
    cases done with
    | zero => simp [r,SRun.eventAt,diagnosticRun] at hit
    | succ done => cases done with
      | zero =>
        have eq : l.instanceId = id ∧ .C1 = t ∧ 0 = n ∧ 0 = event ∧ l.root = value := by
          simpa [r,SRun.eventAt,diagnosticRun] using hit
        obtain ⟨rfl,rfl,rfl,rfl,rfl⟩ := eq
        exact ⟨.leaf 0 l,rfl,root,valid,by omega⟩
      | succ done => cases done with
        | zero => simp [r,SRun.eventAt,diagnosticRun] at hit
        | succ done => cases done <;> simp [r,SRun.eventAt,diagnosticRun] at hit
  · intro v mem
    have same : v = l.label := by
      simpa [Round47.drawn,Round47.eraseCall,Round47.replay,PVSim.Round23.replay,
        PVSim.Round23.drawn,drawData,receivedRoots,r,diagnosticRun,SRun.erase,
        SEvent.erase,PVSim.Round23.step,eventReads,readOne,Provenance.empty] using mem
    subst v
    exact ⟨1,l.instanceId,.C1,0,0,by simpa [root] using
      (show r.eventAt 1 = some (.treeBuilt l.instanceId .C1 0 0 l.root) from rfl)⟩

/-- Cleanliness for the exact full log, including the repeated cached read.
The finite avoidance premises are discharged by safe_second below. -/
theorem clean_log (iv a b : State) (first second : Bytes)
    (different : second ≠ first) (ha : a ≠ iv) (hb : b ≠ iv) (ne : b ≠ a)
    (pa : ∀ j : Fin 5, BinRawByteCollisionTargets.pred j first ≠ some a)
    (pb : ∀ j : Fin 5, BinRawByteCollisionTargets.pred j first ≠ some b)
    (pc : ∀ j : Fin 5, BinRawByteCollisionTargets.pred j second ≠ some b) :
    ¬ FS.hitsBad (AllAddressCollision.bad iv BinRawByteCollisionTargets.pred 2)
      FS.emptyTable [(first,a),(second,b),(second,b)] := by
  simp only [FS.hitsBad,FS.emptyTable,put,different,ite_false,ite_true,
    Option.some_ne_none,true_and,false_and,or_false]
  rintro (bad | bad)
  · obtain ⟨_,eq | old | parsed⟩ := bad
    · exact ha eq
    · obtain ⟨_,hit⟩ := old; cases hit
    · obtain ⟨j,address,eq | impossible,hit⟩ := parsed
      · subst address; exact pa j hit
      · exact impossible rfl
  · obtain ⟨_,eq | old | parsed⟩ := bad
    · exact hb eq
    · obtain ⟨address,hit⟩ := old
      unfold put at hit
      split_ifs at hit with eq
      · exact ne (Option.some.inj hit).symm
      · cases hit
    · obtain ⟨j,address,eq | prior,hit⟩ := parsed
      · subst address; exact pc j hit
      · by_cases eq : address = first
        · subst address; exact pb j hit
        · simp [put,FS.emptyTable,eq] at prior

/-- Finite avoidance for the second address. This is no entropy claim. -/
theorem safe_second (iv a : State) (first second : Bytes) :
    ∃ b : State, b ≠ iv ∧ b ≠ a ∧
      (∀ j : Fin 5, BinRawByteCollisionTargets.pred j first ≠ some b) ∧
      (∀ j : Fin 5, BinRawByteCollisionTargets.pred j second ≠ some b) := by
  let f : Finset State := Finset.univ.image fun j : Fin 5 =>
    (BinRawByteCollisionTargets.pred j first).getD iv
  let g : Finset State := Finset.univ.image fun j : Fin 5 =>
    (BinRawByteCollisionTargets.pred j second).getD iv
  let s := insert iv (insert a (f ∪ g))
  have hf : f.card ≤ 5 := by
    exact (Finset.card_image_le).trans (by simp)
  have hg : g.card ≤ 5 := by
    exact (Finset.card_image_le).trans (by simp)
  have small : s.card ≤ 12 := by
    have hu := Finset.card_union_le f g
    have h1 := Finset.card_insert_le a (f ∪ g)
    have h2 := Finset.card_insert_le iv (insert a (f ∪ g))
    dsimp [s]; omega
  have missing : ∃ b : State, b ∉ s := by
    by_contra! allPresent
    have sub : (Finset.univ : Finset State) ⊆ s := fun b _ => allPresent b
    have bound := Finset.card_le_card sub
    rw [Finset.card_univ,state_card] at bound
    have large : 12 < 256^32 := by norm_num
    omega
  obtain ⟨b,hb⟩ := missing
  have absent : b ≠ iv ∧ b ≠ a ∧ b ∉ f ∧ b ∉ g := by
    simpa [s,Finset.mem_union,not_or] using hb
  refine ⟨b,absent.1,absent.2.1,?_,?_⟩
  · intro j eq
    exact absent.2.2.1 (Finset.mem_image.mpr ⟨j,Finset.mem_univ _,by simp [eq]⟩)
  · intro j eq
    exact absent.2.2.2 (Finset.mem_image.mpr ⟨j,Finset.mem_univ _,by simp [eq]⟩)

/-- Concrete local obstruction with no collision-freedom assumption. Both
outputs are chosen outside the finite bad targets. All saves are structured,
all three retained per-call wellformedness clauses hold, and the label is
visible in the same instance, but the exact Available goal is false.
This is not a full accepted reused-root execution or an obligation-5 refutation. -/
theorem structured_counterexample (o : Outcome) (x : Public) (iv : State) (base : Leaf) :
    ∃ (l : Leaf) (payload : Bytes) (w : State),
      let v := diagnostic x l payload w
      let z := Round56.testObservation o v.call.log
        (List.replicate v.call.log.length .simulator) [v]
      Round49.WellFormedCommit x Provenance.empty.history v.call.privateRun ∧
      WellFormedTree x Provenance.empty.history v.call.privateRun ∧
      (∀ value ∈ (Round47.drawn x Provenance.empty.history v.call).roots,
        Round54.BuiltRoot v.call.privateRun value) ∧
      RunSavesStructured v.call.privateRun ∧
      Round56.LeafRead z v 0 .C1 l ∧
      Round59.KnownLabel z.2.2.2 l.instanceId l.label ∧
      ¬ Round67.DuplicateHonestLeaf z ∧ ¬ Round56.Collision iv 2 z ∧
      ¬ Round56.Available z.2.2.2 1 l.instanceId l.root l.position l.address l.label := by
  let payload := base.payload ++ [0]
  have diff : ({ base with payload := payload } : Leaf).address ≠ base.address := by
    intro eq
    have len := congrArg List.length eq
    simp [Leaf.address,Fixed.saltedLeafAddress,BinMerkle32Leaf.leafInput,payload] at len
  obtain ⟨a,ha,pa⟩ := Round52.safe_answer iv base.address
  obtain ⟨b,hb,ne,pb,pc⟩ := safe_second iv a base.address
    ({ base with payload := payload } : Leaf).address
  let l := { base with label := a, root := a, position := 0 }
  let v := diagnostic x l payload b
  let z := Round56.testObservation o v.call.log
    (List.replicate v.call.log.length .simulator) [v]
  have different : ({ l with payload := payload } : Leaf).address ≠ l.address := diff
  obtain ⟨structured,save,visible,noDup,noAvailable⟩ :=
    diagnostic_not_available o x l payload b different
  obtain ⟨wf,tree,roots⟩ := diagnostic_wellformed x l payload b rfl rfl
  have log := diagnostic_log x l payload b different
  refine ⟨l,payload,b,wf,tree,roots,structured,?_,?_,noDup,?_,noAvailable⟩
  · refine ⟨l.label,false,false,(l.label,[]),rfl,rfl,?_⟩
    change v.call.log[0]? = some (l.address,l.label)
    rw [log]; rfl
  · exact ⟨0,v,{ l with payload := payload },by simp [z,Round56.testObservation],
      by simp [v,z,Round56.testObservation],visible,rfl,rfl⟩
  · change ¬ FS.hitsBad (AllAddressCollision.bad iv BinRawByteCollisionTargets.pred 2)
      FS.emptyTable v.call.log
    rw [log]
    exact clean_log iv a b l.address ({ l with payload := payload } : Leaf).address
      different ha hb ne pa pb pc

#print axioms structured_counterexample
#print axioms diagnostic_wellformed
#print axioms clean_log
#print axioms safe_second
#print axioms erased_save
#print axioms honest_satisfier
#print axioms observer_violator
#print axioms saved_forgets_address
#print axioms diagnostic_structured
#print axioms diagnostic_not_available
#print axioms diagnostic_log
end AspisRR.Round68
end
