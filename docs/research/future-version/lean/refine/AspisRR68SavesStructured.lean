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

#print axioms erased_save
#print axioms honest_satisfier
#print axioms observer_violator
#print axioms saved_forgets_address
#print axioms diagnostic_structured
#print axioms diagnostic_not_available
#print axioms diagnostic_log
end AspisRR.Round68
end
