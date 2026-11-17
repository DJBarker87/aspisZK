import AspisRR62RecoveryResidual

/-! Authorized event-definition revision (Round63 lead ruling). The original
label-window event is retained. The added branch charges proof-preimage queries
by the accepted terminal verifier; it has no probability bound here. -/
set_option autoImplicit false
noncomputable section
namespace AspisRR.Round64
open FS FS2 AspisV8PairedCommitment
open AspisV8R19.DuplexFrames AspisV8R19.SourceDuplexStep
open AspisV8R19.MemoizedProgramLaw AspisV8R19.OracleProgramOps
open AspisRR.Repaired AspisRR.Operational
open PVSim.Round23 PVSim.Round23.Provenance
open AspisRR.VisitTrace Round57 Round58 Round59 Round50 Round61
open AspisR1 BinMerkle32Path OraclePortStoredExperimentC4
open OraclePortCompactDraft OraclePortSelectedDraft OraclePortBatchDraft OraclePortAllSelectedRecoveryC6
attribute [local instance] Classical.propDecidable

/-- Only the terminal verifier, replayed with the observation's shared oracle.
The done prefix issues no query. This includes the verifier transcript reads. -/
def terminal (D : LiteralByteProtocol.Decoder) (z : Round56.Observation) :=
  eval (Round56.oracle z) (AspisRR.experiment D AspisR33.dV_aspisR33 (.done z.2.1.1))

/-- Core material test. The query list is execution DATA, not a contract.
KnownLabel is exactly Round58's full-cut, all-roots same-instance union. -/
def UnseenPreimage (calls : List (Invocation SRun)) (reads : List (Bytes × State))
    (address : Bytes) (l : Leaf) : Prop :=
  l.address = address ∧ (address,l.label) ∈ reads ∧
    ¬ KnownLabel calls l.instanceId l.label

/-- Candidate/instance attachment is supplied by Semantic below. ParseSummed
in Candidate binds p to stored bytes: leaf p kind pos constructs the salted
leaf preimage from those bytes, rather than searching for a label window.
The owning historical label must be the answer to THAT terminal leaf query. -/
def PreimageAt (D : LiteralByteProtocol.Decoder) (z : Round56.Observation)
    (p : Parsed) (kind : Nat) (v : Invocation SRun) (id : CommitmentId) (t : Tree) : Prop :=
  z.2.1.2 = true ∧ (terminal D z).2.2 = true ∧
  ∃ pos event l, pos < 22 ∧ Round56.LeafRead z v event t l ∧
    l.instanceId = id ∧ l.root = committedRoot p kind ∧
    UnseenPreimage z.2.2.2 (terminal D z).1 (leaf p kind pos) l

/-- BEFORE: Round56.MissingLabelSHA. AFTER: its union with the verifier's
own proof-preimage recovery event. No original event definition is edited. -/
def MissingLabelSHA2 (D : LiteralByteProtocol.Decoder) (z : Round56.Observation) : Prop :=
  Round56.MissingLabelSHA D z ∨
    Round56.Semantic D z (fun p _ kind v id t => PreimageAt D z p kind v id t)

theorem widens (D : LiteralByteProtocol.Decoder) (z : Round56.Observation) :
    Round56.MissingLabelSHA D z → MissingLabelSHA2 D z := Or.inl

/-- A nonempty query and a hidden historical label satisfy the added material
body. As in Round56 diagnostics, this is not an accepted-forgery construction. -/
theorem preimage_satisfier (x : Public) (l : Leaf) :
    UnseenPreimage [Round56.hidden x l] [(l.address,l.label)] l.address l := by
  refine ⟨rfl,by simp,?_⟩
  rintro ⟨k,v,m,_,hit,visible,_,_⟩
  cases k with
  | zero =>
    simp only [List.getElem?_cons_zero,Option.some.injEq] at hit
    subst v
    simp [Round56.Visible,Round56.hidden,Round47.replay,SRun.erase,SEvent.erase] at visible
  | succ k => simp at hit

/-- Reproducing a label already in the union does not satisfy the new body. -/
theorem preimage_violator (x : Public) (l : Leaf) :
    ¬ UnseenPreimage [Round56.shown x l] [(l.address,l.label)] l.address l := by
  intro h
  exact h.2.2 ⟨0,Round56.shown x l,l,by simp,by simp,
    Round56.visible_satisfier x l,rfl,rfl⟩

/-- The terminal replay really is the accepted verifier, with the actual
outcome and shared oracle; it is not an adversary or historical-prover query. -/
theorem terminal_accept (H : Bytes → State) (G : Trace SRun Outcome)
    (D : LiteralByteProtocol.Decoder)
    (accepted : (eval H (VisitTrace.erase (VisitTrace.experiment D AspisR33.dV_aspisR33 G))).2.2 = true) :
    let z := VisitTrace.run H (VisitTrace.experiment D AspisR33.dV_aspisR33 G)
    z.2.1.2 = true ∧ (terminal D z).2.2 = true := by
  intro z
  let T := VisitTrace.experiment D AspisR33.dV_aspisR33 G
  let J := Round56.oracle z
  have replay : eval J (VisitTrace.erase T) = eval H (VisitTrace.erase T) := by
    rw [← run_projection J T,← run_projection H T]
    exact congrArg (fun w : Round56.Observation => Round56.view w) (Round37.replay_run T H)
  have out : (eval J (VisitTrace.erase G)).2 = z.2.1.1 := by
    have projection := congrArg (fun w : AspisRR.Run => w.2.1) (run_projection H T)
    have unchanged : (eval J (VisitTrace.erase T)).2.1 = (eval J (VisitTrace.erase G)).2 := by
      simp only [T,VisitTrace.erase_experiment,AspisRR.experiment,eval_bind,eval]
    rw [← unchanged,replay]
    exact projection.symm
  have ok : (eval J (VisitTrace.erase T)).2.2 = true := by rw [replay]; exact accepted
  have actual : z.2.1.2 = true := by
    exact (congrArg (fun w : AspisRR.Run => w.2.2) (run_projection H T)).trans accepted
  refine ⟨actual,?_⟩
  simpa only [T,VisitTrace.erase_experiment,AspisRR.experiment,eval_bind,eval,out,
    terminal,J] using ok

/-- Every authenticated accepted opening is either in the historical union
or charged by the revised event. No first-definer type is excluded. -/
theorem information_or_missing2 (H : Bytes → State) (G : Trace SRun Outcome)
    (D : LiteralByteProtocol.Decoder) (p : Parsed) (q : Fin 22 → Fin 262144)
    (kind k : Nat) (v : Invocation SRun) (id : CommitmentId) (t : Tree)
    (j pos : Nat) (l : Leaf)
    (candidate : Round56.Candidate D (VisitTrace.run H (VisitTrace.experiment D AspisR33.dV_aspisR33 G)) p q kind k v)
    (built : Round56.Instance v id t (committedRoot p kind))
    (accepted : (eval H (VisitTrace.erase (VisitTrace.experiment D AspisR33.dV_aspisR33 G))).2.2 = true)
    (bound : pos < 22)
    (read : Round56.LeafRead (VisitTrace.run H (VisitTrace.experiment D AspisR33.dV_aspisR33 G)) v j t l)
    (hi : l.instanceId = id) (hr : l.root = committedRoot p kind)
    (addr : l.address = leaf p kind pos) :
    let T := VisitTrace.experiment D AspisR33.dV_aspisR33 G
    (∃ root, l.label ∈ labels (scan H T) (scan H T).length id root) ∨
      MissingLabelSHA2 D (VisitTrace.run H T) := by
  intro T
  let z := VisitTrace.run H T
  by_cases known : KnownLabel z.2.2.2 id l.label
  · left; exact (known_label_exact H T id l.label).mp known
  right; right
  refine ⟨p,q,kind,k,v,id,t,candidate,built,?_⟩
  obtain ⟨actual,ok⟩ := terminal_accept H G D accepted
  refine ⟨actual,ok,pos,j,l,bound,read,hi,hr,addr,?_,?_⟩
  · obtain ⟨p',q',parsed,paths⟩ := Round51.accepted_paths D (.done z.2.1.1) (Round56.oracle z) ok
    have same : p' = p := Option.some.inj (parsed.symm.trans candidate.1)
    subst p'
    obtain ⟨path,_,reads⟩ := paths kind candidate.2.2.1 pos bound
    have mem := reads (leaf p kind pos) (by simp [BinMerkle32Leaf.fullTrace])
    have logged := List.mem_of_getElem? read.choose_spec.choose_spec.choose_spec.choose_spec.2.2
    have consistent : ∀ av ∈ z.1, av.2 = H av.1 := by
      rw [congrArg Prod.fst (run_projection H T)]
      exact FS.eval_consistent H _
    have answer : Round56.oracle z l.address = l.label :=
      (OracleProgramReplay.oracleOf_eq H z.1 consistent l.address
        (List.mem_map.mpr ⟨(l.address,l.label),logged,rfl⟩)).trans (consistent _ logged).symm
    rw [addr] at answer
    simpa only [terminal,answer] using mem
  · simpa only [hi] using known

/-- In particular the exact Round62 third arm is included; the denied literal
label window is not used or silently inferred. -/
theorem residual_included (H : Bytes → State) (G : Trace SRun Outcome)
    (D : LiteralByteProtocol.Decoder) (p : Parsed) (q : Fin 22 → Fin 262144)
    (kind k : Nat) (v : Invocation SRun) (id : CommitmentId) (t : Tree)
    (j pos : Nat) (l : Leaf)
    (candidate : Round56.Candidate D (VisitTrace.run H (VisitTrace.experiment D AspisR33.dV_aspisR33 G)) p q kind k v)
    (built : Round56.Instance v id t (committedRoot p kind))
    (accepted : (eval H (VisitTrace.erase (VisitTrace.experiment D AspisR33.dV_aspisR33 G))).2.2 = true)
    (bound : pos < 22)
    (read : Round56.LeafRead (VisitTrace.run H (VisitTrace.experiment D AspisR33.dV_aspisR33 G)) v j t l)
    (hi : l.instanceId = id) (hr : l.root = committedRoot p kind)
    (addr : l.address = leaf p kind pos)
    (residual : (∀ root, l.label ∉ labels
      (scan H (VisitTrace.experiment D AspisR33.dV_aspisR33 G))
      (scan H (VisitTrace.experiment D AspisR33.dV_aspisR33 G)).length id root) ∧
      ¬ Round56.SuppliedLabel (VisitTrace.run H (VisitTrace.experiment D AspisR33.dV_aspisR33 G)).2.1.1.forgery.stored l.label) :
    MissingLabelSHA2 D (VisitTrace.run H (VisitTrace.experiment D AspisR33.dV_aspisR33 G)) := by
  rcases information_or_missing2 H G D p q kind k v id t j pos l candidate built accepted bound read hi hr addr with known | missing
  · obtain ⟨root,mem⟩ := known
    exact False.elim (residual.1 root mem)
  · exact missing

/-- Obligation 4 CLOSED at the conditional operational model level: the same
accepted witness, every opening and every first-definer case. Coverage and mass
are not claimed. ReuseAt/OutsideAt transports remain explicitly attached. -/
theorem accepted_first_definer_cases (H : Bytes → State) (x0 : Public) (iv : State) (n c Q : Nat)
    (sample : Nat → Fin n → Program Bytes State Public)
    (runs : Public → History → Law SRun)
    (code : Fin n → Public → History → Program Bytes State (JointCall SRun))
    (honest : Round54.HonestCodeWellFormed2 code)
    (provider : ChronologicalProviderFixed n c code)
    (law : ConditionalTableLawFixed (Round47.simulator runs) n code)
    (nc pc : Nat → Fin n) (adv : Adversary) (D : LiteralByteProtocol.Decoder)
    (coins : HonestIdeal.Coins) :
    let G := VisitTrace.game sample code nc pc adv 0 [] [] 0 ⟨emptyTable,[],[]⟩
    let T := VisitTrace.experiment D AspisR33.dV_aspisR33 G
    let z := VisitTrace.run H T
    (∀ H', firstReads emptyTable (eval H' (VisitTrace.erase T)).1 ≤ Q) →
    RootSplit.ReusedAccept (Round47.own T) (eval H (VisitTrace.erase T)) coins →
    ∃ (p : Parsed) (q : Fin 22 → Fin 262144) (kind k : Nat) (v : Invocation SRun),
      Round56.Candidate D z p q kind k v ∧
      (Round56.Collision iv Q z ∨
        ∃ (id : CommitmentId) (t : Tree) (done rootEvent : Nat) (b : TreeBuild 18),
          v.call.privateRun.eventAt done = some (.treeBuilt id t 18 rootEvent (committedRoot p kind)) ∧
          b.event = rootEvent ∧ b.root = committedRoot p kind ∧
          b.valid v.publicInput v.history v.call.privateRun id t (committedRoot p kind) 0 ∧
          (∀ pos, pos < 22 → ∃ j l, l.instanceId = id ∧ l.root = committedRoot p kind ∧
            l.address = leaf p kind pos ∧ (j,l) ∈ b.leaves ∧
            Round56.LeafRead z v j t l ∧
            ClassifiedLeaf x0 (scan H T) z v id t (leaf p kind pos) ∧
            (Round56.ReuseAt z id (leaf p kind pos) ∨
              Round56.OutsideAt z v id t (leaf p kind pos) ∨
              (∃ root, l.label ∈ labels (scan H T) (scan H T).length id root) ∨
              MissingLabelSHA2 D z)) ∧
          (∀ pos, pos < 22 → Round56.ReuseAt z id (leaf p kind pos) → Round56.Reuse D z) ∧
          (∀ pos, pos < 22 → Round56.OutsideAt z v id t (leaf p kind pos) → Round56.Outside D z)) := by
  intro G T z budget accepted
  obtain ⟨p,q,kind,k,v,candidate,result⟩ :=
    accepted_witness_composition H x0 iv n c Q sample runs code honest provider law
      nc pc adv D coins budget accepted
  refine ⟨p,q,kind,k,v,candidate,?_⟩
  rcases result with collision | ⟨id,t,done,rootEvent,b,marker,eventEq,rootEq,valid,leaves,reuse,outside⟩
  · exact Or.inl collision
  right
  refine ⟨id,t,done,rootEvent,b,marker,eventEq,rootEq,valid,?_,reuse,outside⟩
  intro pos bound
  obtain ⟨j,l,hi,hr,addr,mem,read,classified⟩ := leaves pos bound
  refine ⟨j,l,hi,hr,addr,mem,read,classified,?_⟩
  exact Or.inr (Or.inr (information_or_missing2 H G D p q kind k v id t j pos l
    candidate ⟨done,18,rootEvent,marker⟩ accepted.1 bound read hi hr addr))

#print axioms widens
#print axioms preimage_satisfier
#print axioms preimage_violator
#print axioms terminal_accept
#print axioms information_or_missing2
#print axioms residual_included
#print axioms accepted_first_definer_cases
end AspisRR.Round64
end
