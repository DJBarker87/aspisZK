import AspisRR64MissingLabelSHA2

/-! Obligation 5 audit. Same-instance label knowledge is not position coverage.
No event, source predicate, or existing theorem is changed. -/
set_option autoImplicit false
noncomputable section
namespace AspisRR.Round65
open FS FS2 AspisV8PairedCommitment
open AspisV8R19.DuplexFrames AspisV8R19.SourceDuplexStep
open AspisV8R19.MemoizedProgramLaw AspisV8R19.OracleProgramOps
open AspisRR.Repaired AspisRR.Operational
open PVSim.Round23 PVSim.Round23.Provenance
open AspisRR.VisitTrace Round57 Round58 Round59 Round50 Round61
open AspisR1 BinMerkle32Path OraclePortStoredExperimentC4
open OraclePortCompactDraft OraclePortSelectedDraft OraclePortBatchDraft OraclePortAllSelectedRecoveryC6
attribute [local instance] Classical.propDecidable

/-- The material promotion required by Owned is false, even with identical
instance, root, address and label. Position is not encoded by Leaf.address.
This is a counterexample to the local promotion, not an accepted forgery. -/
theorem known_label_not_available (x : Public) (l : Leaf) :
    let m := { l with position := l.position + 1 }
    KnownLabel [Round56.shown x m] l.instanceId l.label ∧
    ¬ Round56.Available [Round56.shown x m] 1 l.instanceId l.root
      l.position l.address l.label := by
  intro m
  constructor
  · exact ⟨0,Round56.shown x m,m,by simp,by simp,
      Round56.visible_satisfier x m,rfl,rfl⟩
  · rintro ⟨k,v,q,bound,hit,visible,hi,hr,pos,addr,lab⟩
    have zero : k = 0 := by omega
    subst k
    simp only [List.getElem?_cons_zero,Option.some.injEq] at hit
    subst v
    have same : q = m := by
      have opening := visible.1
      simpa [Round56.shown,Round47.replay,SRun.erase,SEvent.erase] using opening
    subst q
    change l.position + 1 = l.position at pos
    omega

/-- In particular, repeating the same unsatisfied requirement 22 times does
not repair it. This retains duplicate indices and the exact Covered body. -/
theorem known_labels_not_covered (x : Public) (l : Leaf) :
    let m := { l with position := l.position + 1 }
    (∀ _ : Fin 22, KnownLabel [Round56.shown x m] l.instanceId l.label) ∧
    ¬ Round56.Covered [Round56.shown x m] l.instanceId l.root
      (fun _ => (l.position,l.address,l.label)) := by
  intro m
  obtain ⟨known,missing⟩ := known_label_not_available x l
  refine ⟨fun _ => known,?_⟩
  intro covered
  exact missing (covered 0)

/-- Exact all-opening information consequence available from Round64. This
keeps ONE candidate/instance/build/cut for every position, but does NOT claim
Owned: the visible label's position/root/address have not been identified. -/
theorem accepted_all_labels (H : Bytes → State) (x0 : Public) (iv : State) (n c Q : Nat)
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
    ¬ Round56.Reuse D z → ¬ Round56.Outside D z →
    ¬ Round64.MissingLabelSHA2 D z → ¬ Round56.Collision iv Q z →
    ∃ (p : Parsed) (q : Fin 22 → Fin 262144) (kind k : Nat) (v : Invocation SRun)
      (id : CommitmentId) (t : Tree),
      Round56.Candidate D z p q kind k v ∧
      Round56.Instance v id t (committedRoot p kind) ∧
      ∀ pos : Fin 22, ∃ j l, Round56.LeafRead z v j t l ∧
        l.instanceId = id ∧ l.root = committedRoot p kind ∧
        l.address = leaf p kind pos.val ∧
        ∃ root, l.label ∈ labels (scan H T) (scan H T).length id root := by
  intro G T z budget accepted noReuse noOutside noMissing noCollision
  obtain ⟨p,q,kind,k,v,candidate,result⟩ :=
    Round64.accepted_first_definer_cases H x0 iv n c Q sample runs code honest
      provider law nc pc adv D coins budget accepted
  rcases result with collision | ⟨id,t,done,rootEvent,b,marker,eventEq,rootEq,valid,leaves,reuse,outside⟩
  · exact False.elim (noCollision collision)
  refine ⟨p,q,kind,k,v,id,t,candidate,⟨done,18,rootEvent,marker⟩,?_⟩
  intro pos
  obtain ⟨j,l,hi,hr,addr,mem,read,classified,cases⟩ := leaves pos.val pos.isLt
  refine ⟨j,l,read,hi,hr,addr,?_⟩
  rcases cases with reused | planted | known | missing
  · exact False.elim (noReuse (reuse pos.val pos.isLt reused))
  · exact False.elim (noOutside (outside pos.val pos.isLt planted))
  · exact known
  · exact False.elim (noMissing missing)

#print axioms known_label_not_available
#print axioms known_labels_not_covered
#print axioms accepted_all_labels
end AspisRR.Round65
end
