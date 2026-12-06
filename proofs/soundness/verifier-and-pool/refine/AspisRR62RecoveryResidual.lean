import AspisRR61AcceptedWitness
import AspisRR59MissingInterpretation

set_option autoImplicit false
noncomputable section
namespace AspisRR.Round62
open FS FS2 AspisV8PairedCommitment
open AspisV8R19.DuplexFrames AspisV8R19.SourceDuplexStep
open AspisV8R19.MemoizedProgramLaw AspisV8R19.OracleProgramOps
open AspisRR.Repaired AspisRR.Operational
open PVSim.Round23 PVSim.Round23.Provenance
open AspisRR.VisitTrace Round57 Round58 Round59 Round50 Round61
open AspisR1 BinMerkle32Path OraclePortStoredExperimentC4
open OraclePortCompactDraft OraclePortSelectedDraft OraclePortBatchDraft OraclePortAllSelectedRecoveryC6
attribute [local instance] Classical.propDecidable


/-- Exact residual on the actual observation. This is NOT the requested
information-or-recovery dichotomy: its third arm records the missing conjunct.
No first-definer case, visibility or recovery premise is added. -/
theorem recovery_residual (H : Bytes → State) (T : Trace SRun (Outcome × Bool))
    (v : Invocation SRun) (j : Nat) (t : Tree) (l : Leaf)
    (read : Round56.LeafRead (VisitTrace.run H T) v j t l) :
    (∃ root, l.label ∈ labels (scan H T) (scan H T).length l.instanceId root) ∨
    Round56.MissingAt (VisitTrace.run H T) v l.instanceId t l.root ∨
    ((∀ root, l.label ∉ labels (scan H T) (scan H T).length l.instanceId root) ∧
      ¬ Round56.SuppliedLabel (VisitTrace.run H T).2.1.1.forgery.stored l.label) := by
  by_cases known : ∃ root, l.label ∈ labels (scan H T) (scan H T).length l.instanceId root
  · exact Or.inl known
  have absent : ∀ root, l.label ∉ labels (scan H T) (scan H T).length l.instanceId root := by
    intro root mem
    exact known ⟨root,mem⟩
  by_cases supplied : Round56.SuppliedLabel (VisitTrace.run H T).2.1.1.forgery.stored l.label
  · exact Or.inr (Or.inl ((missing_on_actual H T v l.instanceId t l.root).mpr
      ⟨j,l,read,rfl,rfl,supplied,absent⟩))
  · exact Or.inr (Or.inr ⟨absent,supplied⟩)


/-- Same accepted witness and unchanged events as Round61, with the unresolved
no-information/no-stored-label arm retained explicitly. Does not close 4(b). -/
theorem accepted_recovery_residual (H : Bytes → State) (x0 : Public) (iv : State) (n c Q : Nat)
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
            ((∃ root, l.label ∈ labels (scan H T) (scan H T).length id root) ∨
              Round56.MissingAt z v id t (committedRoot p kind) ∨
              ((∀ root, l.label ∉ labels (scan H T) (scan H T).length id root) ∧
                ¬ Round56.SuppliedLabel z.2.1.1.forgery.stored l.label))) ∧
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
  simpa only [hi,hr] using recovery_residual H T v j t l read

#print axioms recovery_residual
#print axioms accepted_recovery_residual
end AspisRR.Round62
end
