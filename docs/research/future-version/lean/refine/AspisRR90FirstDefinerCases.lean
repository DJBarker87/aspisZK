import AspisRR90RecoveryResidual
import AspisRR64MissingLabelSHA2

/-! Authorized event-definition revision (Round63 lead ruling). The original
label-window event is retained. The added branch charges proof-preimage queries
by the accepted terminal verifier; it has no probability bound here. -/
set_option autoImplicit false
noncomputable section
namespace AspisRR.Round90
open FS FS2 AspisV8PairedCommitment
open AspisV8R19.DuplexFrames AspisV8R19.SourceDuplexStep
open AspisV8R19.MemoizedProgramLaw AspisV8R19.OracleProgramOps
open AspisRR.Repaired AspisRR.Operational
open PVSim.Round23 PVSim.Round23.Provenance
open AspisRR.VisitTrace Round57 Round58 Round59 Round50 Round61
open AspisR1 BinMerkle32Path OraclePortStoredExperimentC4
open OraclePortCompactDraft OraclePortSelectedDraft OraclePortBatchDraft OraclePortAllSelectedRecoveryC6
attribute [local instance] Classical.propDecidable

/-- Obligation 4 CLOSED at the conditional operational model level: the same
accepted witness, every opening and every first-definer case. Coverage and mass
are not claimed. ReuseAt/OutsideAt transports remain explicitly attached. -/
theorem accepted_first_definer_cases (H : Bytes → State) (x0 : Public) (iv : State) (n c Q : Nat)
    (sample : Nat → Fin n → Program Bytes State Public)
    (runs : Public → History → Law SRun)
    (code : Fin n → Public → History → Program Bytes State (JointCall SRun))
    (honest : Round89.HonestRunsClassified code)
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
              Round64.MissingLabelSHA2 D z)) ∧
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
  exact Or.inr (Or.inr (Round64.information_or_missing2 H G D p q kind k v id t j pos l
    candidate ⟨done,18,rootEvent,marker⟩ accepted.1 bound read hi hr addr))

#print axioms accepted_first_definer_cases
end AspisRR.Round90
end
