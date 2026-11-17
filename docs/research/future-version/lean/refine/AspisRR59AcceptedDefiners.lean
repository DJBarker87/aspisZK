import AspisRR59OpeningSemantics

/-! Operational interpretation of every authenticated leaf/path receipt.
The original semantic events are not weakened to turn a residual into a charge. -/
set_option autoImplicit false
noncomputable section
namespace AspisRR.Round59
open FS FS2 AspisV8PairedCommitment
open AspisV8R19.DuplexFrames AspisV8R19.SourceDuplexStep
open AspisV8R19.MemoizedProgramLaw AspisV8R19.OracleProgramOps
open AspisRR.Repaired AspisRR.Operational
open PVSim.Round23 PVSim.Round23.Provenance
open AspisRR.VisitTrace Round57 Round58 Round50
open AspisR1 BinMerkle32Path OraclePortStoredExperimentC4
open OraclePortCompactDraft OraclePortSelectedDraft OraclePortBatchDraft OraclePortAllSelectedRecoveryC6
attribute [local instance] Classical.propDecidable

/-- Same accepted parse, reused builds, typed associations and all 22 openings.
Every leaf and all 18 nodes retain their actual first definer. No semantic
event inclusion, recovery implication or probability bound is asserted. -/
theorem accepted_definer_interpretation (H : Bytes → State) (x0 : Public) (iv : State) (n c Q : Nat)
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
    let es := scan H T
    (∀ H', firstReads emptyTable (eval H' (VisitTrace.erase T)).1 ≤ Q) →
    RootSplit.ReusedAccept (Round47.own T) (eval H (VisitTrace.erase T)) coins →
    ∃ (p : Parsed) (q : Fin 22 → Fin 262144),
      AspisOneTx.parseSummed (eval H (VisitTrace.erase G)).2.forgery.stored = some p ∧
      (BinCombinedMerkleCollision.Coll iv Q (eval H (VisitTrace.erase T)) ∨
      ∀ kind, kind < 3 → committedRoot p kind ∈ Round47.own T (eval H (VisitTrace.erase T)) →
        ∃ (v : Invocation SRun) (k m done : Nat) (id : CommitmentId) (t : Tree)
          (rootEvent : Nat) (b : TreeBuild 18),
          (VisitTrace.run H T).2.2.2[k]? = some v ∧ coordinate es k = some m ∧
          es[m]? = some (.call v.publicInput v.history v.call) ∧
          v.call.privateRun.eventAt done = some (.treeBuilt id t 18 rootEvent (committedRoot p kind)) ∧
          b.event = rootEvent ∧ b.root = committedRoot p kind ∧
          b.valid v.publicInput v.history v.call.privateRun id t (committedRoot p kind) 0 ∧
          (∀ cut, m < cut →
            (∀ j l, (j,l) ∈ b.leaves → l.instanceId = id ∧ l.root = committedRoot p kind ∧
              HistoricalSave es cut t l ∧
              (l ∈ historicalInformation es cut id t (committedRoot p kind) ↔
                l ∈ information es cut id (committedRoot p kind))) ∧
            (∀ node ∈ b.nodes m id t 0, node.call = m ∧ node.instanceId = id ∧ node.tree = t) ∧
            ∀ pos, pos < 22 → ∃ ap : Path (BinMultiproof.slots 18 (index q kind pos)),
              Round55.OpeningAlignment H v.publicInput v.history v.call.privateRun k id t
                (committedRoot p kind) b (index q kind pos) (leaf p kind pos)
                (inputTrace H ap (H (leaf p kind pos))) ∧
              AssociatedOpening H es cut m v.publicInput id t (committedRoot p kind) kind
                (index q kind pos) (leaf p kind pos) (inputTrace H ap (H (leaf p kind pos))) ∧
              InterpretedOpening x0 es cut m v.publicInput id t (committedRoot p kind)
                (index q kind pos) (leaf p kind pos) (inputTrace H ap (H (leaf p kind pos))))) := by
  intro G T es budget accepted
  obtain ⟨p,q,parsed,result⟩ := accepted_historical_information H iv n c Q sample runs code
    honest provider law nc pc adv D coins budget accepted
  refine ⟨p,q,parsed,?_⟩
  rcases result with collision | builds
  · exact Or.inl collision
  right
  intro kind bound reused
  obtain ⟨v,k,m,done,id,t,rootEvent,b,hit,coord,atCall,marker,eventEq,rootEq,valid,inventory⟩ :=
    builds kind bound reused
  refine ⟨v,k,m,done,id,t,rootEvent,b,hit,coord,atCall,marker,eventEq,rootEq,valid,?_⟩
  intro cut prior
  obtain ⟨leaves,nodes,paths⟩ := inventory cut prior
  refine ⟨leaves,nodes,?_⟩
  intro pos posBound
  obtain ⟨ap,aligned,associated⟩ := paths pos posBound
  obtain ⟨m',coord',interpreted⟩ := interpret_alignment H x0 n c sample runs code provider law
    nc pc adv D AspisR33.dV_aspisR33 k v hit id t (committedRoot p kind) b
    (index q kind pos) (leaf p kind pos) (inputTrace H ap (H (leaf p kind pos))) aligned
  have same : m' = m := Option.some.inj (coord'.symm.trans coord)
  subst m'
  exact ⟨ap,aligned,associated,interpreted cut prior⟩

#print axioms accepted_definer_interpretation
end AspisRR.Round59
end
