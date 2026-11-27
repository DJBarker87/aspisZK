import AspisRR51OperationalPaths

/-! Both recorded-path premises of Round50 are derived for actual historical
saves and accepted openings. Depth/index/root association remains visible in
the CONCLUSION. This is not the five-arm partition. -/
set_option autoImplicit false
noncomputable section
namespace AspisRR.Round51
open FS FS2 AspisV8PairedCommitment
open AspisV8R19.DuplexFrames AspisV8R19.SourceDuplexStep
open AspisV8R19.MemoizedProgramLaw AspisV8R19.OracleProgramOps
open AspisV8R19.AdaptiveFirstReadLaw AspisV8R19.OracleResampling
open AspisRR.Repaired PVSim.Round23 PVSim.Round23.Provenance
open AspisR1 BinMerkle32Path OraclePortStoredExperimentC4
open OraclePortCompactDraft OraclePortSelectedDraft OraclePortBatchDraft
open Round50

theorem operational_authentication (H : Bytes → State) (iv : State) (n c Q : Nat)
    (sample : Nat → Fin n → Program Bytes State Public)
    (runs : Public → History → Law SRun)
    (code : Fin n → Public → History → Program Bytes State (JointCall SRun))
    (honest : HonestCodeWellFormed code)
    (provider : ChronologicalProviderFixed n c code)
    (law : ConditionalTableLawFixed (Round47.simulator runs) n code)
    (nc pc : Nat → Fin n) (adv : Adversary) (D : LiteralByteProtocol.Decoder)
    (coins : HonestIdeal.Coins) :
    let G := VisitTrace.game sample code nc pc adv 0 [] [] 0 ⟨emptyTable,[],[]⟩
    let T := VisitTrace.experiment D AspisR33.dV_aspisR33 G
    (∀ H', firstReads emptyTable (eval H' (VisitTrace.erase T)).1 ≤ Q) →
    RootSplit.ReusedAccept (Round47.own T) (eval H (VisitTrace.erase T)) coins →
    ∃ (p : Parsed) (q : Fin 22 → Fin 262144),
      AspisOneTx.parseSummed (eval H (VisitTrace.erase G)).2.forgery.stored = some p ∧
      ∀ v ∈ (VisitTrace.run H T).2.2.2, ∀ t l,
        Round49.Saved v.call.privateRun t l →
        ∃ depth, ∃ hp : Path (BinMultiproof.slots depth l.position),
          foldPath H hp (H l.address) = l.root ∧
          RecordedInputs H (eval H (VisitTrace.erase T)).1
            (BinMerkle32Leaf.fullTrace H hp l.address) ∧
          ∀ kind, kind < 3 → ∀ pos, pos < 22 →
            ∃ ap : Path (BinMultiproof.slots 18 (index q kind pos)),
              foldPath H ap (H (leaf p kind pos)) = committedRoot p kind ∧
              RecordedInputs H (eval H (VisitTrace.erase T)).1
                (BinMerkle32Leaf.fullTrace H ap (leaf p kind pos)) ∧
              (depth = 18 → l.position = index q kind pos → l.root = committedRoot p kind →
                l.address = leaf p kind pos ∨
                  BinCombinedMerkleCollision.Coll iv Q (eval H (VisitTrace.erase T))) := by
  intro G T budget accepted
  have projection : VisitTrace.erase T =
      AspisRR.experiment D AspisR33.dV_aspisR33 (VisitTrace.erase G) :=
    VisitTrace.erase_experiment D AspisR33.dV_aspisR33 G
  have accept : (eval H (AspisRR.experiment D AspisR33.dV_aspisR33
      (VisitTrace.erase G))).2.2 = true := by
    rw [← projection]
    exact accepted.1
  obtain ⟨p,q,parsed,paths⟩ := accepted_paths D (VisitTrace.erase G) H accept
  refine ⟨p,q,parsed,?_⟩
  intro v member t l saved
  obtain ⟨depth,hp,hroot,hreads⟩ := operational_historical_paths H n c sample runs code
    honest provider law nc pc adv D AspisR33.dV_aspisR33 v member t l saved
  refine ⟨depth,hp,hroot,hreads,?_⟩
  intro kind kindBound pos posBound
  obtain ⟨ap,aroot,areads⟩ := paths kind kindBound pos posBound
  rw [← projection] at areads
  refine ⟨ap,aroot,areads,?_⟩
  intro depthEq positionEq rootEq
  subst depth
  have aligned : ∃ ap' : Path (BinMultiproof.slots 18 l.position),
      foldPath H ap' (H (leaf p kind pos)) = committedRoot p kind ∧
      RecordedInputs H (eval H (VisitTrace.erase T)).1
        (BinMerkle32Leaf.fullTrace H ap' (leaf p kind pos)) := by
    rw [positionEq]
    exact ⟨ap,aroot,areads⟩
  obtain ⟨ap',aroot',areads'⟩ := aligned
  rcases leaf_path_authentication iv Q H (eval H (VisitTrace.erase T))
    (FS.eval_consistent H _) (budget H) hp ap' l.address (leaf p kind pos)
    hreads areads' ((hroot.trans rootEq).trans aroot'.symm) with good | collision
  · exact Or.inl good.1
  · exact Or.inr collision

#print axioms operational_authentication
end AspisRR.Round51
end
