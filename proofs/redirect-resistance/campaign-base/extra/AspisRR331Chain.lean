import AspisRR331Chronology

set_option autoImplicit false
noncomputable section
namespace AspisRR.Round331
open FS FS2 FS2.Duplex AspisV8PairedCommitment AspisR1
open AspisV8R19.DuplexFrames AspisV8R19.SourceDuplexStep
open AspisV8R19.MemoizedProgramLaw AspisV8R19.OracleProgramOps
open AspisRR.Repaired AspisRR.Operational AspisRR.VisitTrace
open PVSim.Round23 PVSim.Round23.Provenance
open OraclePortStoredExperimentC4
open AspisRR.Round226 AspisRR.Round318 AspisRR.Round320 AspisRR.Round322
open AspisRR.Round77 AspisRR.Round98
attribute [local instance] Classical.propDecidable
attribute [local irreducible] buildState

/-- Unordered canonical producer receipts give an indexed chronological
chain of actual first reads, outside the existing collision event. -/
theorem recorded_first_chain {O : Type} (T : Trace SRun O) (H : Bytes → State)
    (iv : State) (Q : Nat)
    (budget : firstReads emptyTable (eval H (erase T)).1 ≤ Q)
    (clean : ¬ BinCombinedMerkleCollision.Coll iv Q (eval H (erase T)))
    (x : Public) (root : State) (payload : Nat → Bytes) (n : Nat) (bound : n ≤ 88)
    (recorded : BuildRecorded H (run H T).1 x root payload n) :
    ChainAt x (run H T).1 root payload n
      (firstIdx (buildAddress H x root payload n) (run H T).1)
      (buildState H x root payload n) := by
  have projection := congrArg Prod.fst (run_projection H T)
  have consistent : ∀ av ∈ (run H T).1, av.2 = H av.1 := by
    rw [projection]; exact FS.eval_consistent H _
  have budget' : firstReads emptyTable (run H T).1 ≤ Q := by rwa [projection]
  have clean' : ¬ BinCombinedMerkleCollision.Coll iv Q ((run H T).1,()) := by
    change ¬ hitsBad (AllAddressCollision.bad iv BinRawByteCollisionTargets.pred Q) emptyTable (run H T).1
    rw [projection]; exact clean
  have atFirst (m : Nat) (rec : BuildRecorded H (run H T).1 x root payload m) :
      (run H T).1[firstIdx (buildAddress H x root payload m) (run H T).1]? =
        some (buildAddress H x root payload m,buildState H x root payload m) := by
    have mem := rec _ (buildAddress_mem H x root payload m)
    obtain ⟨value,first⟩ := Round95.firstIdx_read _ _ (List.mem_map.mpr ⟨_,mem,rfl⟩)
    have same : value = buildState H x root payload m :=
      (consistent _ (List.mem_of_getElem? first)).trans (consistent _ mem).symm
    simpa only [same] using first
  induction n with
  | zero => exact .start _ _ (atFirst 0 recorded)
  | succ n ih =>
    have prior := recorded_previous H (run H T).1 x root payload n recorded
    have chain := ih (by omega) prior
    have old := prior _ (buildAddress_mem H x root payload n)
    have last := recorded _ (buildAddress_mem H x root payload (n+1))
    obtain ⟨target,parsed⟩ := predecessor_target (n+1) _ _
      (predecessor_producing x root (buildState H x root payload n) payload (n+1) (by omega))
    have before := AllAddressCollisionTrace.parsed_target_after iv BinRawByteCollisionTargets.pred H
      (run H T).1 Q consistent budget' clean' target
      (buildAddress H x root payload n) (buildAddress H x root payload (n+1))
      (List.mem_map.mpr ⟨_,old,rfl⟩) (List.mem_map.mpr ⟨_,last,rfl⟩)
      (by rw [buildAddress_state H x root payload n]; exact parsed)
    exact .step n _ _ _ _ chain before.2 (by omega) (atFirst (n+1) recorded)

/-- The actual challenge chain supplies its C1 root target in the strict
cut prefix. No caller-supplied parsed-target receipt is needed. -/
theorem chain_initial_target_before_cut {O : Type} (T : Trace SRun O)
    (H : Bytes → State) (i : Nat) (f : Round72.QueryCut)
    (cut : (Round72.cuts H T [] [])[i]? = some f)
    (x : Public) (root : State) (payload : Nat → Bytes) (n j : Nat) (state : State)
    (chain : ChainAt x (run H T).1 root payload n j state) (earlier : j < i) :
    ∃ answer, (Fixed.semanticStartAddress x root,answer) ∈ f.beforeLog ∧
      BinRawByteCollisionTargets.pred 2 (Fixed.semanticStartAddress x root) = some root := by
  obtain ⟨idx,answer,le,read⟩ := chain_start_before x (run H T).1 root payload n j state chain
  obtain ⟨tail,whole⟩ := (Round72.cut_prefix H T [] [] f (List.mem_of_getElem? cut)).1
  simp only [List.nil_append] at whole
  have len := (Round73.indexed_cut H T [] [] i f cut).1
  simp only [List.length_nil,Nat.zero_add] at len
  rw [whole,List.getElem?_append_left (by omega : idx < f.beforeLog.length)] at read
  refine ⟨answer,List.mem_of_getElem? read,?_⟩
  rw [BinRawByteCollisionTargets.pred_tail]
  exact BinRawByteCollisionTargets.trailing_frame _ root

/-- The inside-call case at an actual indexed cut, using unordered canonical
receipts instead of an assumed selected chronological chain. -/
theorem campaign_inside_recorded_binding {s n k : Nat} (c : Nat)
    (sample : Nat → Fin s → Program Bytes State Public)
    (code : Fin s → Public → History → Program Bytes State (JointCall SRun))
    (provider : ChronologicalProviderFixed s c code)
    (chained : TranscriptChained code)
    (nc pc : Nat → Fin s) (D : LiteralByteProtocol.Decoder) (decision : Decision)
    (C : CampNK n k) (H : Bytes → State) (iv : State) (Q : Nat)
    (budget : firstReads emptyTable (eval H (erase (campaign sample code nc pc D decision C))).1 ≤ Q)
    (i : Nat) (f : Round72.QueryCut)
    (cut : (Round72.cuts H (campaign sample code nc pc D decision C) [] [])[i]? = some f)
    (v : Invocation SRun)
    (member : v ∈ (run H (campaign sample code nc pc D decision C)).2.2.2)
    (started : v.history.log.length ≤ i)
    (unfinished : i < v.history.log.length + v.call.log.length)
    (x : Public) (root : State) (payload : Nat → Bytes) (d : Fin 8)
    (recorded : BuildRecorded H (run H (campaign sample code nc pc D decision C)).1
      x root payload (64+d.val))
    (address : f.address = Fixed.challengeInput (buildState H x root payload (64+d.val))) :
    x = v.publicInput ∨ BinCombinedMerkleCollision.Coll iv Q
      (eval H (erase (campaign sample code nc pc D decision C))) := by
  by_cases collision : BinCombinedMerkleCollision.Coll iv Q
      (eval H (erase (campaign sample code nc pc D decision C)))
  · exact Or.inr collision
  have chain := recorded_first_chain _ H iv Q budget collision x root payload (64+d.val) (by omega) recorded
  have hit := (Round73.indexed_cut H (campaign sample code nc pc D decision C) [] [] i f cut).2.2.1
  rw [campaign_visit_decomposition c sample code provider nc pc D decision C H v member,
    List.append_assoc,List.getElem?_append_right started,
    List.getElem?_append_left (by omega : i-v.history.log.length < v.call.log.length),address] at hit
  exact campaign_inside_challenge_binding c sample code provider chained nc pc D decision C H iv Q budget
    v member x root payload d _ (i-v.history.log.length) _ f.answer chain hit

#print axioms recorded_first_chain
#print axioms chain_initial_target_before_cut
#print axioms campaign_inside_recorded_binding
end AspisRR.Round331
end
