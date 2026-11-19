import AspisRR163Cuts
import AspisRR163End

set_option autoImplicit false
noncomputable section
namespace AspisRR.Round163
open FS FS2 AspisV8PairedCommitment AspisR1
open AspisV8R19.DuplexFrames AspisV8R19.SourceDuplexStep
open AspisV8R19.MemoizedProgramLaw AspisV8R19.OracleProgramOps
open AspisRR.Repaired AspisRR.Operational AspisRR.VisitTrace
open PVSim.Round23 PVSim.Round23.Provenance
attribute [local instance] Classical.propDecidable

open Round77 Round98
attribute [local irreducible] indexedValue indexedLog indexedBuild jointLog jointRun buildState campaign sample inputs readAll callCode

theorem terminal_input (input : OraclePortStoredExperimentC4.Input) (D : LiteralByteProtocol.Decoder) (H : Bytes → State) (off : H probe ≠ 0) :
    terminal input D H = AspisR33.HitMass.verifier D AspisR33.dV_aspisR33
      (Round155.proofInput Round155.fixedPublic (indexedValue (base 1) H 18 0)) := by
  unfold terminal outcome
  rw [if_neg off,(tracked_source H).2.2.2]
  rfl

theorem query_read (input : OraclePortStoredExperimentC4.Input) (D : LiteralByteProtocol.Decoder) (H : Bytes → State) (off : H probe ≠ 0) :
    queryAddress H ∈ (eval H (terminal input D H)).1.map Prod.fst := by
  let root := indexedValue (base 1) H 18 0
  let pf := Round155.proof root
  have initial : pf 0 = .initial root Round155.zeroWord := by simp only [pf,Round155.proof,ite_true]
  have payload : ∀ r, 0 < r → r ≤ 31 → LiteralTranscript.erase (pf r) = .payload (Round155.message r) := by
    intro r lo hi
    simp only [pf,Round155.proof,show r ≠ 0 by omega,ite_false,LiteralTranscript.erase]
  have read := Round98.query_squeeze_read D H Round155.fixedPublic pf (Round155.message 31)
    (payload 31 (by omega) (by omega)) 0 (by omega)
  rw [query_state_build D H Round155.fixedPublic pf root Round155.zeroWord Round155.message
    initial payload 0 (by omega)] at read
  change (queryAddress H,H (queryAddress H)) ∈
    (eval H ((LiteralByteProtocol.protocol D).chain H Round155.fixedPublic pf 31).toProgram).1 at read
  have roweq := AspisR33.chain_first33 D (AspisRows40.Protocol.protocol D).extract [] H
    Round155.fixedPublic pf 31 (by omega)
  change AspisR33.chainR33 (AspisR33.pr D) [] H Round155.fixedPublic pf 31 = _ at roweq
  have row : (queryAddress H,H (queryAddress H)) ∈
      (eval H (AspisR33.chainR33 (AspisR33.pr D) [] H Round155.fixedPublic pf 31).toProgram).1 := by
    rw [roweq]; exact read
  rw [terminal_input input D H off,AspisR33.HitMass.verifier,AspisR33.Decision.verifier_eval]
  apply List.mem_map.mpr
  refine ⟨(queryAddress H,H (queryAddress H)),List.mem_append_left _ ?_,rfl⟩
  apply List.mem_flatten.mpr
  refine ⟨(eval H (AspisR33.chainR33 (AspisR33.pr D) [] H Round155.fixedPublic pf 31).toProgram).1,
    List.mem_map.mpr ⟨31,by simp,?_⟩,row⟩
  rfl

theorem actual_carries_saves (input : OraclePortStoredExperimentC4.Input) (D : LiteralByteProtocol.Decoder) (H : Bytes → State)
    (v : Invocation SRun) (mem : v ∈ (run H (campaign input D)).2.2.2) (id : CommitmentId)
    (carried : Round95.Carries v.call.privateRun id) :
    ∃ root pos label, .save id root pos label ∈ Round47.trace v.publicInput v.history v.call := by
  have localSave (b : Leaf) (h : History) (agree : TableAgrees H h.table) (result : Reply)
      (carry : Round95.Carries {jointRun b 18 H Round155.fixedPublic with result := result} id) :
      ∃ root pos label, .save id root pos label ∈ Round47.trace Round155.fixedPublic h
        (Round47.replay Round155.fixedPublic h {jointRun b 18 H Round155.fixedPublic with result := result}) := by
    have same := Round163Core.joint_ids (saltAt H b) b H 18 Round155.fixedPublic id carry
    let l := indexedLeaf b H 0 (H (indexedAddress b H 0)) (indexedValue b H 18 0)
    have saved : Round49.Saved {jointRun b 18 H Round155.fixedPublic with result := result} .C1 l :=
      Round163Core.joint_saved (saltAt H b) b H 18 _ h agree 0 l (Round163Core.indexed_first (saltAt H b) b H _ 18)
    have trace := Round155.saved_trace Round155.fixedPublic h _ .C1 l saved
    refine ⟨l.root,l.position,l.label,?_⟩
    rw [same]
    exact trace
  rw [(actual input D H).2.2] at mem
  simp only [List.mem_cons,List.mem_singleton,List.not_mem_nil,or_false] at mem
  rcases mem with rfl | rfl
  · rw [(tracked_source H).2.2.1] at carried ⊢
    exact localSave (base 0) (firstHistory H) (histories_agree H).1 _ carried
  · rw [(tracked_source H).2.2.2] at carried ⊢
    exact localSave (base 1) (nextHistory H) (histories_agree H).2 _ carried

theorem selected_k_one (input : OraclePortStoredExperimentC4.Input) (D : LiteralByteProtocol.Decoder) (H : Bytes → State)
    (f : Round72.QueryCut) (s : Round105.Selection)
    (atCut : f ∈ Round72.cuts H (campaign input D) [] [])
    (past : f.beforeCalls = (run H (campaign input D)).2.2.2)
    (chosen : Round110.selector (Round105.prefixOfCut f) = some s) :
    Round71.k f.beforeCalls f.beforeCalls.length s.owner.2.1 = 1 := by
  have ownerChosen := (Round110.selector_spec _ _ chosen).1.2.2
  obtain ⟨x,h,c,hit,roots,inst⟩ := Round96.selectOwner_spec _ _ _ ownerChosen
  have lookup : (f.beforeCalls[s.owner.1]?).map Round57.invocationData = some (x,h,c) := by
    simpa only [Round105.prefixOfCut,List.getElem?_map] using hit
  cases hv : f.beforeCalls[s.owner.1]? with
  | none => simp [hv] at lookup
  | some v =>
    have eq : Round57.invocationData v = (x,h,c) := Option.some.inj (by simpa [hv] using lookup)
    have instV : Round56.Instance v s.owner.2.1 s.owner.2.2 s.root := by
      have dataEq : v.publicInput = x ∧ v.history = h ∧ v.call = c := by
        cases v; simpa only [Round57.invocationData,Prod.mk.injEq] using eq
      simpa only [Round56.Instance,dataEq.1,dataEq.2.1,dataEq.2.2] using inst
    have carried := Round96.instance_carries v _ _ _ instV
    have invoked : v ∈ (run H (campaign input D)).2.2.2 := by rw [← past]; exact List.mem_of_getElem? hv
    obtain ⟨root,pos,label,saved⟩ := actual_carries_saves input D H v invoked _ carried
    have indexBound := (List.getElem?_eq_some_iff.mp hv).1
    have saving : s.owner.1 ∈ Round71.savingCalls f.beforeCalls f.beforeCalls.length s.owner.2.1 := by
      simp only [Round71.savingCalls,Round42.savingCalls,Nat.min_self,Finset.mem_filter,Finset.mem_range]
      refine ⟨indexBound,root,pos,label,?_⟩
      simpa only [Round71.traceAt,hv] using saved
    have lower : 0 < Round71.k f.beforeCalls f.beforeCalls.length s.owner.2.1 :=
      Finset.card_pos.mpr ⟨s.owner.1,saving⟩
    obtain ⟨j,hj⟩ := List.mem_iff_getElem?.mp atCut
    have upper := ownerBound input D H j f s hj chosen
    omega

theorem selected_cut (input : OraclePortStoredExperimentC4.Input) (D : LiteralByteProtocol.Decoder)  :
    ∃ (H : Bytes → State) (j : Nat) (f : Round72.QueryCut) (s : Round105.Selection),
      (Round72.cuts H (campaign input D) [] [])[j]? = some f ∧
      f.origin = .verifier ∧ f.address = queryAddress H ∧
      Round110.selector (Round105.prefixOfCut f) = some s ∧
      Round71.k f.beforeCalls f.beforeCalls.length s.owner.2.1 = 1 ∧
      (∀ v, (f.address,v) ∉ f.beforeLog) := by
  have small : BinCombinedMerkleCollision.kappa Q < 1 := by
    rw [numerical_Q]
    norm_num [BinCombinedMerkleCollision.kappa]
  obtain ⟨H,clean⟩ := Round89.program_off_coll (erase (campaign input D)) 0
    Q (budget input D) small
  have off : H probe ≠ 0 := by
    intro eq
    have bad := gate_collision input D H eq
    rw [Round56.collision_actual] at bad
    exact clean bad
  obtain ⟨f,mem,addr,fresh⟩ := Round157.fresh_cut H (outcome input (secondTrack H).2.1 (H probe)) (terminal input D H)
    (prefixLog H) (run H (campaign input D)).2.2.2 (queryAddress H) (query_read input D H off) (prefix_fresh input D H 0 clean)
  have facts := terminal_cut input D H f mem
  obtain ⟨s,chosen⟩ := eligible_cut input D H 0 clean f mem addr fresh
  obtain ⟨j,hit⟩ := List.mem_iff_getElem?.mp facts.1
  exact ⟨H,j,f,s,hit,facts.2.1,addr,chosen,selected_k_one input D H f s facts.1 facts.2.2.1 chosen,fresh⟩

#print axioms terminal_input
#print axioms query_read
#print axioms actual_carries_saves
#print axioms selected_k_one
#print axioms selected_cut
end AspisRR.Round163
end
