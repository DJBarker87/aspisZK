import AspisRR163Tail

set_option autoImplicit false
noncomputable section
namespace AspisRR.Round163
open FS FS2 AspisV8PairedCommitment AspisR1
open AspisV8R19.DuplexFrames AspisV8R19.SourceDuplexStep
open AspisV8R19.MemoizedProgramLaw AspisV8R19.OracleProgramOps
open AspisRR.Repaired AspisRR.Operational AspisRR.VisitTrace
open PVSim.Round23 PVSim.Round23.Provenance
open AspisRefine OraclePortStoredExperimentC4
attribute [local instance] Classical.propDecidable
attribute [local irreducible] Round163Core.indexedValue Round163Core.jointRun
  Round163Core.jointLog readAll inputs sample callCode campaign indexedValue jointRun jointLog


open Round77 Round98

def terminalTrace (input : Input) (D : LiteralByteProtocol.Decoder) (H : Bytes → State) :=
  Round154.Toy.finish (outcome input (secondTrack H).2.1 (H probe)) (terminal input D H)

theorem terminal_cut (input : Input) (D : LiteralByteProtocol.Decoder) (H : Bytes → State)
    (f : Round72.QueryCut)
    (mem : f ∈ Round72.cuts H (terminalTrace input D H) (prefixLog H)
      (run H (campaign input D)).2.2.2) :
    f ∈ Round72.cuts H (campaign input D) [] [] ∧ f.origin = .verifier ∧
      f.beforeCalls = (run H (campaign input D)).2.2.2 ∧
      ∀ av ∈ (secondTrack H).1, av ∈ f.beforeLog := by
  have props := Round154.Toy.finish_cuts H (outcome input (secondTrack H).2.1 (H probe)) (terminal input D H)
    (prefixLog H) (run H (campaign input D)).2.2.2 f mem
  refine ⟨?_,props.2,props.1,?_⟩
  · have shape : campaign input D = VisitTrace.experiment D AspisR33.dV_aspisR33 (prelude input) := by
      unfold campaign prelude
      rfl
    rw [shape]
    apply suffix_cut H (prelude input) D f
    simpa only [(prelude_actual input H).1,(prelude_actual input H).2,terminalTrace,terminal,
      shape] using mem
  · intro av hav
    obtain ⟨tail,split⟩ := (Round72.cut_prefix H (terminalTrace input D H) (prefixLog H)
      (run H (campaign input D)).2.2.2 f mem).1
    have cutlen : (prefixLog H).length ≤ f.beforeLog.length := by
      obtain ⟨j,hit⟩ := List.mem_iff_getElem?.mp mem
      have len := (Round73.indexed_cut H (terminalTrace input D H) (prefixLog H)
        (run H (campaign input D)).2.2.2 j f hit).1
      omega
    have takes := congrArg (fun xs : List (Bytes × State) => xs.take (prefixLog H).length) split
    simp only [List.take_append_of_le_length (le_refl (prefixLog H).length),List.take_length,
      List.take_append_of_le_length cutlen] at takes
    have avpre : av ∈ prefixLog H := by simp [prefixLog,hav]
    rw [takes] at avpre
    exact List.mem_of_mem_take avpre

def queryAddress (H : Bytes → State) : Bytes := Fixed.challengeInput
  (buildState H Round155.fixedPublic (indexedValue (base 1) H 18 0) Round87.payload 64)

theorem source_sub (input : Input) (D : LiteralByteProtocol.Decoder) (H : Bytes → State)
    (b : Nat) (hb : b ≤ 1) : ∀ av ∈ jointLog (base b) 18 H Round155.fixedPublic,
      av ∈ (run H (campaign input D)).1 := by
  intro av mem
  have casesB : b = 0 ∨ b = 1 := by omega
  rw [(actual input D H).1]
  simp only [List.mem_append]
  rcases casesB with rfl | rfl
  · exact Or.inl (Or.inl (Or.inl (Or.inr (by rwa [(tracked_source H).1]))))
  · exact Or.inl (Or.inr (by rwa [(tracked_source H).2.1]))

theorem derive_length (a i : Nat) : (derive a i).length = 138 := by
  simp only [derive,List.length_append,bytes_length,List.length_replicate]
  norm_num [Round84.privateTag]

theorem sample_no_challenge (H : Bytes → State) (a : Nat) (s v : State) :
    (Fixed.challengeInput s,v) ∉ sampleLog H a := by
  intro mem
  simp only [sampleLog,List.mem_append,List.mem_map,List.mem_singleton] at mem
  rcases mem with ⟨q,mem,eq⟩ | eq
  · rw [inputs] at mem
    obtain ⟨i,rfl⟩ := List.mem_ofFn.mp mem
    have len := congrArg (fun q : Bytes × State => q.1.length) eq
    simp only [derive_length,Fixed.challengeInput,List.length_append,bytes_length,List.length_singleton] at len
    omega
  · have len := congrArg (fun q : Bytes × State => q.1.length) eq
    simp [Fixed.challengeInput,bytes_length] at len
theorem chain_sub (input : Input) (D : LiteralByteProtocol.Decoder) (H : Bytes → State)
    (b : Nat) (hb : b ≤ 1) : BuildRecorded H (run H (campaign input D)).1 Round155.fixedPublic
      (indexedValue (base b) H 18 0) Round87.payload 71 := by
  intro av mem
  apply source_sub input D H b hb av
  rw [jointLog,Round163Core.jointLog]
  apply List.mem_append_left
  apply List.mem_append_right
  simpa only [indexedValue] using mem

theorem prefix_fresh (input : Input) (D : LiteralByteProtocol.Decoder) (H : Bytes → State) (iv : State)
    (clean : ¬ BinCombinedMerkleCollision.Coll iv Q
      (eval H (erase (campaign input D)))) : ∀ v, (queryAddress H,v) ∉ prefixLog H := by
  have logEq : (run H (campaign input D)).1 = (eval H (erase (campaign input D))).1 := congrArg Prod.fst (run_projection H (campaign input D))
  have consistent : ∀ av ∈ (run H (campaign input D)).1, av.2 = H av.1 := by
    rw [logEq]
    exact FS.eval_consistent H _
  have cap : firstReads emptyTable (run H (campaign input D)).1 ≤ Q := by
    rw [logEq]; exact budget input D H
  have distinct (b : Nat) (hb : b ≤ 1) : queryAddress H ≠ Fixed.challengeInput
      (buildState H Round155.fixedPublic (indexedValue (base b) H 18 0) Round87.payload 71) := by
    intro eq
    have left := Round157.block_chain H Round155.fixedPublic (indexedValue (base 1) H 18 0)
      _ (chain_sub input D H 1 (by omega)) 0 (by omega)
    have right := Round157.block_chain H Round155.fixedPublic (indexedValue (base b) H 18 0)
      _ (chain_sub input D H b hb) 7 (by omega)
    change Round110.PrefixChain (run H (campaign input D)).1 (queryAddress H) 0 at left
    rw [← eq] at right
    have same := Round110.prefixChain_unique H iv _ (eval H (erase (campaign input D)))
      (run H (campaign input D)).1 (by intro av hav; rwa [← logEq])
      (FS.eval_consistent H _) (budget input D H) clean (queryAddress H) (0:Fin 8) (7:Fin 8) left right
    have bad := congrArg Fin.val same
    norm_num at bad
  have lengths (b i : Nat) : queryAddress H ≠ indexedAddress (base b) H i := by
    intro eq
    have len := congrArg List.length eq
    simp only [queryAddress,Fixed.challengeInput,List.length_append,List.length_singleton,
      bytes_length,address_length] at len
    omega
  have noJoint (b : Nat) (hb : b ≤ 1) (v : State) :
      (queryAddress H,v) ∉ jointLog (base b) 18 H Round155.fixedPublic := by
    intro mem
    simp only [jointLog,Round163Core.jointLog,List.mem_append,List.mem_cons,List.not_mem_nil,or_false] at mem
    rcases mem with (tree | chain) | (final | leaf | leaf)
    · exact indexed_no_challenge (base b) H 18 Round155.fixedPublic _ v tree
    · exact build_no_challenge H Round155.fixedPublic _ Round87.payload 71 _ v chain
    · apply distinct b hb
      simpa only [indexedValue] using congrArg Prod.fst final
    · exact lengths b 0 (congrArg Prod.fst leaf)
    · exact lengths b 1 (congrArg Prod.fst leaf)
  intro v mem
  simp only [prefixLog,List.mem_append,List.mem_singleton] at mem
  rcases mem with (((hSampleA | hFirst) | hSampleB) | hSecond) | hProbe
  · exact sample_no_challenge H 0 _ v hSampleA
  · exact noJoint 0 (by omega) v (by rwa [← (tracked_source H).1])
  · exact sample_no_challenge H 1 _ v hSampleB
  · exact noJoint 1 (by omega) v (by rwa [← (tracked_source H).2.1])
  · have len := congrArg (fun q : Bytes × State => q.1.length) hProbe
    simp only [queryAddress,probe,Round157.probe,Round157.indexedAddress,
      Round157.indexedLeaf,Round89.uniformLeaf,Leaf.address,Fixed.saltedLeafAddress,
      BinMerkle32Leaf.leafInput,Fixed.challengeInput,List.length_cons,List.length_nil,
      List.length_append,List.length_replicate,bytes_length] at len
    omega

theorem eligible_cut (input : Input) (D : LiteralByteProtocol.Decoder) (H : Bytes → State) (iv : State)
    (clean : ¬ BinCombinedMerkleCollision.Coll iv Q
      (eval H (erase (campaign input D))))
    (f : Round72.QueryCut)
    (mem : f ∈ Round72.cuts H (terminalTrace input D H) (prefixLog H) (run H (campaign input D)).2.2.2)
    (addr : f.address = queryAddress H) (fresh : ∀ v, (f.address,v) ∉ f.beforeLog) :
    ∃ s, Round110.selector (Round105.prefixOfCut f) = some s := by
  have tf := terminal_cut input D H f mem
  have sub : ∀ av ∈ f.beforeLog, av ∈ (run H (campaign input D)).1 := by
    obtain ⟨tail,split⟩ := (Round72.cut_prefix H (campaign input D) [] [] f tf.1).1
    intro av hav
    rw [show (run H (campaign input D)).1 = f.beforeLog ++ (f.address,f.answer)::tail by simpa using split]
    exact List.mem_append_left _ hav
  have logEq : (run H (campaign input D)).1 = (eval H (erase (campaign input D))).1 := congrArg Prod.fst (run_projection H (campaign input D))
  have consistent : ∀ av ∈ (run H (campaign input D)).1, av.2 = H av.1 := by
    rw [logEq]; exact FS.eval_consistent H _
  have cap : firstReads emptyTable (run H (campaign input D)).1 ≤ Q := by
    rw [logEq]; exact budget input D H
  have cp := fun av hav => consistent av (sub av hav)
  have inj := prefix_injective H iv _ (run H (campaign input D)).1 f.beforeLog sub consistent cap
    (by simpa only [logEq,BinCombinedMerkleCollision.Coll,BinRawByteCollisionTargets.event] using clean)
  have rec71 : BuildRecorded H f.beforeLog Round155.fixedPublic
      (indexedValue (base 1) H 18 0) Round87.payload 71 := by
    intro av hav
    apply tf.2.2.2 av
    rw [(tracked_source H).2.1,jointLog,Round163Core.jointLog]
    apply List.mem_append_left
    apply List.mem_append_right
    simpa only [indexedValue] using hav
  have rec64 : BuildRecorded H f.beforeLog Round155.fixedPublic
      (indexedValue (base 1) H 18 0) Round87.payload 64 := by
    intro av hav
    exact rec71 av (Round157.build_mono H _ _ _ 64 71 (by omega) av hav)
  have decoded : Round103.decodeRootAt f.beforeLog f.address 0 0 =
      some (indexedValue (base 1) H 18 0) := by
    rw [addr]
    change decodeRoot f.beforeLog (queryAddress H) 0 = _
    exact decodeRoot_build H f.beforeLog Round155.fixedPublic _ Round87.payload 0 _ cp inj rec64
      (by norm_num [rootPhase]) (initial_root _ _)
  have own : ∃ owner, Round96.OwnerAt ((Round105.prefixOfCut f).past)
      (indexedValue (base 1) H 18 0) owner := by
    refine ⟨(1,(base 1).instanceId,.C1),Round155.fixedPublic,nextHistory H,(secondTrack H).2.1,?_,?_,?_⟩
    · simp only [Round105.prefixOfCut,tf.2.2.1,(actual input D H).2.2,List.map_cons,List.map_nil,
        List.getElem?_cons_succ,List.getElem?_cons_zero,Round57.invocationData]
    · rw [(tracked_source H).2.2.2]
      exact joint_root_drawn (base 1) H 17 _ _ (histories_agree H).2 _
    · rw [(tracked_source H).2.2.2]
      exact ⟨Round89.cellCount 18,18,_,joint_marker (base 1) 18 H Round155.fixedPublic⟩
  obtain ⟨owner,chosen,_⟩ := Round96.selectOwner_exists _ _ own
  have eligible : Round110.Eligible' (Round105.prefixOfCut f) ⟨0,0,_,owner⟩ :=
    ⟨⟨fresh,decoded,chosen⟩,by
      change Round110.PrefixChain f.beforeLog f.address 0
      rw [addr]
      exact Round157.block_chain H _ _ _ rec71 0 (by omega)⟩
  obtain ⟨s,chosen,_⟩ := Round110.selector_exists _ ⟨_,eligible⟩
  exact ⟨s,chosen⟩

#print axioms terminal_cut
#print axioms source_sub
#print axioms derive_length
#print axioms sample_no_challenge
#print axioms chain_sub
#print axioms prefix_fresh
#print axioms eligible_cut
end AspisRR.Round163
end
