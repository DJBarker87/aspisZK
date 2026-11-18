import AspisRR157CutShape

set_option autoImplicit false
noncomputable section
namespace AspisRR.Round157
open FS FS2 AspisV8PairedCommitment AspisR1
open AspisV8R19.DuplexFrames AspisV8R19.SourceDuplexStep
open AspisV8R19.MemoizedProgramLaw AspisV8R19.OracleProgramOps
open AspisRR.Repaired AspisRR.Operational AspisRR.VisitTrace
open PVSim.Round23 PVSim.Round23.Provenance
attribute [local instance] Classical.propDecidable

open Round77 Round98
attribute [local irreducible] indexedValue indexedLog indexedEvents indexedBuild jointLog jointRun buildState

def queryAddress (H : Bytes → State) : Bytes := Fixed.challengeInput
  (buildState H Round155.fixedPublic (indexedValue (base 1) H 18 0) Round87.payload 64)

theorem source_sub (D : LiteralByteProtocol.Decoder) (H : Bytes → State)
    (b : Nat) (hb : b ≤ 1) : ∀ av ∈ jointLog (base b) 18 H Round155.fixedPublic,
      av ∈ (run H (campaign D)).1 := by
  intro av mem
  have casesB : b = 0 ∨ b = 1 := by omega
  rw [(actual D H).1]
  simp only [List.append_assoc]
  rcases casesB with rfl | rfl
  · rw [← (tracked_source H).1] at mem
    exact List.mem_cons_of_mem _ (List.mem_append_left _ mem)
  · rw [← (tracked_source H).2.1] at mem
    exact List.mem_cons_of_mem _ (List.mem_append_right _
      (List.mem_cons_of_mem _ (List.mem_append_left _ mem)))

theorem chain_sub (D : LiteralByteProtocol.Decoder) (H : Bytes → State)
    (b : Nat) (hb : b ≤ 1) : BuildRecorded H (run H (campaign D)).1 Round155.fixedPublic
      (indexedValue (base b) H 18 0) Round87.payload 71 := by
  intro av mem
  apply source_sub D H b hb av
  rw [jointLog]
  exact List.mem_append_left _ (List.mem_append_right _ mem)

theorem prefix_fresh (D : LiteralByteProtocol.Decoder) (H : Bytes → State) (iv : State)
    (clean : ¬ BinCombinedMerkleCollision.Coll iv (2*Round89.cellCount 18+1264)
      (eval H (erase (campaign D)))) : ∀ v, (queryAddress H,v) ∉ prefixLog H := by
  have logEq : (run H (campaign D)).1 = (eval H (erase (campaign D))).1 := congrArg Prod.fst (run_projection H (campaign D))
  have consistent : ∀ av ∈ (run H (campaign D)).1, av.2 = H av.1 := by
    rw [logEq]
    exact FS.eval_consistent H _
  have cap : firstReads emptyTable (run H (campaign D)).1 ≤ 2*Round89.cellCount 18+1264 := by
    rw [logEq]; exact budget D H
  have distinct (b : Nat) (hb : b ≤ 1) : queryAddress H ≠ Fixed.challengeInput
      (buildState H Round155.fixedPublic (indexedValue (base b) H 18 0) Round87.payload 71) := by
    intro eq
    have left := block_chain H Round155.fixedPublic (indexedValue (base 1) H 18 0)
      _ (chain_sub D H 1 (by omega)) 0 (by omega)
    have right := block_chain H Round155.fixedPublic (indexedValue (base b) H 18 0)
      _ (chain_sub D H b hb) 7 (by omega)
    change Round110.PrefixChain (run H (campaign D)).1 (queryAddress H) 0 at left
    rw [← eq] at right
    have same := Round110.prefixChain_unique H iv _ (eval H (erase (campaign D)))
      (run H (campaign D)).1 (by intro av hav; rwa [← logEq])
      (FS.eval_consistent H _) (budget D H) clean (queryAddress H) (0:Fin 8) (7:Fin 8) left right
    have bad := congrArg Fin.val same
    norm_num at bad
  have lengths (b i : Nat) : queryAddress H ≠ indexedAddress (base b) i := by
    intro eq
    have len := congrArg List.length eq
    change (bytes _ ++ [1]).length =
      ([16,Round84.treeTag .C1] ++ List.replicate 480 0 ++ bytes (salt (base b) i)).length at len
    simp only [List.length_append,List.length_cons,List.length_nil,List.length_replicate,bytes_length] at len
    omega
  have noJoint (b : Nat) (hb : b ≤ 1) (v : State) :
      (queryAddress H,v) ∉ jointLog (base b) 18 H Round155.fixedPublic := by
    intro mem
    simp only [jointLog,List.mem_append,List.mem_cons,List.not_mem_nil,or_false] at mem
    rcases mem with (tree | chain) | (final | leaf | leaf)
    · exact indexed_no_challenge (base b) H 18 Round155.fixedPublic _ v tree
    · exact build_no_challenge H Round155.fixedPublic _ Round87.payload 71 _ v chain
    · exact distinct b hb (congrArg Prod.fst final)
    · exact lengths b 0 (congrArg Prod.fst leaf)
    · exact lengths b 1 (congrArg Prod.fst leaf)
  intro v mem
  simp only [prefixLog,List.cons_append,List.append_assoc,List.mem_cons,List.mem_append,List.not_mem_nil,or_false] at mem
  rcases mem with hEmptyA | hFirst | hEmptyB | hSecond | hProbe
  · have len := congrArg (fun q : Bytes × State => q.1.length) hEmptyA
    simp [queryAddress,Fixed.challengeInput,bytes_length] at len
  · exact noJoint 0 (by omega) v (by rwa [← (tracked_source H).1])
  · have len := congrArg (fun q : Bytes × State => q.1.length) hEmptyB
    simp [queryAddress,Fixed.challengeInput,bytes_length] at len
  · exact noJoint 1 (by omega) v (by rwa [← (tracked_source H).2.1])
  · exact lengths 0 0 (congrArg Prod.fst hProbe)

theorem eligible_cut (D : LiteralByteProtocol.Decoder) (H : Bytes → State) (iv : State)
    (clean : ¬ BinCombinedMerkleCollision.Coll iv (2*Round89.cellCount 18+1264)
      (eval H (erase (campaign D))))
    (f : Round72.QueryCut)
    (mem : f ∈ Round72.cuts H (terminalTrace D H) (prefixLog H) (run H (campaign D)).2.2.2)
    (addr : f.address = queryAddress H) (fresh : ∀ v, (f.address,v) ∉ f.beforeLog) :
    ∃ s, Round110.selector (Round105.prefixOfCut f) = some s := by
  have tf := terminal_cut D H f mem
  have sub : ∀ av ∈ f.beforeLog, av ∈ (run H (campaign D)).1 := by
    obtain ⟨tail,split⟩ := (Round72.cut_prefix H (campaign D) [] [] f tf.1).1
    intro av hav
    rw [show (run H (campaign D)).1 = f.beforeLog ++ (f.address,f.answer)::tail by simpa using split]
    exact List.mem_append_left _ hav
  have logEq : (run H (campaign D)).1 = (eval H (erase (campaign D))).1 := congrArg Prod.fst (run_projection H (campaign D))
  have consistent : ∀ av ∈ (run H (campaign D)).1, av.2 = H av.1 := by
    rw [logEq]; exact FS.eval_consistent H _
  have cap : firstReads emptyTable (run H (campaign D)).1 ≤ 2*Round89.cellCount 18+1264 := by
    rw [logEq]; exact budget D H
  have cp := fun av hav => consistent av (sub av hav)
  have inj := prefix_injective H iv _ (run H (campaign D)).1 f.beforeLog sub consistent cap
    (by simpa only [logEq,BinCombinedMerkleCollision.Coll,BinRawByteCollisionTargets.event] using clean)
  have rec71 : BuildRecorded H f.beforeLog Round155.fixedPublic
      (indexedValue (base 1) H 18 0) Round87.payload 71 := by
    intro av hav
    apply tf.2.2.2 av
    rw [(tracked_source H).2.1,jointLog]
    exact List.mem_append_left _ (List.mem_append_right _ hav)
  have rec64 : BuildRecorded H f.beforeLog Round155.fixedPublic
      (indexedValue (base 1) H 18 0) Round87.payload 64 := by
    intro av hav
    exact rec71 av (build_mono H _ _ _ 64 71 (by omega) av hav)
  have decoded : Round103.decodeRootAt f.beforeLog f.address 0 0 =
      some (indexedValue (base 1) H 18 0) := by
    rw [addr]
    change decodeRoot f.beforeLog (queryAddress H) 0 = _
    exact decodeRoot_build H f.beforeLog Round155.fixedPublic _ Round87.payload 0 _ cp inj rec64
      (by norm_num [rootPhase]) (initial_root _ _)
  have own : ∃ owner, Round96.OwnerAt ((Round105.prefixOfCut f).past)
      (indexedValue (base 1) H 18 0) owner := by
    refine ⟨(1,(base 1).instanceId,.C1),Round155.fixedPublic,nextHistory H,(secondTrack H).2.1,?_,?_,?_⟩
    · simp only [Round105.prefixOfCut,tf.2.2.1,(actual D H).2.2,List.map_cons,List.map_nil,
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
      exact block_chain H _ _ _ rec71 0 (by omega)⟩
  obtain ⟨s,chosen,_⟩ := Round110.selector_exists _ ⟨_,eligible⟩
  exact ⟨s,chosen⟩

#print axioms source_sub
#print axioms chain_sub
#print axioms prefix_fresh
#print axioms eligible_cut
end AspisRR.Round157
end
