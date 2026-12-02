import AspisRR163Tail

/-! Variable-trace cut facts. Concrete height-18 trees are never reduced here. -/
set_option autoImplicit false
noncomputable section
namespace AspisRR.Round163CutsS7Core
open FS FS2 AspisV8PairedCommitment AspisR1
open AspisV8R19.DuplexFrames AspisV8R19.SourceDuplexStep
open AspisV8R19.MemoizedProgramLaw AspisV8R19.OracleProgramOps
open AspisRR.Repaired AspisRR.Operational AspisRR.VisitTrace
open PVSim.Round23 PVSim.Round23.Provenance
open Round77 Round98
attribute [local instance] Classical.propDecidable

variable {O : Type}

theorem log_eq (H : Bytes → State) (P : Trace SRun O) :
    (run H P).1 = (eval H (erase P)).1 :=
  congrArg Prod.fst (run_projection H P)

theorem consistent (H : Bytes → State) (P : Trace SRun O) :
    ∀ av ∈ (run H P).1, av.2 = H av.1 := by
  rw [log_eq H P]
  exact FS.eval_consistent H _

theorem cut_sub (H : Bytes → State) (P : Trace SRun O) (f : Round72.QueryCut)
    (mem : f ∈ Round72.cuts H P [] []) :
    ∀ av ∈ f.beforeLog, av ∈ (run H P).1 := by
  obtain ⟨tail,split⟩ := (Round72.cut_prefix H P [] [] f mem).1
  intro av hav
  rw [show (run H P).1 = f.beforeLog ++ (f.address,f.answer)::tail by simpa using split]
  exact List.mem_append_left _ hav

theorem chain_distinct (H : Bytes → State) (iv : State) (Q : Nat)
    (P : Trace SRun O) (cap : firstReads emptyTable (eval H (erase P)).1 ≤ Q)
    (clean : ¬ BinCombinedMerkleCollision.Coll iv Q (eval H (erase P)))
    (a b : Bytes) (left : Round110.PrefixChain (run H P).1 a 0)
    (right : Round110.PrefixChain (run H P).1 b 7) : a ≠ b := by
  intro eq
  rw [← eq] at right
  have same := Round110.prefixChain_unique H iv Q (eval H (erase P))
    (run H P).1 (by intro av hav; rwa [← log_eq H P])
    (FS.eval_consistent H _) cap clean a (0:Fin 8) (7:Fin 8) left right
  have bad := congrArg Fin.val same
  norm_num at bad

theorem second_owner (f : Round72.QueryCut) (v0 v1 : Invocation SRun)
    (past : f.beforeCalls = [v0,v1]) (root : State) (id : CommitmentId) (tree : Tree)
    (drawn : root ∈ (Round47.drawn v1.publicInput v1.history v1.call).roots)
    (inst : Round56.Instance v1 id tree root) :
    ∃ owner, Round96.OwnerAt (Round105.prefixOfCut f).past root owner := by
  refine ⟨(1,id,tree),v1.publicInput,v1.history,v1.call,?_,drawn,?_⟩
  · simp only [Round105.prefixOfCut,past,List.map_cons,List.map_nil,
      List.getElem?_cons_succ,List.getElem?_cons_zero,Round57.invocationData]
  · exact inst

theorem eligible (H : Bytes → State) (iv : State) (Q : Nat)
    (P : Trace SRun O) (cap : firstReads emptyTable (eval H (erase P)).1 ≤ Q)
    (clean : ¬ BinCombinedMerkleCollision.Coll iv Q (eval H (erase P)))
    (f : Round72.QueryCut) (mem : f ∈ Round72.cuts H P [] [])
    (x : Public) (root : State)
    (addr : f.address = Fixed.challengeInput (buildState H x root Round87.payload 64))
    (fresh : ∀ v, (f.address,v) ∉ f.beforeLog)
    (rec71 : BuildRecorded H f.beforeLog x root Round87.payload 71)
    (own : ∃ owner, Round96.OwnerAt (Round105.prefixOfCut f).past root owner) :
    ∃ s, Round110.selector (Round105.prefixOfCut f) = some s := by
  have sub := cut_sub H P f mem
  have cp := fun av hav => consistent H P av (sub av hav)
  have runCap : firstReads emptyTable (run H P).1 ≤ Q := by rw [log_eq]; exact cap
  have inj := prefix_injective H iv Q (run H P).1 f.beforeLog sub (consistent H P) runCap
    (by simpa only [log_eq H P,BinCombinedMerkleCollision.Coll,BinRawByteCollisionTargets.event] using clean)
  have rec64 : BuildRecorded H f.beforeLog x root Round87.payload 64 := by
    intro av hav
    exact rec71 av (Round157.build_mono H _ _ _ 64 71 (by omega) av hav)
  have decoded : Round103.decodeRootAt f.beforeLog f.address 0 0 = some root := by
    rw [addr]
    change decodeRoot f.beforeLog (Fixed.challengeInput (buildState H x root Round87.payload 64)) 0 = _
    exact decodeRoot_build H f.beforeLog x root Round87.payload 0 _ cp inj rec64
      (by norm_num [rootPhase]) (initial_root _ _)
  obtain ⟨owner,chosen,_⟩ := Round96.selectOwner_exists _ _ own
  have eligible : Round110.Eligible' (Round105.prefixOfCut f) ⟨0,0,root,owner⟩ :=
    ⟨⟨fresh,decoded,chosen⟩,by
      change Round110.PrefixChain f.beforeLog f.address 0
      rw [addr]
      exact Round157.block_chain H _ _ _ rec71 0 (by omega)⟩
  obtain ⟨s,chosen,_⟩ := Round110.selector_exists _ ⟨_,eligible⟩
  exact ⟨s,chosen⟩

#print axioms log_eq
#print axioms consistent
#print axioms cut_sub
#print axioms chain_distinct
#print axioms second_owner
#print axioms eligible
end AspisRR.Round163CutsS7Core
end
