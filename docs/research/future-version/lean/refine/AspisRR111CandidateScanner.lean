import AspisRR111PrefixScanner

/-! All root kinds at the same actual query cut. This reuses the accepted
Round103 decoder; it does not identify the selector's guessed block. -/
set_option autoImplicit false
noncomputable section
namespace AspisRR.Round111
open FS FS2 FS2.Duplex AspisR1
open AspisV8R19.DuplexFrames AspisV8R19.SourceDuplexStep
open AspisV8R19.MemoizedProgramLaw AspisV8R19.OracleProgramOps
open AspisRR.Repaired AspisRR.VisitTrace Round77 Round51
open PVSim.Round23 PVSim.Round23.Provenance
open OraclePortStoredExperimentC4 OraclePortCompactDraft OraclePortSelectedDraft OraclePortBatchDraft
attribute [local instance] Classical.propDecidable

/-- At an actual candidate coordinate, decode ALL root kinds in that cut's
strict prefix. The address and cut are local deterministic interfaces, not
assumptions exported by the earliest-cut residual theorem. -/
theorem candidate_cut_scanner (H : Bytes → State) (G : Trace SRun Outcome)
    (D : LiteralByteProtocol.Decoder) (iv : State) (Q : Nat)
    (p : Parsed) (q : Fin 22 → Fin 262144) (kind k : Nat) (v : Invocation SRun) :
    let T := VisitTrace.experiment D AspisR33.dV_aspisR33 G
    let z := run H T
    (eval H (erase T)).2.2 = true →
    Round56.Candidate D z p q kind k v →
    firstReads emptyTable z.1 ≤ Q → ¬ Round56.Collision iv Q z →
    ∀ (j : Nat) (f : Round72.QueryCut), (Round72.cuts H T [] [])[j]? = some f →
    ∀ d : Fin 8,
      f.address = actualQueryInput D (Round56.oracle z) z.2.1.1.forgery d.val →
    ∀ S : Finset (Fin 262144), Round96.rawChoice q ⊆ S →
    ChainInside (Round56.oracle z) f.beforeLog f.address d.val S := by
  intro T z accepted candidate budget noCollision j f atCut d address S covered
  let J := Round56.oracle z
  have sameRun : run J T = z := Round37.replay_run T H
  have proj := run_projection J T
  rw [sameRun] at proj
  let P := erase G
  let F := forgeryProgram P
  have full : AspisR33.Run.run40 D F J = (z.1,(z.2.1.1.forgery,z.2.1.2)) := by
    rw [AspisRR.Round51.accepted_projection]
    rw [← erase_experiment]
    exact congrArg (fun r => (r.1,(r.2.1.forgery,r.2.2))) proj.symm
  have inputEq : AspisR33.Run.input F J = z.2.1.1.forgery := by
    have out : (eval J P).2 = z.2.1.1 := by
      have h := congrArg (fun r => r.2.1) proj.symm
      simpa only [T,erase_experiment,AspisRR.experiment,eval_bind,eval,P] using h
    simpa only [AspisR33.Run.input,F,forgeryProgram,eval_bind,eval,out]
  have acceptJ : (AspisR33.Run.run40 D F J).2.2 = true := by
    rw [full]
    have ph := run_projection H T
    exact (congrArg (fun r => r.2.2) ph).trans accepted
  obtain ⟨_,_,p',q',ii,hp,hq,_,_,_⟩ := AspisR33.accepted_detailsSR33 _ _ _ J
    (AspisR33.Run.accepted40 D F J acceptJ)
  have psame : p' = p := by
    apply Option.some.inj
    have parse := (AspisOneTx.parsedS _ _ p' hp).1
    rw [inputEq] at parse
    exact parse.symm.trans candidate.1
  subst p'
  have qsame : q' = q := by
    apply Option.some.inj
    have decoded : Round56.queries D z = some q' := by
      simpa only [Round56.queries,J,← inputEq] using hq
    exact decoded.symm.trans candidate.2.1
  subst q'
  obtain ⟨tail,split⟩ := (Round72.cut_prefix H T [] [] f (List.mem_of_getElem? atCut)).1
  have whole : z.1 = f.beforeLog ++ (f.address,f.answer)::tail := by simpa using split
  have decoded := accepted_prefix_scanner D F J iv Q acceptJ p q hp hq
    (by rw [full]; exact budget) (by rw [full]; exact noCollision)
    d.val d.isLt f.beforeLog tail f.answer
    (by rw [full,inputEq]; simpa only [address] using whole) S covered
  simpa only [inputEq,address] using decoded

#print axioms candidate_cut_scanner
end AspisRR.Round111
end
