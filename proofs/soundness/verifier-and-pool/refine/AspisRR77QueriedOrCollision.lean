import AspisRR77QueryReceipts
import AspisRR77ActualCalls

/-! Obligation 8's honest/simulator input-binding exclusion on the actual
experiment. This is conditional operational-model mathematics; client
conformance, the pre-answer selector and prior-cut coverage remain open. -/
set_option autoImplicit false
noncomputable section
namespace AspisRR.Round77
open FS FS2 FS2.Duplex
open AspisV8R19.DuplexFrames AspisV8R19.SourceDuplexStep
open AspisV8R19.MemoizedProgramLaw AspisV8R19.OracleProgramOps
open AspisRR.Repaired AspisRR.Operational AspisRR.VisitTrace
open PVSim.Round23 PVSim.Round23.Provenance
open AspisR1 OraclePortStoredExperimentC4
open AspisRR.Round51

/-- For every actual completed honest/simulator call, every one of the eight
accepted Q22 operands, and every matching challenge read in that call, the
accepted statement is queried or the EXISTING shared-log Coll occurs.
Call membership and the matching read are the antecedent being classified;
no prefix, matching phase, queried membership or injection fact is assumed. -/
theorem queried_or_collision (H : Bytes → State) (iv : State) (n c Q : Nat)
    (sample : Nat → Fin n → Program Bytes State Public)
    (code : Fin n → Public → History → Program Bytes State (JointCall SRun))
    (provider : ChronologicalProviderFixed n c code)
    (honest : HonestCodeWellFormed4 code)
    (nc pc : Nat → Fin n) (adv : Adversary) (D : LiteralByteProtocol.Decoder) :
    let G := VisitTrace.game sample code nc pc adv 0 [] [] 0 ⟨(fun _ => none),[],[]⟩
    let T := VisitTrace.experiment D AspisR33.dV_aspisR33 G
    let r := eval H (VisitTrace.erase T)
    (∀ K, FS.firstReads (fun _ => none) (eval K (VisitTrace.erase T)).1 ≤ Q) →
    r.2.2 = true →
    ∀ (v : Invocation SRun), v ∈ (VisitTrace.run H T).2.2.2 →
    ∀ (d : Nat), d < 8 → ∀ (i : Nat) (answer : State),
      v.call.log[i]? = some (actualQueryInput D H r.2.1.forgery d,answer) →
      r.2.1.forgery.statement ∈ r.2.1.queried ∨ BinCombinedMerkleCollision.Coll iv Q r := by
  intro G T r budget accepted v member d hd i answer read
  have projection := VisitTrace.run_projection H T
  have whole : (VisitTrace.run H T).1 = r.1 := congrArg Prod.fst projection
  have output : (VisitTrace.run H T).2.1 = r.2 := congrArg Prod.snd projection
  have initialAgree : TableAgrees H (fun _ : Bytes => (none : Option State)) := by
    intro a w hit; cases hit
  have named := named_experiment H D AspisR33.dV_aspisR33 G []
    (named_game H sample code nc pc adv 0 [] [] 0 ⟨(fun _ => none),[],[]⟩)
  have served := named_member H (fun o : Outcome × Bool => o.1.queried) [] T named v member
  rw [output] at served
  have executed := executed_experiment H code D AspisR33.dV_aspisR33 G
    (executed_game H n c sample code provider nc pc adv 0 [] [] 0 ⟨(fun _ => none),[],[]⟩ initialAgree)
  obtain ⟨seed,agree,callEq,logEq⟩ := executed_member H code T executed v member
  have chained := honest.2 seed v.publicInput v.history H
  rw [complete_agrees H v.history.table agree,logEq] at chained
  let s := queryState D H r.2.1.forgery.statement r.2.1.forgery.proof
    (queryPayload r.2.1.forgery.proof) d
  change v.call.log[i]? = some (Fixed.challengeInput s,answer) at read
  obtain ⟨c2,q,m,k,phase,earlier,rightChain⟩ := chained i s answer read
  have aligned := aligned_experiment H D AspisR33.dV_aspisR33 G []
    (aligned_game H n c sample code provider nc pc adv 0 [] [] 0 ⟨(fun _ => none),[],[]⟩ initialAgree)
  have split := invocation_decomposition H T [] aligned v member
  have rightMem : ∀ av ∈ v.call.log, av ∈ r.1 := by
    intro av mem
    rw [← whole]
    have eq : (VisitTrace.run H T).1 = v.history.log ++ v.call.log ++ v.after := by
      simpa only [List.nil_append] using split
    rw [eq]
    simp only [List.mem_append]
    exact Or.inl (Or.inr mem)
  let P := VisitTrace.erase G
  let F := forgeryProgram P
  have runEq : r = eval H (AspisRR.experiment D AspisR33.dV_aspisR33 P) := by
    change eval H (VisitTrace.erase (VisitTrace.experiment D AspisR33.dV_aspisR33 G)) = _
    rw [VisitTrace.erase_experiment]
  have full : AspisR33.Run.run40 D F H = (r.1,(r.2.1.forgery,r.2.2)) := by
    rw [accepted_projection]
    rw [← runEq]
  have outcome : r.2.1 = (eval H P).2 := by
    rw [runEq]
    simp only [AspisRR.experiment,eval_bind,eval]
  have inputEq : AspisR33.Run.input F H = r.2.1.forgery := by
    simp only [AspisR33.Run.input,F,forgeryProgram,eval_bind,eval]
    rw [← outcome]
  have accept40 : (AspisR33.Run.run40 D F H).2.2 = true := by
    rw [full]; exact accepted
  obtain ⟨c1,p,leftMem,operandEq⟩ := accepted_query_receipts D F H accept40 d (by omega)
  rw [full,inputEq] at leftMem
  rw [inputEq] at operandEq
  have consistent : ∀ av ∈ r.1, av.2 = H av.1 := FS.eval_consistent H _
  have leftChain := build_chain H r.2.1.forgery.statement c1 p (64+d) (by omega)
  have same : Fixed.challengeInput (buildState H r.2.1.forgery.statement c1 p (64+d)) =
      Fixed.challengeInput s := operandEq.symm
  have bound := query_binding iv Q H r consistent (budget H)
    r.2.1.forgery.statement v.publicInput
    (buildLog H r.2.1.forgery.statement c1 p (64+d)) v.call.log
    leftMem rightMem c1 c2 p q d (64+d) k m
    (buildState H r.2.1.forgery.statement c1 p (64+d)) s
    (by omega) leftChain rightChain phase same
  rcases bound with statements | collision
  · left
    rw [statements]
    exact served
  · exact Or.inr collision

#print axioms queried_or_collision
end AspisRR.Round77
end
