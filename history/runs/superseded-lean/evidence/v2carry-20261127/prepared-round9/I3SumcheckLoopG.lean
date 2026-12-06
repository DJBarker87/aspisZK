import I3SumcheckHonest
import I3SumcheckInvariant
import I3FeeBundlesS7
noncomputable section
namespace I3
open Aeneas Aeneas.Std Result ProverAspis PVQM31 Polynomial
open AspisV8R15.ExactTowerBase
set_option backward.isDefEq.respectTransparency false

theorem round_successor_value (round : U32) (hr : round.val < 10) :
    (U32.wrapping_add round 1#u32).val=round.val+1 := by
  rw [U32.wrapping_add_val_eq,UScalar.size_def]
  simp only [show (1#u32).val=1 from rfl,show UScalarTy.U32.numBits=32 from rfl]
  change (round.val+1)%4294967296=round.val+1
  omega

/-- Loop induction with the round polynomial abstracted: `P base round` is, by `hP`, the emitted
complete round oracle term.  The abstraction only keeps the induction's terms small. -/
theorem sumcheck_loop_generic
    {H T1 T2 : Type} (digest : aspis_core.digest.Digest32 H)
    (fn : core.ops.function.FnOnce T1 (aspis_core.field.QM31 × aspis_core.field.QM31)
      (core.result.Result (alloc.vec.Vec aspis_core.field.QM31) r1_wire.Error))
    (commit : host_semantic.Commitments T2)
    (columns : QColumns) (self : aspis_statement.pool_v1.pair_forest_semantic_terminal.r0.Public)
    (c : aspis_core.state_only_prefix.r0.Challenges) (eta : aspis_core.field.QM31)
    (coefficients : Array aspis_core.field.QM31 1024#usize)
    (platform : I1.PlatformWord64) (mapRow : StdArrayMapPointwise19) (cloneRow : StdRangeCloneUsize19)
    (sp : DigestPublic) (cpub : DigestPublicCanonicalS7 sp)
    (hsp : aspis_statement.pool_v1.pair_forest_semantic_terminal.r0.Public.semantic self=ok sp)
    (hcols : ColumnShape columns)
    (clambda : CanonQM31 c.lambda) (cchi : CanonQM31 c.chi) (ctheta : CanonQM31 c.theta)
    (cmu : CanonQM31 c.mu) (czc : ∀ q ∈ c.zc.val, CanonQM31 q)
    (ceta : CanonQM31 eta) (cd : ∀ q ∈ coefficients.val, CanonQM31 q)
    (ca : CanonM31 sp.asset_id) (cw : CanonM31 (core.option.Option.unwrap_or sp.withdrawal_amount 0#u32))
    (P : (Nat → QM31Exact) → U32 → Polynomial QM31Exact)
    (hP : ∀ base round, P base round=roundOracleTerm(sp,columns,c,eta,coefficients,base,round))
    (n : Nat) (round : U32) (transcript : r1_wire.SemanticTranscript H) (output : alloc.vec.Vec U8)
    (point : Array aspis_core.field.QM31 10#usize) (running : aspis_core.field.QM31)
    (hn : round.val+n=10)
    (cpoint : ∀ q ∈ point.val, CanonQM31 q) (cr : CanonQM31 running)
    (inv0 : n=0 → ∃ base : Nat → QM31Exact,
      (∀ i, i < 10 → (selectorLine base 9 i).eval (absQM31 point[9]!)=absQM31 point[i]!) ∧
      absQM31 running=(P base 9#u32).eval (absQM31 point[9]!))
    (inv1 : 0<n → absQM31 running=(P (fun i => absQM31 point[i]!) round).eval 0+
      (P (fun i => absQM31 point[i]!) round).eval 1)
    (honest : SumcheckHonest digest fn commit columns self c eta coefficients n round transcript output point) :
    ∃ pointF runningF transcriptF outputF,
      host_sumcheck.prove_sumcheck_loop digest (host_semantic.build_with_helper_mode.closure_3.Insts.CoreOpsFunctionFnMutTupleShared6ArrayQM3110ResultQM31Error digest fn commit)
        transcript output (columns,self,c,eta,coefficients) point running round=
        ok (.Ok (pointF,runningF),transcriptF,outputF) ∧
      (∀ q ∈ pointF.val, CanonQM31 q) ∧ CanonQM31 runningF ∧
      ∃ base : Nat → QM31Exact,
        (∀ i, i < 10 → (selectorLine base 9 i).eval (absQM31 pointF[9]!)=absQM31 pointF[i]!) ∧
        absQM31 runningF=(P base 9#u32).eval (absQM31 pointF[9]!) := by
  induction n generalizing round transcript output point running with
  | zero =>
    obtain ⟨out,captureOut,hcall⟩ := honest
    obtain ⟨base,epoint,er⟩ := inv0 rfl
    rw [hP] at er
    have hround : ¬round < 10#u32 := by
      intro h
      have h' : round.val < 10 := h
      omega
    have hbody := sumcheck_terminal_step digest fn commit columns self c eta coefficients point out captureOut
      platform mapRow cloneRow sp cpub hsp hcols cpoint clambda cchi ctheta cmu czc ceta cd ca cw
      base round hround epoint running cr er transcript output hcall
    refine ⟨point,running,transcript,output,?_,cpoint,cr,base,epoint,?_⟩
    · unfold host_sumcheck.prove_sumcheck_loop
      refine loop_done_step6 _ _ _ ?_
      exact hbody
    · rw [hP]
      exact er
  | succ n ih =>
    have hr : round.val < 10 := by omega
    obtain ⟨pointOut,values,coefficientsOut,boundary,captureOut,transcript',output',point',running',
      hsucc,hi,hb,htail,hcanon,hrest⟩ := honest
    have er := inv1 (Nat.succ_pos n)
    simp only [hP] at er
    obtain ⟨hbody,ecap,cp',cr',ch,er',eprefix'⟩ := sumcheck_round_step digest fn commit columns self c eta coefficients
      point captureOut platform mapRow cloneRow sp cpub hsp hcols cpoint clambda cchi ctheta cmu czc ceta cd ca cw
      (fun i => absQM31 point[i]!) round hr (fun i _ => rfl) pointOut values coefficientsOut hi
      transcript output running boundary cr er hb hsucc transcript' output' point' running' htail hcanon
    subst ecap
    have hR := round_successor_value round hr
    have inv0' : n=0 → ∃ base : Nat → QM31Exact,
        (∀ i, i < 10 → (selectorLine base 9 i).eval (absQM31 point'[9]!)=absQM31 point'[i]!) ∧
        absQM31 running'=(P base 9#u32).eval (absQM31 point'[9]!) := by
      intro hn0
      subst hn0
      obtain ⟨base2,e1,e2⟩ := sumcheck_terminal_invariant sp columns c eta coefficients (fun i => absQM31 point[i]!) round
        (UScalar.eq_of_val_eq (by
          have : round.val = 9 := by omega
          exact this.trans (show (9:Nat) = (9#u32).val from rfl))) point' running' ch er' eprefix'
      refine ⟨base2,e1,?_⟩
      rw [hP]
      exact e2
    have inv1' : 0<n → absQM31 running'=(P (fun i => absQM31 point'[i]!) (U32.wrapping_add round 1#u32)).eval 0+
        (P (fun i => absQM31 point'[i]!) (U32.wrapping_add round 1#u32)).eval 1 := by
      intro hn1
      have hnn : ∃ n', n=n'+1 := ⟨n-1,by omega⟩
      obtain ⟨n',hn'⟩ := hnn
      subst hn'
      obtain ⟨pointOut2,values2,coefficientsOut2,boundary2,captureOut2,transcript2,output2,point2,running2,
        hsucc2,hi2,hb2,htail2,hcanon2,hrest3⟩ := hrest
      have adj := fixed_round_adjacent digest fn commit columns self c eta coefficients point' captureOut2
        platform mapRow cloneRow sp cpub hsp hcols cp' clambda cchi ctheta cmu czc ceta cd ca cw
        (fun i => absQM31 point[i]!) (fun i => absQM31 point'[i]!) ch round (U32.wrapping_add round 1#u32)
        (by omega) hR (sumcheck_prefix_step (fun i => absQM31 point[i]!) ch round (U32.wrapping_add round 1#u32) hR
          point point' eprefix') (fun i _ => rfl) pointOut2 values2 hsucc2
      simp only [hP]
      exact er'.trans adj.symm
    obtain ⟨pF,rF,tF,oF,hloop,hfin⟩ := ih (U32.wrapping_add round 1#u32) transcript' output' point' running'
      (by omega) cp' cr' inv0' inv1' hrest
    refine ⟨pF,rF,tF,oF,?_,hfin⟩
    unfold host_sumcheck.prove_sumcheck_loop
    refine loop_cont_step6 _ _ (transcript',output',(columns,self,c,eta,coefficients),point',running',
      U32.wrapping_add round 1#u32) _ ?_ ?_
    · exact hbody
    · unfold host_sumcheck.prove_sumcheck_loop at hloop
      exact hloop

#print axioms round_successor_value
#print axioms sumcheck_loop_generic
end I3
