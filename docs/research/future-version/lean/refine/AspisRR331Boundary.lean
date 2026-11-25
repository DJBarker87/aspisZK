import AspisRR331Chronology

set_option autoImplicit false
noncomputable section
namespace AspisRR.Round331
open FS FS2 AspisV8PairedCommitment AspisR1
open AspisV8R19.DuplexFrames AspisV8R19.SourceDuplexStep
open AspisV8R19.MemoizedProgramLaw AspisV8R19.OracleProgramOps
open AspisRR.Repaired AspisRR.Operational AspisRR.VisitTrace
open PVSim.Round23 PVSim.Round23.Provenance
open OraclePortStoredExperimentC4
open AspisRR.Round226 AspisRR.Round228 AspisRR.Round318 AspisRR.Round320
open AspisRR.Round322 AspisRR.Round324 AspisRR.Round326
attribute [local instance] Classical.propDecidable

/-- Stop immediately after submission i's verifier, before entering its
continuation. The terminal outcome is an adapter; all preceding operations
and invocation data are the original source operations. -/
def submissionTraceAt {Seed : Type}
    (sample : Nat → Seed → Program Bytes State Public)
    (code : Seed → Public → History → Program Bytes State (JointCall SRun))
    (nc pc : Nat → Seed) (D : LiteralByteProtocol.Decoder) (decision : Decision)
    (fallback : Input) :
    {n k : Nat} → CampNK n k → Nat → List Public → List Public → Nat → History →
      Nat → Trace SRun (Outcome × Bool)
  | _, _, .stop, j, xs, hs, q, _, _ => .done (⟨fallback,xs,hs,q,j⟩,false)
  | _, _, .ask a f, j, xs, hs, q, h, i => .ask .adversary a fun v =>
      submissionTraceAt sample code nc pc D decision fallback (f v) j xs hs (q+1)
        ⟨put h.table a v,h.log ++ [(a,v)],h.replies⟩ i
  | _, _, .call f, j, xs, hs, q, h, i =>
      seq (lift .sampler (track (sample j (nc j)) h)) fun xh =>
        invoke (code (pc j)) xh.1 xh.2 fun reply hh =>
          submissionTraceAt sample code nc pc D decision fallback (f reply) (j+1)
            (xs ++ [xh.1]) (hs ++ [xh.1]) q
            ⟨hh.table,hh.log,hh.replies ++ [reply]⟩ i
  | _, _, .submit P f, j, xs, hs, q, h, i =>
      seq (subRun P h q) fun ihq =>
        seq (lift .verifier (track (AspisR33.HitMass.verifier D decision ihq.1) ihq.2.1)) fun okh =>
          match i with
          | 0 => .done (⟨ihq.1,xs,hs,ihq.2.2,j⟩,okh.1)
          | i+1 => submissionTraceAt sample code nc pc D decision fallback
              (f okh.1) j xs hs ihq.2.2 okh.2 i

/-- Root projection before a selected block; invocation suffixes are unused. -/
def submissionRoots (node : NodeAddress) : List KBlk → Nat → List State
  | [], _ => []
  | .adv _ :: bs, i => submissionRoots node bs i
  | .call _ _ v :: bs, i =>
      (Round321.drawn node v.publicInput v.history v.call).roots ++ submissionRoots node bs i
  | .sub _ _ _ _ :: bs, 0 => []
  | .sub _ _ _ _ :: bs, i+1 => submissionRoots node bs i

/-- The counted source stop retains exactly the calls before that submission,
even when a continuation starts with zero-read calls. No provider is needed. -/
theorem submissionTraceAt_roots {Seed : Type} (node : NodeAddress)
    (sample : Nat → Seed → Program Bytes State Public)
    (code : Seed → Public → History → Program Bytes State (JointCall SRun))
    (nc pc : Nat → Seed) (D : LiteralByteProtocol.Decoder) (decision : Decision)
    (fallback : Input) {n k : Nat} (C : CampNK n k) (j : Nat)
    (xs hs : List Public) (q : Nat) (h : History) (i : Nat) (H : Bytes → State) :
    (run H (submissionTraceAt sample code nc pc D decision fallback C j xs hs q h i)).2.2.2.flatMap
        (fun v => (Round321.drawn node v.publicInput v.history v.call).roots) =
      submissionRoots node (blocksAt sample code nc pc D decision H C j h) i := by
  induction C generalizing j xs hs q h i with
  | stop => rfl
  | ask a f ih => exact ih (H a) _ _ _ _ _ _
  | call f ih =>
    simp only [submissionTraceAt,Round97.run_seq,Round155.run_lift,track_eval,invoke,run,
      List.map_nil,List.nil_append,List.map_cons,List.flatMap_cons,List.flatMap_map,
      Function.comp_def,Round97.extendCall,List.append_nil,blocksAt,submissionRoots]
    rw [ih]
  | submit P f ih =>
    cases i with
    | zero =>
      simp only [submissionTraceAt,Round97.run_seq,run_subRun,Round155.run_lift,track_eval,run,
        List.map_nil,List.nil_append,List.flatMap_nil,blocksAt,submissionRoots]
    | succ i =>
      simpa only [submissionTraceAt,Round97.run_seq,run_subRun,Round155.run_lift,track_eval,
        List.map_nil,List.nil_append,blocksAt,submissionRoots] using ih _ j xs hs _ _ i

/-- The selected input, verdict and entire ordered read prefix agree with
the existing counted compiler plus this same decision's verifier. -/
theorem submissionTraceAt_counted {Seed : Type}
    (sample : Nat → Seed → Program Bytes State Public)
    (code : Seed → Public → History → Program Bytes State (JointCall SRun))
    (nc pc : Nat → Seed) (D : LiteralByteProtocol.Decoder) (decision : Decision)
    (fallback : Input) {n k : Nat} (C : CampNK n k) (j : Nat)
    (xs hs : List Public) (q : Nat) (h : History) (i : Nat) (H : Bytes → State) (inp : Input)
    (present : (eval H (countedSegmentAt sample code nc pc D decision C j h i)).2 = some inp) :
    let T := submissionTraceAt sample code nc pc D decision fallback C j xs hs q h i
    (run H T).1 = (eval H (countedSegmentAt sample code nc pc D decision C j h i)).1 ++
      (eval H (AspisR33.HitMass.verifier D decision inp)).1 ∧
    (run H T).2.1.1.forgery = inp ∧
    (run H T).2.1.2 = (eval H (AspisR33.HitMass.verifier D decision inp)).2 := by
  dsimp only
  induction C generalizing j xs hs q h i with
  | stop => simp [countedSegmentAt,eval] at present
  | ask a f ih =>
    simp only [countedSegmentAt,eval] at present ⊢
    obtain ⟨log,input,verdict⟩ := ih (H a) _ xs hs (q+1) _ i present
    exact ⟨congrArg (List.cons (a,H a)) log,input,verdict⟩
  | call f ih =>
    simp only [countedSegmentAt,eval_bind,track_eval] at present ⊢
    obtain ⟨log,input,verdict⟩ := ih _ (j+1) _ _ q _ i present
    simp only [submissionTraceAt,Round97.run_seq,Round155.run_lift,track_eval,invoke,run,
      List.map_nil,List.nil_append]
    exact ⟨by simpa only [List.append_assoc] using congrArg (fun l => _ ++ (_ ++ l)) log,
      input,verdict⟩
  | submit P f ih =>
    cases i with
    | zero =>
      simp only [countedSegmentAt,eval_bind,track_eval,eval,List.append_nil,Option.some.injEq] at present
      subst inp
      simp only [submissionTraceAt,Round97.run_seq,run_subRun,Round155.run_lift,track_eval,run,
        List.map_nil,List.nil_append,List.append_nil,countedSegmentAt,eval_bind,eval]
      exact ⟨rfl,rfl,rfl⟩
    | succ i =>
      simp only [countedSegmentAt,eval_bind,track_eval] at present ⊢
      obtain ⟨log,input,verdict⟩ := ih _ j xs hs _ _ i present
      simp only [submissionTraceAt,Round97.run_seq,run_subRun,Round155.run_lift,track_eval,
        List.map_nil,List.nil_append]
      exact ⟨by simpa only [List.append_assoc] using congrArg (fun l => _ ++ (_ ++ l)) log,
        input,verdict⟩

/-- Projection of the actual selected block's preceding call union. -/
theorem submissionRoots_selected (node : NodeAddress) (pre post : List KBlk)
    (L V : List (Bytes × State)) (inp : Input) (ok : Bool) :
    submissionRoots node (pre ++ .sub L inp ok V :: post) (pre.filter KBlk.isSub).length =
      (pre.flatMap KBlk.vis).flatMap
        (fun v => (Round321.drawn node v.publicInput v.history v.call).roots) := by
  induction pre with
  | nil => rfl
  | cons b pre ih => cases b <;>
      simp only [List.cons_append,fs_adv,fs_call,fs_sub,List.length_cons,submissionRoots,
        List.flatMap_cons,vis_adv,vis_call,vis_sub,List.nil_append,List.flatMap_append,
        List.flatMap_singleton,ih]

/-- Same-source selected boundary and own-log stable observer. This is generic
in sampler, code, node and decision, without a free observer or equality premise. -/
theorem selected_submission_boundary {Seed : Type} (node : NodeAddress)
    (sample : Nat → Seed → Program Bytes State Public)
    (code : Seed → Public → History → Program Bytes State (JointCall SRun))
    (nc pc : Nat → Seed) (D : LiteralByteProtocol.Decoder) (decision : Decision)
    (fallback : Input) {n k : Nat} (C : CampNK n k) (H : Bytes → State)
    (pre post : List KBlk) (L V : List (Bytes × State)) (inp : Input) (ok : Bool)
    (split : blocksAt sample code nc pc D decision H C 0 Round168.Fixed.initial =
      pre ++ .sub L inp ok V :: post) :
    let T := submissionTraceAt sample code nc pc D decision fallback C 0 [] [] 0
      Round168.Fixed.initial (pre.filter KBlk.isSub).length
    (run H T).1 = pre.flatMap KBlk.log ++ L ++ V ∧
    (run H T).2.1.1.forgery = inp ∧ (run H T).2.1.2 = ok ∧
    Round321.own node T (eval H (erase T)) =
      (pre.flatMap KBlk.vis).flatMap
        (fun v => (Round321.drawn node v.publicInput v.history v.call).roots) := by
  intro T
  have count := (blocksAt_run sample code nc pc D decision H C 0 Round168.Fixed.initial [] [] 0 []).2.2.2
  rw [split,List.filter_append,fs_sub,List.length_append,List.length_cons] at count
  obtain ⟨inp',present⟩ := countedSegmentAt_present sample code nc pc D decision C 0
    Round168.Fixed.initial (pre.filter KBlk.isSub).length H (by omega)
  have boundary := blocksAt_boundary sample code nc pc D decision H C 0 Round168.Fixed.initial
    (pre.filter KBlk.isSub).length inp' present
  rw [split,Round311.blockBoundary_selected] at boundary
  have same := Option.some.inj boundary
  have inputEq : inp' = inp := (congrArg (fun r => r.2.1) same).symm
  subst inp'
  have verdict : (eval H (AspisR33.HitMass.verifier D decision inp)).2 = ok :=
    (congrArg (fun r => r.2.2) same).symm
  have ⟨log,input,okEq⟩ := submissionTraceAt_counted sample code nc pc D decision fallback C 0
    [] [] 0 Round168.Fixed.initial _ H inp present
  refine ⟨log.trans (congrArg Prod.fst same).symm,input,okEq.trans verdict,?_⟩
  rw [Round321.own,Round37.produced_at]
  exact (submissionTraceAt_roots node sample code nc pc D decision fallback C 0 [] [] 0
    Round168.Fixed.initial _ H).trans (by rw [split]; exact submissionRoots_selected node pre post L V inp ok)

#print axioms submissionTraceAt_roots
#print axioms submissionTraceAt_counted
#print axioms submissionRoots_selected
#print axioms selected_submission_boundary
end AspisRR.Round331
end
