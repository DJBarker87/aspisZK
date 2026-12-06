import AspisRR323Reused

set_option autoImplicit false
noncomputable section
namespace AspisRR.Round323
open FS FS2 AspisV8PairedCommitment AspisR1
open AspisV8R19.DuplexFrames AspisV8R19.SourceDuplexStep
open AspisV8R19.MemoizedProgramLaw AspisV8R19.OracleProgramOps
open AspisRR.Repaired AspisRR.Operational AspisRR.VisitTrace
open PVSim.Round23 PVSim.Round23.Provenance
open AspisRR.Round226 AspisRR.Round318 AspisRR.Round320 AspisRR.Round321
open OraclePortStoredExperimentC4
attribute [local instance] Classical.propDecidable

open AspisRR.Round228
open AspisR33 AspisRR.RoundKSC2
theorem gameNKAt_subs_prefix {Seed : Type}
    (sample : Nat → Seed → Program Bytes State Public)
    (code : Seed → Public → History → Program Bytes State (JointCall SRun))
    (nc pc : Nat → Seed) (D : LiteralByteProtocol.Decoder) (d : Decision) {n k : Nat}
    (C : CampNK n k) (j : Nat) (xs hs : List Public) (q : Nat)
    (h : History) (acc : List (Input × Bool)) (H : Bytes → State) :
    ∃ tail, (run H (gameNKAt sample code nc pc D d C j xs hs q h acc)).2.1.subs = acc ++ tail := by
  induction C generalizing j xs hs q h acc with
  | stop => exact ⟨[], by simp [gameNKAt, run]⟩
  | ask a f ih =>
    rw [gameNKAt_ask_data]
    exact ih (H a) _ _ _ _ _ _
  | call f ih =>
    rw [gameNKAt_call_data]
    exact ih _ _ _ _ _ _ _
  | submit P f ih =>
    rw [gameNKAt_sub_data]
    let L := (eval H P).1
    let v := eval H (AspisR33.HitMass.verifier D d (eval H P).2)
    let h1 : History := ⟨L.foldl (fun tab av => put tab av.1 av.2) h.table, h.log ++ L, h.replies⟩
    let h2 : History := ⟨v.1.foldl (fun tab av => put tab av.1 av.2) h1.table, h1.log ++ v.1, h1.replies⟩
    obtain ⟨tail, ht⟩ := ih v.2 j xs hs (q + L.length) h2 (acc ++ [((eval H P).2, v.2)])
    refine ⟨((eval H P).2, v.2) :: tail, ?_⟩
    simpa only [L, v, h1, h2, List.append_assoc, List.singleton_append] using ht


/-- The selected input and verdict occur at the corresponding submission index. -/
theorem countedSegmentAt_submission {Seed : Type}
    (sample : Nat → Seed → Program Bytes State Public)
    (code : Seed → Public → History → Program Bytes State (JointCall SRun))
    (nc pc : Nat → Seed) (D : LiteralByteProtocol.Decoder) (d : Decision) {n k : Nat}
    (C : CampNK n k) (j : Nat) (xs hs : List Public) (q : Nat)
    (h : History) (acc : List (Input × Bool)) (i : Nat) (H : Bytes → State) (inp : Input)
    (hi : (eval H (countedSegmentAt sample code nc pc D d C j h i)).2 = some inp) :
    ∃ pre tail, pre.length = i ∧
      (run H (gameNKAt sample code nc pc D d C j xs hs q h acc)).2.1.subs =
      acc ++ pre ++ (inp, (eval H (AspisR33.HitMass.verifier D d inp)).2) :: tail := by
  induction C generalizing j xs hs q h acc i with
  | stop => simp [countedSegmentAt, eval] at hi
  | ask a f ih =>
    simp only [countedSegmentAt, eval] at hi
    rw [gameNKAt_ask_data]
    exact ih (H a) _ _ _ _ _ _ _ hi
  | call f ih =>
    simp only [countedSegmentAt, eval_bind, track_eval] at hi
    rw [gameNKAt_call_data]
    exact ih _ _ _ _ _ _ _ _ hi
  | submit P f ih =>
    rw [gameNKAt_sub_data]
    cases i with
    | zero =>
      simp only [countedSegmentAt, eval_bind, track_eval, eval, List.append_nil, Option.some.injEq] at hi
      subst inp
      let L := (eval H P).1
      let v := eval H (AspisR33.HitMass.verifier D d (eval H P).2)
      let h1 : History := ⟨L.foldl (fun tab av => put tab av.1 av.2) h.table, h.log ++ L, h.replies⟩
      let h2 : History := ⟨v.1.foldl (fun tab av => put tab av.1 av.2) h1.table, h1.log ++ v.1, h1.replies⟩
      obtain ⟨tail, ht⟩ := gameNKAt_subs_prefix sample code nc pc D d (f v.2) j xs hs
        (q + L.length) h2 (acc ++ [((eval H P).2, v.2)]) H
      exact ⟨[], tail, rfl, by simpa only [L, v, h1, h2, List.append_nil, List.append_assoc, List.singleton_append] using ht⟩
    | succ i =>
      simp only [countedSegmentAt, eval_bind, track_eval] at hi
      obtain ⟨pre, tail, hp, ht⟩ := ih _ j xs hs (q + (eval H P).1.length) _
        (acc ++ [((eval H P).2, (eval H (AspisR33.HitMass.verifier D d (eval H P).2)).2)]) i hi
      refine ⟨((eval H P).2, (eval H (AspisR33.HitMass.verifier D d (eval H P).2)).2) :: pre, tail, by simp [hp], ?_⟩
      simpa only [List.append_assoc, List.singleton_append] using ht


theorem campOriginsAt_projection (D : LiteralByteProtocol.Decoder) (d : Decision) (A : RoundKSC2.OriginAdv)
    (H : Bytes → State) : ∀ n L h,
    ((eval H (Round317.campOriginsAt D d A n L h)).1,(eval H (Round317.campOriginsAt D d A n L h)).2.1) =
      eval H (RoundKS2.camp D d (RoundKSC2.eraseAdv A) n L h) := by
  intro n
  induction n with
  | zero => intro L h; rfl
  | succ n ih =>
      intro L h
      have hr := ih
        (L ++ ((RoundKSC2.originEval H (A L h)).1.map Prod.snd ++
          (eval H (HitMass.verifier D d (RoundKSC2.originEval H (A L h)).2)).1))
        (h ++ [((RoundKSC2.originEval H (A L h)).2,
          (eval H (HitMass.verifier D d (RoundKSC2.originEval H (A L h)).2)).2)])
      simp only [Round317.campOriginsAt,RoundKS2.camp,eval_bind,RoundKSC2.recordOrigin_eval,OracleProgramRecording.eval_record,
        HitMass.original_eval,RoundKSC2.eraseAdv,RoundKSC2.eraseOrigin_eval,eval,List.append_nil]
      rw [← hr]
      simp only [List.append_assoc]


/-- Each indexed campaign entry has the same ordered prefix, input and verdict as genNK. -/
theorem campaign_entry_prefix (node : NodeAddress) {n k : Nat} (tape : Nat → State)
    (C : CampNK n k) (D : LiteralByteProtocol.Decoder) (d : Decision)
    (fallback : Input) (H : Bytes → State) (j : Nat) (hj : j < k) :
    ∃ L inp verdict tail,
      (eval H (RoundKS2.camp D d (prodNK node tape C D d fallback) k [] [])).2[j]? =
        some (L,(inp,verdict)) ∧
      (run H (genNK node tape C D d)).1 = L ++ tail ∧
      (run H (genNK node tape C D d)).2.1.subs[j]? = some (inp,verdict) ∧
      (eval H (countedSegmentAt (Round196.sampleN tape) (callCodeN node tape)
        Round155.tape Round155.tape D d C 0 Round168.Fixed.initial j)).2 = some inp ∧
      L = (eval H (countedSegmentAt (Round196.sampleN tape) (callCodeN node tape)
        Round155.tape Round155.tape D d C 0 Round168.Fixed.initial j)).1 ++
        (eval H (HitMass.verifier D d inp)).1 ∧
      verdict = (eval H (HitMass.verifier D d inp)).2 := by
  obtain ⟨inp,hi,hc⟩ := Round320.campaign_marked_boundaryAt node tape C D d fallback H j hj
  have projection := congrArg Prod.snd (campOriginsAt_projection D d
    (originProdNK node tape C D d fallback) H k [] [])
  rw [erase_originProdNK] at projection
  dsimp only at projection
  rw [projection] at hc
  have he := RoundKSC2.eraseOrigin_eval H (markedPrefix node tape C D d j)
  rw [erase_originSegmentAt] at he
  have inputEq := congrArg Prod.snd he
  have logEq := congrArg Prod.fst he
  dsimp only at inputEq logEq
  rw [← inputEq] at hi
  rw [← logEq] at hc
  obtain ⟨tail,ht⟩ := countedSegmentAt_verifier_prefix (Round196.sampleN tape)
    (callCodeN node tape) Round155.tape Round155.tape D d C 0 [] [] 0
    Round168.Fixed.initial [] j H inp hi
  obtain ⟨pre,rest,hp,hs⟩ := countedSegmentAt_submission (Round196.sampleN tape)
    (callCodeN node tape) Round155.tape Round155.tape D d C 0 [] [] 0
    Round168.Fixed.initial [] j H inp hi
  refine ⟨_,inp,_,tail,hc,?_,?_,hi,rfl,rfl⟩
  · change (run H (gameNKAt (Round196.sampleN tape) (callCodeN node tape)
      Round155.tape Round155.tape D d C 0 [] [] 0 Round168.Fixed.initial [])).1 = _
    simpa only [List.append_assoc] using ht
  · change (run H (gameNKAt (Round196.sampleN tape) (callCodeN node tape)
      Round155.tape Round155.tape D d C 0 [] [] 0 Round168.Fixed.initial [])).2.1.subs[j]? = _
    simp only [List.nil_append] at hs
    rw [hs,← hp]
    simp

#print axioms gameNKAt_subs_prefix
#print axioms countedSegmentAt_submission
#print axioms campOriginsAt_projection
#print axioms campaign_entry_prefix
end AspisRR.Round323
end
