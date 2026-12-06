import AspisRRKSC2Origins
set_option autoImplicit false
noncomputable section
namespace AspisRR.RoundKSC2
open FS FS2 R0C.V3 AspisV8PairedCommitment
open AspisV8R19.DuplexFrames AspisV8R19.SourceDuplexStep
open AspisV8R19.MemoizedProgramLaw AspisV8R19.OracleProgramOps
open AspisV8R19.AdaptiveFirstReadLaw AspisV8R19.CausalFirstHitUnionBound
open AspisR1 DecodedFirstReadUnionBound OraclePortStoredExperimentC4
open AspisPerStep.WeightedFirstRead AspisPerStep.RowStarts
open AspisCharge40 AspisRowStarts40
open AspisR33 AspisRR.RoundKS2 AspisRR.RoundKS14 AspisRR.RoundKSC1
attribute [local instance] Classical.propDecidable

abbrev OriginAdv := List (Bytes × State) → List (Input × Bool) → OriginProgram Input
abbrev eraseAdv (A : OriginAdv) : Adv := fun L h => eraseOrigin (A L h)
abbrev Segments := List (List Tagged × List (Bytes × State))

def segmentAsks : Segments → Nat
  | [] => 0
  | (xs,_)::rest => askCount xs + segmentAsks rest

/-- Exact chronological first-read weight of the honest-origin adversary segments. -/
def segmentRoute : Table Bytes State → Segments → ℚ
  | _, [] => 0
  | T, (xs,vtr)::rest => routeWeight T xs +
      segmentRoute (applyTrace (applyTrace T (xs.map Prod.snd)) vtr) rest

/-- Recording separates the adversary's origin tags from each actual verifier segment. -/
def campOrigins (D : LiteralByteProtocol.Decoder) (A : OriginAdv) :
    Nat → List (Bytes × State) → List (Input × Bool) →
      Program Bytes State (List RunView × Segments)
  | 0, _, _ => .done ([],[])
  | n+1, L, h =>
      bind (recordOrigin (A L h)) fun rp =>
        bind (OracleProgramRecording.record (HitMass.verifier D (decision separatedNode) rp.1)) fun rv =>
          bind (campOrigins D A n (L ++ (rp.2.map Prod.snd ++ rv.1)) (h ++ [(rp.1,rv.2)])) fun rest =>
            .done ((L ++ (rp.2.map Prod.snd ++ rv.1),(rp.1,rv.2))::rest.1,
              (rp.2,rv.1)::rest.2)

theorem campOrigins_projection (D : LiteralByteProtocol.Decoder) (A : OriginAdv)
    (H : Bytes → State) : ∀ n L h,
    ((eval H (campOrigins D A n L h)).1,(eval H (campOrigins D A n L h)).2.1) =
      eval H (camp D (decision separatedNode) (eraseAdv A) n L h) := by
  intro n
  induction n with
  | zero => intro L h; rfl
  | succ n ih =>
      intro L h
      have hr := ih
        (L ++ ((originEval H (A L h)).1.map Prod.snd ++
          (eval H (HitMass.verifier D (decision separatedNode) (originEval H (A L h)).2)).1))
        (h ++ [((originEval H (A L h)).2,
          (eval H (HitMass.verifier D (decision separatedNode) (originEval H (A L h)).2)).2)])
      simp only [campOrigins,camp,eval_bind,recordOrigin_eval,OracleProgramRecording.eval_record,
        HitMass.original_eval,eraseAdv,eraseOrigin_eval,eval,List.append_nil]
      rw [← hr]
      simp only [List.append_assoc]

theorem campOrigins_weight (D : LiteralByteProtocol.Decoder) (A : OriginAdv)
    (H : Bytes → State) : ∀ n L h (T : Table Bytes State),
    decoderFirstWeight AspisRows40.FinalStarts.decFinal charge40 T
      (eval H (campOrigins D A n L h)).1 ≤
        (segmentAsks (eval H (campOrigins D A n L h)).2.2 : ℚ)*capMax +
        (n:ℚ)*verifierCharge40 + segmentRoute T (eval H (campOrigins D A n L h)).2.2 := by
  intro n
  induction n with
  | zero => intro L h T; simp [campOrigins,eval,segmentAsks,segmentRoute,decoderFirstWeight]
  | succ n ih =>
      intro L h T
      let xs := (originEval H (A L h)).1
      let inp := (originEval H (A L h)).2
      let v := eval H (HitMass.verifier D (decision separatedNode) inp)
      have ha := split_weight T xs
      have hv := AspisRR.RoundKS15.nodeC_pass_weight D inp H (applyTrace T (xs.map Prod.snd))
      have ht := ih (L ++ (xs.map Prod.snd ++ v.1)) (h ++ [(inp,v.2)])
        (applyTrace (applyTrace T (xs.map Prod.snd)) v.1)
      simp only [campOrigins,eval_bind,recordOrigin_eval,OracleProgramRecording.eval_record,
        eval,List.append_nil]
      change decoderFirstWeight _ _ T (xs.map Prod.snd ++ (v.1 ++
        (eval H (campOrigins D A n (L ++ (xs.map Prod.snd ++ v.1)) (h ++ [(inp,v.2)]))).1)) ≤ _
      rw [decoderFirstWeight_append,decoderFirstWeight_append]
      simp only [segmentAsks,segmentRoute,Nat.cast_add,Nat.cast_one]
      linarith

#print axioms campOrigins_projection
#print axioms campOrigins_weight
end AspisRR.RoundKSC2
end
