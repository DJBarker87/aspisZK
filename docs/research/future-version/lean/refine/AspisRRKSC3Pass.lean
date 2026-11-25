import AspisRRKSC3Domain

set_option autoImplicit false
noncomputable section
namespace AspisRR.RoundKSC3
open FS FS2 R0C.V3 AspisV8PairedCommitment
open AspisV8R19.DuplexFrames AspisV8R19.SourceDuplexStep
open AspisV8R19.MemoizedProgramLaw AspisV8R19.OracleProgramOps
open AspisV8R19.AdaptiveFirstReadLaw
open AspisR1 DecodedFirstReadUnionBound OraclePortStoredExperimentC4
open AspisPerStep.WeightedFirstRead AspisR33 AspisRR.RoundKS14

theorem nodeC_pass_weightDec (dec : AspisRows40.Starts.BDec) (domain : SameDomain dec)
    (D : LiteralByteProtocol.Decoder) (input : Input) (H : Bytes → State) (T : Table Bytes State) :
    decoderFirstWeight dec AspisCharge40.charge40 T
      (eval H (HitMass.verifier D (decision separatedNode) input)).1 ≤
      AspisRowStarts40.verifierCharge40 := by
  rw [weight_domain dec domain]
  exact AspisRR.RoundKS15.nodeC_pass_weight D input H T

theorem pass_weightDec (choose : RawLiteralDecoderDensity.WordChoice)
    (D : LiteralByteProtocol.Decoder) (input : Input) (H : Bytes → State) (T : Table Bytes State) :
    decoderFirstWeight (decoderOf choose) AspisCharge40.charge40 T
      (eval H (HitMass.verifier D (decision separatedNode) input)).1 ≤
      AspisRowStarts40.verifierCharge40 :=
  nodeC_pass_weightDec _ (decoder_domain choose) D input H T

#print axioms nodeC_pass_weightDec
#print axioms pass_weightDec
end AspisRR.RoundKSC3
end
