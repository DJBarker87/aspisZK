import QueryRun14
import Digest14_148
import Inject14

namespace V2.Prover14.Opening
open Aeneas Aeneas.Std AspisV2Prover V2.Sound V2.Sound.RO
open V2.Sound.RO.Exchange hiding bytes
open V2.ProverRefine2 V2.ProverRefine3 V2.ProverRefine4
open V2.Prover8.Witness V2.Prover11.Arith V2.Prover12 V2.Prover14.Frames
open aspis_core.field.quintic aspis_core.field.decic f5w24_verify
open scoped Classical V2.Sound.Concrete
noncomputable section
set_option maxRecDepth 4096
set_option maxHeartbeats 1400000

def asF (b : Block) := reduceFNat (value b).val

theorem scalar_eq {x : Quintic} {d : Block} (h : asF d = raw x) :
    RO.reduce sampleBasis (value d) = absF x := by
  rw [evalF_reduceFNat,← asF,h]
  rfl

theorem decic_eq {x : Decic} {l h : Block}
    (a : asF l = raw x.lo) (b : asF h = raw x.hi) :
    pairedCoin l h = absG x := by
  rw [pairedCoin,scalar_eq a,scalar_eq b]
  rfl

theorem kappa_value : asF d149 = raw recorded.kappa := by decide +kernel
theorem residual_value : asF d167 = raw recorded.rho := by decide +kernel
theorem state_value : d168 = recorded.state := by rfl

attribute [local irreducible] V2.Prover12.recorded sha256Real

theorem kappa_step (s : Slice U8) (h : bytes s.val = foldsPart1) :
    TranscriptF5.scalar_f realHash (stateAt d147) 31#u8 s false =
      Result.ok (recorded.kappa,stateAt d150) := by
  have len : s.val.length = 40 := by rw [← bytes_length,h,foldsPart1_len]
  obtain ⟨x,run,cx,vx⟩ := transcript_scalar_f_refines realHash sha256Real (stateAt d147)
    (pureDigest32_spec _) 31#u8 s (by omega)
  simp only [stateAt,transcriptAbsorbKey,transcriptFrame,len,h,
    show (160+(31#u8).val).toUInt8 = 191 from rfl,hash148,hash149,hash150] at run vx
  rw [scalar_eq kappa_value] at vx
  rw [absF_injective cx can.kappa vx] at run
  exact run

theorem residual_step :
    TranscriptF5.scalar_f realHash (stateAt d165) 35#u8
      (Array.to_slice (Std.Array.empty U8)) false =
      Result.ok (recorded.rho,stateAt recorded.state) := by
  obtain ⟨x,run,cx,vx⟩ := transcript_scalar_f_refines realHash sha256Real (stateAt d165)
    (pureDigest32_spec _) 35#u8 (Array.to_slice (Std.Array.empty U8)) (by decide)
  have h : transcriptAbsorbKey (stateAt d165).state 35#u8 (Array.to_slice (Std.Array.empty U8)) =
      octets (value d165) ++ ([0,195] ++ le32 0 ++ []) := rfl
  rw [h,hash166,hash167,scalar_eq residual_value] at vx
  rw [h,hash166,hash168,state_value,absF_injective cx rho vx] at run
  exact run

#print axioms kappa_step
#print axioms residual_step
end
end V2.Prover14.Opening
