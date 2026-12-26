import Horner
namespace V2.Refine
open Aeneas Aeneas.Std AspisV2 V2.Sound
noncomputable section
open V2.Sound.RO V2.Sound.RO.Exchange V2.Sound.RO.Exchange.Strict.Sequential
open AspisV2.aspis_r1_cost_probe.f5w24_one_tx AspisV2.aspis_r1_cost_probe.f5w24_verify
open AspisV2.aspis_r1_cost_probe.f5w24_format

open AspisV2.aspis_core.field.quintic
 AspisV2.aspis_core.field.decic

def pairedCoin (x y : Block) :=
  algebraMap F G (RO.reduce sampleBasis (value x)) +
  AdjoinRoot.root (quadratic F) * algebraMap F G (RO.reduce sampleBasis (value y))

theorem ordinary_pair (x y : Block) :
    ∃ z, ordinary_sample_g x y = Result.ok z ∧ CanonG z ∧ absG z = pairedCoin x y := by
  obtain ⟨a,ea,ca,ra⟩ := ordinary_reduce x
  obtain ⟨b,eb,cb,rb⟩ := ordinary_reduce y
  exact ⟨⟨a,b⟩,by simp only [ordinary_sample_g,ea,eb,bind_ok],⟨ca,cb⟩,
    by simp only [absG,pairedCoin,ra,rb]⟩

theorem fold_pair (H : Bytes → Block) (h : SHA H) (st : State) (row : U8)
    (data : Slice U8) (len : data.val.length < 2^32) :
    let d := H (absorbKey st row data)
    ∃ z, TranscriptF5.scalar_g sha st row data false =
      Result.ok (z,{st with state := H (suffix d 2)}) ∧ CanonG z ∧
      absG z = pairedCoin (H (drawKey d 0)) (H (drawKey d 1)) := by
  intro d
  obtain ⟨z,e,c,r⟩ := ordinary_pair (H (drawKey d 0)) (H (drawKey d 1))
  refine ⟨z,?_,c,r⟩
  unfold d at *
  rw [scalar_g H h st row data len false,samplePair]
  simp only [Bool.false_eq_true,↓reduceIte,e,bind_ok]

theorem one_pair : CanonG Decic.ONE ∧ absG Decic.ONE = 1 := by
  rw [Decic.ONE,Quintic.ONE,Quintic.ZERO]
  refine ⟨by unfold CanonG CanonF CanonM31; decide,?_⟩
  simp [absG,absF,eval5,limb,absM31,Array.make]

#print axioms ordinary_pair
#print axioms fold_pair
#print axioms one_pair
end
end V2.Refine
