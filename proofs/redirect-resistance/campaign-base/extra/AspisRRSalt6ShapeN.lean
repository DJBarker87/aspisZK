import AspisRRSalt6Shape

/-! RR-SALT round 6, item 3 (part 3): `genN` satisfies `CampaignShape`.

`shapeN n` has the tape `Fin n → State` (one seed per call, read as `extTape`), the sampler
`sampleN (extTape t)`, the code `callCodeN (extTape t)`, the derivation addresses `deriveN`, the
seed slice `seedSlice`, and the census `262145` per call. Every field is an earlier theorem of
rounds 191 to 196; `shapeN_gen` is `rfl`, `shapeN_good` identifies the shape's good tapes with the
injective seed vectors, and `genN_inventory` is round 1's `fresh_salt_inventoryN`. -/
set_option autoImplicit false
noncomputable section
namespace AspisRR.RoundSalt6
open FS FS2 FS2.Duplex AspisV8PairedCommitment AspisR1
open AspisV8R19.DuplexFrames AspisV8R19.SourceDuplexStep
open AspisV8R19.MemoizedProgramLaw AspisV8R19.OracleProgramOps
open AspisV8R19.OracleResampling AspisRR.Repaired AspisRR.Operational AspisRR.VisitTrace
open PVSim.Round23 PVSim.Round23.Provenance
open OraclePortStoredExperimentC4
open AspisRR.Round196
attribute [local instance] Classical.propDecidable

def shapeN (n : Nat) : CampaignShape n where
  Tape := Fin n → State
  Seed := State
  slot := fun t a => extTape t a
  smp := fun t => sampleN (extTape t)
  cd := fun t => callCodeN (extTape t)
  runs := fun t => callRunsN (extTape t)
  nAddr := 262144
  pos := fun i => i
  att := fun _ => 0
  derive := fun t a i => deriveN (extTape t) a i
  seedAt := fun t a _ => extTape t a
  seedOf := seedSlice
  coord := fun a i => ((baseN a).instanceId, Tree.C1, i)
  sampleLen := 262145
  smp_local := fun t t' k h H => sampleN_congr _ _ k h H 0
  cd_local := fun t t' H hx h => callCodeN_congr _ _ H 0 hx h
  smp_public := fun t H k => by rw [sampleN_eval]
  smp_len := fun t H k => by rw [sampleN_length]
  provider := fun t => callN_provider _
  law := fun t => callN_law _
  srcBudget := fun t => callN_sourceBudget _
  classified := fun t => callN_classified _
  idx_ext := fun i j _ _ h _ => h
  derive_local := fun t t' a i h => deriveN_congr _ _ a h i
  derive_slice := fun t a i => deriveN_slice _ a i
  derive_inj := fun t a b i j hi hj e => by
    obtain ⟨h1, h2⟩ := deriveN_inj _ a b i j hi hj e
    exact ⟨h1, h2⟩

theorem shapeN_gen {n : Nat} (t : Fin n → State) (C : CampN n) (D : LiteralByteProtocol.Decoder) :
    (shapeN n).gen t C D = genN (extTape t) C D := by
  simp only [CampaignShape.gen, genN, shapeN]

theorem shapeN_good {n : Nat} (t : Fin n → State) :
    (shapeN n).Good t ↔ Function.Injective t := by
  rw [← goodTape_extTape]
  constructor
  · intro g a b e
    exact Fin.ext (g a b 0 0 a.isLt b.isLt (by show 0 < 262144; decide)
      (by show 0 < 262144; decide) e).1
  · intro g a b i j ha hb _ _ e
    exact ⟨congrArg Fin.val (g ⟨a, ha⟩ ⟨b, hb⟩ e), rfl⟩

/-- The census of `genN` as an upper bound, from the shape; the exact count is round 191's
`sampler_total_N`. -/
theorem genN_census_le {n : Nat} (t : Fin n → State) (C : CampN n)
    (D : LiteralByteProtocol.Decoder) (H : Bytes → State) :
    Round75.samplerReads H (genN (extTape t) C D) ≤ n * 262145 :=
by
  have h := shape_census (shapeN n) t C D H
  rw [shapeN_gen] at h
  exact h

theorem genN_inventory (n : Nat) : ShapeInventory (shapeN n) := by
  intro t g C D
  have ht := (shapeN_good t).mp g
  have inv := AspisRR.RoundSalt.fresh_salt_inventoryN C D t ht
  have e1 : (shapeN n).flatAddr t = AspisRR.RoundSalt.addressN t := funext fun c => rfl
  have e2 : (shapeN n).flatCoord = AspisRR.RoundSalt.coordN := funext fun c => rfl
  have e0 : (shapeN n).gen t C D = genN (extTape t) C D := shapeN_gen t C D
  rw [e0]
  rw [← e1, ← e2] at inv
  exact inv

#print axioms shapeN
#print axioms shapeN_gen
#print axioms shapeN_good
#print axioms genN_census_le
#print axioms genN_inventory
end AspisRR.RoundSalt6
end
