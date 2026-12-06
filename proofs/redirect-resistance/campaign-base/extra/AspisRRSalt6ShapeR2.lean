import AspisRRSalt6Shape
import AspisRRSalt4Touch
import AspisRRSalt4Code
import AspisRRSalt4View

/-! RR-SALT round 6, item 3 (part 4): the real run `genR2` against `CampaignShape`.

`shapeR2 P acc n` has the tape `Fin (8 * n) → NZ` (eight non-zero attempt seeds per call, read as
`tapeOf`), the sampler `sampleR P acc (tapeOf t)`, the code `callCodeR2 P acc (tapeOf t)` (an
exhausted call publishes nothing), the census `8 * 786432 + 1` per call, and the family-0
derivation addresses of all eight attempts (`i = 262144 * k + position`, the address of attempt `k`
position `p`). Every field is proved from rounds 2 to 4 and `Round123.salt_fields`.

What this shows: the block decomposition, the census upper bound, the view before call `m` and its
invariance under the seeds of call `m`, the END theorem with the census as an upper bound
(`shape_end_le`) and address injectivity on good tapes all hold for `genR2` by instantiation of
the generic theorems.  What it does NOT show: `ShapeInventory (shapeR2 P acc n)` (the fresh-salt
inventory, which needs the identification of every honest save of the real run with a leaf of a
call whose salt is the table answer at the ACCEPTED attempt's address), the value-level model of
the trees of families 1 and 2, and the chain's uses of `saltsN` and `Round173.callLeaf`, which are
not fields of the shape. -/
set_option autoImplicit false
noncomputable section
namespace AspisRR.RoundSalt6
open FS FS2 FS2.Duplex AspisV8PairedCommitment AspisR1
open AspisV8R19.DuplexFrames AspisV8R19.SourceDuplexStep
open AspisV8R19.MemoizedProgramLaw AspisV8R19.OracleProgramOps
open AspisV8R19.OracleResampling AspisRR.Repaired AspisRR.Operational AspisRR.VisitTrace
open PVSim.Round23 PVSim.Round23.Provenance
open OraclePortStoredExperimentC4
open AspisRR.Round196 AspisRR.RoundSalt3 AspisRR.RoundSalt4
attribute [local instance] Classical.propDecidable

/-- The index inside a family, from the flat address index. -/
def finPos (i : Nat) : Fin 262144 := ⟨i % 262144, Nat.mod_lt _ (by norm_num)⟩

def shapeR2 (P : PubData) (acc : AccFn) (n : Nat) : CampaignShape n where
  Tape := Fin (8 * n) → RoundSalt2.NZ
  Seed := CallSeeds
  slot := fun t a => tapeOf t a
  smp := fun t => sampleR P acc (tapeOf t)
  cd := fun t => callCodeR2 P acc (tapeOf t)
  runs := fun t => callRunsR2 P acc (tapeOf t)
  nAddr := 8 * 262144
  pos := fun i => i % 262144
  att := fun i => i / 262144
  derive := fun t a i => addrR P a (tapeOf t a) (i / 262144) 0 (finPos i)
  seedAt := fun t a i => tapeOf t a (i / 262144)
  seedOf := AspisRR.Round123.seedSuffix
  coord := fun a i => ((baseN a).instanceId, Tree.C1, i % 262144)
  sampleLen := 8 * 786432 + 1
  smp_local := fun t t' k h H => by rw [sampleR_congr P acc (tapeOf t) (tapeOf t') k h]
  cd_local := fun t t' H hx h => callCodeR2_congr P acc _ _ H 0 hx h
  smp_public := fun t H k => sampleR_public P acc _ H k 0
  smp_len := fun t H k => sampleR_length_le P acc _ H k 0
  provider := fun t => callR2_provider P acc _
  law := fun t => callR2_law P acc _
  srcBudget := fun t => callR2_sourceBudget P acc _
  classified := fun t => callR2_classified P acc _
  idx_ext := fun i j _ _ hp ha => by
    have a1 := Nat.div_add_mod i 262144
    have a2 := Nat.div_add_mod j 262144
    have hp' : i % 262144 = j % 262144 := hp
    have ha' : i / 262144 = j / 262144 := ha
    omega
  derive_local := fun t t' a i h => by simp only [h]
  derive_slice := fun t a i => addrR_suffix P a (tapeOf t a) (i / 262144) 0 (finPos i)
  derive_inj := fun t a b i j _ _ e => by
    obtain ⟨_, _, _, hi, hs⟩ := AspisRR.Round123.salt_fields _ _ _ _ _ _ _ _ _ _ e
    have h2 := RoundSalt2.idx32_injective hi
    exact ⟨congrArg Fin.val h2, hs⟩

theorem shapeR2_gen (P : PubData) (acc : AccFn) {n : Nat} (t : Fin (8 * n) → RoundSalt2.NZ)
    (C : CampN n) (D : LiteralByteProtocol.Decoder) :
    (shapeR2 P acc n).gen t C D = genR2 P acc (tapeOf t) C D := by
  simp only [CampaignShape.gen, genR2, shapeR2]

/-- The sampler census of the real run, as an upper bound, for every campaign and oracle. -/
theorem genR2_census_le (P : PubData) (acc : AccFn) {n : Nat} (t : Fin (8 * n) → RoundSalt2.NZ)
    (C : CampN n) (D : LiteralByteProtocol.Decoder) (H : Bytes → State) :
    Round75.samplerReads H (genR2 P acc (tapeOf t) C D) ≤ n * (8 * 786432 + 1) := by
  have h := shape_census (shapeR2 P acc n) t C D H
  have e0 : (shapeR2 P acc n).gen t C D = genR2 P acc (tapeOf t) C D := shapeR2_gen P acc t C D
  rw [e0] at h
  exact h

/-- The view of the real run before call `m` is invariant under the seeds of call `m`
(the shape's `shape_view_congr` for `shapeR2`). -/
theorem genR2_view_congr (P : PubData) (acc : AccFn) {n : Nat}
    (t t' : Fin (8 * n) → RoundSalt2.NZ) (C : CampN n) (H : Bytes → State) (m : Nat)
    (agree : ∀ j, j < m → tapeOf t j = tapeOf t' j) :
    viewS (sampleR P acc (tapeOf t)) (callCodeR2 P acc (tapeOf t)) H C m =
      viewS (sampleR P acc (tapeOf t')) (callCodeR2 P acc (tapeOf t')) H C m :=
by
  have h := shape_view_congr (shapeR2 P acc n) t t' C H m agree
  simp only [shapeR2] at h
  exact h

#print axioms shapeR2
#print axioms shapeR2_gen
#print axioms genR2_census_le
#print axioms genR2_view_congr
end AspisRR.RoundSalt6
end
