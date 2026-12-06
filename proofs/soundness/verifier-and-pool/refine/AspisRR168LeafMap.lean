import AspisRR168Transport

set_option autoImplicit false
noncomputable section
namespace AspisRR.Round168
open FS FS2 AspisV8PairedCommitment AspisR1
open AspisV8R19.DuplexFrames AspisV8R19.SourceDuplexStep
open AspisV8R19.MemoizedProgramLaw AspisV8R19.OracleProgramOps
open AspisV8R19.OracleResampling AspisRR.Repaired AspisRR.VisitTrace
open PVSim.Round23 PVSim.Round23.Provenance
attribute [local instance] Classical.propDecidable
attribute [local irreducible] Fixed.readAll Fixed.sample Fixed.callCode Fixed.inputs
  Round102.install Fixed.indexedValue Fixed.jointRun

/-- Every actual salted leaf uses exactly its second-stage address on the
complete installed oracle, for every honest private tape. -/
theorem actual_leaf_address (coins : Fin coinCount) (salt labels : Fin Fixed.N → State)
    (distinct : Function.Injective salt) (H : Bytes → State) (i : Fin Fixed.N) :
    let K := complete (Round102.install (leafAddress salt) labels
      (Round102.install (address coins) salt emptyTable)) H
    Fixed.indexedAddress (expand (decodeCoins coins)) (Round156.base (i.val / Fixed.L)) K
      (i.val % Fixed.L) = leafAddress salt i := by
  intro K
  let t := expand (decodeCoins coins)
  have atSalt := (Round166.staged_answers Fixed.N Fixed.N (address coins)
    (leafAddress salt) (Fixed.address_injective t) (Round166.leafAddress_injective salt distinct)
    (derivation_leaf_separate coins salt) salt labels emptyTable H).1 i
  have ha : i.val / Fixed.L = 0 ∨ i.val / Fixed.L = 1 := by
    have := i.isLt
    dsimp [Fixed.L,Fixed.N] at *
    omega
  have hp : i.val % Fixed.L < Fixed.L := Nat.mod_lt _ (by decide)
  have hs : Fixed.saltAt t K (Round156.base (i.val / Fixed.L))
      (Round156.base (i.val / Fixed.L)) (i.val % Fixed.L) = K (address coins i) := by
    rcases ha with ha | ha
    · simpa only [ha,Fixed.saltAt,Fixed.historyFor,Round156.base,ite_true,
        Fixed.firstHistory,address,Fixed.address] using
        Fixed.sampled_salt t K 0 (i.val % Fixed.L) Fixed.initial hp
    · simpa only [ha,Fixed.saltAt,Fixed.historyFor,Round156.base,
        show (1:Nat) ≠ 0 from by omega,ite_false,Fixed.nextHistory,address,Fixed.address] using
        Fixed.sampled_salt t K 1 (i.val % Fixed.L) (Fixed.afterFirst t K) hp
  change [16,Round84.treeTag .C1] ++ List.replicate 480 0 ++ bytes
    (Fixed.saltAt t K (Round156.base (i.val / Fixed.L))
      (Round156.base (i.val / Fixed.L)) (i.val % Fixed.L)) = _
  change K (address coins i) = salt i at atSalt
  rw [hs,atSalt]
  rfl

#print axioms actual_leaf_address
end AspisRR.Round168
end
