import AspisRR168LeafMap
import AspisRR169FreshRoots

set_option autoImplicit false
noncomputable section
namespace AspisRR.Round169
open FS FS2 AspisV8PairedCommitment AspisR1
open AspisV8R19.DuplexFrames AspisV8R19.SourceDuplexStep
open AspisV8R19.MemoizedProgramLaw AspisV8R19.OracleProgramOps
open AspisV8R19.OracleResampling AspisRR.Repaired
attribute [local instance] Classical.propDecidable
attribute [local irreducible] Round102.install Round168.address Round168.Fixed.indexedAddress
  Round168.Fixed.indexedValue Round168.Fixed.saltAt

/-- The exact round168 staged oracle, on a constant leaf-answer vector. -/
def zeroLeafOracle (coins : Fin Round168.coinCount)
    (salt : Fin Round168.Fixed.N → State) (H : Bytes → State) : Bytes → State :=
  complete (Round102.install (Round168.leafAddress salt) (fun _ => 0)
    (Round102.install (Round168.address coins) salt emptyTable)) H

/-- No salt collision is used: every saved leaf answer is still zero on
this legitimate second-stage vector of the original equality of laws. -/
theorem campaign_zero_leaf (coins : Fin Round168.coinCount)
    (salt : Fin Round168.Fixed.N → State) (good : Function.Injective salt)
    (H : Bytes → State) (position : Nat) (bound : position < Round168.Fixed.L) :
    zeroLeafOracle coins salt H
      (Round168.Fixed.indexedAddress (Round168.expand (Round168.decodeCoins coins))
        (Round156.base 0) (zeroLeafOracle coins salt H) position) = 0 := by
  let i : Fin Round168.Fixed.N := ⟨position,by
    have : Round168.Fixed.L ≤ Round168.Fixed.N := by decide
    omega⟩
  have addr := Round168.actual_leaf_address coins salt (fun _ => 0) good H i
  have div : i.val / Round168.Fixed.L = 0 := Nat.div_eq_of_lt bound
  have mod : i.val % Round168.Fixed.L = position := Nat.mod_eq_of_lt bound
  simp only [div,mod] at addr
  change Round168.Fixed.indexedAddress (Round168.expand (Round168.decodeCoins coins))
    (Round156.base 0) (zeroLeafOracle coins salt H) position = Round168.leafAddress salt i at addr
  rw [addr]
  exact complete_cached _ H _ _
    (Round102.install_at (Round168.leafAddress salt)
      (Round166.leafAddress_injective salt good) (fun _ => 0) _ i)

/-- Two DIFFERENT bottom-parent positions in the actual round168 tree have
identical hashed inputs on this good-salt branch. Positions 2..5 are used;
the fixture's two explicit openings are positions 0 and 1. -/
theorem campaign_honest_parent_alias (coins : Fin Round168.coinCount)
    (salt : Fin Round168.Fixed.N → State) (good : Function.Injective salt) (H : Bytes → State) :
    let K := zeroLeafOracle coins salt H
    let t := Round168.expand (Round168.decodeCoins coins)
    let value := Round168.Fixed.indexedValue t (Round156.base 0) K
    Fixed.nodeAddress (value 0 2) (value 0 3) =
      Fixed.nodeAddress (value 0 4) (value 0 5) := by
  intro K t value
  have atLeaf (position : Nat) (bound : position < Round168.Fixed.L) :
      value 0 position = 0 := by
    simpa only [value,Round168.Fixed.indexedValue,Round163Core.indexedValue,
      Round168.Fixed.indexedAddress] using campaign_zero_leaf coins salt good H position bound
  rw [atLeaf 2 (by decide),atLeaf 3 (by decide),atLeaf 4 (by decide),atLeaf 5 (by decide)]

#print axioms campaign_zero_leaf
#print axioms campaign_honest_parent_alias
end AspisRR.Round169
end
