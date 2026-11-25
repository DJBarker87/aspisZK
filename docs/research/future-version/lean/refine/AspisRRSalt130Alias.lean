import AspisRRSalt8Trees

set_option autoImplicit false
noncomputable section
namespace AspisRR.RoundSalt130
open AspisV8R19.DuplexFrames AspisV8R19.SourceDuplexStep
open AspisRR.RoundSalt8

/-- An alias between any two family leaf inputs forces equal salt answers. -/
theorem leaf_alias_salts (f g : Nat) (pay pay' : Nat → Bytes)
    (sal sal' : Nat → State) (u v : Nat)
    (equal : famAddr f pay sal u = famAddr g pay' sal' v) : sal u = sal' v := by
  apply AspisRR.ReadScope.bytes_injective
  have h := congrArg AspisRR.Round123.seedSuffix equal
  simpa only [famAddr_suffix] using h

#print axioms leaf_alias_salts
end AspisRR.RoundSalt130
end
