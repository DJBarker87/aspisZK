import SatFields
import FieldInstance54e
import ComposeFinal52bP

noncomputable section
namespace PTOP.Satisfier.Native
open PTOP.ProtocolRecords PTOP.LateRowsPivot PTOP.ComposeArithmetic22P
open PTOP.ComposeArithmetic24P PTOP.ComposeFinal52P
set_option autoImplicit false
set_option maxRecDepth 4096
set_option maxHeartbeats 800000
set_option synthInstance.maxSize 4096
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

/-- The checked fibre index has 18 bits; high bits of the total extension are ignored. -/
def rev18 (n : Nat) : Nat :=
  ∑ i : Fin 18, if n.testBit i.val then 2^(17-i.val) else 0

/-- r0/domain.rs fibre_point: the exact complex base-field power, kept symbolic. -/
def circlePower (n : Nat) : FieldInstance54.CM31 :=
  (⟨2, 1268011823⟩ : FieldInstance54.CM31) ^ (1024 + 4096 * rev18 n)

/-- Base-field coordinates of the native fibre, embedded in the four-limb field. -/
def queryPoint (n : Nat) : F × F :=
  (FieldInstanceVb.embed (circlePower n).re, FieldInstanceVb.embed (circlePower n).im)

/-- r0/domain.rs stored_point, with the native four-child slot order. -/
def domain (n : Nat) : F × F :=
  fibrePoint24 (queryPoint (n/4)).1 (queryPoint (n/4)).2
    ⟨n%4, Nat.mod_lt _ (by decide)⟩

/-- No circle power is evaluated to establish base-field membership. -/
theorem queryPoint_mem (n : Nat) :
    (queryPoint n).1 ∈ base ∧ (queryPoint n).2 ∈ base := by
  constructor <;> apply (FieldInstanceVb.mem_baseF _).2 <;> exact ⟨_, rfl⟩

attribute [local irreducible] circlePower queryPoint

/-- This supplies the target geometry for every coefficient order. -/
theorem geometry (g : PTOP.SpecAttempt.Public F E (SemanticChallenges22 F) 10 64 22) :
    @GeoPoint52 F E (inferInstance) (inferInstance) g base queryPoint := by
  intro n _ s j
  exact FieldInstance54e.circleFibre_mem base
    (coefficient g.order (Pi.single (g.order j) 1))
    (fun i => FieldInstance54e.coefficient_single_mem base g.order j i)
    (queryPoint n).1 (queryPoint n).2 (queryPoint_mem n).1 (queryPoint_mem n).2 s

/-- The native consecutive-child chart is symbolic in the fibre index. -/
theorem chart : ChartPoint52 domain queryPoint := by
  intro n _ k
  have hdiv : (4*n+k.val)/4 = n := by omega
  have hmod : (4*n+k.val)%4 = k.val := by omega
  unfold domain
  rw [hdiv]
  congr 1
  exact Fin.ext hmod

#print axioms geometry
#print axioms chart
end PTOP.Satisfier.Native
end
