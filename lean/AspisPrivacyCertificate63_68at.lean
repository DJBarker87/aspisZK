import AspisPrivacyCertificate63_68as

noncomputable section
namespace PTOP.AspisPrivacyCertificate62
open PVSim PVSim.Causal PVSim.Prelude
open AspisV8R19.DuplexFrames AspisV8R19.SourceDuplexStep
attribute [local instance] Classical.propDecidable Classical.decEq
set_option autoImplicit false
set_option maxHeartbeats 800000
set_option maxRecDepth 4096

/-- A pure scanner core: 24 distinct candidates in the first three blocks
force the actual pre-word stop test in the third block. -/
theorem scanPairs_three_prefix68 (w : Fin 24 → Nat) (unique_added : Function.Injective w)
    (p0 p1 p2 : Pair5) (ps : List Pair5) (last : State)
    (first_added : queryWords5 p0.squeezed = [w 0,w 1,w 2,w 3,w 4,w 5,w 6,w 7])
    (second_added : queryWords5 p1.squeezed = [w 8,w 9,w 10,w 11,w 12,w 13,w 14,w 15])
    (third_added : queryWords5 p2.squeezed = [w 16,w 17,w 18,w 19,w 20,w 21,w 22,w 23]) :
    scanPairs5 (p0::p1::p2::ps) [] last =
      .accepted [w 0,w 1,w 2,w 3,w 4,w 5,w 6,w 7,w 8,w 9,w 10,w 11,w 12,w 13,
        w 14,w 15,w 16,w 17,w 18,w 19,w 20,w 21] p2.advanced := by
  simp [scanPairs5,first_added,second_added,third_added,scanWords5,unique_added.eq_iff]

/-- Positions from three consecutive squeeze slots stay distinct even if
their low-18-bit words wrap at the modulus. -/
def scannerWord68 (n : Nat) (i : Fin 24) : Nat :=
  (8*(n+2*(i.val/8))+i.val%8) % 2^18

theorem scannerWord_injective68 (n : Nat) : Function.Injective (scannerWord68 n) := by
  intro i j equal_added
  have ib_added := i.isLt
  have jb_added := j.isLt
  unfold scannerWord68 at equal_added
  apply Fin.ext
  omega

#print axioms scanPairs_three_prefix68
#print axioms scannerWord_injective68
end PTOP.AspisPrivacyCertificate62
