import AspisPrivacyCertificate63_69dw
import AspisPrivacyCertificate63_69dx

noncomputable section
namespace PTOP.AspisPrivacyCertificate62
open PTOP.ComposeTerminal31P PTOP.ComposeFactor33P PTOP.ComposeSeparation36sP PTOP.ComposeWidths35P
open PTOP.AspisPrivacyCertificate50P PTOP.AspisPrivacyCertificate57cP PTOP.AspisPrivacyCertificate57fP
open PVSim PVSim.Causal PVSim.Prelude
open AspisV8R19.DuplexFrames AspisV8R19.SourceDuplexStep AspisV8R19.MemoizedProgramLaw AspisV8R19.OracleProgramOps
attribute [local instance] Classical.propDecidable Classical.decEq
set_option autoImplicit false
set_option maxRecDepth 4096
attribute [local irreducible] attempt33 material33

/-- Every reached material entry is attached to the complete native
history. ADDED precheck, reachability and entry are source receipts only.
The actual header length is supplied, including rejection branches. -/
theorem native_reached_material_segment69 {C D : Type} (s0 : CallInputs21 C D) (store : Store)
    (x : ↥(AD57 s0 store) → State) (u : J57 → State) (k : Nat) (target : Store)
    (precheck_added : publicPrecheck21 s0 = true)
    (reached_added : Reached35 (nativeHash68 s0 store x u)
      (withCoins50 s0 (jointCoins62 u)) 8 0 store k target)
    (entry_added : MaterialEntry35 (nativeHash68 s0 store x u)
      (attemptData7 (backbone21 (withCoins50 s0 (jointCoins62 u))).data k target) s0.publicInput) :
    let H := nativeHash68 s0 store x u
    let s := withCoins50 s0 (jointCoins62 u)
    let d := attemptData7 (backbone21 s).data k target
    ∃ before header after, nativeHistory68 s0 store x u = (before ++ header) ++
      (eval (nativeLabelHash36s H) (material33 k d.encoder d.witness
        (entryContext35 H d s0.publicInput entry_added) entry_added.sec entry_added.nextStore)).1 ++ after ∧
      header.length = 2 ∧
      ∃ rest, nativeHistory68 s0 store x u = before ++
        (eval (nativeLabelHash36s H) (attempt33 s k target)).1 ++ rest := by
  dsimp only
  obtain ⟨before,after,attempt_added⟩ := native_reached_attempt_segment69 s0 store x u k target
    precheck_added reached_added
  have original_added := attempt_added
  obtain ⟨header,prelude_added,count_added⟩ := prelude_material_segment69
    (nativeHash68 s0 store x u) k
    (attemptData7 (backbone21 (withCoins50 s0 (jointCoins62 u))).data k target) s0.publicInput entry_added
  change (eval (nativeLabelHash36s (nativeHash68 s0 store x u))
    (labelledPrelude36s (withCoins50 s0 (jointCoins62 u)) k target)).1 = _ at prelude_added
  rw [labelled_attempt_reads36s,prelude_added] at attempt_added
  refine ⟨before,header,
    (eval (nativeLabelHash36s (nativeHash68 s0 store x u))
      (labelledAfter36s (nativeHash68 s0 store x u) (withCoins50 s0 (jointCoins62 u)) k target)).1 ++ after,
    ?_,count_added,after,original_added⟩
  simpa only [List.append_assoc] using attempt_added

#print axioms native_reached_material_segment69
end PTOP.AspisPrivacyCertificate62
