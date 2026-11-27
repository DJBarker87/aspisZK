import AspisFirstExtensionAddress
import AspisFirstScannedDomain

namespace AspisRefine
open Aeneas Aeneas.Std AspisX1

def firstExtensionK (q : Array U8 608#usize) (which : Nat) (slot : Fin 4) : aspis_core.field.QM31 :=
  firstRawK q (firstExtensionOffset which slot.val)

/-- The named same-byte scan precondition. It contains four actual decoder
acceptance facts, not any coefficient, dot-state or fold conclusion. -/
def FirstExtensionScan (q : Array U8 608#usize) (which : Nat) : Prop :=
  ∀ s : Fin 4, ∃ x, aspis_core.field.QM31.from_le_bytes
    (firstRawBytes q (firstExtensionOffset which s.val)) = Result.ok (some x)

/-- Address closure and raw reader composed on every actual lane/slot. -/
theorem first_extension_read (q : Array U8 608#usize) (which slot : Usize)
    (hw : which.val < 3) (hs : slot.val < 4) :
    (do let addr ←
          aspis_r1_cost_probe.verifier.candidate.one_tx.extension_lane.closure_1.Insts.CoreOpsFunctionFnTupleUsizeUsize.call which slot
        aspis_r1_cost_probe.verifier.candidate.one_tx.scanned_k q addr) =
      Result.ok (firstExtensionK q which.val ⟨slot.val,hs⟩) := by
  obtain ⟨addr,hr,hv,hb⟩ := first_extension_address which slot hw hs
  have hh := first_scanned_k q addr hb
  rw [hv] at hh
  simpa only [hr,bind_ok,firstExtensionK] using hh

/-- Checked acceptance on these same bytes derives each canonical operand.
Actual caller bounds are supplied separately by first_extension_read. -/
theorem first_extension_scan_canonical (q : Array U8 608#usize) (which : Nat)
    (scan : FirstExtensionScan q which) :
    ∀ s : Fin 4, CanonQM31 (firstExtensionK q which s) := by
  classical
  intro s
  obtain ⟨x,hx⟩ := scan s
  have he := Result.ok_injective (hx.symm.trans (first_scanned_decoder q (firstExtensionOffset which s.val)))
  change CanonQM31 (firstRawK q (firstExtensionOffset which s.val))
  by_contra hn
  simp only [firstCheckedK,hn,ite_false] at he
  cases he

#print axioms first_extension_read
#print axioms first_extension_scan_canonical
end AspisRefine
