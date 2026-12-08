import StdReserveRow
import R2LGuardsRows

/-!
# RSupReserveRowEquiv: the two spellings of the `try_reserve_exact` contents row are the same proposition

`I2.StdVecTryReserveExactContents` (`proofs/prover-rust/merkle-and-storage/lean/StdReserveRow.lean:7`, a definition parameterised by the
reserve function, default `@alloc.vec.Vec.try_reserve_exact`) and the owner-adopted row `PTOP.R2L.C.StdVecTryReserveExactContents`
(`proofs/prover-rust/attempt-core/R2LGuardsRows.lean:65`) are equivalent at the default argument, and the equivalence holds by `rfl`.
`PTOP.R2L.Final.i2_tryReserveContents_of_c` (`proofs/privacy/real-prover/final/R2LFinalProviderEq.lean:182`) proves one direction only.
This module adds the converse and the `Iff`; it adds no hypothesis and changes no statement.
-/

namespace PTOP.R2L.C

open Aeneas Aeneas.Std Result ProverAspis

theorem i2_tryReserveContents_iff_c :
    I2.StdVecTryReserveExactContents ↔ PTOP.R2L.C.StdVecTryReserveExactContents :=
  ⟨fun h T A v v' n r hok => h T A v v' n r hok, fun h T A v v' n r hok => h T A v v' n r hok⟩

theorem c_of_i2_tryReserveContents (h : I2.StdVecTryReserveExactContents) :
    PTOP.R2L.C.StdVecTryReserveExactContents :=
  i2_tryReserveContents_iff_c.mp h

theorem i2_tryReserveContents_eq_c :
    I2.StdVecTryReserveExactContents = PTOP.R2L.C.StdVecTryReserveExactContents := rfl

#print axioms i2_tryReserveContents_iff_c
#print axioms c_of_i2_tryReserveContents
#print axioms i2_tryReserveContents_eq_c

end PTOP.R2L.C
