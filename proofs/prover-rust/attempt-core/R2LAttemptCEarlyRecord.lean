import R2LAttemptCEarlyExtra
import R2LAttemptCStatementPoints
import TracePhysP

noncomputable section
namespace PTOP.R2L.C
open Aeneas Aeneas.Std Result ProverAspis PVQM31 PVSim.SourceGuard
open AspisV8R15.ExactTowerBase
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
attribute [local instance] Classical.propDecidable Classical.decEq
local instance : Inhabited K := ⟨aspis_core.field.QM31.ZERO⟩

theorem inactive_image_core {R S : Type*} [Fintype R] [DecidableEq S]
    (f : R → S) (inj : Function.Injective f) (p : R → Prop) [DecidablePred p]
    (pivot : R) (hp : p pivot) (r : R) :
    f r ∈ insert (f pivot) (((Finset.univ.filter p).image f).erase (f pivot)) ↔ p r := by
  have mem : f pivot ∈ (Finset.univ.filter p).image f :=
    Finset.mem_image.mpr ⟨pivot,Finset.mem_filter.mpr ⟨Finset.mem_univ _,hp⟩,rfl⟩
  rw [Finset.insert_erase mem]
  constructor
  · intro h
    obtain ⟨s,hs,e⟩ := Finset.mem_image.mp h
    have same : s=r := inj e
    subst s
    exact (Finset.mem_filter.mp hs).2
  · intro h
    exact Finset.mem_image.mpr ⟨r,Finset.mem_filter.mpr ⟨Finset.mem_univ _,h⟩,rfl⟩

def earlyNativeRow (r : Fin 1024) : Usize :=
  Usize.ofNatCore r.val (by have bound := r.isLt; scalar_tac)

def earlyInactive : Finset (Fin 10 → Bool) :=
  (((Finset.univ.filter (fun r : Fin 1024 => guardNativeInactive (earlyNativeRow r))).image
    PTOP.GuardModel.physicalRow).erase (PTOP.GuardModel.physicalRow 0))

def earlyShift (kind : Fin 2) (x : List FieldInstance54.QM31) : List FieldInstance54.QM31 :=
  List.ofFn (fun i : Fin 10 => statementPointValue (fun j => x.getD j 0) (kind.val+1) i.val)

/-- Code-determined early fields of an issued record. All other fields are
arbitrary payload: early16 does not inspect them. LEAD TO CONFIRM this name. -/
def issuedEarlyRecord {Ch : Type} (payload : PTOP.GuardModel.Public Ch)
    (alpha : Array K 10#usize) : PTOP.GuardModel.Public Ch :=
  { payload with
    order := PTOP.TracePhysP.coefficientChart
    first := earlyFirst
    inactive := earlyInactive
    alpha := fun i => iota (absQM31 alpha.val[i.val]!)
    shift := earlyShift }

/-- The literal first mask word has its low bit clear; no table enumeration. -/
theorem early_native_zero : guardNativeInactive (earlyNativeRow 0) := by
  unfold guardNativeInactive aspis_core.r0.opening.COPY_ACTIVE_ROW_MASKS
  change (6144#u16 &&& U16.wrapping_shl 1#u16 (guardRowBit (earlyNativeRow 0)))=0#u16
  decide

theorem issued_early_inactive {Ch : Type} (payload : PTOP.GuardModel.Public Ch)
    (alpha : Array K 10#usize) (r : Usize) (hr : r.val < 1024) :
    PTOP.GuardModel.inactive (issuedEarlyRecord payload alpha) ⟨r.val,hr⟩ ↔
      guardNativeInactive r := by
  have core := inactive_image_core PTOP.GuardModel.physicalRow
    PTOP.TracePhysP.physEquiv.injective
    (fun r : Fin 1024 => guardNativeInactive (earlyNativeRow r)) 0 early_native_zero ⟨r.val,hr⟩
  have same : earlyNativeRow ⟨r.val,hr⟩=r := UScalar.eq_of_val_eq (by simp only [earlyNativeRow,Usize.ofNatCore_val_eq])
  change PTOP.GuardModel.physicalRow ⟨r.val,hr⟩ ∈
    insert (PTOP.GuardModel.physicalRow 0) earlyInactive ↔ _
  simpa only [same,earlyInactive] using core

/-- Exact S2 coefficient-to-physical row binding at the native inverse row. -/
theorem issued_early_order (r : Fin 1024) :
    PTOP.TracePhysP.coefficientChart ⟨PVSim.Guard.inverseRow r.val,inverseRow_bound r.val⟩ =
      PTOP.GuardModel.physicalRow r := by
  change PTOP.GuardModel.physicalRow
    (PTOP.ProtocolRecords.s2Row ⟨PVSim.Guard.inverseRow r.val,inverseRow_bound r.val⟩) = _
  apply congrArg PTOP.GuardModel.physicalRow
  apply Fin.ext
  simpa only [PTOP.ProtocolRecords.s2Row,rowPerm,Nat.mul_comm] using rowPerm_inverse r.val r.isLt

#print axioms inactive_image_core
#print axioms early_native_zero
#print axioms issued_early_inactive
#print axioms issued_early_order
end PTOP.R2L.C
end
