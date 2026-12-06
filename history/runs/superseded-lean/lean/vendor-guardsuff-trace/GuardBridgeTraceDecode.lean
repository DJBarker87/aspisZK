import GuardBridgeTraceResidueSource
import GuardBridgeTracePhysical

/-! Own-k reconstruction of the common 112-coordinate model raw columns.
This matches the six-quartic/88-base layout. Native limb/array identifications
remain open; no native encoding function is silently assumed to be k.symm. -/
noncomputable section
namespace PTOP.GuardBridgeTraceDecode
open ProtocolRecords EarlyRows LateRowsPivot SpecAttemptPivot TypedSpecPivot TypedGuardBridgePivot
open LinkModel GuardBridgeTraceCoordinates GuardBridgeTraceObservation
open GuardBridgeTraceResidueSource GuardBridgeTracePhysical GuardSufficiencyOwn
attribute [local instance] Classical.propDecidable Classical.decEq
set_option maxHeartbeats 800000
variable {f K E Ch : Type} [Field f] [Field K] [Field E] [Algebra f K]

/-- Native own_k layout, using the explicitly supplied tower inverse. -/
def decode (k : K ≃ₗ[f] (Fin 4 → f)) (y : Fin 112 → f) (r : Fin 94) : K :=
  if h : r.val<6 then k.symm (fun b => y ⟨4*r.val+b.val,by omega⟩)
  else algebraMap f K (y ⟨r.val+18,by omega⟩)

/-- Reconstruct the full 94 entries from the faithful compressed coordinates.
AddedBaseRead is exactly the shared equation already in the headline. -/
theorem decode_encode (base : Subfield K) (k : K ≃ₗ[f] (Fin 4 → f))
    (baseRead : K →ₗ[f] f)
    (AddedBaseRead : ∀ z : K, z∈base → algebraMap f K (baseRead z)=z)
    (x : Fin 94 → K) (hx : ∀ r, 6≤r.val → x r∈base) :
    decode k (encode k baseRead x)=x := by
  funext r
  by_cases hr : r.val<6
  · have he : (fun b : Fin 4 => encode k baseRead x ⟨4*r.val+b.val,by omega⟩)=k (x r) := by
      funext b
      have h24 : 4*r.val+b.val<24 := by omega
      have hd : (4*r.val+b.val)/4=r.val := by omega
      have hm : (4*r.val+b.val)%4=b.val := by omega
      simp only [encode,AddMonoidHom.coe_mk,ZeroHom.coe_mk,dite_eq_left h24,hd,hm]
    simp only [decode,dite_eq_left hr,he,k.symm_apply_apply]
  · have h24 : ¬r.val+18<24 := by omega
    have hd : r.val+18-18=r.val := by omega
    simp only [decode,dite_eq_right hr,encode,AddMonoidHom.coe_mk,ZeroHom.coe_mk,
      dite_eq_right h24,hd]
    exact AddedBaseRead (x r) (hx r (by omega))

/-- Original query entries of any base-valued source column are in base. -/
theorem own_original_base (base : Subfield K) (c : SpecAttempt.Public K E Ch 10 64 22)
    (AddedGeometryBase : geoBase base c) (v : Column K 10) (hv : ∀ s, v s∈base) :
    ∀ r : Fin 94, 6≤r.val → flat (own c v) r∈base := by
  intro r hr
  have h0 : ¬r.val<3 := by omega
  have h1 : r.val≠3 := by omega
  have h2 : ¬r.val<6 := by omega
  simp only [flat,dite_eq_right h0,ite_eq_right h1,dite_eq_right h2]
  change fibreL (c.cx ⟨(r.val-6)/4,by omega⟩) (c.cy ⟨(r.val-6)/4,by omega⟩)
    (coefficient c.order v) ⟨(r.val-6)%4,by omega⟩∈base
  exact opening_base base c AddedGeometryBase v hv _ _

/-- Pure unit-row typing, independent of geometry. -/
theorem unit_mem (base : Subfield K) (r s : TraceRows) : (Pi.single r (1:K) : TraceRows → K) s∈base := by
  by_cases hs : s=r <;> simp [Pi.single_apply,hs,eq_comm]

/-- rawOf's unit column is the same uncompressed own functional before encode. -/
theorem raw_unit (c : SpecAttempt.Public K E Ch 10 64 22)
    (k : K ≃ₗ[f] (Fin 4 → f)) (baseRead : K →ₗ[f] f)
    (e : _root_.Equiv (Fin 1024) TraceRows) (r : Fin 1024) :
    rawOf (observation c k baseRead) e r =
      traceCoordinates k baseRead (own c (Pi.single (e r) 1)) := by
  change traceCoordinates k baseRead (own c (GuardBridgeTraceResidueSource.liftColumn (Pi.single (e r) 1))) = _
  congr 2
  funext s
  simp [GuardBridgeTraceResidueSource.liftColumn,Pi.single_apply]

/-- Inactive padding-column decoding equals the exact 94-entry model own
column at the two unit directions. No native own_k equality is claimed. -/
theorem decode_balanced (base : Subfield K) (c : SpecAttempt.Public K E Ch 10 64 22)
    (k : K ≃ₗ[f] (Fin 4 → f)) (baseRead : K →ₗ[f] f)
    (AddedBaseRead : ∀ z : K, z∈base → algebraMap f K (baseRead z)=z)
    (AddedGeometryBase : geoBase base c) (e : _root_.Equiv (Fin 1024) TraceRows)
    (inactive : Set (Fin 1024)) (d r : Fin 1024) (hr : r∈inactive) :
    decode k (balancedColumn (rawOf (observation c k baseRead) e) inactive d r) =
      flat (own c (Pi.single (e r) 1-Pi.single (e d) 1)) := by
  rw [balancedColumn,if_pos hr,raw_unit,raw_unit,← map_sub,← map_sub]
  apply decode_encode base k baseRead AddedBaseRead
  apply own_original_base base c AddedGeometryBase
  intro s
  exact base.sub_mem (unit_mem base (e r) s) (unit_mem base (e d) s)

#print axioms decode_encode
#print axioms own_original_base
#print axioms unit_mem
#print axioms raw_unit
#print axioms decode_balanced
end PTOP.GuardBridgeTraceDecode
