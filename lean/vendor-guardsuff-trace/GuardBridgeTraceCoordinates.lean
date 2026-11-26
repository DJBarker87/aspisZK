import TypedGuardBridgePivot

/-! Faithfulness of the 112 trace coordinates at an arbitrary balancing pivot.
The flat/112 layout is a pivot port of the specification-side coordinate idea
in TraceOntoCore; that old all-false module is not imported by this chain.
Only the shared AddedBaseRead and AddedGeometryBase equations are retained. -/
noncomputable section
namespace PTOP.GuardBridgeTraceCoordinates
open ProtocolRecords EarlyRows LateRowsPivot SpecAttemptPivot TypedSpecPivot TypedGuardBridgePivot
attribute [local instance] Classical.propDecidable Classical.decEq
variable {f K E Ch : Type*} [Field f] [Field K] [Field E] [Algebra f K]

/-- Three claims, extra, two endpoints, then 22 four-point queries. -/
def flat (y : LaneRecord K 22) (r : Fin 94) : K :=
  if h : r.val<3 then y.1 ⟨r.val,h⟩
  else if r.val=3 then y.2.1
  else if h : r.val<6 then y.2.2.1 ⟨r.val-4,by omega⟩
  else y.2.2.2 ⟨(r.val-6)/4,by omega⟩ ⟨(r.val-6)%4,Nat.mod_lt _ (by omega)⟩

def flatHom : LaneRecord K 22 →+ (Fin 94 → K) where
  toFun := flat
  map_zero' := by funext r; unfold flat; split_ifs <;> rfl
  map_add' x y := by
    funext r
    change flat (x+y) r=flat x r+flat y r
    unfold flat
    split_ifs <;> rfl

theorem flat_injective : Function.Injective (flat (K:=K)) := by
  intro x y h
  apply Prod.ext
  · funext p
    have he := congrFun h ⟨p.val,by omega⟩
    simpa only [flat,dite_eq_left p.isLt] using he
  · apply Prod.ext
    · exact congrFun h 3
    · apply Prod.ext
      · funext p
        have he := congrFun h ⟨p.val+4,by omega⟩
        have h0 : ¬p.val+4<3 := by omega
        have h1 : p.val+4≠3 := by omega
        have h2 : p.val+4<6 := by omega
        simpa only [flat,dite_eq_right h0,ite_eq_right h1,dite_eq_left h2,Nat.add_sub_cancel] using he
      · funext q s
        have he := congrFun h ⟨6+4*q.val+s.val,by omega⟩
        have h0 : ¬6+4*q.val+s.val<3 := by omega
        have h1 : 6+4*q.val+s.val≠3 := by omega
        have h2 : ¬6+4*q.val+s.val<6 := by omega
        have hd : (6+4*q.val+s.val-6)/4=q.val := by omega
        have hm : (6+4*q.val+s.val-6)%4=s.val := by omega
        simpa only [flat,dite_eq_right h0,ite_eq_right h1,dite_eq_right h2,hd,hm] using he

/-- Keep all four limbs of six extension entries, one base coordinate of 88 originals. -/
def encode (k : K ≃ₗ[f] (Fin 4 → f)) (baseRead : K →ₗ[f] f) :
    (Fin 94 → K) →+ (Fin 112 → f) where
  toFun y r := if h : r.val<24 then
    k (y ⟨r.val/4,by omega⟩) ⟨r.val%4,Nat.mod_lt _ (by omega)⟩
    else baseRead (y ⟨r.val-18,by omega⟩)
  map_zero' := by funext r; split_ifs <;> simp
  map_add' y z := by
    funext r
    simp only [Pi.add_apply]
    split_ifs <;> simp_all only [map_add,Pi.add_apply]

def traceCoordinates (k : K ≃ₗ[f] (Fin 4 → f)) (baseRead : K →ₗ[f] f) :
    LaneRecord K 22 →+ (Fin 112 → f) := (encode k baseRead).comp flatHom

/-- Pure compression core: no pivot or source appears. -/
theorem encode_injective_on (base : Subfield K)
    (k : K ≃ₗ[f] (Fin 4 → f)) (baseRead : K →ₗ[f] f)
    (AddedBaseRead : ∀ z : K, z∈base → algebraMap f K (baseRead z)=z)
    (x y : Fin 94 → K) (hx : ∀ r, 6≤r.val → x r∈base)
    (hy : ∀ r, 6≤r.val → y r∈base)
    (h : encode k baseRead x=encode k baseRead y) : x=y := by
  funext r
  by_cases hr : r.val<6
  · apply k.injective
    funext b
    have he := congrFun h ⟨4*r.val+b.val,by omega⟩
    have hh : 4*r.val+b.val<24 := by omega
    have hd : (4*r.val+b.val)/4=r.val := by omega
    have hm : (4*r.val+b.val)%4=b.val := by omega
    simpa only [encode,AddMonoidHom.coe_mk,ZeroHom.coe_mk,dite_eq_left hh,hd,hm] using he
  · have h6 : 6≤r.val := by omega
    have he := congrFun h ⟨r.val+18,by omega⟩
    have hh : ¬r.val+18<24 := by omega
    have hd : r.val+18-18=r.val := by omega
    have he0 : baseRead (x r)=baseRead (y r) := by
      simpa only [encode,AddMonoidHom.coe_mk,ZeroHom.coe_mk,dite_eq_right hh,hd] using he
    rw [← AddedBaseRead (x r) (hx r h6),← AddedBaseRead (y r) (hy r h6),he0]

/-- All retained original entries are base-valued on each typed trace lane. -/
theorem lane_original_base (pivot : Fin 10 → Bool) (base : Subfield K)
    (c : SpecAttempt.Public K E Ch 10 64 22) (AddedGeometryBase : geoBase base c)
    (C : typedColumns (n:=10) base) (i : Fin 16) :
    ∀ r : Fin 94, 6≤r.val →
      flat (laneU (sU pivot c C) ⟨i.val,by omega⟩) r∈base := by
  intro r hr
  have h0 : ¬r.val<3 := by omega
  have h1 : r.val≠3 := by omega
  have h2 : ¬r.val<6 := by omega
  simp only [flat,dite_eq_right h0,ite_eq_right h1,dite_eq_right h2]
  unfold laneU sU fullU columnRecord lateMap
  change fibreL (c.cx ⟨(r.val-6)/4,by omega⟩) (c.cy ⟨(r.val-6)/4,by omega⟩)
    (coefficient c.order (bColumns (balanceColumnsAt pivot c.inactive C) (uLane ⟨i.val,by omega⟩)))
      ⟨(r.val-6)%4,Nat.mod_lt _ (by omega)⟩ ∈ base
  apply opening_base base c AddedGeometryBase
  intro x
  exact bColumns_typed base _ (balance_typed pivot base c.inactive C C.property)
    _ (by simp [uLane,i.isLt]; omega) x

/-- Exact AddedTraceCoordinateInjective type, with the headline's already
retained field reader and geometryBase inputs, and no image/bridge premise. -/
theorem trace_coordinate_injective (pivot : Fin 10 → Bool) (base : Subfield K)
    (c : SpecAttempt.Public K E Ch 10 64 22)
    (k : K ≃ₗ[f] (Fin 4 → f)) (baseRead : K →ₗ[f] f)
    (AddedBaseRead : ∀ z : K, z∈base → algebraMap f K (baseRead z)=z)
    (AddedGeometryBase : geoBase base c) :
    ∀ i : Fin 16, Set.InjOn (traceCoordinates k baseRead)
      (Set.range (fun C : typedColumns (n:=10) base =>
        laneU (sU pivot c C) ⟨i.val,by omega⟩)) := by
  intro i x hx y hy h
  obtain ⟨C,rfl⟩ := hx
  obtain ⟨D,rfl⟩ := hy
  apply flat_injective
  exact encode_injective_on base k baseRead AddedBaseRead _ _
    (lane_original_base pivot base c AddedGeometryBase C i)
    (lane_original_base pivot base c AddedGeometryBase D i) h

#print axioms flat_injective
#print axioms encode_injective_on
#print axioms lane_original_base
#print axioms trace_coordinate_injective
end PTOP.GuardBridgeTraceCoordinates
