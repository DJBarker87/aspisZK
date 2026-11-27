import GuardBridgeTraceCoordinates

/-! The padding coordinate equivalence is purely a rearrangement of the
same own record. Its source/evaluation attachment remains a separate equation. -/
noncomputable section
namespace PTOP.GuardBridgeTracePadding
open PTOP.TypedGuardBridgePivot PTOP.GuardBridgeTraceCoordinates
variable {K : Type*} [Field K]

def unflat (x : Fin 94 → K) : LaneRecord K 22 :=
  (fun p => x ⟨p.val,by omega⟩,x 3,
    (fun p => x ⟨4+p.val,by omega⟩),
    fun q s => x ⟨6+4*q.val+s.val,by omega⟩)

theorem endpoint_index (n : Nat) (h : 4≤n) : 4+(n-4)=n := by omega

theorem opening_index (n : Nat) (h : 6≤n) : 6+4*((n-6)/4)+(n-6)%4=n := by omega

/-- The inverse-index arithmetic is small and independent of source values. -/
theorem flat_unflat (x : Fin 94 → K) : flat (unflat x)=x := by
  funext r
  unfold flat unflat
  split_ifs with h0 h1 h2
  · rfl
  · exact congrArg x (Fin.ext (by omega))
  · exact congrArg x (Fin.ext (endpoint_index r.val (by omega)))
  · exact congrArg x (Fin.ext (opening_index r.val (by omega)))

/-- Exactly the 94-coordinate equivalence required by the headline. -/
def paddingCoordinates : LaneRecord K 22 ≃+ (Fin 94 → K) :=
  AddEquiv.ofBijective flatHom ⟨flat_injective,fun x => ⟨unflat x,flat_unflat x⟩⟩

theorem padding_coordinates_apply (y : LaneRecord K 22) :
    paddingCoordinates y=flat y := rfl

#print axioms flat_unflat
#print axioms paddingCoordinates
#print axioms padding_coordinates_apply
end PTOP.GuardBridgeTracePadding
