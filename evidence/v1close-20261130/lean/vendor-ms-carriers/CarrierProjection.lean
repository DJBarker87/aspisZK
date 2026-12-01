import CarrierTransport
noncomputable section
namespace PTOP.PrivacyGame.Chain.Carrier
variable {A U B Z V : Type} [Fintype A] [Fintype U] [Fintype B] [Nonempty B]
set_option autoImplicit false
-- Prevent concrete source/destination carrier comparison under one projection.
theorem push_aliased (e : A → U) (f : Z → V) (r : FreshResult A B Z) :
    (pushResult e f r).aliased = r.aliased := rfl
#print axioms push_aliased
end PTOP.PrivacyGame.Chain.Carrier
