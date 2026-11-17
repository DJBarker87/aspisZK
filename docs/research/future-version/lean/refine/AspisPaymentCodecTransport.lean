import AspisPaymentCodecDomain
import contracts.CoreArraySliceOps_sliceArrayNe
import contracts.CoreArraySliceOps_poolSliceArrayNe

set_option autoImplicit false
namespace AspisRefine.Payment.Codecs
open Aeneas Aeneas.Std

/-- Total outer-result transport: errors and divergence are preserved. -/
def mapOuter {α β : Type} (f : α → β) (r : Result α) : Result β := do
  let x ← r
  .ok (f x)

theorem mapOuter_bind {α β γ : Type} (f : β → γ) (r : Result α) (k : α → Result β) :
    mapOuter f (r >>= k) = r >>= fun x => mapOuter f (k x) := by
  cases r <;> rfl

theorem bind_mapOuter {α β γ : Type} (f : α → β) (r : Result α) (k : β → Result γ) :
    (mapOuter f r >>= k) = r >>= fun x => k (f x) := by
  cases r <;> rfl

theorem mapOuter_ok {α β : Type} (f : α → β) (x : α) :
    mapOuter f (.ok x) = .ok (f x) := rfl

def mapInner {α β ε δ : Type} (f : α → β) (g : ε → δ) :
    core.result.Result α ε → core.result.Result β δ
  | .Ok x => .Ok (f x)
  | .Err e => .Err (g e)

theorem mapDecoded_outer {α β ε δ : Type} (f : α → β) (g : ε → δ)
    (r : Result (core.result.Result α ε)) : mapDecoded f g r = mapOuter (mapInner f g) r := by
  cases r with
  | ok x => cases x <;> rfl
  | fail e => rfl
  | div => rfl

theorem bind_same {α β : Type} (r : Result α) (k l : α → Result β)
    (h : ∀ x, k x = l x) : (r >>= k) = (r >>= l) := by
  cases r <;> simp_all

#print axioms mapOuter_bind
#print axioms mapOuter_ok
#print axioms bind_mapOuter
#print axioms mapDecoded_outer
#print axioms bind_same
end AspisRefine.Payment.Codecs
