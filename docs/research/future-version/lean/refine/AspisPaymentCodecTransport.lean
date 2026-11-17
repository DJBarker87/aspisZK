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
  simp only [mapOuter,bind_assoc,bind_ok]

theorem bind_mapOuter {α β γ : Type} (f : α → β) (r : Result α) (k : β → Result γ) :
    (mapOuter f r >>= k) = r >>= fun x => k (f x) := by
  simp only [mapOuter,bind_assoc,bind_ok]

theorem mapOuter_ok {α β : Type} (f : α → β) (x : α) :
    mapOuter f (.ok x) = .ok (f x) := by simp only [mapOuter,bind_ok]

def mapInner {α β ε δ : Type} (f : α → β) (g : ε → δ) :
    core.result.Result α ε → core.result.Result β δ
  | .Ok x => .Ok (f x)
  | .Err e => .Err (g e)

theorem mapDecoded_outer {α β ε δ : Type} (f : α → β) (g : ε → δ)
    (r : Result (core.result.Result α ε)) : mapDecoded f g r = mapOuter (mapInner f g) r := by
  unfold mapDecoded mapOuter
  apply congrArg (fun k => r >>= k)
  funext x
  cases x <;> rfl

theorem bind_same {α β : Type} (r : Result α) (k l : α → Result β)
    (h : ∀ x, k x = l x) : (r >>= k) = (r >>= l) := by
  exact congrArg (fun k => r >>= k) (funext h)

#print axioms mapOuter_bind
#print axioms mapOuter_ok
#print axioms bind_mapOuter
#print axioms mapDecoded_outer
#print axioms bind_same
end AspisRefine.Payment.Codecs
