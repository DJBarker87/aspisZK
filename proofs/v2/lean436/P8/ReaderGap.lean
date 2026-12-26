import P7.Transfer

noncomputable section
namespace V2.Sound.RO.Exchange.Strict
open IOP
open scoped Classical V2.Sound.Concrete

variable {X : Type} (D : Geometry M F G)
local notation "m" => Record.excluded
variable (layout : Layout M F G Bytes) (g : Sampler (Game D Record.excluded) X) (aux : Auxiliary D X)
  (calls : PathData X) (l : Log Bytes X) (T : Messages M F G) (w : Coins D m)
set_option autoImplicit false

def different (p : Short F 27) : Short F 27 :=
  if p.val = 0 then ⟨1,by simp⟩ else ⟨0,by simp⟩

theorem differs (p : Short F 27) : different p ≠ p := by
  intro eq
  have val := congrArg Subtype.val eq
  unfold different at val
  split at val <;> simp_all

def changed : Auxiliary D X := fun pre path key i =>
  match i with
  | .masked => (⟨fun j _ => different (T.semantic j),
    (aux pre path key .masked : Rounds F).truth⟩ : Rounds F)
  | j => aux pre path key j

/-- The same paths and coins still decode after altering every sent polynomial. -/
theorem unchanged (h : Decoded D g (readPrefix D layout g Payload.decode aux) calls l T w) :
    Decoded D g (readPrefix D layout g Payload.decode (changed D aux T)) calls l T w := by
  refine ⟨?_,h.semantic,h.last⟩
  intro i hi hj
  obtain ⟨a,b,c⟩ := h.block i hi hj
  refine ⟨a,b,?_⟩
  cases i <;> exact c

theorem incompatible (A : Air F G) (v : Tuple F) (hv : listed D T v) (hc : InCode D v) :
    ¬ ∃ bits links, Tables D A m T w (combine D (readPrefix D layout g Payload.decode (changed D aux T)) calls) bits links := by
  rintro ⟨bits,links,t⟩
  exact differs (T.semantic 0) ((t.semantic v hv hc).sent 0)

#print axioms unchanged
#print axioms incompatible
end V2.Sound.RO.Exchange.Strict
