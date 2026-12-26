import Priv.P12.Campaign
import Priv.P12.Wire

noncomputable section
namespace V2.ZK.Campaign.Seeded.Online.Wire
open PMF Hybrid Hybrid.Lazy Sound.RO Sound.RO.Exchange
open scoped Classical V2.Sound.Concrete
set_option autoImplicit false
set_option maxRecDepth 2048
set_option synthInstance.maxSize 4096
set_option exponentiation.threshold 512

/-- Each continuation sees the attempt index and proof, or the final
failure code. It can also ask the shared oracle after each payment. -/
inductive Client (I V : Type) : ℕ → ℕ → Type where
  | done (v : PMF V) : Client I V 0 0
  | ask {n r} (b : Bytes) (k : Digest → Client I V n r) : Client I V n (r+1)
  | pay {n r} (i : I) (k : Result → Client I V n r) : Client I V (n+1) r

variable {I V : Type} {n r : ℕ}
def client : {n r : ℕ} → Client I V n r → Strategy I V n r
  | _,_,.done v => .done v
  | _,_,.ask b k => .ask b fun z => client (k z)
  | _,_,.pay i k => .pay i fun z => client (k (serialise z))

def residual := dy 128 - Strict.total (2^20) (2^96) (2^20) (2^20)

theorem available : dy 129 < residual ∧ residual < dy 128 := by
  rw [residual,Strict.evaluation]
  norm_num [dy]

variable (R : Finset Bytes) (e : Fin orderF ≃ Sound.F)
  (input : I → Input) (encode : Input → Renderer) (w : ∀ i, Witness (input i))
  (t : Client I V (2^20) r)

theorem budget (queries : r ≤ 2^96 + 1369*2^20 + 2^28*2^20)
    (safe : extra R e input encode w (client t) start ≤ residual) (test : V → PMF Bool) :
    |yes ((campaign R e input w (client t)).bind test) -
      yes ((simulator R e input encode (client t) start).bind test)| ≤ dy 128 := by
  have h := adaptive R e input encode w (client t) _ _ _ queries test
  apply h.trans
  apply min_le_of_right_le
  have lt : Strict.total (2^20) (2^96) (2^20) (2^20) < 1 :=
    Strict.owner.2.trans (by norm_num [dy])
  unfold residual Strict.total at safe
  unfold Strict.total at lt
  rw [min_eq_right (lt_of_not_ge (fun h => lt.ne (min_eq_left h))).le] at safe
  exact add_le_of_le_sub_left safe

#print axioms client
#print axioms residual
#print axioms available
#print axioms budget
end V2.ZK.Campaign.Seeded.Online.Wire
