import Priv.P11.Paths

noncomputable section
namespace V2.ZK.Campaign.Seeded.Online
open PMF Sound.RO Sound.RO.Exchange Hybrid Hybrid.Lazy Forest.Derivation.Extended.Schedule
open scoped Classical V2.Sound.Concrete
set_option autoImplicit false
set_option maxRecDepth 2048
set_option synthInstance.maxSize 4096

/-- The second index counts external queries only. -/
inductive Calls (View : Type) : ℕ → ℕ → Type where
  | done (v : PMF View) : Calls View 0 0
  | ask {n r} (k : Bytes) (t : Digest → Calls View n r) : Calls View n (r+1)
  | pay {n r} (c : Request) (t : Outcome → Calls View n r) : Calls View (n+1) r

variable {View A : Type} {n r : ℕ} (e : Fin orderF ≃ Sound.F)

def charge (n r : ℕ) := r + n*(8*widthAttempt+1)
theorem single (n r : ℕ) : charge (n+1) r = charge n r + 8*widthAttempt + 1 := by
  unfold charge; rw [Nat.succ_mul]; omega

def compile : {n r : ℕ} → Calls View n r → Game View n (charge n r)
  | _,_,.done v => .done v
  | n,_,.ask k t => by
    rw [show ∀ r, charge n (r+1) = charge n r + 1 by intro; unfold charge; omega]
    exact .ask k fun z => compile (t z)
  | _,_,.pay c t => by
    rw [single]
    exact .ask (List.ofFn c.publicInput.bytes) fun d =>
      .pay (draw e c.publicInput d) (freshCoins e)
        (by rw [drawLaw]; exact (Close.same _).mono (by rw [Strict.floorValue]; positivity))
        fun w => issue e w c fun y => compile (t y)

variable [Fintype A] (μ : PMF A) (t : A → Calls View n r)
  (base : A → Bytes → Digest) (q k p : ℕ)

def actual := μ.bind fun x => Secret.real [] (compile e (t x)) (emptyHistory (base x))
def fresh := μ.bind fun x => Secret.ideal (compile e (t x)) (base x)

/-- Keep all public calls on the same oracle and replace only the
private derivation by independent tapes. Arithmetic is unchanged. -/
theorem many (budget : r ≤ q + 1369*k + 2^28*p) :
    Close (actual e μ t base) (fresh e μ t base)
      (n * Secret.cost internal 200 (Strict.limit n q k p) radix) := by
  apply Secret.mix
  intro x
  have size : 0+charge n r+(n-1)*internal ≤ Strict.limit n q k p := by
    unfold Strict.limit charge
    rw [count.1]
    unfold internal
    omega
  have z := Secret.erase [] (compile e (t x)) (emptyHistory (base x)) _ size
  rw [countGroups] at z
  exact z

/-- This isolates the additional simulation obligation with the
public oracle still present, including queries after each opening. -/
theorem compose (budget : r ≤ q + 1369*k + 2^28*p) (sim : PMF View)
    (online : Close (fresh e μ t base) sim (n * Strict.loss)) :
    Close (actual e μ t base) sim (Strict.total n q k p) := by
  have cmp := (many e μ t base q k p budget).trans online
  rw [← mul_add] at cmp
  exact fun j => le_min (Close.one _ _ j) (cmp j)

theorem owner (payments : n = 2^20) (budget : r ≤ 2^96 + 1369*2^20 + 2^28*2^20)
    (sim : PMF View) (online : Close (fresh e μ t base) sim (n * Strict.loss)) :
    Close (actual e μ t base) sim (dy 128) :=
  (compose e μ t base _ _ _ budget sim online).mono
    ((Strict.largest _).mpr (by rw [payments]; decide))

#print axioms single
#print axioms compile
#print axioms many
#print axioms compose
#print axioms owner
end V2.ZK.Campaign.Seeded.Online
