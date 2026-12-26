import Priv.P10.Payment

noncomputable section
namespace V2.ZK.Campaign.Seeded
open PMF Hybrid Hybrid.Lazy Honest Sound.IOP Sound.RO Sound.RO.Exchange
open Forest.Derivation.Extended
open scoped Classical V2.Sound.Concrete
local notation "M" => V2.Sound.M
local notation "F" => V2.Sound.F
local notation "G" => V2.Sound.G
local instance : NeZero orderF := ⟨Fintype.card_ne_zero⟩
set_option autoImplicit false
set_option maxRecDepth 2048
set_option synthInstance.maxSize 4096

def Request (Z : Type) :=
  Forest.Derivation.Public × Forest.Payload × (Fin 8 → Schedule.Frames) ×
  (Fin orderF ≃ F) × (Σ s : Payment.Statement, Σ D : Geometry M F G,
    Trial.Family s D × ValidTrace (Payment.relation s D)) ×
  (List Reason → Trial.Pool → Base M → V F 600 × V F 270 → Z) ×
  (List Reason → Bool → Z) × (List Reason → Z) × (ForestTape → Z → Z)

attribute [local irreducible] Request

/-- Each branch uses the same remaining budget. A caller can ignore
the answers to padding requests. Each payment includes one digest read. -/
inductive Calls (Z View : Type) : ℕ → ℕ → Type where
  | done (v : PMF View) : Calls Z View 0 0
  | ask {n r} (k : Bytes) (t : Digest → Calls Z View n r) : Calls Z View n (r+1)
  | pay {n r} (c : Request Z) (t : Z → Calls Z View n r) : Calls Z View (n+1) (r+1)

variable {Z View : Type} {n r : ℕ}
def issue (c : Request Z) (t : Z → Play Z View n r) : Play Z View (n+1) (r+1) := by
  unfold Request at c
  obtain ⟨p,b,f,e,⟨s,D,h,v⟩,enc,err,fail,pub⟩ := c
  exact payment p b f e s D h v enc err fail pub t

def compile : {n r : ℕ} → Calls Z View n r → Play Z View n r
  | _,_,.done v => .done v
  | _,_,.ask k t => .ask k fun z => compile (t z)
  | _,_,.pay c t => issue c fun z => compile (t z)

def emptyHistory (base : Bytes → Digest) : Hybrid.Lazy.History Bytes radix 0 :=
  ⟨base,Fin.elim0⟩

/-- The randomness outside the calls may choose both the initial
oracle and the adaptive strategy. The payment tapes are fresh. -/
theorem many {A : Type} [Fintype A] (μ : PMF A) (t : A → Calls Z View n r)
    (base : A → Bytes → Digest) (q k p : ℕ)
    (budget : r ≤ q + 1369*k + 2^28*p + (2^28-internal)*n) :
    Close (μ.bind fun x => Secret.real [] (compile (t x)) (emptyHistory (base x)))
      (μ.bind fun x => Secret.simulation (compile (t x)) (base x)) (total n q k p) :=
  Secret.mix μ (fun x => campaign k p r (compile (t x)) (emptyHistory (base x)) budget)

#print axioms compile
#print axioms many
end V2.ZK.Campaign.Seeded
