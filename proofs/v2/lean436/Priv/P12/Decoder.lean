import Priv.P12.FinalRounds
import P10.Public

noncomputable section
namespace V2.ZK.Campaign.Seeded.Online.Wire
open PMF Sound Sound.IOP Sound.RO Sound.RO.Exchange Hybrid Hybrid.Lazy Honest
open Forest.Derivation.Extended.Schedule
open scoped Classical V2.Sound.Concrete
set_option autoImplicit false
set_option maxRecDepth 2048
set_option synthInstance.maxSize 4096

structure PublicPayment where
  data : Payment.Public
  valid : Payment.validPublic data
  envelope : Exchange.Strict.Run.Envelope
  fingerprints : Fin 16 → UInt8

def statement (a : PublicPayment) : Online.Input :=
  let bytes := Exchange.Strict.Run.publicBytes a.data a.envelope
  ⟨a.data.toStatement,⟨fun i => bytes[i.val]'(by
    rw [show bytes.length = 2037 from (Exchange.Strict.Run.sizes _ _).2]; exact i.isLt),
    a.fingerprints⟩⟩

theorem statementBytes (a : PublicPayment) :
    List.ofFn (statement a).bytes.bytes = Exchange.Strict.Run.publicBytes a.data a.envelope := by
  apply List.ext_get
  · rw [List.length_ofFn,(Exchange.Strict.Run.sizes _ _).2]
  · intro j h k
    simp only [List.get_eq_getElem,List.getElem_ofFn,statement]

variable (e : Fin orderF ≃ F)
def points (z : Trial.Pool) := Trial.pointsOf e Trial.Domain.node (Trial.remaining z)

def decode (x : Prefix) : Reconstruct := recover e fun a z b y =>
  let p := points e z
  let v := restore p (combine (mixers e x) b) y.1
  let last := endValue a e x p b y.1
  let narrow := fun r k =>
    if r = 16 then backward p y.2 last 10
    else if r < 27 then sentAt p y.2 last (Fin.ofNat 10 (r-17)) (Fin.ofNat 27 k)
    else answerAt b y.1 ((if r = 30 then 4 else 0)+k/30) (Fin.ofNat 30 k)
  ⟨fun u k => match chooseSet z.1.2 with
      | none => 0
      | some q => limb k (atSibling q u v (Fin.ofNat 4 (k/10))),
    fun r k => if r ≤ 30 then Concrete.Fibre.Base.proj (Fin.ofNat 5 k) (narrow r (k/5))
      else limb k (wide p z e x v r (k/10))⟩

def renderPayment (a : Online.Input) : Renderer := fun u rs z b y =>
  let raw := replies (nodes (tape u z)) (Fin.ofNat 8 rs.length)
  assemble e (decode e raw) a u rs z b y

theorem hasSize (a : Online.Input) (u rs z b y) :
    Fits (serialise (renderPayment e a u rs z b y)) :=
  assembled e a _ u rs z b y

variable {I V : Type} {n r : ℕ} (R : Finset Bytes) (family : I → PublicPayment)
local notation "inputs" => statement ∘ family

def publicSimulator (t : Client I V n r) :=
  simulator R e (inputs) (renderPayment e) (client t) start

theorem simulatorSize (a : PublicPayment) (z : Outcome)
    (h : z ∈ (simulate e (renderPayment e (statement a))).support) : Fits (serialise z) :=
  shape e (renderPayment e) (statement a) (hasSize e (statement a)) z h

theorem projectedBound (t : Client I V n r) (w : ∀ a, Online.Witness ((inputs) a)) :
    Close (projectedCampaign R e (inputs) (renderPayment e) w (client t) start)
      (publicSimulator e R family t) (n * Strict.loss) :=
  projectedPrivacy R e (inputs) (renderPayment e) w _ _

theorem campaignBound (t : Client I V (2^20) r)
    (w : ∀ a, Online.Witness ((inputs) a))
    (queries : r ≤ 2^96 + 1369*2^20 + 2^28*2^20)
    (safe : extra R e (inputs) (renderPayment e) w (client t) start ≤ residual)
    (test : V → PMF Bool) :
    |yes ((campaign R e (inputs) w (client t)).bind test) -
      yes ((publicSimulator e R family t).bind test)| ≤ dy 128 :=
  budget R e (inputs) (renderPayment e) w t queries safe test

#print axioms statementBytes
#print axioms decode
#print axioms hasSize
#print axioms publicSimulator
#print axioms simulatorSize
#print axioms projectedBound
#print axioms campaignBound
end V2.ZK.Campaign.Seeded.Online.Wire
