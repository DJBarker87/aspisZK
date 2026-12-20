import Priv.P12.Exposure

noncomputable section
namespace V2.ZK.Campaign.Seeded.Online
open PMF Hybrid Hybrid.Lazy Sound.RO Sound.RO.Exchange Deferred
open Forest.Derivation.Extended.Schedule
open scoped Classical V2.Sound.Concrete
set_option autoImplicit false
set_option maxRecDepth 2048
set_option synthInstance.maxSize 4096

/-- A caller names a payment from a public family and can branch on the
entire released log. The interpreter supplies the private computation. -/
inductive Strategy (I View : Type) : ℕ → ℕ → Type where
  | done (v : PMF View) : Strategy I View 0 0
  | ask {n r} (b : Bytes) (k : Digest → Strategy I View n r) : Strategy I View n (r+1)
  | pay {n r} (i : I) (k : Outcome → Strategy I View n r) : Strategy I View (n+1) r

variable {I View : Type} {n r : ℕ} (R : Finset Bytes) (e : Fin orderF ≃ Sound.F)
  (input : I → Input) (encode : Input → Renderer) (w : ∀ i, Witness (input i))

def instantiate : {n r : ℕ} → Strategy I View n r → Calls View n r
  | _,_,.done v => .done v
  | _,_,.ask b k => .ask b fun z => instantiate (k z)
  | _,_,.pay i k => .pay (request (w i)) fun o => instantiate (k o)

def simulator : {n r : ℕ} → Strategy I View n r → Store → PMF View
  | _,_,.done v,_ => v
  | _,_,.ask b k,h => (uniformOfFintype Digest).bind fun z =>
      simulator (k (response R h b z)) (save R h b z)
  | _,_,.pay i k,h => (simulate e (encode (input i))).bind fun o =>
      simulator (k o) (publish h o)

/-- Average over the prefixes reached by projected reports, without
maximising over unreachable caches or assuming independent payments. -/
def extra : {n r : ℕ} → Strategy I View n r → Store → ℝ
  | _,_,.done _,_ => 0
  | _,_,.ask b k,h => avg (uniformOfFintype Digest) fun z =>
      extra (k (response R h b z)) (save R h b z)
  | _,_,.pay i k,h =>
      risk R e (w i) (encode (input i)) (fun o => instantiate input w (k o)) h +
      avg (uniformOfFintype AllWords) fun x =>
        let o := report e (encode (input i)) (w i) x
        extra (k o) (publish h o)

theorem average {A : Type} [Fintype A] (p : PMF A) (f : A → ℝ) (b : ℝ) :
    avg p (fun a => f a + b) = avg p f + b := by
  simp only [avg,mul_add,Finset.sum_add_distrib,← Finset.sum_mul,mass,one_mul]

local notation "sim" => simulator R e input encode
local notation "fee" => extra R e input encode w
local notation "real" => instantiate input w

theorem online (t : Strategy I View n r) (h : Store) :
    Close (integrated R e (real t) h) (sim t h) (fee t h + n * Strict.loss) := by
  induction t generalizing h with
  | done v =>
    simp only [instantiate,integrated,compile,Secret.ideal,Secret.dry,bind_const,simulator,
      extra,Nat.cast_zero,zero_mul,add_zero]
    exact Close.same _
  | @ask n r b k ih =>
    rw [instantiate,ask,simulator,extra,← average]
    apply mixture
    intro z
    exact ih _ _
  | @pay n r i k ih =>
    let g := encode (input i)
    let u := report e g (w i)
    let next := fun o => sim (k o) (publish h o)
    have later := mixture (uniformOfFintype AllWords)
      (fun x => integrated R e (real (k (u x))) (publish h (u x)))
      (fun x => next (u x)) (fun x => fee (k (u x)) (publish h (u x)) + n * Strict.loss)
      (fun x => ih _ _)
    rw [average] at later
    have last := post (masked e g (w i)) next
    rw [bind_map] at last
    have first := compare R e (w i) g (fun o => real (k o)) h
    rw [instantiate,simulator,extra,Nat.cast_succ,add_mul,one_mul,← add_assoc,add_assoc
      (risk _ _ _ _ _ _) _ _]
    exact (first.trans later).trans last

def start : Store := fun _ => none
def campaign (t : Strategy I View n r) :=
  actual e (uniformOfFintype (Table R)) (fun _ => real t) (Deferred.oracle R start)

theorem adaptive (t : Strategy I View n r) (q k p : ℕ)
    (budget : r ≤ q + 1369*k + 2^28*p) :
    Close (campaign R e input w t) (sim t start)
      (min 1 (n * (Secret.cost internal 200 (Strict.limit n q k p) radix + Strict.loss) + fee t start)) := by
  have left := many e (uniformOfFintype (Table R)) (fun _ => real t)
    (Deferred.oracle R start) q k p budget
  have both := left.trans (online R e input encode w t start)
  intro test
  apply le_min (Close.one _ _ test)
  exact (both test).trans_eq (by ring)

#print axioms instantiate
#print axioms simulator
#print axioms extra
#print axioms average
#print axioms online
#print axioms campaign
#print axioms adaptive
end V2.ZK.Campaign.Seeded.Online
