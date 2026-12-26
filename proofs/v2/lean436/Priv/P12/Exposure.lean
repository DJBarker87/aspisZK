import Priv.P12.Report

noncomputable section
namespace V2.ZK.Campaign.Seeded.Online
open PMF Hybrid Hybrid.Lazy Honest Sound.RO Sound.RO.Exchange Deferred
open Forest.Derivation.Extended.Schedule
open scoped Classical V2.Sound.Concrete
set_option autoImplicit false
set_option maxRecDepth 2048
set_option synthInstance.maxSize 4096

variable {View : Type} {n r : ℕ} (R : Finset Bytes) (e : Fin orderF ≃ Sound.F)
  {a : Input} (w : Witness a) (render : Renderer)
  (t : Outcome → Calls View n r) (h : Store)

def request : Request := ⟨a.bytes,w.2.2.2⟩

abbrev Future (R : Finset Bytes) (n : ℕ) := Table R × (Fin n → AllWords)

def follow (o : Outcome) (s : Store) (b : Future R n) :=
  Secret.dry (compile e (t o)) b.2 (Deferred.oracle R s b.1)

theorem law (o : Outcome) (s : Store) :
    integrated R e (t o) s = (uniformOfFintype (Future R n)).bind (follow R e t o s) := by
  rw [split (Equiv.refl (Future R n))]
  rfl

/-- An observer can distinguish two caches only by asking a key
where the answers differ, including inside a later payment. -/
def exposure (x : AllWords) (b : Future R n) :=
  let z := runPayment R e (request w) h x
  let o := report e render w x
  let f := Deferred.oracle R (publish h o) b.1
  z.1 ≠ o ∨ ∃ j, let k := Secret.keys (compile e (t o)) b.2 f j;
    Deferred.oracle R z.2 b.1 k ≠ f k

def risk := avg (uniformOfFintype AllWords) fun x =>
  avg (uniformOfFintype (Future R n)) fun b => if exposure R e w render t h x b then 1 else 0

theorem agreement (x : AllWords) (b : Future R n)
    (ok : ¬exposure R e w render t h x b) :
    let z := runPayment R e (request w) h x
    let o := report e render w x
    follow R e t z.1 z.2 b = follow R e t o (publish h o) b := by
  simp only [exposure,not_or,not_exists,not_not] at ok
  dsimp only
  rw [ok.1]
  exact Secret.localised _ _ _ _ ok.2

theorem compare :
    Close (integrated R e (.pay (request w) t) h)
      ((uniformOfFintype AllWords).bind fun x =>
        let o := report e render w x
        integrated R e (t o) (publish h o)) (risk R e w render t h) := by
  rw [pay]
  apply mixture
  intro x
  dsimp only
  rw [law,law]
  apply mixture
  intro b
  split
  · exact Close.one _ _
  · rw [agreement R e w render t h x b (by assumption)]
    exact Close.same _

#print axioms law
#print axioms exposure
#print axioms agreement
#print axioms compare
end V2.ZK.Campaign.Seeded.Online
