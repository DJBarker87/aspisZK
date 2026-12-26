import Priv.P12.Allocation

noncomputable section
namespace V2.ZK.Campaign.Seeded.Online
open PMF Sound.RO Sound.RO.Exchange Hybrid Hybrid.Lazy Deferred
open Forest.Derivation.Extended.Schedule
open scoped Classical V2.Sound.Concrete
set_option autoImplicit false
set_option maxRecDepth 2048
set_option synthInstance.maxSize 4096
variable {V : Type} {n r : ℕ} (R : Finset Bytes) (e : Fin orderF ≃ Sound.F)

def integrated (t : Calls V n r) (h : Store) :=
  (uniformOfFintype (Table R)).bind fun a => Secret.ideal (compile e t) (Deferred.oracle R h a)

theorem castIdeal {j : ℕ} (eq : r = j) (t : Game V n j) (f : Bytes → Digest) :
    Secret.ideal ((congrArg (Game V n) eq).mpr t) f = Secret.ideal t f := by
  subst j; rfl

theorem askIdeal (b : Bytes) (t : Digest → Calls V n r) (f : Bytes → Digest) :
    Secret.ideal (compile e (.ask b t)) f = Secret.ideal (compile e (t (f b))) f := by
  rw [compile]
  exact (castIdeal (show charge n (r+1) = charge n r + 1 by unfold charge; omega)
    (.ask b fun z => compile e (t z)) f)

theorem stepAsk (b : Bytes) (t : Digest → Game V n r) (f : Bytes → Digest) :
    Secret.ideal (.ask b t) f = Secret.ideal (t (f b)) f := rfl

theorem emit (p : Forest.Derivation.Public) (d : Digest) (x : AllWords) :
    (draw e p d).emit x = coinsAt e x := rfl

theorem payIdeal (c : Request) (t : Outcome → Calls V n r) (f : Bytes → Digest) :
    Secret.ideal (compile e (.pay c t)) f =
    (uniformOfFintype AllWords).bind fun x =>
      Secret.ideal (issue e (coinsAt e x) c (fun y => compile e (t y))) f := by
  rw [compile]
  refine (castIdeal (single n r) _ f).trans ?_
  rw [stepAsk, Secret.payIdeal]
  simp only [experiment,emit]

theorem ask (b : Bytes) (t : Digest → Calls V n r) (h : Store) :
    integrated R e (.ask b t) h =
      (uniformOfFintype Digest).bind fun z =>
        integrated R e (t (response R h b z)) (save R h b z) := by
  simp only [integrated,askIdeal]
  exact Deferred.read R h b (fun z f => Secret.ideal (compile e (t z)) f)

def runPayment (c : Request) (h : Store) (x : AllWords) :=
  whole R e c (coinsAt e x) h (x ∘ reserve)

theorem pay (c : Request) (t : Outcome → Calls V n r) (h : Store) :
    integrated R e (.pay c t) h =
    (uniformOfFintype AllWords).bind fun x =>
      let a := runPayment R e c h x
      integrated R e (t a.1) a.2 := by
  simp only [integrated,payIdeal,runPayment]
  rw [bind_comm]
  refine Eq.trans ?_ (allocate e c.publicInput 0 (fun w y =>
    let a := whole R e c w h y
    (uniformOfFintype (Table R)).bind fun u =>
      Secret.ideal (compile e (t a.1)) (Deferred.oracle R a.2 u)))
  apply congrArg (PMF.bind _)
  funext x
  exact deferredIssue R e c (coinsAt e x) (fun y => compile e (t y)) h

#print axioms castIdeal
#print axioms askIdeal
#print axioms payIdeal
#print axioms ask
#print axioms pay
end V2.ZK.Campaign.Seeded.Online
