import Priv.P13.Buckets
noncomputable section
namespace V2.ZK.Campaign.Seeded.Online.Wire
open PMF Sound Sound.RO Sound.RO.Exchange Hybrid Hybrid.Lazy Forest Honest Deferred
open Forest.Derivation.Extended Forest.Derivation.Extended.Schedule
open scoped Classical V2.Sound.Concrete
set_option autoImplicit false
set_option maxRecDepth 2048
set_option synthInstance.maxSize 4096
set_option exponentiation.threshold 512
set_option maxHeartbeats 600000
namespace Joint
open Sound.RO.Exchange.Strict.Sequential
local instance : NeZero orderF := ⟨Fintype.card_ne_zero⟩


abbrev CoinsFor (n r : ℕ) := (Fin n → AllWords) × (Fin r → Digest)
abbrev View := List (Digest ⊕ Result)

def askSplit (n r : ℕ) : CoinsFor n (r+1) ≃ Digest × CoinsFor n r :=
  (Equiv.prodCongr (Equiv.refl _) (Fin.consEquiv (fun _ : Fin (r+1) => Digest)).symm).trans
    ((Equiv.prodAssoc _ _ _).symm.trans ((Equiv.prodCongr (Equiv.prodComm _ _) (Equiv.refl _)).trans (Equiv.prodAssoc _ _ _)))
def paySplit (n r : ℕ) : CoinsFor (n+1) r ≃ AllWords × CoinsFor n r :=
  (Equiv.prodCongr (Fin.consEquiv (fun _ : Fin (n+1) => AllWords)).symm (Equiv.refl _)).trans
    (Equiv.prodAssoc _ _ _)

variable {I V : Type} {n r : ℕ} (R : Finset Bytes) (e : Fin orderF ≃ F)
  (a : I → Online.Input) (w : ∀ i, Witness (a i))
def payment (ideal : Bool) (i : I) (h : Store) (x : AllWords) : Outcome × Store :=
  if ideal then
    let o := report e (renderPayment e (a i)) (w i) x
    (o,publish h o)
  else runPayment R e (request (w i)) h x

def view (ideal : Bool) : {n r : ℕ} → Client I V n r → Store → CoinsFor n r → View
  | _,_,.done _,_,_ => []
  | _,_,.ask b k,h,x =>
    let y := response R h b (x.2 0)
    .inl y :: view ideal (k y) (save R h b (x.2 0)) (x.1,Fin.tail x.2)
  | _,_,.pay i k,h,x =>
    let z := payment R e a w ideal i h (x.1 0)
    let o := serialise z.1
    .inr o :: view ideal (k o) z.2 (Fin.tail x.1,x.2)

def output : {n r : ℕ} → Client I V n r → View → PMF V
  | _,_,.done v,_ => v
  | _,_,.ask _ k,.inl y :: t => output (k y) t
  | _,_,.ask _ k,_ => output (k 0) []
  | _,_,.pay _ k,.inr z :: t => output (k z) t
  | _,_,.pay _ k,_ => output (k .failedSeed) []

def execute (ideal : Bool) (t : Client I V n r) (h : Store) :=
  (uniformOfFintype (CoinsFor n r)).bind fun x =>
    output t (view R e a w ideal t h x)


theorem askLaw (ideal : Bool) (b : Bytes) (k : Digest → Client I V n r) (h : Store) :
    execute R e a w ideal (.ask b k) h =
    (uniformOfFintype Digest).bind fun z =>
      execute R e a w ideal (k (response R h b z)) (save R h b z) := by
  unfold execute
  rw [split (askSplit n r)]
  apply congrArg (PMF.bind _)
  funext z
  apply congrArg (PMF.bind _)
  funext x
  change output _ (view R e a w ideal (.ask b k) h (x.1,Fin.cons z x.2)) = _
  simp only [view,Fin.cons_zero,Fin.tail_cons,output]

theorem payLaw (ideal : Bool) (i : I) (k : Result → Client I V n r) (h : Store) :
    execute R e a w ideal (.pay i k) h =
    (uniformOfFintype AllWords).bind fun z =>
      let y := payment R e a w ideal i h z
      execute R e a w ideal (k (serialise y.1)) y.2 := by
  unfold execute
  rw [split (paySplit n r)]
  apply congrArg (PMF.bind _)
  funext z
  apply congrArg (PMF.bind _)
  funext x
  change output _ (view R e a w ideal (.pay i k) h (Fin.cons z x.1,x.2)) = _
  simp only [view,Fin.cons_zero,Fin.tail_cons,output]

attribute [local irreducible] report runPayment

theorem onlineLaw (t : Client I V n r) (h : Store) :
    integrated R e (instantiate a w (client t)) h = execute R e a w false t h := by
  induction t generalizing h with
  | done v =>
    simp only [execute,output,client,instantiate,integrated,compile,Secret.ideal,Secret.dry,bind_const]
  | ask b k ih => simp only [client,instantiate,ask,askLaw,ih]
  | pay i k ih =>
    rw [client,instantiate,pay,payLaw]
    simp only [payment,Bool.false_eq_true,if_false,ih]

theorem idealLaw (t : Client I V n r) (h : Store) :
    projectedCampaign R e a (renderPayment e) w (client t) h = execute R e a w true t h := by
  induction t generalizing h with
  | done v => simp only [execute,output,client,projectedCampaign,bind_const]
  | ask b k ih => simp only [client,projectedCampaign,askLaw,ih]
  | pay i k ih =>
    rw [client,projectedCampaign,payLaw]
    simp only [payment,if_true,ih]

end Joint
end V2.ZK.Campaign.Seeded.Online.Wire
