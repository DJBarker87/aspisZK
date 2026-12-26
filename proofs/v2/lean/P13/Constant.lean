import P13.Campaign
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

variable {n r m : ℕ} (e : Fin orderF ≃ F)

def silent (g : Game Bool n r) := ∀ {a : ℕ} (h : CacheAt a), Secret.real [] g h = PMF.pure false

theorem silentCast (eq : m = r) (g : Game Bool n r) (h : silent g) :
    silent ((congrArg (Game Bool n) eq).mpr g) := by subst m; exact h

theorem silentDrive (c : Request) (w : Coins) (t : Log → Game Bool n r)
    (ok : ∀ l, silent (t l)) (m : ℕ) (p : Fin m → Event) (l : Log) :
    silent (drive e c w t m p l) := by
  induction m generalizing l with
  | zero => exact ok l
  | succ m ih =>
    intro a h
    rw [drive,Secret.real]
    exact ih _ _ _

attribute [local irreducible] drive
theorem silentPay (c : Request) (t : Outcome → Calls Bool n r)
    (ok : ∀ o, silent (compile e (t o))) : silent (compile e (.pay c t)) := by
  rw [compile]
  apply silentCast (single n r)
  intro a h
  rw [Secret.real,Secret.real,experiment]
  have step (w : Coins) : silent (issue e w c (fun o => compile e (t o))) :=
    silentDrive e c w _ (fun _ => ok _) _ order.symm (fun _ => none)
  simp only [silent] at step
  simp only [step,PMF.bind_const]

theorem silentAsk (b : Bytes) (t : Digest → Calls Bool n r)
    (ok : ∀ z, silent (compile e (t z))) : silent (compile e (.ask b t)) := by
  rw [compile]
  apply silentCast (show charge n (r+1) = charge n r+1 by unfold charge; omega)
  intro a h
  rw [Secret.real]
  exact ok _ _

variable (p : PublicPayment) (u : Witness (statement p))
local notation "fam" => (fun _ : Unit => p)
local notation "exec" => instantiate (statement ∘ fam) (fun _ => u)
def constantResult (t : Client Unit Bool n r) :=
  silent (compile e (exec (client t))) ∧ ∀ h, interact e fam t h = PMF.pure false

theorem queriesConstant (r : ℕ) (f : Fin r → Bytes) : constantResult e p u (batchQueries r f) := by
  induction r with
  | zero => simp only [constantResult,batchQueries,client,instantiate,compile,silent,Secret.real,
      interact,forall_const]; exact ⟨fun _ => trivial,trivial⟩
  | succ r ih =>
    rw [constantResult,batchQueries,client,instantiate]
    exact ⟨silentAsk _ _ _ (fun _ => (ih _).1),fun h => by
      simp only [interact,(ih (Fin.tail f)).2,PMF.bind_const]⟩

theorem paymentsConstant (n : ℕ) (t : Client Unit Bool 0 r) (ok : constantResult e p u t) :
    constantResult e p u (repeatPay t n) := by
  induction n with
  | zero => exact ok
  | succ n ih =>
    rw [constantResult,repeatPay,client,instantiate]
    exact ⟨silentPay _ _ _ (fun _ => ih.1),fun h => by
      simp only [interact,ih.2,PMF.bind_const]⟩

theorem zeroAdvantage (n : ℕ) (b : Bucket) :
    real e fam (fun _ => u) (fixedClient n b) =
    interact e fam (fixedClient n b) start := by
  have ok : constantResult e p u (fixedClient n b) :=
    paymentsConstant e p u n _ (queriesConstant e p u _ (query b))
  rw [ok.2,real,campaign,actual]
  have eq (h : CacheAt 0) := ok.1 h
  simp only [eq,PMF.bind_const]

#print axioms silentCast
#print axioms silentDrive
#print axioms silentPay
#print axioms silentAsk
#print axioms queriesConstant
#print axioms paymentsConstant
#print axioms zeroAdvantage
end V2.ZK.Campaign.Seeded.Online.Wire
