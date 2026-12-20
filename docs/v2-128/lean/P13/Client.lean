import P13.Cost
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

variable {n r m : ℕ} {V : Type} (e : Fin orderF ≃ F) (k : Bytes)
def reads (g : Game V n r) := ∀ y f, ∃ j, Secret.keys g y f j = k

theorem castReads (eq : m = r) (g : Game V n r) (h : reads k g) :
    reads k ((congrArg (Game V n) eq).mpr g) := by subst m; exact h

theorem readAsk (b : Bytes) (t : Digest → Game V n r) (h : b = k ∨ ∀ d, reads k (t d)) :
    reads k (.ask b t) := by
  intro y f
  rcases h with rfl|h
  · exact ⟨0,by rw [Secret.keys,Fin.cons_zero]⟩
  obtain ⟨j,hj⟩ := h (f b) y f
  exact ⟨j.succ,by rw [Secret.keys,Fin.cons_succ,hj]⟩

theorem readDrive (c : Request) (w : Coins) (t : Log → Game V n r)
    (ok : ∀ l, reads k (t l)) (m : ℕ) (p : Fin m → Event) (l : Log) :
    reads k (drive e c w t m p l) := by
  induction m generalizing l with
  | zero => exact ok l
  | succ m ih =>
    rw [drive]; exact readAsk _ _ _ (.inr fun _ => ih _ _)

attribute [local irreducible] drive
theorem visitPay (c : Request) (t : Outcome → Calls V n r) (ok : ∀ o, visited e (t o) k) :
    visited e (.pay c t) k := by
  unfold visited
  rw [compile]
  apply castReads k (single n r)
  apply readAsk
  right
  intro d y f
  rw [Secret.keys]
  let z := (draw e c.publicInput d).emit (y 0)
  exact readDrive e k c z (fun l => compile e (t (finish e z l))) (fun _ => ok _)
    _ order.symm (fun _ => none) (Fin.tail y) f

theorem visitAsk (b : Bytes) (t : Digest → Calls V n r)
    (ok : b = k ∨ ∀ d, visited e (t d) k) : visited e (.ask b t) k := by
  unfold visited
  rw [compile]
  apply castReads k (show charge n (r+1) = charge n r+1 by unfold charge; omega)
  exact readAsk _ _ _ ok

def batchQueries : (r : ℕ) → (Fin r → Bytes) → Client Unit Bool 0 r
  | 0,_ => .done (PMF.pure false)
  | r+1,f => .ask (f 0) fun _ => batchQueries r (Fin.tail f)
def repeatPay (t : Client Unit Bool 0 r) : (n : ℕ) → Client Unit Bool n r
  | 0 => t
  | n+1 => .pay () fun _ => repeatPay t n
def query (b : Bucket) (j : Offset) := blank (layout.symm (b,j))
def fixedClient (n : ℕ) (b : Bucket) := repeatPay (batchQueries (2^96) (query b)) n

variable (a : Online.Input) (w : Witness a)
local notation "exec" => instantiate (fun _ : Unit => a) (fun _ => w)
attribute [local irreducible] compile gather visited
theorem allQueries (r : ℕ) (f : Fin r → Bytes) (j : Fin r) :
    f j ∈ footprint (batchQueries r f) ∧ visited e (exec (client (batchQueries r f))) (f j) := by
  induction r with
  | zero => exact Fin.elim0 j
  | succ r ih =>
    rw [batchQueries,footprint,client,instantiate]
    cases j using Fin.cases with
    | zero => exact ⟨Finset.mem_insert_self ..,visitAsk _ _ _ _ (.inl rfl)⟩
    | succ j =>
      obtain ⟨mem,hit⟩ := ih (Fin.tail f) j
      exact ⟨Finset.mem_insert_of_mem (belongs (fun _ : Digest => footprint
        (batchQueries r (Fin.tail f))) 0 _ mem),visitAsk _ _ _ _ (.inr fun _ => hit)⟩

theorem allPayments (n : ℕ) (t : Client Unit Bool 0 r) (mem : k ∈ footprint t)
    (hit : visited e (exec (client t)) k) :
    k ∈ footprint (repeatPay t n) ∧ visited e (exec (client (repeatPay t n))) k := by
  induction n with
  | zero => exact ⟨mem,hit⟩
  | succ n ih =>
    rw [repeatPay,footprint,client,instantiate]
    exact ⟨belongs (fun _ : Codes => footprint (repeatPay t n)) (.inl 0) _ ih.1,
      visitPay _ _ _ _ (fun _ => ih.2)⟩

theorem completeQueries (n : ℕ) (d : Digest) :
    blank d ∈ footprint (fixedClient n (bucket d)) ∧
    visited e (exec (client (fixedClient n (bucket d)))) (blank d) := by
  have h := allQueries e a w _ (query (bucket d)) (layout d).2
  have eq : query (bucket d) (layout d).2 = blank d := by
    unfold query bucket; rw [Prod.mk.eta,Equiv.symm_apply_apply]
  rw [eq] at h
  exact allPayments e _ a w n _ h.1 h.2
#print axioms castReads
#print axioms readAsk
#print axioms readDrive
#print axioms visitPay
#print axioms visitAsk
#print axioms allQueries
#print axioms allPayments
#print axioms completeQueries
end V2.ZK.Campaign.Seeded.Online.Wire
