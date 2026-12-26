import Priv.P14.Replay
import Priv.P13.Values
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


open TrialHash
abbrev Info := (Reason ⊕ Bool) × Option (Fin 3 ↪ Outside Record.excluded) × Option (Draws 22 × Option Sound.Sample)
abbrev Record8 := Fin 8 → Option (Option Info)

variable (e : Fin orderF ≃ F)
def detail (p : Trial.Pool) : Info :=
  (decidePool e p,circles e p.1.1,
    if circles e p.1.1 = none then none else some (p.2,chooseSet p.1.2))
def entry (s : Observer.Sample) :=
  if (supply e (fun _ => s) 0).2 then some (detail e s.2.2) else none
def rejects (u : Option Info) := ∃ v, u = some v ∧ v.1.isLeft = true
def reached (f : Fin 8 → Option Info) (i : Fin 8) := ∀ j < i, rejects (f j)
def stopped (f : Fin 8 → Option Info) : Record8 :=
  fun i => if reached f i then some (f i) else none

def onlineEntry (w : Coins) (l : Log) (i : Fin 8) : Option Info :=
  if w.ok i then some (values e (replies l i)) else none

theorem retryIff (w : Coins) (l : Log) (i : Fin 8) :
    rejects (onlineEntry e w l i) ↔ w.ok i = true ∧ (verdict e l i).isLeft = true := by
  have a (z : Reason ⊕ Option Trial.Pool) : (signal z).isLeft = z.isLeft := by cases z <;> rfl
  simp only [rejects,onlineEntry]
  by_cases ok : w.ok i = true <;> simp [ok,values,decidePool,a,verdict]

theorem stopEq (f g : Fin 8 → Option Info)
    (h : ∀ i, reached f i → f i = g i) : stopped f = stopped g := by
  have same (i) : reached f i ↔ reached g i := by
    induction i using WellFoundedLT.induction with
    | ind i ih =>
      constructor
      · intro a j hj
        rw [← h j (fun k hk => a k (hk.trans hj))]
        exact a j hj
      · intro a j hj
        rw [h j ((ih j hj).mpr (fun k hk => a k (hk.trans hj)))]
        exact a j hj
  funext i
  by_cases r : reached f i
  · rw [stopped,stopped,if_pos r,if_pos ((same _).mp r),h i r]
  · rw [stopped,stopped,if_neg r,if_neg (mt (same _).mpr r)]

variable (R : Finset Bytes) (c : Request) (h : Store)
def observed (x : AllWords) (m : ℕ) (p : Fin m → Event) (y : Words m) :=
  stopped (onlineEntry e (coinsAt e x) (replaySlots R e c (coinsAt e x) m p (fun _ => none) h y).1)
def hashedHistory (x : AllWords) := observed e R c h x _ order.symm (x ∘ reserve)
def history (b : Observer.Bundle) := stopped (entry e ∘ b)

attribute [local irreducible] replaySlots
theorem alignedWhenLive (x : AllWords) (w : Coins) (l : Log) (n : ℕ)
    (law : labels e w x l n) (big : ∀ j, time j < n)
    (i : Fin 8) (a : live e w l i) :
    aligned e (replies l i) (fun k => x (hashAt (i,k))) := by
  intro k lt g on
  refine law (readAt i k) (big _) ⟨?_,fun _ => on⟩
  exact ⟨a,g.1,g.2,fun z => False.elim (by change 221 ≤ k.val at z; omega),
    fun z => False.elim (by change 224 ≤ k.val at z; omega)⟩

theorem endLabels (x : AllWords) (w : Coins) (m : ℕ) (p : Fin m → Event)
    (clock : ∀ k, time (p k) = k.val) (salt : salts w x) (all : complete R)
    (inj : Function.Injective x) (free : clearAt x h 0) :
    labels e w x (replaySlots R e c w m p (fun _ => none) h
      (fun k => x (Online.slot (p k)))).1 m := by
  have law := replay R e w x c m p (fun _ => none) h 0
    (fun k => by rw [clock,zero_add]) salt inj all (fun j lt => False.elim (Nat.not_lt_zero _ lt)) free
  rw [zero_add] at law
  exact law

theorem historyOf (x : AllWords) (l : Log) (n : ℕ)
    (law : labels e (coinsAt e x) x l n) (big : ∀ j, time j < n) :
    stopped (onlineEntry e (coinsAt e x) l) = history e (byQuery x).1 := by
  apply stopEq
  intro i hi
  let w := coinsAt e x
  change (if w.ok i then some (values e (replies l i)) else none) =
    (if w.ok i then some (detail e (challenges (fun k => x (hashAt (i,k))))) else none)
  split
  next a =>
    have liveI : live e w l i := ⟨a,fun j hj => (retryIff e w l j).mp (hi j hj)⟩
    exact congrArg some (valuesAgree e _ _ (alignedWhenLive e x w l n law big i liveI))
  · rfl

theorem uniformHistory (x : AllWords) (m : ℕ) (p : Fin m → Event)
    (clock : ∀ k, time (p k) = k.val) (big : ∀ j, time j < m)
    (all : complete R) (inj : Function.Injective x) (free : clearAt x h 0) :
    observed e R c h x m p (fun k => x (Online.slot (p k))) = history e (byQuery x).1 :=
  historyOf e x _ _ (endLabels e R c h x (coinsAt e x) m p clock (fun _ _ => rfl) all inj free) big

attribute [local irreducible] observed
theorem sameHistory (x : AllWords) (all : complete R) (inj : Function.Injective x)
    (free : clearAt x h 0) : hashedHistory e R c h x = history e (byQuery x).1 :=
  uniformHistory e R c h x _ order.symm (fun k => by rw [time,Equiv.apply_symm_apply])
    (fun j => (order j).isLt) all inj free

theorem joint (S : Finset Bytes) (all : complete R) (past : coversStore S h) :
    Close ((uniformOfFintype AllWords).map (hashedHistory e R c h))
      ((uniformOfFintype Observer.Bundle).map (history e)) (TrialHash.cost S.card) := by
  have eq : (uniformOfFintype Observer.Bundle).map (history e) =
      (uniformOfFintype AllWords).bind (fun x => PMF.pure (history e (byQuery x).1)) := by
    rw [split byQuery]
    simp only [Equiv.apply_symm_apply,PMF.bind_const]; rfl
  have size : Fintype.card (Failure S) = internal*(internal+S.card*6) := by
    unfold Failure
    rw [Fintype.card_prod,Fintype.card_sum,Fintype.card_prod,Fintype.card_coe,
      Fintype.card_fin,Fintype.card_fin]
  have fee : TrialHash.cost S.card = Fintype.card (Failure S) / (radix : ℝ) := by
    rw [size,TrialHash.cost]; push_cast; rfl
  rw [eq,fee,PMF.map]
  refine sites _ _ _ (bad S) ?_ (atomBound S)
  intro x good
  have inj : Function.Injective x := fun i j eq => by_contra fun ne => good (i,.inl j) ⟨ne,eq⟩
  refine congrArg PMF.pure (sameHistory e R c h x all inj ?_)
  intro i k _ label
  apply past
  intro mem
  obtain ⟨j,u,eq⟩ := (pinned x k i label).2
  exact good (j,.inr (⟨k,mem⟩,u)) eq

end Joint
end V2.ZK.Campaign.Seeded.Online.Wire
