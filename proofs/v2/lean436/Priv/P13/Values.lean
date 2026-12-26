import Priv.P13.Payment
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
namespace TrialHash
open Sound.RO.Exchange.Strict.Sequential
local instance : NeZero orderF := ⟨Fintype.card_ne_zero⟩


variable (e : Fin orderF ≃ F)
def values (x : Prefix) :=
  let p := challenges x
  let circle := circles e p.1.1
  (decidePool e p, circle, if circle = none then none else some (p.2,chooseSet p.1.2))

attribute [local irreducible] circles chooseSet decidePool
theorem valuesAgree (x y : Prefix) (a : aligned e x y) : values e x = values e y := by
  have c := sameCircle e x y a
  simp only [values,stoppedDecision e x y a,← c]
  by_cases good : circles e (challenges x).1.1 ≠ none
  · obtain ⟨l,r⟩ := fields e x y a good
    rw [l,r]
  · rw [if_pos (not_not.mp good),if_pos (not_not.mp good)]

variable (R : Finset Bytes) (c : Request) (h : Store) (w : Coins)
local notation "μ" => uniformOfFintype AllWords

def readValues (m : ℕ) (p : Fin m → Event) (y : Labels m radix) :=
  values e (replies (replaySlots R e c w m p (fun _ => none) h y).1 0)

def viaTable (m : ℕ) (p : Fin m → Event) :=
  (uniformOfFintype (Table R)).bind fun t =>
    PMF.pure (values e (replies (fill e c w (Deferred.oracle R h t) m p (fun _ => none)) 0))

def derived :=
  (μ).bind fun x => viaTable e R c h (salted w x) _ order.symm
def independent := (μ).map fun x => values e (raw x)

attribute [local irreducible] fill replaySlots values
theorem valueLaw :
    derived e R c h w =
      (μ).bind (fun x => PMF.pure (readValues e R c h (salted w x) _ order.symm (x ∘ reserve))) := by
  have table (m : ℕ) (p : Fin m → Event) (z : Coins) :
      viaTable e R c h z m p =
        (uniformOfFintype (Labels m radix)).bind (fun y => PMF.pure (readValues e R c h z m p y)) := by
    let k := fun l (_ : Bytes → Digest) => PMF.pure (values e (replies l 0))
    unfold viaTable
    rw [defer R e c z k m p _ h]
    simp only [k,PMF.bind_const,readValues]
  simp only [derived,table]
  exact separate reserve Online.injective (salted w) (independentSalts w)
    (fun z y => PMF.pure (readValues e R c h z _ order.symm y))

theorem commonValues (x : AllWords) (m : ℕ) (p : Fin m → Event)
    (clocked : ∀ j, rank (p j) = j.val) (big : ∀ j, rank j < m)
    (ok : w.ok 0 = true) (salt : salts w x) (inj : Function.Injective x)
    (all : complete R) (free : clearAt x h 0) :
    readValues e R c h w m p (fun j => x (Online.slot (p j))) = values e (raw x) := by
  have law := replay R e w x c m p (fun _ => none) h 0
    (fun k => by rw [clocked,zero_add]) salt inj all (fun j lt => False.elim (Nat.not_lt_zero _ lt)) free
  rw [zero_add] at law
  apply valuesAgree
  intro j hj g on
  exact law (call j) (big _)
    (le_of_not_gt fun t => (not_lt.mpr (show j ≤ (220 : Fin 245) from hj))
      ((earlierCall _ _).mp t)) ⟨ok,g,fun _ => on⟩

attribute [local irreducible] readValues viaTable
variable (S : Finset Bytes)
theorem valuesClose (ok : w.ok 0 = true) (all : complete R) (past : coversStore S h) :
    Close (derived e R c h w) (independent e) (cost S.card) := by
  rw [valueLaw,independent,PMF.map]
  have size : Fintype.card (Failure S) = internal*(internal+S.card*6) := by
    unfold Failure
    rw [Fintype.card_prod,Fintype.card_sum,Fintype.card_prod,Fintype.card_coe,
      Fintype.card_fin,Fintype.card_fin]
  have fee : cost S.card = Fintype.card (Failure S) / (radix : ℝ) := by
    rw [size,cost]; push_cast; rfl
  rw [fee]
  refine sites _ _ _ (bad S) ?_ (atomBound S)
  intro x good
  have inj : Function.Injective x := fun i j eq => by_contra fun ne => good (i,.inl j) ⟨ne,eq⟩
  have free : clearAt x h 0 := by
    intro i k _ _ label
    apply past
    intro mem
    obtain ⟨j,u,eq⟩ := (pinned x k i label).2
    exact good (j,.inr (⟨k,mem⟩,u)) eq
  exact congrArg PMF.pure (commonValues e R c h (salted w x) x _ order.symm
    (fun k => by rw [rank,Equiv.apply_symm_apply]) (fun j => (order j).isLt)
    ok (fun _ _ => rfl) inj all free)

theorem valuesIndependent (T : Finset Bytes) (d : Request) (g : Store) (v : Coins)
    (ok : w.ok 0 = true) (ok' : v.ok 0 = true) (all : complete R)
    (past : coversStore S h) (other : coversStore T g)
    (size : S.card ≤ 2^97) (size' : T.card ≤ 2^97) :
    Close (derived e R c h w) (derived e R d g v) (dy 128) := by
  have l := (valuesClose e R c h w S ok all past).mono (estimate _ size)
  have r := (valuesClose e R d g v T ok' all other).mono (estimate _ size')
  have rev : Close (independent e) (derived e R d g v) (dy 129) :=
    fun test => by rw [abs_sub_comm]; exact r test
  exact (l.trans rev).mono (by norm_num [dy])

#print axioms valuesAgree
#print axioms valueLaw
#print axioms commonValues
#print axioms valuesClose
#print axioms valuesIndependent
end TrialHash
end V2.ZK.Campaign.Seeded.Online.Wire
