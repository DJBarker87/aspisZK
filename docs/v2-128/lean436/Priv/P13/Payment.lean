import Priv.P13.Unconditional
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


variable (e : Fin orderF ≃ F) (R : Finset Bytes) (c : Request) (h : Store) (S : Finset Bytes)
local notation "μ" => uniformOfFintype AllWords
def resultBit (o : Outcome) := PMF.pure (firstProof (serialise o))
def runBit (x : AllWords) := resultBit (runPayment R e c h x).1
def testBit (z : Option (Reason ⊕ Bool)) := PMF.pure (success z)

attribute [local irreducible] replaySlots finish
theorem matchesBit (x : AllWords) :
    runBit e R c h x = testBit (attempt e R c h x) := by
  simp only [runBit,resultBit,runPayment,whole,wholeAt,firstResult,testBit,attempt,liveSignal]
  rfl

def observeFirst (c : Request) : Calls Bool 1 0 :=
  .pay c fun o => .done (resultBit o)

theorem done (b : PMF Bool) : integrated R e (.done b) h = b := by
  unfold integrated
  have g (t : Table R) :
      Secret.ideal (compile e (.done b)) (Deferred.oracle R h t) = b := by
    simp only [compile,Secret.ideal,Secret.dry,PMF.bind_const]
  simp only [g,PMF.bind_const]

attribute [local irreducible] runPayment attempt
theorem paymentLaw : integrated R e (observeFirst c) h =
    ((μ).map (attempt e R c h)).bind testBit := by
  rw [observeFirst,pay,PMF.bind_map]
  simp only [done]
  exact congrArg (PMF.bind μ) (funext (matchesBit e R c h))

variable {a : Online.Input} (v : Witness a)
include v in
theorem paymentClose (all : complete R) (past : coversStore S h) :
    Close (integrated R e (observeFirst c) h) ((poolTrial e).bind publishes)
      (cost S.card + Strict.loss) := by
  have eq : ((poolTrial e).map some).bind testBit = (poolTrial e).bind publishes := by
    rw [PMF.bind_map]
    apply congrArg (PMF.bind _)
    funext z
    cases z <;> rfl
  rw [paymentLaw,← eq]
  intro test
  rw [PMF.bind_bind,PMF.bind_bind]
  exact comparison e R c h S v all past (fun z => (testBit z).bind test)

def observer : Client Unit Bool 1 0 := .pay () (fun z => .done (PMF.pure (firstProof z)))
variable (p : PublicPayment) (u : Witness (statement p))
local notation "fam" => (fun _ : Unit => p)
local notation "wit" => (fun _ : Unit => u)
def realBit := real e fam wit observer
def oneCost := Secret.cost internal 200 (Strict.limit 1 0 0 0) radix + (cost 0 + Strict.loss)

attribute [local irreducible] domain observeFirst
theorem singlePayment :
    Close (realBit e p u) ((poolTrial e).bind publishes) oneCost := by
  obtain ⟨T,all⟩ := universeExists
  let D := domain e fam wit observer
  let U := D ∪ T
  have inc : D ⊆ U := Finset.subset_union_left
  have full : complete U := fun k key => Finset.mem_union_right _ (all k key)
  have l := Online.many e (uniformOfFintype (Table U)) (fun _ => observeFirst (request u))
    (Deferred.oracle U start) 0 0 0 (by decide)
  rw [Nat.cast_one,one_mul] at l
  have r := paymentClose e U (request u) start ∅ u full (fun _ _ => rfl)
  rw [Finset.card_empty] at r
  rw [realBit,real,← enlarge e fam wit observer U inc]
  have same : instantiate (statement ∘ fam) wit (client observer) = observeFirst (request u) := by
    unfold observeFirst
    simp only [observer,client,instantiate,resultBit,Function.comp_apply]
  rw [campaign,same]
  exact l.trans r

theorem exactPublication :
    1 - (Trial.Four.cost : ℝ) - oneCost ≤ yes (realBit e p u) := by
  have cmp := singlePayment e p u (fun b => PMF.pure b)
  rw [PMF.bind_pure,PMF.bind_pure] at cmp
  linarith only [poolSuccess e,(abs_le.mp cmp).1]

theorem oneSmall : oneCost ≤ dy 200 := by
  rw [oneCost,Strict.floorValue]
  norm_num [Secret.cost,internal,Strict.limit,cost,radix,dy]

theorem realPublication : 9102557/10000000 < yes (realBit e p u) := by
  have up := (Rat.cast_lt (K := ℝ)).mpr Trial.Four.slack
  push_cast at up
  have fee := oneSmall
  unfold dy at fee
  linarith only [exactPublication e p u,up,fee]

theorem realIndependence (p' : PublicPayment) (u' : Witness (statement p')) :
    Close (realBit e p u) (realBit e p' u') (dy 199) := by
  have rev : Close ((poolTrial e).bind publishes) (realBit e p' u') oneCost :=
    fun test => by rw [abs_sub_comm]; exact singlePayment e p' u' test
  exact ((singlePayment e p u).trans rev).mono ((add_le_add oneSmall oneSmall).trans
    (by norm_num [dy]))

#print axioms exactPublication
#print axioms oneSmall
#print axioms realPublication
#print axioms realIndependence
#print axioms matchesBit
#print axioms paymentLaw
#print axioms paymentClose
#print axioms singlePayment
end TrialHash
end V2.ZK.Campaign.Seeded.Online.Wire
