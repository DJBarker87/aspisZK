import Priv.P13.First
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
def attempt (x : AllWords) :=
  if (coinsAt e x).ok 0 then some (reading e R c h (material e (alloc x).1.1) x) else none

def samplePool (x : AllWords) := decidePool e (challenges (raw x))

def reference (x : AllWords) := if (coinsAt e x).ok 0 then some (samplePool e x) else none

attribute [local irreducible] reading coinsAt decidePool
theorem replayBound (all : complete R) (past : coversStore S h) :
    Close ((μ).map (attempt e R c h)) ((μ).map (reference e)) (cost S.card) := by
  have size : Fintype.card (Failure S) = internal*(internal+S.card*6) := by
    unfold Failure
    rw [Fintype.card_prod,Fintype.card_sum,Fintype.card_prod,Fintype.card_coe,
      Fintype.card_fin,Fintype.card_fin]
  have fee : cost S.card = Fintype.card (Failure S) / (radix : ℝ) := by
    rw [size,cost]; push_cast; rfl
  rw [fee,PMF.map,PMF.map]
  refine sites _ _ _ (bad S) ?_ (atomBound S)
  intro x good
  have inj : Function.Injective x := fun i j eq => by_contra fun ne => good (i,.inl j) ⟨ne,eq⟩
  have free : clearAt x h 0 := by
    intro i k _ _ label
    apply past
    intro mem
    obtain ⟨j,u,eq⟩ := (pinned x k i label).2
    exact good (j,.inr (⟨k,mem⟩,u)) eq
  simp only [Function.comp_apply,attempt,reference]
  split
  next ok =>
    have ok' : (material e (alloc x).1.1).ok 0 = true := by
      unfold coinsAt at ok
      exact ok
    rw [compareFirst e R c h _ x ok' inj all free]
    rfl
  · rfl

variable {a : Online.Input} (v : Witness a)
include v in
theorem privateLoss : Close ((μ).map (reference e)) ((poolTrial e).map some) Strict.loss := by
  rw [← rawLaw,PMF.map_bind,PMF.map]
  refine Close.mono ?_ (drawLoss e v)
  unfold chance
  apply mixture
  intro x
  simp only [Function.comp_apply,PMF.pure_map,reference,samplePool]
  by_cases ok : (coinsAt e x).ok 0 = true
  · rw [if_pos ok,if_neg (not_not.mpr ok)]
    exact Close.same _
  · rw [if_neg ok,if_pos ok]
    exact Close.one _ _

include v in
theorem comparison (all : complete R) (past : coversStore S h) :
    Close ((μ).map (attempt e R c h)) ((poolTrial e).map some) (cost S.card + Strict.loss) :=
  (replayBound e R c h S all past).trans (privateLoss e v)

theorem twoInputs (T : Finset Bytes) (d : Request) (g : Store)
    (all : complete R) (past : coversStore S h) (other : coversStore T g)
    (size : S.card ≤ 2^97) (size' : T.card ≤ 2^97) :
    Close ((μ).map (attempt e R c h)) ((μ).map (attempt e R d g)) (dy 128) := by
  have l := (replayBound e R c h S all past).mono (estimate _ size)
  have r := (replayBound e R d g T all other).mono (estimate _ size')
  have rev : Close ((μ).map (reference e)) ((μ).map (attempt e R d g)) (dy 129) :=
    fun test => by rw [abs_sub_comm]; exact r test
  exact (l.trans rev).mono (by norm_num [dy])

#print axioms replayBound
#print axioms privateLoss
#print axioms comparison
#print axioms twoInputs
end TrialHash
end V2.ZK.Campaign.Seeded.Online.Wire
