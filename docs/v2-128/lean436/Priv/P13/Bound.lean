import Priv.P13.Distribution
import Priv.P13.Cost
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

abbrev Failure (S : Finset Bytes) := Fin internal × (Fin internal ⊕ (↥S × Fin 6))
def bad (S : Finset Bytes) (i : Failure S) (x : AllWords) :=
  match i.2 with
  | .inl j => i.1 ≠ j ∧ x i.1 = x j
  | .inr (k,u) => x i.1 = fieldAt k.val u

def cost (n : ℕ) : ℝ := (internal : ℝ)*(internal + (n : ℝ)*6)/radix
variable (e : Fin orderF ≃ F) (R : Finset Bytes) (c : Request) (h : Store) (w : Coins)
  (S : Finset Bytes)

theorem atomBound (i : Failure S) :
    avg (uniformOfFintype AllWords) (fun x => if bad S i x then 1 else 0) ≤ 1 / (radix : ℝ) := by
  rcases i with ⟨i,j|⟨k,u⟩⟩
  · by_cases eq : i = j
    · exact guess i (fun _ => 0) (fun _ _ _ => rfl) (bad S (i,.inl j)) (fun _ h => (h.1 eq).elim)
    exact guess i (fun x => x j) (fun _ _ a => a _ (Ne.symm eq)) (bad S (i,.inl j)) (fun _ h => h.2)
  · exact guess i (fun _ => fieldAt k.val u) (fun _ _ _ => rfl) (bad S (i,.inr (k,u))) (fun _ h => h)

attribute [local irreducible] reading hashedTrial decidePool
theorem transfer (ok : w.ok 0 = true) (all : complete R) (past : coversStore S h) :
    Close (hashedTrial e R c h w) (poolTrial e) (cost S.card) := by
  rw [realLaw,← rawLaw]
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
  rw [compareFirst e R c h w x ok inj all free]

theorem estimate (n : ℕ) (size : n ≤ 2^97) : cost n ≤ dy 129 := by
  have b : (n:ℝ) ≤ 2^97 := by exact_mod_cast size
  unfold cost dy radix internal
  push_cast
  linarith only [b]

theorem independence (T : Finset Bytes) (d : Request) (g : Store) (v : Coins)
    (ok : w.ok 0 = true) (ok' : v.ok 0 = true) (all : complete R)
    (past : coversStore S h) (other : coversStore T g)
    (size : S.card ≤ 2^97) (size' : T.card ≤ 2^97) :
    Close (hashedTrial e R c h w) (hashedTrial e R d g v) (dy 128) := by
  have l := (transfer e R c h w S ok all past).mono (estimate _ size)
  have r := (transfer e R d g v T ok' all other).mono (estimate _ size')
  have rev : Close (poolTrial e) (hashedTrial e R d g v) (dy 129) :=
    fun test => by rw [abs_sub_comm]; exact r test
  exact (l.trans rev).mono (by norm_num [dy])

#print axioms atomBound
#print axioms transfer
#print axioms estimate
#print axioms independence
end TrialHash
end V2.ZK.Campaign.Seeded.Online.Wire
