import Mixed10
import Mass9

noncomputable section
namespace V2.ComposeCoupled.R3.Nine
open Coupling Coupling.R3 Cost2 Sound.RO Sound.RO.Exchange MultiRho3 ZK3 ZK3.Hybrid.Lazy ZK3.Honest
open ZK3.Campaign ZK3.Campaign.Seeded ZK3.Campaign.Seeded.Online Wire
open AspisV2Prover f5w24_prover Lower7
open scoped Classical V2.Sound.Concrete
set_option autoImplicit false
set_option maxRecDepth 4096
set_option synthInstance.maxSize 4096
set_option maxHeartbeats 420000

-- Either use no query coefficients, or use at most ten queries and no circle coefficients.
def narrow (p : Concrete.Points) :=
  ∃ (u : Obs →ₗ[Sound.M] Sound.M) (S : Finset (Fin 21)), S.card ≤ 10 ∧
    (S = ∅ ∨ ∀ i : Fin 119, i.val < 35 → 4 ≤ i.val % 7 → u (Pi.single i 1) = 0) ∧
    (∀ j : Fin 1024, u (raw p j.val) = if Concrete.inactive j.val then 1 else 0) ∧
    ∀ i : Fin 119, 35 ≤ i.val → (⟨(i.val-35)/4,by omega⟩ : Fin 21) ∉ S →
      u (Pi.single i 1) = 0

local notation "π₀" => FieldOrder.layout
local notation "e₀" => v2EquivF_comp
def narrowEvent : Event := fun b l i t =>
  Risk.lower e₀ b l i t ∧ narrow (points e₀ (challenges (replies l i)))
def counted : Event := fun b l i t =>
  Risk.lower e₀ b l i t ∧ ¬narrow (points e₀ (challenges (replies l i)))

theorem lengthVisits {I V : Type} {n q : ℕ} (H : MultiRho3.Hash)
    (a : I → PublicPayment) (w : ∀ j, Online.Witness (statement (a j)))
    (t : Client I V n q) (s : Masters n) : (visits e₀ H π₀ a w t s).length ≤ n := by
  induction t with
  | done => simp [visits]
  | ask k f ih => rw [visits]; exact ih _ _
  | pay j f ih =>
    rw [visits,List.length_cons]
    apply Nat.succ_le_succ
    split
    · exact Nat.zero_le _
    · exact ih _ _

private theorem bound {A J : Type} [Fintype A] [Fintype J] (μ : PMF A)
    (P : A → Prop) (B : J → A → Prop)
    (sub : ∀ a, P a → ∃ j, B j a) (h : ∀ j, chance μ (B j) ≤ (Count.single + Count.mixed)) :
    chance μ P ≤ Fintype.card J * (Count.single + Count.mixed) := by
  let Y (j : J) (a : A) : ℝ := if B j a then 1 else 0
  calc
    _ ≤ avg μ (fun a => ∑ j, Y j a) := by
      apply meanMono
      intro a
      have nn (j : J) (_ : j ∈ Finset.univ) : 0 ≤ Y j a := by unfold Y; split <;> simp
      split
      next ha =>
        obtain ⟨j,hj⟩ := sub a ha
        simpa only [Y,ite_eq_left hj] using Finset.single_le_sum nn (Finset.mem_univ j)
      · exact Finset.sum_nonneg nn
    _ = ∑ j, chance μ (B j) := by
      simp only [chance,avg,Y,Finset.mul_sum]; rw [Finset.sum_comm]
    _ ≤ ∑ _ : J, (Count.single + Count.mixed) := Finset.sum_le_sum fun j _ => h j
    _ = _ := by rw [Finset.sum_const,Finset.card_univ,nsmul_eq_mul]

variable {K I V : Type} [Fintype K] (keys : PMF K)
  (D : Sound.IOP.Geometry Sound.M Sound.F Sound.G)
  (family : K → I → PublicPayment)
  (v : ∀ x j, Builder.Valid (family x j) D)
  (lo hi : SharedLoPoints) (other : Retry5.Output → Wire.Result)
  (user : K → Client I V Npriv Qpriv) (U : K → Finset Bytes)
local notation "P" => (inputs D family v)
local notation "A" => (canonical family)
local notation "w" => (witnesses D A P (valid D family v))
local notation "hit" => (occurs D family v lo hi other user U)

def slot (x : K) (j : Fin Npriv × Fin 8) (r : MultiRho3.Randomness (U x) Npriv) :=
  let H := Deferred.oracle (U x) start r.1
  ¬marked D family v lo hi other user U x r ∧
    ∃ u, (visits e₀ H π₀ (A x) (w x) (clientAt user x) r.2)[j.1.val]? = some u ∧
      let c := Online.request (w x u.1)
      let b := bundle π₀ e₀ H c u.2
      let a := P x u.1
      counted b (MultiRho3.logOf e₀ H c b) j.2 (trial H a.pub a.trace u.2 lo hi)

local notation "atSlot" => (slot D family v lo hi other user U)
def narrowMass := avg keys fun x => chance (coins (U x) Npriv) (hit narrowEvent x)

theorem campaignCount
    (per : ∀ x j, chance (coins (U x) Npriv) (atSlot x j) ≤ (Count.single + Count.mixed)) :
    lowerMass keys D family v lo hi other user U ≤
      narrowMass keys D family v lo hi other user U + (3/4)/2^130 := by
  rw [← constantMean keys ((3/4)/2^130)]
  unfold lowerMass narrowMass
  rw [show ∀ (f g : K → ℝ), avg keys f + avg keys g = avg keys (fun x => f x + g x)
    from fun f g => by simp only [avg,mul_add,Finset.sum_add_distrib]]
  apply meanMono
  intro x
  refine subdivide _ (left := hit narrowEvent x) (right := hit counted x) ?_ le_rfl ?_
  · rintro r ⟨good,u,mem,i,low⟩
    by_cases h : narrow (points e₀ (challenges (replies
        (MultiRho3.logOf e₀ (Deferred.oracle (U x) start r.1) (Online.request (w x u.1))
        (bundle π₀ e₀ (Deferred.oracle (U x) start r.1) (Online.request (w x u.1)) u.2)) i)))
    · exact .inl ⟨good,u,mem,i,low,h⟩
    · exact .inr ⟨good,u,mem,i,low,h⟩
  · refine (bound _ _ (atSlot x) ?_ (per x)).trans ?_
    · rintro r ⟨good,u,mem,i,h⟩
      obtain ⟨j,hj,eq⟩ := List.getElem_of_mem mem
      have lt := lt_of_lt_of_le hj (lengthVisits _ _ _ _ _)
      exact ⟨(⟨j,lt⟩,i),good,u,(List.getElem?_eq_getElem hj).trans (congrArg some eq),h⟩
    · simpa only [Fintype.card_prod,Fintype.card_fin,Npriv,Nat.cast_mul,Nat.cast_pow,
        Nat.cast_ofNat] using Count.combinedNumeric.le

#print axioms lengthVisits
#print axioms bound
#print axioms campaignCount
end V2.ComposeCoupled.R3.Nine
