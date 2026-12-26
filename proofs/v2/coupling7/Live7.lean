import Failure7
import Replay7
noncomputable section
namespace V2.Coupling.R3
open PMF Sound.RO Sound.RO.Exchange MultiRho3 ZK3 ZK3.Honest ZK3.Hybrid.Lazy
open ZK3.Campaign ZK3.Campaign.Deferred ZK3.Campaign.Seeded ZK3.Campaign.Seeded.Online
open Wire SimSound3
open scoped Classical V2.Sound.Concrete
set_option autoImplicit false
set_option maxRecDepth 4096
set_option synthInstance.maxSize 4096
set_option maxHeartbeats 500000


open AspisV2Prover f5w24_prover Publication7
attribute [local irreducible] Wire.encode MultiRho3.logOf

variable (e : Fin orderF ≃ Sound.F) (H : MultiRho3.Hash)
  (c : Request) (w : Coins) (l : Log) (t : Fin 8 → Retry5.Trial)

-- A byte comparison on the original log. The sizes and the correspondence
-- to the disclosed encoding are conclusions of replayInputs.
def fault (i : Fin 8) :=
  live e w l i ∧
    (((verdict e l i).isLeft ∧ t i ≠ .ok (.Err .Rejected)) ∨
     (verdict e l i = .inr none ∧ t i ≠ .ok (.Err .Transcript)) ∨
     (verdict e l i = .inr (some (challenges (replies l i))) ∧
       (front l i).length = 64472 ∧ (Wire.certificate l i).length = 480 ∧
       (inverse l i).length = 420 ∧
       ¬∃ v ranks, t i = .ok (.Ok (v,ranks)) ∧
         ProverRefine2.bytes v.val = front l i ++ Wire.certificate l i ++ inverse l i))

local notation "L" => (MultiRho3.logOf e H c w)
theorem liveIff : AtLive e w L t ↔ ¬∃ i, fault e w L t i := by
  constructor
  · rintro good ⟨i,hl,⟨left,h⟩|⟨scan,h⟩|⟨win,_,_,_,h⟩⟩
    · exact h (good.reject i hl left)
    · exact h (good.scan i hl scan)
    · have yes := ((StrictRank.publishes e Trial.Domain.node _ _).mp win).1.2.1
      obtain ⟨q,hq⟩ := Option.ne_none_iff_exists'.mp yes
      obtain ⟨v,r,hv,eq⟩ := good.emit i hl win q hq
      have data := replayInputs e c w H L (chronological e c w H) i hl win q hq
      exact h ⟨v,r,hv,eq.trans data.2.2.2.1⟩
  · intro good
    constructor
    · intro i hl left
      by_contra h
      exact good ⟨i,hl,.inl ⟨left,h⟩⟩
    · intro i hl scan
      by_contra h
      exact good ⟨i,hl,.inr (.inl ⟨scan,h⟩)⟩
    · intro i hl win q hq
      obtain ⟨a,b,d,eq,_⟩ := replayInputs e c w H L (chronological e c w H) i hl win q hq
      rw [eq]
      by_contra h
      exact good ⟨i,hl,.inr (.inr ⟨win,a,b,d,h⟩)⟩

variable {I V : Type} {n r : ℕ} (π : Equiv.Perm Observer.Expansion)
  (family : I → PublicPayment) (wit : ∀ j, Online.Witness (statement (family j)))
  (input : I → InputPair) (lo hi : SharedLoPoints)

def visits : {n r : ℕ} → Client I V n r → Masters n → List (I × Digest)
  | _,_,.done _,_ => []
  | _,_,.ask k f,s => visits (f (H k)) s
  | _,_,.pay j f,s =>
    let a := Online.request (wit j)
    let b := bundle π e H a (s 0)
    let z := Wire.serialise (visit e H a b 7 le_rfl)
    (j,s 0) :: if z = .failedSeed then [] else visits (f z) (Fin.tail s)

def discrepancy (u : I × Digest) :=
  let a := Online.request (wit u.1)
  let b := bundle π e H a u.2
  ∃ i, fault e b (MultiRho3.logOf e H a b)
    (trial H (input u.1).pub (input u.1).trace u.2 lo hi) i

theorem passingIff (user : Client I V n r) (s : Masters n) :
    passing π e family wit input lo hi H user s ↔
      ∀ u ∈ visits e H π family wit user s, ¬discrepancy e H π family wit input lo hi u := by
  induction user with
  | done => simp only [passing,visits,List.not_mem_nil,false_implies,implies_true]
  | ask k f ih => rw [passing,visits]; exact ih _ _
  | pay j f ih =>
    rw [passing,visits]
    simp only [List.forall_mem_cons,liveIff,discrepancy,ih]
    split
    next h => simp only [h,List.not_mem_nil,false_implies,implies_true,ne_eq,not_true_eq_false,and_true]
    next h => rw [imp_iff_right h]

#print axioms liveIff
#print axioms passingIff
end V2.Coupling.R3
