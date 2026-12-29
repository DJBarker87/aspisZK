import nkwallet.join.Marked14NK
import nkwallet.join.RealArithInstanceNK
import nkwallet.mask.HeaderTransportNK

noncomputable section
namespace V2.Coupling.NK.Fourteen.Adaptive
open PMF Sound.RO Sound.RO.Exchange ZK3 ZK3.Honest ZK3.Hybrid ZK3.Hybrid.Lazy
open ZK3.Campaign ZK3.Campaign.Deferred ZK3.Campaign.Seeded.Online
open ZK3.Campaign.Seeded
open R3 R3.Stop12 AspisV2Prover f5w24_prover
open scoped Classical V2.Sound.Concrete
set_option autoImplicit false
set_option maxHeartbeats 520000
set_option maxRecDepth 4096
set_option synthInstance.maxSize 4096

variable {I V K : Type} {n r : ℕ} (e : Fin orderF ≃ Sound.F)
    (π : Equiv.Perm Observer.Expansion) (H : MultiRho3.Hash) (request : I → Request)
    (family : I → Wire.PublicPayment)

-- The client follows the same requests after the mark and changes only its output.
def mark : {n r : ℕ} → Wire.Client I V n r → Prop → Wire.Client I (Option V) n r
  | _,_,.done v,ok => .done (if ok then v.map some else PMF.pure none)
  | _,_,.ask k f,ok => .ask k fun d => mark (f d) ok
  | _,_,.pay j f,ok => .pay j fun y => mark (f y) (ok ∧ y ≠ .failedSeed)

theorem marked (t : Wire.Client I V n r) (s : Fin n → Digest) (ok : Prop) :
    reference e π H request (mark t ok) s =
      if ok ∧ sampled e π H request t s then (reference e π H request t s).map some
      else PMF.pure none := by
  induction t generalizing ok with
  | done => simp [mark,reference,sampled]
  | ask k f ih => exact ih _ _ _
  | pay j f ih => simp only [mark,reference,sampled,ih,and_assoc]; congr 1

-- The balanced NK public simulator, using `BalancedNK`, `freeMapNK`, `openingsNK`, `check12NK3`,
-- and the 139-link `renderPaymentNK` decoder.
def generate (a : Online.Input) (u : Forest.Derivation.Extended.Schedule.Rest) :=
  V2.NKWallet.Mask.AttemptedNK.simulate12NK e (V2.NKWallet.Join.RealArithInstanceNK.renderPaymentNK e a) u

def simulate (a : Online.Input) :=
  V2.NKWallet.Mask.AttemptedNK.simulatorNK e (V2.NKWallet.Join.RealArithInstanceNK.renderPaymentNK e a)

theorem supported (a : Online.Input) (z : Outcome) (h : z ∈ (simulate e a).support) :
    Wire.serialise z ≠ .failedSeed := by
  rw [simulate, V2.NKWallet.Mask.AttemptedNK.simulatorNK, mem_support_bind_iff] at h
  obtain ⟨u, _, hu⟩ := h
  unfold V2.NKWallet.Mask.AttemptedNK.simulate12NK at hu
  generalize 8 = k at hu
  generalize ([] : List Reason) = rs at hu
  induction k generalizing rs with
  | zero =>
    simp only [ZK3.retry, V2.NKWallet.Mask.AttemptedNK.simulatedNK, mem_support_pure_iff] at hu
    subst z
    simp [Online.failed, Wire.serialise]
  | succ k ih =>
    rw [ZK3.retry, mem_support_bind_iff] at hu
    obtain ⟨i, _, hi⟩ := hu
    split at hi
    · exact ih _ hi
    next t _ =>
      cases t with
      | none =>
        simp only [V2.NKWallet.Mask.AttemptedNK.simulatedNK, mem_support_pure_iff] at hi
        subst z
        simp [Online.failed, Wire.serialise]
      | some t =>
        simp only [V2.NKWallet.Mask.AttemptedNK.simulatedNK, mem_support_bind_iff,
          mem_support_pure_iff] at hi
        obtain ⟨x, _, u', _, m, _, rfl⟩ := hi
        simp only [V2.NKWallet.Join.RealArithInstanceNK.renderPaymentNK, Wire.assemble, conclude]
        split <;> simp [Wire.serialise]

def ideal : {n r : ℕ} → Wire.Client I V n r → Store → PMF V
  | _,_,.done v,_ => v
  | _,_,.ask b k,h => (uniformOfFintype Digest).bind fun z =>
      let y := (h b).getD z
      ideal (k y) (Function.update h b (some y))
  | _,_,.pay i k,h => (simulate e (Wire.statement (family i))).bind fun o =>
      ideal (k (Wire.serialise o)) (publish h o)

theorem unmarked (t : Wire.Client I V n r) (h : Store) :
    ideal e family (mark t True) h = (ideal e family t h).map some := by
  induction t generalizing h with
  | done => simp [mark,ideal]
  | ask b f ih => simp only [mark,ideal,PMF.map_bind,ih]
  | pay j f ih =>
    rw [mark,ideal,ideal,PMF.map_bind]
    apply Wire.bindSame
    intro y hy
    have he : (True ∧ Wire.serialise y ≠ .failedSeed) = True := eq_true ⟨trivial,supported e _ _ hy⟩
    rw [he]
    apply ih

theorem swapClient8_mark {n r : ℕ} (t : Wire.Client I V n r) (ok : Prop) :
    V2.NKWallet.Mask.HeaderTransport.swapClient8 (mark t ok) =
      mark (V2.NKWallet.Mask.HeaderTransport.swapClient8 t) ok := by
  induction t generalizing ok with
  | done v => rfl
  | ask b f ih =>
    simp only [mark, V2.NKWallet.Mask.HeaderTransport.swapClient8]
    congr 1; funext d; exact ih d ok
  | pay j f ih =>
    simp only [mark, V2.NKWallet.Mask.HeaderTransport.swapClient8]
    congr 1; funext y; exact ih y _

variable [Fintype K] (keys : PMF K) (U : K → Finset Bytes) (req : K → I → Request)
    (payments : K → I → Wire.PublicPayment) (client : K → Wire.Client I V n r)

def simulation :=
  keys.bind fun x =>
    (ideal e (payments x) (V2.NKWallet.Mask.HeaderTransport.swapClient8 (client x)) start).map fun y => (x, y)
def attach (y : K × Option V) := y.2.map fun v => (y.1,v)
local notation "C" => (fun x => coins (U x) n)
local notation "T" => (fun x => mark (client x) True)

omit [Fintype K] in
theorem transfer (d : ℝ)
    (h : Close (balanced e π keys U C req T) (simulation e keys payments T) d) :
    Close (flagged keys C
      (fun x z => sampled e π (oracle U x z) (req x) (client x) z.2)
      (fun x z => (reference e π (oracle U x z) (req x) (client x) z.2).map (fun y => (x,y))))
      ((simulation e keys payments client).map some) d := by
  intro test
  have a := h (test ∘ attach)
  unfold balanced simulation at a
  unfold flagged simulation
  simp only [swapClient8_mark, unmarked, PMF.bind_map, PMF.bind_bind, marked, true_and,
    Function.comp_def, attach, Option.map_some] at a ⊢
  convert a using 4
  all_goals
    apply congrArg (PMF.bind _)
    funext z
    apply congrArg (PMF.bind _)
    funext u
    split <;> simp [PMF.bind_map,Function.comp_def]

variable (rust : K → I → InputPair) (lo hi : SharedLoPoints)
    (other : Retry5.NK.Output → Wire.Result)
    (pool : ∀ x z, Pool (oracle U x (n := n) z) (rust x) lo hi)

theorem walletBound (large : AspisV2ProverPin8.f5w24_prover.SharedLoPoints.new 1024#usize = .ok (.Ok lo))
    (small : AspisV2ProverPin8.f5w24_prover.SharedLoPoints.new 256#usize = .ok (.Ok hi))
    (inc : ∀ x, Covers (U x)) (size : n = 2^20)
    (d : ℝ)
    (bound : Close (balanced e π keys U C req T) (simulation e keys payments T) d) :
    Close (threaded lo hi other keys U req rust client pool)
      (simulation e keys payments client)
      (d + (1 / 2^211 + mismatch keys e π lo hi U req rust client)) :=
  composed keys e π lo hi other large small U req rust client pool inc size _ d
    (transfer e π keys U req payments client d bound)

#print axioms walletBound
#print axioms marked
#print axioms supported
#print axioms unmarked
#print axioms transfer
end V2.Coupling.NK.Fourteen.Adaptive
