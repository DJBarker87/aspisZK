import WalletDriver
import ReservationGap

noncomputable section
namespace V2.Coupling.R3
open AspisV2Prover f5w24_prover Sound.RO Sound.RO.Exchange MultiRho3 ZK3 ZK3.Hybrid.Lazy
open ZK3.Campaign ZK3.Campaign.Seeded ZK3.Campaign.Seeded.Online Wire
open scoped Classical V2.Sound.Concrete
set_option autoImplicit false
set_option maxRecDepth 4096
set_option synthInstance.maxSize 4096
set_option maxHeartbeats 550000

variable {I V : Type} {n r : ℕ} (input : I → InputPair) (digest : I → Digest)
  (lo hi : SharedLoPoints) (other : Retry5.Output → Wire.Result) (H : Hash)

def actions (j : I) (s : Digest) :=
  schedule H s (digest j) (input j) lo hi (fun _ => [])

def execute : {n r : ℕ} → Client I V n r → (Fin n → Digest) → Ledger → PMF V
  | _,_,.done v,_,_ => v
  | _,_,.ask k f,seeds,z => execute (f (H k)) seeds z
  | _,_,.pay j f,seeds,z =>
    let a := walk 8 (actions input digest lo hi H j (seeds 0)) z
    execute (f (observe other a.out)) (Fin.tail seeds) a.store

def clean : {n r : ℕ} → Client I V n r → (Fin n → Digest) → Ledger → Prop
  | _,_,.done _,_,_ => True
  | _,_,.ask k f,seeds,z => clean (f (H k)) seeds z
  | _,_,.pay j f,seeds,z =>
    let next := inserted (reached 8 (actions input digest lo hi H j (seeds 0))) z
    next.Nodup ∧ clean (f (observe other (driver H (input j).pub (input j).trace (seeds 0))))
      (Fin.tail seeds) next

variable (hl : SharedLoPoints.new 1024#usize = .ok (.Ok lo))
  (hh : SharedLoPoints.new 256#usize = .ok (.Ok hi))

include hl hh in
theorem agree (t : Client I V n r) (seeds : Fin n → Digest) (z : Ledger)
    (ok : clean input digest lo hi other H t seeds z) :
    execute input digest lo hi other H t seeds z = play input other H t seeds := by
  induction t generalizing z with
  | done => rfl
  | ask k f ih => exact ih _ _ _ ok
  | pay j f ih =>
    rw [clean] at ok
    obtain ⟨nd,rest⟩ := ok
    obtain ⟨e,p,_⟩ := driver_eq H (seeds 0) (digest j) (input j) lo hi (fun _ => []) z nd hl hh
    simp only [execute,actions,e,p,play]
    exact ih _ _ _ rest

variable (π : Equiv.Perm Observer.Expansion) (e : Fin orderF ≃ Sound.F)
  (family : I → PublicPayment) (w : ∀ j, Online.Witness (statement (family j)))

def wallet (t : Client I V n r) (z : Ledger) (a : SourceCoinsFor π e family t w) :=
  execute input digest lo hi other (Deferred.oracle _ start a.1) t a.2 z

include hl hh in
theorem onPath (t : Client I V n r) (z : Ledger) (a : SourceCoinsFor π e family t w)
    (ok : clean input digest lo hi other (Deferred.oracle _ start a.1) t a.2 z)
    (step : Local π e family w input lo hi) :
    checkedRunFor π e family t w a = (wallet input digest lo hi other π e family w t z a).map some ∨
    checkedRunFor π e family t w a = PMF.pure none := by
  rw [wallet,agree input digest lo hi other _ hl hh t _ _ ok]
  exact refines π e family w input other lo hi hl hh step t a

open Capacity
theorem duplicate (j : I) (s : Digest) (z : Ledger) (refusal : other refused = .failedSeed) :
    execute input digest lo hi other H (probe j 2 false) (fun _ => s) z = PMF.pure true := by
  have keep := firstKey H s (digest j) (input j) lo hi (fun _ => []) z
  simp only [probe,execute,actions,Fin.tail,repeated _ _ _ _ _ _ _ _ keep]
  simp [observe,refused,Aeneas.Std.Result.match.ok] at refusal ⊢
  simp [refusal]

#print axioms agree
#print axioms onPath
#print axioms duplicate
end V2.Coupling.R3
