import ClientRun
import MonitorFor
noncomputable section
namespace V2.Coupling
open AspisV2Prover f5w24_prover
open aspis_statement.pool_v1.f5w24_types aspis_statement.pool_v1.f5w24_trace
open PMF Sound.RO Sound.RO.Exchange ZK3 ZK3.Hybrid.Lazy MultiRho3
open ZK3.Campaign ZK3.Campaign.Seeded ZK3.Campaign.Seeded.Online
open Wire
open scoped Classical V2.Sound.Concrete
set_option autoImplicit false
set_option maxRecDepth 4096
set_option synthInstance.maxSize 4096
set_option maxHeartbeats 230000

variable {I V : Type} {n r : ℕ} (o : Equiv.Perm Observer.Expansion) (e : Fin orderF ≃ Sound.F)
  (family : I → PublicPayment) (w : ∀ j, Online.Witness (statement (family j)))
  (input : I → InputPair) (other : Retry5.Output → Wire.Result)

variable (lo hi : SharedLoPoints)
    (hl : SharedLoPoints.new 1024#usize = .ok (.Ok lo))
    (hh : SharedLoPoints.new 256#usize = .ok (.Ok hi))
    (steps : Local o e family w input lo hi)

include hl hh steps in
theorem adaptive (H : MultiRho3.Hash) (t : Client I V n r) (seeds : Fin n → Digest) :
    executeWith o e H (calls family w (monitor t False)) seeds =
      (play input other H t seeds).map some ∨
    executeWith o e H (calls family w (monitor t False)) seeds = PMF.pure none := by
  unfold calls
  induction t with
  | done => left; simp only [monitor,client,instantiate,executeWith,ite_false,play]
  | ask k contn ih =>
    simp only [monitor,client,instantiate,executeWith,play]
    exact ih _ _
  | pay j contn ih =>
    let c := Online.request (w j)
    let b := bundle o e H c (seeds 0)
    let z := Wire.serialise (visit e H c b 7 le_rfl)
    have m : Matches z (driver H (input j).pub (input j).trace (seeds 0)) := by
      unfold z
      rw [visitEq]
      exact stopped _ _ _ _ (steps H (seeds 0) j) _ (running _ _ _ _ lo hi hl hh)
    simp only [monitor,client,instantiate,executeWith,play,false_or]
    change executeWith o e H (calls family w (monitor (contn z) (z = .failedSeed))) _ =
      _ ∨ executeWith o e H (calls family w (monitor (contn z) (z = .failedSeed))) _ = _
    by_cases bad : z = .failedSeed
    · right
      rw [propext (iff_true_intro bad)]
      exact marked o e family w H (contn z) (Fin.tail seeds)
    · have eq := (project other z _ m).resolve_right bad
      rw [propext (iff_false_intro bad),eq]
      exact ih _ _

def actual (t : Client I V n r) (z : SourceCoinsFor o e family t w) :=
  play input other (Deferred.oracle _ start z.1) t z.2

include hl hh steps in
theorem refines (t : Client I V n r) :
    RefinesUntilFailureFor o e family t w (actual o e family w input other t) :=
  fun z => adaptive o e family w input other lo hi hl hh steps _ t z.2

#print axioms adaptive
#print axioms refines
end V2.Coupling
