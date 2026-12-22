import Physical

noncomputable section
namespace V2.Coupling.Pathwise
open ProverRefine3 AspisV2Prover aspis_statement.pool_v1.f5w24_types
open PMF Sound.RO Sound.RO.Exchange ZK3 ZK3.Hybrid.Lazy MultiRho3
open ZK3.Campaign ZK3.Campaign.Seeded ZK3.Campaign.Seeded.Online
open Wire Universal
open scoped Classical V2.Sound.Concrete
set_option autoImplicit false
set_option maxRecDepth 4096
set_option synthInstance.maxSize 4096
set_option maxHeartbeats 600000

variable {I V : Type} {n r : ℕ} (o : Order) (e : Fin orderF ≃ Sound.F)
    (family : I → PublicPayment) (w : ∀ j, Online.Witness (statement (family j)))
    (u : I → InputPair) (lib : Prover11.Pinned11)
local notation "W" => witnesses e family w
local notation "A" => tables lib

def atPayment (H : MultiRho3.Hash) (s : Digest) (j : I) :=
  let c := Online.request (W j)
  let b := bundle o.perm e H c s
  let l := MultiRho3.logOf e H c b
  let a := raw u j
  let pub := (u j).pub
  PublicFields (family j) pub ∧ Trace24WF (u j).trace ∧
  Universal.cells (w j).2.1.1 = Prover7.clean a ∧
  ∀ i, live e b l i →
    let result := trial H pub (u j).trace s (A).lo (A).hi i
    Residual H s i (family j) pub a A ∧ Decisions i e l result ∧
    Published H c.publicInput s i l result

theorem one (H : MultiRho3.Hash) (s : Digest) (j : I)
    (h : atPayment o e family w u lib H s j) :
    let c := Online.request (W j)
    let b := bundle o.perm e H c s
    Matches (Wire.serialise (visit e H c b 7 le_rfl)) (driver H (u j).pub (u j).trace s) := by
  intro c b
  obtain ⟨f,wf,eq,step⟩ := h
  rw [visitEq]
  refine stopped _ _ _ _ ?_ _ (running _ _ _ _ _ _ (A).readyLo (A).readyHi)
  apply stopAtLive H c.publicInput s
  intro i hi
  obtain ⟨res,d,p⟩ := step i hi
  refine ⟨?_,d,p⟩
  have ok := good o e c.publicInput _ H s i hi.1
  obtain ⟨run⟩ := execution H s i e (family j) (u j).pub (raw u j) A lib f
    (w j) ((represented _ _).mpr eq) ok res
  have cls := classify H s i (pair (u j).pub (raw u j)) A lib e (family j)
    (payment f _) _ ok run
  rw [Universal.pair,raw,decode _ wf] at cls
  exact cls

def needed (H : MultiRho3.Hash) : {n r : ℕ} → Client I V n r → (Fin n → Digest) → Prop
  | _,_,.done _,_ => True
  | _,_,.ask k branchFn,seeds => needed H (branchFn (H k)) seeds
  | _,_,.pay j branchFn,seeds =>
    let c := Online.request (W j)
    let b := bundle o.perm e H c (seeds 0)
    let z := Wire.serialise (visit e H c b 7 le_rfl)
    z ≠ .failedSeed →
      atPayment o e family w u lib H (seeds 0) j ∧ needed H (branchFn z) (Fin.tail seeds)

variable (other : Retry5.Output → Wire.Result)
theorem follow (H : MultiRho3.Hash) (t : Client I V n r) (seeds : Fin n → Digest)
    (path : needed o e family w u lib H t seeds) :
    executeWith o.perm e H (calls family W (monitor t False)) seeds =
      (play u other H t seeds).map some ∨
    executeWith o.perm e H (calls family W (monitor t False)) seeds = PMF.pure none := by
  unfold calls
  induction t with
  | done => left; simp only [monitor,client,instantiate,executeWith,ite_false,play]
  | ask k contn ih =>
    simp only [monitor,client,instantiate,executeWith,play]
    rw [needed] at path
    exact ih _ _ path
  | pay j contn ih =>
    let c := Online.request (W j)
    let b := bundle o.perm e H c (seeds 0)
    let z := Wire.serialise (visit e H c b 7 le_rfl)
    simp only [monitor,client,instantiate,executeWith,play,false_or]
    change executeWith o.perm e H (calls family W (monitor (contn z) (z = .failedSeed))) _ =
      _ ∨ executeWith o.perm e H (calls family W (monitor (contn z) (z = .failedSeed))) _ = _
    by_cases bad : z = .failedSeed
    · right
      rw [propext (iff_true_intro bad)]
      exact marked o.perm e family W H (contn z) (Fin.tail seeds)
    · rw [needed] at path
      obtain ⟨step,tail⟩ := path bad
      have m := one o e family w u lib H (seeds 0) j step
      have eq : z = _ := (project other z _ m).resolve_right bad
      rw [propext (iff_false_intro bad),← eq]
      exact ih _ _ tail

variable (t : Client I V n r)
def onSupport := ∀ z : SourceCoinsFor o.perm e family t W,
  needed o e family w u lib (Deferred.oracle _ start z.1) t z.2

theorem pathFor (h : onSupport o e family w u lib t) :
    RefinesUntilFailureFor o.perm e family t W (Coupling.actual o.perm e family W u other t) :=
  fun z => follow o e family w u lib other _ t z.2 (h z)

theorem path (h : onSupport sequential e family w u lib t) :
    RefinesUntilFailure e family t W (Coupling.actual sequential.perm e family W u other t) :=
  pathFor sequential e family w u lib other t h

theorem privatePath (h : onSupport o e family w u lib t)
    (mask : Masked e family W) (q k p : ℕ) (budget : r ≤ q + 1369*k + 2^28*p) :
    Close (Coupling.published o.perm e family W u other t)
      (Wire.interact e family t start) (Wire.Joint.campaignBound n q k p) := by
  let D := universeFor o.perm e family W (monitor t False)
  have close : Close ((coins D n).bind (checkedRunFor o.perm e family t W))
      ((interact e family t start).map some) (Wire.Joint.campaignBound n q k p) := by
    rw [← simMonitor]
    exact privacyWith o.perm e family W (monitor t False) _ rfl q k p budget mask
  exact replaceFailure _ _ _ _ _ (pathFor o e family w u lib other t h) close

#print axioms privatePath
#print axioms one
#print axioms follow
#print axioms pathFor
#print axioms path
end V2.Coupling.Pathwise
