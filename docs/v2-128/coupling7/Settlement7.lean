import Log7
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


open AspisV2Prover f5w24_prover Refine
variable {I V E Q : Type} {n r : ℕ}
  (family : I → PublicPayment) (input : I → InputPair) (lo hi : SharedLoPoints)
  (other : Retry5.Output → Wire.Result) (body : Body I) (H : MultiRho3.Hash)
  (t : Client I V n r) (s : Masters n) (z : Ledger)
  (exec : Trace × List I × V → List E) (queries : E → List Q) (invoke : Q → Settlement.Call)

def settled :=
  (journal family input lo hi other body H t s z [] [] [] .slnil).map fun y =>
    (Settlement.attach H exec queries invoke y.1,y.2)

theorem marginal :
    (settled family input lo hi other body H t s z exec queries invoke).map (fun y => y.1.out) =
      execute input (digestAt family H) lo hi other H (SimSound3.record t [] []) s z := by
  rw [settled,PMF.map_comp]
  exact eraseJournal _ _ _ _ _ _ _ _ _ _ _ _ _ _

theorem replay (spec : SHA (block ∘ H)) (x : Recorded I V × Ledger)
    (mem : x ∈ (journal family input lo hi other body H t s z [] [] [] .slnil).support)
    (live : ∀ a ∈ Settlement.calls exec queries invoke x.1, Settlement.actual a ≠ .div) :
    let y := Settlement.attach H exec queries invoke x.1
    y.out.1.Sublist y.full ∧
    Settlement.replayList H (Settlement.calls exec queries invoke x.1) x.1.full = y.full ∧
    ∀ a ∈ Settlement.calls exec queries invoke x.1, ∃ ps,
      Executes (Settlement.program a) ps (Settlement.actual a) ∧ ps.map Refine.keyBytes = Settlement.keys H a := by
  intro y
  have ok := consistent family input lo hi other body H t s z [] [] [] .slnil
    (by intro k d h; cases h) x mem
  exact ⟨y.asks,Settlement.ordered H spec _ live _ ok,
    fun a h => (Settlement.hostCalls H a spec (live a h) _).mpr rfl⟩

#print axioms marginal
#print axioms replay
end V2.Coupling.R3
