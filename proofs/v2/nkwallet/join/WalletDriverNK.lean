import nkwallet.join.WalletRunNK

noncomputable section
namespace V2.Coupling.NK.R3
open Aeneas Aeneas.Std AspisV2Prover AspisV2ProverPin8 AspisV2ProverPin8.f5w24_prover AspisV2Prover.f5w24_prover
open Sound.RO Sound.RO.Exchange ZK3.Hybrid.Lazy ZK3.Campaign.Seeded.Online
open scoped Classical V2.Sound.Concrete
set_option autoImplicit false
set_option maxRecDepth 4096
set_option maxHeartbeats 500000

variable (H : MultiRho3.Hash) (s d : Digest) (u : InputPair) (lo hi : SharedLoPoints)
  (body : Fin 8 → List Bytes)

def retry (i : Fin 8) : List Bytes := if i = 0 then [] else [retryKey s i]

def schedule (i : Fin 8) : Step :=
  ⟨(d,((retry s i).map H).headD s), idx i,trial H u.pub u.trace s lo hi i,retry s i,body i⟩

local notation "X" => (schedule H s d u lo hi body)

theorem derived (i : Fin 8) :
    OpenHashPin8.V2.Retry5.NK.seedAt (host H) (fast H) (block s) (X i).index =
      .ok (block (X i).key.2) ∧
    OpenHashPin8.V2.Retry5.NK.schedule (host H) (fast H) u.pub u.trace (block s)
      lo hi 0#u8 8 rfl i = item (X i) := by
  refine ⟨?_,row _ _ _ _ _ _ _⟩
  unfold schedule
  rw [seed]
  by_cases h : i = 0 <;> simp [MultiRho3.attemptSeed,retry,h,retryKey]

theorem firstKey (z : Ledger) : (d,s) ∈ (walk 8 X z).store := by
  have h := first 7 X z
  simpa only [schedule,retry,ite_true,List.map_nil,List.headD_nil] using h

theorem repeated (z : Ledger) (dup : (d,s) ∈ z) :
    walk 8 X z = ⟨refused,z,[]⟩ := by
  have key : (X 0).key = (d,s) := by simp [schedule,retry]
  rw [walk,reserve,key,ite_eq_left dup]
  simp [schedule,retry]

theorem driver_eq (z : Ledger) (ok : (inserted (reached 8 X) z).Nodup)
    (hl : SharedLoPoints.new 1024#usize = .ok (.Ok lo))
    (hh : SharedLoPoints.new 256#usize = .ok (.Ok hi)) :
    (walk 8 X z).out = driver H u.pub u.trace s ∧
    (walk 8 X z).store = inserted (reached 8 X) z ∧
    (walk 8 X z).queries = ordered (reached 8 X) := by
  obtain ⟨p,a,b⟩ := compare 8 X z [] ok
  have same := p.trans (running H u.pub u.trace s lo hi hl hh).symm
  exact ⟨(PMF.mem_support_pure_iff _ _).mp (by rw [← same]; simp),a,b⟩

theorem publication (z : Ledger) (ok : (inserted (reached 8 X) z).Nodup)
    (hl : SharedLoPoints.new 1024#usize = .ok (.Ok lo))
    (hh : SharedLoPoints.new 256#usize = .ok (.Ok hi))
    (other : Retry5.NK.Output → Wire.Result) :
    observe other (walk 8 X z).out = observe other (driver H u.pub u.trace s) :=
  congrArg _ (driver_eq H s d u lo hi body z ok hl hh).1

#print axioms derived
#print axioms firstKey
#print axioms repeated
#print axioms driver_eq
#print axioms publication
end V2.Coupling.NK.R3
