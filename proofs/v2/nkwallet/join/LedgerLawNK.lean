import nkwallet.join.RetryLawNK
import nkwallet.join.IssuedNK

noncomputable section
namespace V2.Coupling.NK.R3
open PMF Sound.RO Sound.RO.Exchange MultiRho3 ZK3 ZK3.Honest ZK3.Hybrid.Lazy
open ZK3.Campaign ZK3.Campaign.Deferred ZK3.Campaign.Seeded ZK3.Campaign.Seeded.Online
open Wire SimSound3 SimSound3.NK
open scoped Classical V2.Sound.Concrete
set_option autoImplicit false
set_option maxRecDepth 4096
set_option synthInstance.maxSize 4096
set_option maxHeartbeats 500000

open AspisV2Prover AspisV2ProverPin8 AspisV2Prover.f5w24_prover AspisV2ProverPin8.f5w24_prover
variable {I V : Type} {n r : ℕ} (input : I → InputPair) (digest : I → Digest)
  (lo hi : SharedLoPoints) (other : Retry5.NK.Output → Wire.Result) (H : MultiRho3.Hash)

def reserved (z : Ledger) := (z.map Prod.snd).toFinset

/-- Allow the old ledger to contain the same seed under several statements. -/
def newSeeds (steps : List Step) (z : Ledger) :=
  let ds := steps.map (fun a => a.key.2)
  ds.Nodup ∧ ∀ d ∈ ds, d ∉ reserved z

theorem appendFresh {steps : List Step} {z : Ledger}
    (old : z.Nodup) (ok : newSeeds steps z) :
    (inserted steps z).Nodup := by
  have h : ((steps.map Step.key).map Prod.snd).Nodup := by
    rw [List.map_map]
    exact ok.1
  refine List.nodup_append.mpr ⟨List.nodup_reverse.mpr (h.of_map _),old,?_⟩
  intro a ha b hz e
  subst b
  rw [List.mem_reverse] at ha
  have mem := List.mem_map_of_mem (f := Prod.snd) ha
  rw [List.map_map] at mem
  exact ok.2 _ mem (List.mem_toFinset.mpr (List.mem_map_of_mem hz))

def noRepeat : {n r : ℕ} → Client I V n r → Masters n → Ledger → Prop
  | _,_,.done _,_,_ => True
  | _,_,.ask k f,s,z => noRepeat (f (H k)) s z
  | _,_,.pay j f,s,z =>
    let as' := reached 8 (actions input digest lo hi H j (s 0))
    newSeeds as' z ∧ noRepeat (f (observe other (driver H (input j).pub (input j).trace (s 0))))
      (Fin.tail s) (inserted as' z)

theorem toClean (t : Client I V n r) (s : Masters n) (z : Ledger) (old : z.Nodup)
    (h : noRepeat input digest lo hi other H t s z) :
    clean input digest lo hi other H t s z := by
  induction t generalizing z with
  | done => trivial
  | ask k f ih => exact ih _ _ _ old h
  | pay j f ih =>
    rw [noRepeat] at h
    have next := appendFresh old h.1
    rw [clean]
    exact ⟨next,ih _ _ _ next h.2⟩

theorem slot (j : I) (s : Digest) (i : Fin 8) :
    (actions input digest lo hi H j s i).key.2 = MultiRho3.attemptSeed H s i := by
  by_cases h : i = 0 <;> simp [actions,schedule,retry,MultiRho3.attemptSeed,h,retryKey]

theorem safe (t : Client I V n r) (s : Masters n) (z : Ledger)
    (h : clearSeeds (reserved z) (slotsOf H s)) :
    noRepeat input digest lo hi other H t s z := by
  induction t generalizing z with
  | done => trivial
  | ask k f ih => exact ih _ _ _ h
  | @pay n r j f ih =>
    let x := actions input digest lo hi H j (s 0)
    let a := reached 8 x
    let ids := (List.finRange 8).filter (prior x)
    have eq : a.map (fun v => v.key.2) = ids.map (fun i => slotsOf H s (0,i)) := by
      rw [show a = ids.map x from enumerate _ _,List.map_map]
      exact congrArg (fun g => ids.map g) (funext (slot input digest lo hi H j (s 0)))
    rw [noRepeat]
    constructor
    · change newSeeds a z
      unfold newSeeds
      rw [eq]
      refine ⟨(List.nodup_finRange 8).filter _ |>.map (fun i k e => congrArg Prod.snd (h.1 e)),?_⟩
      intro d hd
      obtain ⟨i,_,rfl⟩ := List.mem_map.mp hd
      exact h.2 _
    · apply ih
      have tail (p : Slots n) : slotsOf H (Fin.tail s) p = slotsOf H s (p.1.succ,p.2) := rfl
      constructor
      · intro p q e
        rw [tail,tail] at e
        exact Prod.ext (Fin.succ_injective _ (congrArg Prod.fst (h.1 e))) (by have he := congrArg Prod.snd (h.1 e); exact he)
      · intro p hp
        change slotsOf H (Fin.tail s) p ∈ reserved (inserted a z) at hp
        simp only [reserved,inserted,List.mem_toFinset,List.map_append,List.map_reverse,
          List.map_map,List.mem_append,List.mem_reverse] at hp
        rcases hp with e|e
        · change slotsOf H (Fin.tail s) p ∈ a.map (fun v => v.key.2) at e
          rw [eq] at e
          obtain ⟨i,_,e⟩ := List.mem_map.mp e
          rw [tail] at e
          exact Fin.succ_ne_zero p.1 (congrArg Prod.fst (h.1 e.symm))
        · exact h.2 (p.1.succ,p.2) (List.mem_toFinset.mpr e)

#print axioms appendFresh
#print axioms toClean
#print axioms safe
end V2.Coupling.NK.R3
