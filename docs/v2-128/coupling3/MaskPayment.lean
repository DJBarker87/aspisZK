import MaskRead
import UniversalSeed

noncomputable section
namespace V2.Coupling.Mask
open Aeneas Aeneas.Std AspisV2Prover Sound Sound.RO Sound.RO.Exchange
open ProverRefine2 ProverRefine3 ProverRefine4 ZK3.Hybrid.Lazy
open ZK3.Campaign.Seeded.Online aspis_prover.state_only_hiding
open scoped Classical V2.Sound.Concrete
set_option autoImplicit false
set_option maxRecDepth 4096
set_option maxHeartbeats 650000

variable (H : MultiRho3.Hash) (d : Digest)
local notation "alg" => (pureDigest32 (block ∘ H))

/-- Iterate the translated method, reporting only the vector or exhaustion. -/
def translated : (n : ℕ) → Expander → Result (Option (Fin n → M))
  | 0,_ => .ok (some Fin.elim0)
  | n+1,s => do
    let (v,t) ← SeedExpander.m31 alg s
    match v with
    | .Err .MaskSampleExhausted => .ok none
    | .Err _ => .div
    | .Ok w =>
      let y ← translated n t
      .ok (y.map (Fin.cons (α := fun _ => M) (absM31 w)))

theorem reads (n : ℕ) (s : Expander) (pos : ℕ) (cur : Cursor H d s pos)
    (bound : pos+16*n ≤ 16*21345) :
    translated H n s = .ok (Route.consecutive n (rest H d pos)) := by
  induction n generalizing s pos with
  | zero => rfl
  | succ n ih =>
    have step := loopRead H d 16 0#usize s pos rfl cur (by omega)
    dsimp only at step
    rw [translated,Route.consecutive]
    unfold SeedExpander.m31 MASK_SAMPLE_RETRY_LIMIT
    cases hs : Route.seek 16 (rest H d pos) with
    | none =>
      rw [hs] at step
      obtain ⟨t,ht⟩ := step
      rw [ht,prod_bind_ok]; rfl
    | some p =>
      obtain ⟨m,x⟩ := p
      rw [hs] at step
      obtain ⟨w,t,k,ht,rfl,ct,rfl,hk⟩ := step
      rw [ht,prod_bind_ok]
      dsimp only [Option.bind_some]
      rw [ih t k ct (by omega),bind_ok]

theorem hasRun (n : ℕ) (s : Expander) (pos : ℕ) (cur : Cursor H d s pos)
    (bound : pos+16*n ≤ 16*21345) (u : Fin n → M)
    (h : translated H n s = .ok (some u)) : ∃ t, Runs alg n s t := by
  induction n generalizing s pos with
  | zero => exact ⟨s,rfl⟩
  | succ n ih =>
    rw [reads H d _ _ _ cur bound] at h
    have yes := Result.ok_injective h
    have step := loopRead H d 16 0#usize s pos rfl cur (by omega)
    dsimp only at step
    rw [Route.consecutive] at yes
    obtain ⟨⟨m,x⟩,hs,ht⟩ := Option.bind_eq_some_iff.mp yes
    rw [hs] at step
    obtain ⟨w,t,k,hw,rfl,ct,rfl,hk⟩ := step
    obtain ⟨v,hv,_⟩ := Option.map_eq_some_iff.mp ht
    have hbd : k+16*n ≤ 16*21345 := by omega
    have part := reads H d n t k ct hbd
    rw [hv] at part
    obtain ⟨z,run⟩ := ih t k ct hbd v part
    refine ⟨z,?_⟩
    rw [Runs]
    exact ⟨w,t,by unfold SeedExpander.m31 MASK_SAMPLE_RETRY_LIMIT; exact hw,run⟩

variable (p : Forest.Derivation.Public) (s : Digest) (i : Fin 8) (e : Fin orderF ≃ F)
local notation "D" => (H (List.ofFn p.bytes))
local notation "a" => (Universal.legacySeed H p s i)
local notation "b" => (MultiRho3.permSeed MultiRho3.aligned e p D H s)

attribute [local irreducible] translated Route.consecutive MultiRho3.collect
  MultiRho3.aligned

theorem payment :
    translated H 21345 (start a) =
      .ok (MultiRho3.collect 21345 (Forest.tapes ((b).expansion i)).1) := by
  let key := MultiRho3.expandSeed H p D s (i,0)
  let x : Observer.Expansion := fun j => MultiRho3.expansionWord H p D s (i,j)
  have tape : (Forest.tapes x).1 = pairs H key := by
    funext j k
    rfl
  change translated H 21345 (start (block key)) =
    .ok (MultiRho3.collect 21345 (Forest.tapes (MultiRho3.aligned x)).1)
  rw [reads H key 21345 _ 0 (initial H key) (by decide),← MultiRho3.maskLaw,tape]
  have eq : rest H key 0 = Route.flatten (pairs H key) := by funext j; simp only [rest,Nat.zero_add]
  rw [eq]

theorem reached (ok : (b).ok i = true) :
    Samples alg a := by
  have good := (Coupling.available H p s i e ok).1
  obtain ⟨u,h,_⟩ := collectOk _ _ good
  have exactRead := payment H p s i e
  change MultiRho3.collect 21345 (Forest.tapes ((b).expansion i)).1 = some u at h
  rw [h] at exactRead
  obtain ⟨t,run⟩ := hasRun H _ _ _ 0 (initial H _) (by decide) u exactRead
  exact ⟨_,t,seed_expander_new_eq alg () _,run⟩

theorem consecutiveAvailable (ok : (b).ok i = true) :
    available (block ∘ H) a :=
  (exactSchedule _ _).mp (reached H p s i e ok)

#print axioms reads
#print axioms payment
#print axioms reached
#print axioms consecutiveAvailable
end V2.Coupling.Mask
