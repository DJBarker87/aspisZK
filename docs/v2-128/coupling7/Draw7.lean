import CounterBridge
import NoiseWitness
-- Adapted from coupling/TraceDraw.lean to the order in FieldOrder.
noncomputable section
namespace V2.Coupling.R3.FieldOrder
open Aeneas Aeneas.Std AspisV2Prover Sound Sound.RO Sound.RO.Exchange
open ProverRefine2 ProverRefine3 ZK3.Hybrid.Lazy MultiRho3
open Forest.Derivation.Extended.Schedule ZK3.Campaign.Seeded.Online
open scoped Classical V2.Sound.Concrete
set_option autoImplicit false
set_option maxRecDepth 4096
set_option maxHeartbeats 600000

variable (H : MultiRho3.Hash) (p : Forest.Derivation.Public) (s : Digest) (i : Fin 8)
local notation "D" => (H (List.ofFn p.bytes))


theorem collectOk (n : ℕ) (x : Fin n → PrivateDraws.Pair)
    (ok : ∀ j, (PrivateDraws.baseWord (x j)).isSome) :
    ∃ u, MultiRho3.collect n x = some u ∧ ∀ j, PrivateDraws.baseWord (x j) = some (u j) := by
  induction n with
  | zero => exact ⟨Fin.elim0,rfl,fun j => j.elim0⟩
  | succ n ih =>
    obtain ⟨m,hm⟩ := Option.isSome_iff_exists.mp (ok 0)
    obtain ⟨y,hy,each⟩ := ih (Fin.tail x) (fun j => ok j.succ)
    refine ⟨Fin.cons (α := fun _ => M) m y,?_,?_⟩
    · rw [MultiRho3.collect,hm,Option.bind_some,hy]; rfl
    · intro j
      cases j using Fin.cases with
      | zero => simpa using hm
      | succ j => rw [Fin.cons_succ]; exact each j


local notation "e₀" => Cost2.v2EquivF_comp
local notation "raw" => (fun j => expansionWord H p D s (i,j))
local notation "coins₀" => (permSeed layout e₀ p D H s)
local notation "tag₀" => (block (tagWord H p D s (i,0)))
def cells := (Forest.tapes (aligned raw)).2.1
def values := fun j => (PrivateDraws.baseWord (cells H p s i j)).getD 0

theorem usableAt (ok : (coins₀).ok i = true) : usable e₀ (layout raw) := by
  simp only [permSeed] at ok
  split at ok
  next h => exact h.2.2.2
  next => contradiction

theorem coordinate :
    Wire.Joint.X ((coins₀).expansion i) = fun j => values H p s i (rustToModelOrder.symm j) := by
  funext j
  simp only [Wire.Joint.X,permSeed,layout,aligned,shuffle,Equiv.coe_fn_mk,Equiv.trans_apply,
    Equiv.apply_symm_apply,Equiv.prodCongr_apply,Prod.map,Equiv.refl_apply,values,cells]

theorem stream :
    MultiRho3.collect 8246 (cells H p s i) =
      Stopping3.rustRunningTape 8246 (8246*2) (by decide) (tape H tag₀ 0) := by
  refine (alignedLaw raw).trans ?_
  apply congrArg (Stopping3.rustRunningTape 8246 (8246*2) _)
  funext k
  obtain ⟨j,rfl⟩ := (finProdFinEquiv (m := 8246) (n := 2)).surjective k
  have eq : (finProdFinEquiv j).val = counter j :=
    show j.2.val + 2*j.1.val = 2*j.1.val + j.2.val by omega
  rw [flattenPairs,Equiv.symm_apply_apply,tape,Nat.zero_add,eq,traceNoiseKey,roundtrip]
  rfl

attribute [local irreducible] rustRunningSeq Stopping3.rustRunningTape MultiRho3.collect

theorem sequence (ok : (coins₀).ok i = true) :
    ∃ count, rustRunningSeq (block ∘ H) tag₀ 8246 0 =
      some (List.ofFn (values H p s i),count) := by
  have yes := (sameTest _ _).mp (usableAt H p s i ok)
  obtain ⟨u,h,each⟩ := collectOk 8246 (cells H p s i) yes.2.1
  have val : values H p s i = u := by funext j; rw [values,each]; rfl
  have same := counterLaw H tag₀ 8246 (8246*2) (by decide) 0
  rw [← stream H p s i,h,Option.map_some] at same
  obtain ⟨⟨l,c⟩,hit,h'⟩ := Option.map_eq_some_iff.mp same
  rw [val]
  exact ⟨c,by rw [hit,← show l = List.ofFn u from h']⟩

open aspis_statement.pool_v1.f5w24_trace
theorem liveTrace (l : Log) (liveAt : live e₀ coins₀ l i) (a : InputPair) (wf : Trace24WF a.trace) :
    ∃ u, apply_hiding_noise_24 (pureDigest32 (block ∘ H)) a.trace () tag₀ = .ok u ∧ Trace24WF u ∧
      ∀ c r, R3.Witness.raw u c r =
        (Wire.Attempted.coeffWitness (R3.Witness.logical (R3.Witness.clean (R3.Witness.raw a.trace))) +
          ZK3.Concrete.freeMap (Wire.Joint.X ((coins₀).expansion i))) c (IOP.Payment.rowOrder r) := by
  obtain ⟨cnt,seq⟩ := sequence H p s i liveAt.1
  obtain ⟨u,run,hu,eq⟩ := R3.Witness.noise _ _ _ (pureDigest32_spec _) _ _ _ seq a.trace wf
  refine ⟨u,run,hu,?_⟩
  have vec : (fun j => (List.ofFn (values H p s i))[(rustToModelOrder.symm j).val]?.getD 0) =
      Wire.Joint.X ((coins₀).expansion i) := by
    rw [coordinate]
    funext j
    rw [List.getElem?_eq_getElem (by rw [List.length_ofFn]; exact (rustToModelOrder.symm j).isLt),
      List.getElem_ofFn]
    rfl
  rw [← vec]
  exact eq

#print axioms coordinate
#print axioms sequence
#print axioms liveTrace
end V2.Coupling.R3.FieldOrder
