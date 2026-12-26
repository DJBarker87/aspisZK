import TraceOrder5
import CounterBridge

noncomputable section
namespace V2.Coupling
open Aeneas Aeneas.Std AspisV2Prover Sound Sound.RO Sound.RO.Exchange
open ProverRefine2 ProverRefine3 ZK3.Hybrid.Lazy MultiRho3
open Forest.Derivation.Extended.Schedule ZK3.Campaign.Seeded.Online
open scoped Classical V2.Sound.Concrete
set_option autoImplicit false
set_option maxRecDepth 4096
set_option maxHeartbeats 600000

variable (H : MultiRho3.Hash) (p : Forest.Derivation.Public) (s : Digest) (i : Fin 8)
local notation "D" => (H (List.ofFn p.bytes))

theorem taggedSalt (fp : p.fingerprints = pinnedFingerprints) (j : Fin 2) :
    salt H p s i (if j = 0 then 126#u8 else 127#u8) =
      block (tagWord H p D s (i,j)) := by
  unfold salt modelLeafSalt tagWord
  simp only [Forest.Derivation.Extended.extra,Forest.Derivation.Extended.tagged,
    Forest.Derivation.values,rowAt,Function.comp_apply,stmt,word,roundtrip,← fp,List.append_assoc]
  fin_cases j <;> rfl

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

variable (e : Fin orderF ≃ F)
def expanded := (permSeed traceOrder e p D H s).expansion i
theorem available (ok : (permSeed traceOrder e p D H s).ok i = true) :
    usable e (expanded H p s i e) := by
  simp only [permSeed] at ok
  split at ok
  next h => exact h.2.2.2
  next => contradiction

def cells := (Forest.tapes (expanded H p s i e)).2.1
def values := fun j => (PrivateDraws.baseWord (cells H p s i e j)).getD 0

theorem coordinate :
    Wire.Joint.X ((permSeed coefficient.perm e p D H s).expansion i) =
      fun j => values H p s i e (rustToModelOrder.symm j) := by
  funext j
  simp only [Wire.Joint.X,permSeed,coefficient,scatter,Equiv.trans_apply,
    Equiv.apply_symm_apply,Equiv.prodCongr_apply,Prod.map,Equiv.refl_apply,
    Equiv.arrowCongr_apply,Function.comp_apply]
  rfl

theorem stream (fp : p.fingerprints = pinnedFingerprints) :
    MultiRho3.collect 8246 (cells H p s i e) =
    Stopping3.rustRunningTape 8246 (8246*2) (by decide)
      (tape H (salt H p s i 126#u8) 0) := by
  let x : Observer.Expansion := fun j => expansionWord H p D s (i,j)
  refine (traceOrderLaw x).trans ?_
  apply congrArg (Stopping3.rustRunningTape 8246 (8246*2) _)
  funext k
  obtain ⟨j,rfl⟩ := (finProdFinEquiv (m := 8246) (n := 2)).surjective k
  have eq : (finProdFinEquiv j).val = counter j :=
    show j.2.val + 2*j.1.val = 2*j.1.val + j.2.val by omega
  have a : salt H p s i 126#u8 = block (tagWord H p D s (i,0)) := taggedSalt H p s i fp 0
  rw [flattenPairs,Equiv.symm_apply_apply,tape,Nat.zero_add,eq,traceNoiseKey,a,roundtrip]
  rfl

attribute [local irreducible] rustRunningSeq Stopping3.rustRunningTape MultiRho3.collect

theorem sequence (fp : p.fingerprints = pinnedFingerprints)
    (ok : (permSeed traceOrder e p D H s).ok i = true) :
    ∃ count, rustRunningSeq (block ∘ H) (salt H p s i 126#u8) 8246 0 =
      some (List.ofFn (values H p s i e),count) := by
  obtain ⟨u,h,each⟩ := collectOk 8246 (cells H p s i e) (available H p s i e ok).2.1
  have val : values H p s i e = u := by funext j; rw [values,each]; rfl
  have same := counterLaw H (salt H p s i 126#u8) 8246 (8246*2) (by decide) 0
  rw [← stream H p s i e fp,h,Option.map_some] at same
  obtain ⟨⟨l,c⟩,hit,h'⟩ := Option.map_eq_some_iff.mp same
  rw [val]
  exact ⟨c,by rw [hit,← show l = List.ofFn u from h']⟩

#print axioms coordinate
#print axioms stream
#print axioms sequence
end V2.Coupling
