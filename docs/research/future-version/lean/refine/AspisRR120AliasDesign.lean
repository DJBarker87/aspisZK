import AspisRR67DuplicateHonestLeaf
import AspisRR101RepeatedCoordinates

/-! Obligation 10 design only. No salt law or source attachment is assumed. -/
set_option autoImplicit false
noncomputable section
namespace AspisRR.Round120
open FS FS2 AspisV8PairedCommitment
open AspisV8R19.DuplexFrames AspisV8R19.SourceDuplexStep
open AspisV8R19.MemoizedProgramLaw AspisV8R19.OracleResampling
open AspisRR.Repaired AspisRR.VisitTrace
open PVSim.Round23 PVSim.Round23.Provenance
attribute [local instance] Classical.propDecidable

/-- Unclipped campaign envelope. B counts fresh salt coordinates, NOT openings
or repeated saves. delta charges failure of the fresh-derivation coupling. -/
def epsilonAlias (B : Nat) (rho delta : ℚ) : ℚ :=
  delta + (Nat.choose B 2 : ℚ) * rho

/-- Missing target fact: the next *new* prover salt coordinate, conditioned on
its entire pre-draw context, has the uniform law. Prefix must include past
salts, oracle history, retry decisions and the adaptive scheduler. Cached
re-reads are not new coordinates. This is a Prop, not an installed premise. -/
def SaltFreshness {P A : Type} [Fintype A] [Nonempty A]
    (law : P → (A → ℚ) → ℚ) : Prop :=
  ∀ context score, law context score = mean score

theorem saltFreshness_satisfier {P A : Type} [Fintype A] [Nonempty A] :
    SaltFreshness (fun (_ : P) (score : A → ℚ) => mean score) := by
  intro _ _; rfl

/-- Even a uniform marginal cannot justify a cached/repeated coordinate:
its conditional law can be point mass. Concrete point-mass violator. -/
theorem saltFreshness_violator :
    ¬ SaltFreshness (fun (_ : Unit) (score : Fin 2 → ℚ) => score 0) := by
  intro h
  have bad := h () (fun a => if a = 0 then (1 : ℚ) else 0)
  norm_num [mean, Fin.sum_univ_two] at bad

/-- The weaker pending K2/E1pp target: conditional point-mass bound.
No law satisfying it is assumed by any theorem in this file. -/
def AdaptiveSaltMinEntropy {P A : Type} [DecidableEq A]
    (law : P → (A → ℚ) → ℚ) (rho : ℚ) : Prop :=
  ∀ context a, law context (fun b => if a = b then 1 else 0) ≤ rho

theorem minEntropy_satisfier {P A : Type} [DecidableEq A]
    [Fintype A] [Nonempty A] :
    AdaptiveSaltMinEntropy (fun (_ : P) (score : A → ℚ) => mean score)
      (1 / (Fintype.card A : ℚ)) := by
  intro context a
  simp [mean]

theorem minEntropy_violator :
    ¬ AdaptiveSaltMinEntropy (fun (_ : Unit) (score : Fin 2 → ℚ) => score 0)
      (1 / 2) := by
  intro h
  have bad := h () 0
  norm_num at bad

/-- Symbolic ideal two-draw kernel; no assertion that real prover salts are
such draws, nor that the SHA output has 256 uniform bits. -/
theorem ideal_pair_mass {A : Type} [Fintype A] [Nonempty A] :
    mean (fun x : A => mean (fun y : A =>
      if x = y then (1 : ℚ) else 0)) = 1 / (Fintype.card A : ℚ) :=
  Round101.independent_mass

/-- A real owning read is a structured honest save in its completed call. -/
theorem leafRead_save (z : Round56.Observation) (k : Nat)
    (v : Invocation SRun) (event : Nat) (t : Tree) (l : Leaf)
    (atCall : z.2.2.2[k]? = some v) (read : Round56.LeafRead z v event t l) :
    Round67.HonestSave z.2.2.2 t l := by
  obtain ⟨fallback,pole,commit,origin,atEvent,_,_⟩ := read
  refine ⟨v,List.mem_of_getElem? atCall,fallback,pole,commit,origin,?_⟩
  exact List.mem_of_getElem? atEvent

/-- Direct deterministic consequence: once the selected address has an
actual same-instance owning read, ReuseAt supplies a second honest save at
a different instance. No probabilistic or sampler hypothesis. -/
theorem reuseAt_owner_duplicate (z : Round56.Observation) (id : CommitmentId)
    (address : Bytes) (k : Nat) (v : Invocation SRun) (event : Nat)
    (t : Tree) (l : Leaf) (atCall : z.2.2.2[k]? = some v)
    (read : Round56.LeafRead z v event t l)
    (owner : l.instanceId = id) (addr : l.address = address)
    (reuse : Round56.ReuseAt z id address) : Round67.DuplicateHonestLeaf z := by
  obtain ⟨j,w,e,u,m,atW,readW,different,same,_⟩ := reuse
  refine ⟨t,u,l,m,leafRead_save z k v event t l atCall read,
    leafRead_save z j w e u m atW readW,?_,addr.trans same.symm⟩
  intro eq
  have ids := congrArg (fun c : CommitmentId × Tree × Nat => c.1) eq
  exact different (ids.symm.trans owner)

#print axioms saltFreshness_satisfier
#print axioms saltFreshness_violator
#print axioms minEntropy_satisfier
#print axioms minEntropy_violator
#print axioms ideal_pair_mass
#print axioms leafRead_save
#print axioms reuseAt_owner_duplicate
end AspisRR.Round120
end
