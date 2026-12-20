import F2AverageTrigger
import F2DensityHistory

/-! Reference batch, returning all commitments in tape order. The
comparison of equal outputs requires no further permutation queries. -/
set_option autoImplicit false
noncomputable section
namespace AspisE2E.F2Average
open Classical ManySpend.FiniteLaw
open WitnessHardnessN1 (Key GlobalPoseidon2Collision4)
open F2CountExt ExtractorCost IdealKeyRecovery
open F2WitnessIdeal (run_bind run_map qs_bind qs_map)
open AspisV8R15.ExactTowerBase (M31Exact)
open R0P (poseidonPermutation noteCommitment)
open F2Morning (probeTapeLaw firstSaltCandidate uniform_exhaustion)
attribute [local irreducible] Finset.univ

variable (owner : Key) (v : Fin (2^30)) (asset : M31Exact)

def probe : (n : Nat) → (Fin n → Key) → PermQ M31Exact (Fin n → Key)
  | 0, _ => .ret Fin.elim0
  | n+1, t =>
    (noteCommitmentQ owner v.val asset (t 0)).bind fun a =>
      (probe n (fun i => t i.succ)).map (fun b => Fin.cons a b)

theorem probe_cost (F : PState → PState) (n : Nat) (t : Fin n → Key) :
    (qs F (probe owner v asset n t)).length = 3*n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    have h : (qs F (noteCommitmentQ owner v.val asset (t 0))).length = 3 :=
      (congrArg Prod.snd (eval_noteCommitment F owner v.val asset (t 0))).trans
        (noteCommitmentP_snd _ _ _ _ _)
    simp only [probe, qs_bind, qs_map, List.length_append, h, ih]
    omega

private theorem cons_tabulate {A B : Type} {n : Nat} (f : A → B) (t : Fin (n+1) → A) :
    (Fin.cons (f (t 0)) (fun i => f (t i.succ)) : Fin (n+1) → B) = fun i => f (t i) := by
  funext i
  refine Fin.cases ?_ (fun j => ?_) i
  · rw [Fin.cons_zero]
  · rw [Fin.cons_succ]

theorem probe_run (n : Nat) (t : Fin n → Key) :
    run poseidonPermutation (probe owner v asset n t) =
      fun i => noteCommitment owner v.val asset (t i) := by
  induction n with
  | zero => exact funext fun i => Fin.elim0 i
  | succ n ih =>
    have h : run poseidonPermutation (noteCommitmentQ owner v.val asset (t 0)) =
        noteCommitment owner v.val asset (t 0) :=
      (congrArg Prod.fst (eval_noteCommitment poseidonPermutation owner v.val asset (t 0))).trans
        (noteCommitmentP_fst owner v.val asset (t 0))
    rw [probe, run_bind, run_map, h, ih]
    exact cons_tabulate (noteCommitment owner v.val asset) t

def found {n : Nat} (t a : Fin n → Key) := ∃ i j, i < j ∧ t i ≠ t j ∧ a i = a j

theorem probe_global {n : Nat} (t : Fin n → Key)
    (h : found t (run poseidonPermutation (probe owner v asset n t))) :
    GlobalPoseidon2Collision4 := by
  rw [probe_run] at h
  obtain ⟨i,j,_,ne,e⟩ := h
  exact Or.inl (Or.inr (Or.inl ⟨⟨owner,v,asset,t i⟩,⟨owner,v,asset,t j⟩,
    Or.inr (Or.inr (Or.inr ne)),e⟩))

theorem probe_joint_mass (k n : Nat) :
    let c := noteCommitment owner v.val asset
    let L := bind (probeTapeLaw k) (fun raw =>
      push (uniformLaw (Fin n → Key)) (fun t => (raw,t)))
    L.mass (fun z => (firstSaltCandidate c (List.ofFn z.1)).1 = .exhausted ∧
      found z.2 (run poseidonPermutation (probe owner v asset n z.2))) = batchHit c k n := by
  intro c L
  let p := (uniformLaw (Fin n → Key)).mass (distinctCollision c)
  let E := fun raw : Fin k → Option Key => (firstSaltCandidate c (List.ofFn raw)).1 =
    F2Morning.SaltSelection.exhausted
  have he : (probeTapeLaw k).mass E = trigger c k := uniform_exhaustion _ _
  change _ = trigger c k * p
  rw [← he, mul_comm, mass_expectation, mass_expectation]
  unfold L
  rw [expectation_bind, ← expectation_smul]
  apply congrArg (expectation (probeTapeLaw k))
  funext raw
  rw [expectation_push]
  by_cases h : E raw
  · change expectation _ (fun t => PTOP.T1AssemblyPivot.indicator
      (E raw ∧ found t (run poseidonPermutation (probe owner v asset n t)))) = _
    simp only [h,true_and,probe_run,PTOP.T1AssemblyPivot.indicator,ite_true,mul_one]
    exact (mass_expectation _ (distinctCollision c)).symm
  · change expectation _ (fun t => PTOP.T1AssemblyPivot.indicator
      (E raw ∧ found t (run poseidonPermutation (probe owner v asset n t)))) = _
    simp [h,PTOP.T1AssemblyPivot.indicator,expectation_const]

#print axioms probe_cost
#print axioms probe_run
#print axioms probe_global
#print axioms probe_joint_mass
end AspisE2E.F2Average
