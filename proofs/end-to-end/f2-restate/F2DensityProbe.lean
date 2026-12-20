import F2DensityPair

/-! The fixed note hash, with two salts and no key derivation.
The collision bound here is indexed by this experiment alone. -/
set_option autoImplicit false
noncomputable section
namespace AspisE2E.F2Morning
open Classical ManySpend.FiniteLaw
open AspisE2E.WitnessHardnessN1
open AspisE2E.UtxoConservation AspisE2E.MerkleForest
open AspisE2E.F2CountExt AspisE2E.ExtractorCost AspisE2E.IdealKeyRecovery
open AspisE2E.F2WitnessIdeal (run_bind run_map qs_bind qs_map)
open AspisV8R15.ExactTowerBase (M31Exact)
open R0P (poseidonPermutation)

attribute [local irreducible] Finset.univ

variable (owner : Key) (v : Fin (2^30)) (asset : M31Exact)

def pairProbe (p : Key × Key) : PermQ M31Exact (Key × Key) :=
  (noteCommitmentQ owner v.val asset p.1).bind fun a =>
    (noteCommitmentQ owner v.val asset p.2).map fun b => (a,b)

theorem pairProbe_cost (F : PState → PState) (p : Key × Key) :
    (qs F (pairProbe owner v asset p)).length = 6 := by
  have len (s : Key) := congrArg Prod.snd (eval_noteCommitment F owner (v.val : M31Exact) asset s)
  have h (s : Key) : (qs F (noteCommitmentQ owner v.val asset s)).length = 3 := by
    exact (len s).trans (noteCommitmentP_snd _ _ _ _ _)
  simp only [pairProbe, qs_bind, qs_map, List.length_append, h]

theorem pairProbe_run (p : Key × Key) :
    run poseidonPermutation (pairProbe owner v asset p) =
      (R0P.noteCommitment owner v.val asset p.1, R0P.noteCommitment owner v.val asset p.2) := by
  have h (s : Key) : run poseidonPermutation (noteCommitmentQ owner v.val asset s) =
      R0P.noteCommitment owner v.val asset s :=
    (congrArg Prod.fst (eval_noteCommitment poseidonPermutation owner v.val asset s)).trans
      (noteCommitmentP_fst owner v.val asset s)
  rw [pairProbe, run_bind, run_map, h, h]

theorem pairProbe_global (p : Key × Key)
    (h : saltPairCollision (R0P.noteCommitment owner v.val asset) p) :
    GlobalPoseidon2Collision := by
  exact Or.inr (Or.inl ⟨⟨owner,v,asset,p.1⟩, ⟨owner,v,asset,p.2⟩,
    Or.inr (Or.inr (Or.inr h.1)), h.2⟩)

def pairProbeCR : Prop :=
  Poseidon2CR3Bound (uniformLaw (Key × Key)).mass 6 epsP2Coll
    (saltPairCollision (R0P.noteCommitment owner v.val asset))

theorem pairProbeCR_iff :
    pairProbeCR owner v asset ↔
      (uniformLaw (Key × Key)).mass (saltPairCollision (R0P.noteCommitment owner v.val asset))
        ≤ epsP2Coll 6 := by
  refine ⟨fun h => h.2.2, fun h => ⟨?_, pairProbe_global owner v asset, h⟩⟩
  intro E E' hE
  exact AspisRR.RealDelivered.mass_mono_support _ _ _ (fun p _ => hE p)

theorem sentinel_density_of_pairProbeCR (h : pairProbeCR owner v asset) :
    (uniformLaw Key).mass (fun s => R0P.noteCommitment owner v.val asset s 7 = 0) ≤
      1 / 2^12 := by
  have hd := sentinel_pair_mass (R0P.noteCommitment owner v.val asset)
  have hu := mul_le_mul_of_nonneg_left h.2.2 p8_pos.le
  have hc : p8 * epsP2Coll 6 = 54 := by
    norm_num [epsP2Coll, poseidon2BirthdayBound, p8, poseidon2DigestCard]
  rw [hc] at hu
  by_contra! ht
  have hs := pow_le_pow_left₀ (by norm_num : (0 : ℚ) ≤ 1 / 2^12) ht.le 2
  linarith only [hs,hd,hu]

#print axioms pairProbe_cost
#print axioms pairProbe_run
#print axioms pairProbe_global
#print axioms pairProbeCR_iff
#print axioms sentinel_density_of_pairProbeCR
end AspisE2E.F2Morning
