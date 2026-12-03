import AspisRRSalt9Real

/-! RR-SALT round 10, item 1: the vf-collision term and the TouchLab bound without the injectivity
conjuncts.

Round 9's `touch_mass3` bounds the mean over seeds `σ`, staged value fields `vf` (the oracle
answers at the derivation addresses, i.e. the salts) and labels `lf` of the event
"`σ` injective, `vf` injective, `TouchLab3`". The complements of the two injectivity conjuncts were
not in that term. Here:

* `vf_not_inj`: the mass of "`vf : Fin N → State` is not injective" is at most `C(N,2) / 2^256`
  (round 196's pairwise birthday count, `seeds_not_inj_gen`, at the carrier `State`).
* `touch_mass3_free`: for every shape with `ShapeOK`, the mean of `TouchLab3` alone (no injectivity
  conjunct in the event) is at most round 9's touch term plus `C(nSeed,2)/|Car|` (the existing
  seed-collision term of round 7) plus `C(NF,2)/2^256` (the vf-collision term). The proof is the
  pointwise inequality `[T] <= [inj sigma and inj vf and T] + [not inj sigma] + [not inj vf]` and
  round 9's `touch_mass3`; no hypothesis is added and nothing restricts what is submitted or
  queried; the budget `Q` is a count of view entries.
* `genN_touch_free`, `genR2_touch_free`: the instances for the model (`nSeed = n`,
  `NF = 262144 n`) and the real run (`nSeed = 8n`, `|Car| = 2^256 - 1`, `NF = 6,291,456 n`).

Scope: the touch term is per call `m`; the two collision terms are about the whole seed vector and
the whole salt vector and are charged once per experiment. `genR2_touch_free` still carries the
payload premise `WOK` (removed in item 3, not here). -/
set_option autoImplicit false
noncomputable section
namespace AspisRR.RoundSalt10
open FS FS2 FS2.Duplex AspisV8PairedCommitment AspisR1
open AspisV8R19.DuplexFrames AspisV8R19.SourceDuplexStep
open AspisV8R19.MemoizedProgramLaw AspisV8R19.OracleProgramOps
open AspisV8R19.OracleResampling AspisRR.Repaired AspisRR.Operational AspisRR.VisitTrace
open PVSim.Round23 PVSim.Round23.Provenance
open OraclePortStoredExperimentC4
open AspisRR.Round196 AspisRR.RoundSalt3 AspisRR.RoundSalt4 AspisRR.RoundSalt6
open AspisRR.RoundSalt7 AspisRR.RoundSalt8 AspisRR.RoundSalt9
attribute [local instance] Classical.propDecidable
attribute [instance] CampaignShape2.carFin CampaignShape2.carNe

/-- The vf-collision term: `N` independent uniform values of `State` are pairwise distinct except
with mass at most `C(N,2) / 2^256`. -/
theorem vf_not_inj (N : Nat) :
    mean (fun vf : Fin N → State => if Function.Injective vf then (0 : ℚ) else 1) ≤
      (N.choose 2 : ℚ) / (2 : ℚ) ^ 256 := by
  exact Round196.seeds_not_injective N

section Free
variable {n : Nat} (S : CampaignShape3 n)

theorem touch_mass3_free (hs : ShapeOK S) (H : Bytes → State) (C : CampN n)
    (D : LiteralByteProtocol.Decoder) (m : Fin n) (Q : Nat)
    (budget : ∀ (t : S.Tape) (H' : Bytes → State),
      (viewS (S.smp t) (S.cd t) H' C m.val).1.length ≤ Q) :
    mean (fun σ : Fin S.nSeed → S.Car => mean (fun vf : Fin (NF S) → State =>
      mean (fun lf : Fin (NF S) → State =>
        if TouchLab3 S (S.tapeEquiv.symm σ) (Kst3 S (S.tapeEquiv.symm σ) vf lf H) m.val
            (viewS (S.smp (S.tapeEquiv.symm σ)) (S.cd (S.tapeEquiv.symm σ))
              (Kst3 S (S.tapeEquiv.symm σ) vf lf H) C m.val).1
        then (1 : ℚ) else 0))) ≤
      (((S.nAtt : ℚ) * Q) / (Fintype.card S.Car : ℚ) +
        ((Q : ℚ) * ((S.nAtt * S.nFam * 262144 : Nat) : ℚ)) / (2 : ℚ) ^ 256) +
      (S.nSeed.choose 2 : ℚ) / (Fintype.card S.Car : ℚ) +
      ((NF S).choose 2 : ℚ) / (2 : ℚ) ^ 256 := by
  have h1 := touch_mass3 S hs H C D m Q budget
  have h2 := seeds_not_inj_gen (A := S.Car) S.nSeed
  have h3 := vf_not_inj (NF S)
  let T : (Fin S.nSeed → S.Car) → (Fin (NF S) → State) → (Fin (NF S) → State) → Prop :=
    fun σ vf lf => TouchLab3 S (S.tapeEquiv.symm σ) (Kst3 S (S.tapeEquiv.symm σ) vf lf H) m.val
            (viewS (S.smp (S.tapeEquiv.symm σ)) (S.cd (S.tapeEquiv.symm σ))
              (Kst3 S (S.tapeEquiv.symm σ) vf lf H) C m.val).1
  have pt : ∀ σ vf lf, (if T σ vf lf then (1 : ℚ) else 0) ≤
      (if Function.Injective σ ∧ Function.Injective vf ∧ T σ vf lf then (1 : ℚ) else 0) +
      ((if Function.Injective σ then (0 : ℚ) else 1) +
        (if Function.Injective vf then (0 : ℚ) else 1)) := by
    intro σ vf lf
    by_cases hT : T σ vf lf
    · by_cases hσ : Function.Injective σ
      · by_cases hv : Function.Injective vf
        · simp [hT, hσ, hv]
        · simp [hT, hσ, hv]
      · by_cases hv : Function.Injective vf <;> simp [hT, hσ, hv]
    · simp only [hT, ite_false]
      split <;> split <;> split <;> norm_num
  calc _ ≤ mean (fun σ : Fin S.nSeed → S.Car => mean (fun vf : Fin (NF S) → State =>
        mean (fun lf : Fin (NF S) → State =>
          (if Function.Injective σ ∧ Function.Injective vf ∧ T σ vf lf then (1 : ℚ) else 0) +
          ((if Function.Injective σ then (0 : ℚ) else 1) +
            (if Function.Injective vf then (0 : ℚ) else 1))))) := by
        apply FS.mean_mono; intro σ
        apply FS.mean_mono; intro vf
        apply FS.mean_mono; intro lf
        exact pt σ vf lf
    _ = mean (fun σ : Fin S.nSeed → S.Car => mean (fun vf : Fin (NF S) → State =>
        mean (fun lf : Fin (NF S) → State =>
          if Function.Injective σ ∧ Function.Injective vf ∧ T σ vf lf then (1 : ℚ) else 0))) +
        (mean (fun σ : Fin S.nSeed → S.Car => if Function.Injective σ then (0 : ℚ) else 1) +
         mean (fun vf : Fin (NF S) → State => if Function.Injective vf then (0 : ℚ) else 1)) := by
        rw [mean3_add (fun σ vf lf =>
          if Function.Injective σ ∧ Function.Injective vf ∧ T σ vf lf then (1 : ℚ) else 0)
          (fun σ vf lf => (if Function.Injective σ then (0 : ℚ) else 1) +
            (if Function.Injective vf then (0 : ℚ) else 1))]
        rw [mean3_add (fun σ _ _ => if Function.Injective σ then (0 : ℚ) else 1)
          (fun _ vf _ => if Function.Injective vf then (0 : ℚ) else 1)]
        simp only [mean_const]
    _ ≤ _ := by
        have := add_le_add h1 (add_le_add h2 h3)
        linarith

end Free

/-! ### The two instances -/

theorem genN_touch_free (n : Nat) (H : Bytes → State) (C : CampN n)
    (D : LiteralByteProtocol.Decoder) (m : Fin n) (Q : Nat)
    (budget : ∀ (t : (shapeN3 n).Tape) (H' : Bytes → State),
      (viewS ((shapeN3 n).smp t) ((shapeN3 n).cd t) H' C m.val).1.length ≤ Q) :
    mean (fun σ : Fin (shapeN3 n).nSeed → (shapeN3 n).Car =>
      mean (fun vf : Fin (NF (shapeN3 n)) → State =>
      mean (fun lf : Fin (NF (shapeN3 n)) → State =>
        if TouchLab3 (shapeN3 n) ((shapeN3 n).tapeEquiv.symm σ)
            (Kst3 (shapeN3 n) ((shapeN3 n).tapeEquiv.symm σ) vf lf H) m.val
            (viewS ((shapeN3 n).smp ((shapeN3 n).tapeEquiv.symm σ))
              ((shapeN3 n).cd ((shapeN3 n).tapeEquiv.symm σ))
              (Kst3 (shapeN3 n) ((shapeN3 n).tapeEquiv.symm σ) vf lf H) C m.val).1
        then (1 : ℚ) else 0))) ≤
      ((Q : ℚ) / (2 : ℚ) ^ 256 + (Q : ℚ) * 262144 / (2 : ℚ) ^ 256) +
      (n.choose 2 : ℚ) / (2 : ℚ) ^ 256 +
      ((n * 262144).choose 2 : ℚ) / (2 : ℚ) ^ 256 := by
  have h := touch_mass3_free (shapeN3 n) (shapeN3_ok n) H C D m Q budget
  have c : (Fintype.card (shapeN3 n).Car : ℚ) = (2 : ℚ) ^ 256 := by
    have := shapeN2_card n
    show (Fintype.card (shapeN2 n).Car : ℚ) = _
    rw [this]; norm_num
  have e : (((shapeN3 n).nAtt * (shapeN3 n).nFam * 262144 : Nat) : ℚ) = 262144 := by
    show ((1 * 1 * 262144 : Nat) : ℚ) = 262144
    norm_num
  have a : ((shapeN3 n).nAtt : ℚ) = 1 := rfl
  have s : (shapeN3 n).nSeed = n := rfl
  have nf : NF (shapeN3 n) = n * 262144 := by
    show n * 1 * 1 * 262144 = _
    ring
  refine le_trans h (le_of_eq ?_)
  rw [c, e, a, one_mul, s, nf]

theorem genR2_touch_free (P : PubData) (acc : AccFn) (n : Nat)
    (W : (Fin (8 * n) → RoundSalt2.NZ) → (Bytes → State) → Nat → Fin 3 → Nat → Bytes)
    (hW : WOK W) (H : Bytes → State) (C : CampN n)
    (D : LiteralByteProtocol.Decoder) (m : Fin n) (Q : Nat)
    (budget : ∀ (t : (shapeR3 P acc n W).Tape) (H' : Bytes → State),
      (viewS ((shapeR3 P acc n W).smp t) ((shapeR3 P acc n W).cd t) H' C m.val).1.length ≤ Q) :
    mean (fun σ : Fin (shapeR3 P acc n W).nSeed → (shapeR3 P acc n W).Car =>
      mean (fun vf : Fin (NF (shapeR3 P acc n W)) → State =>
      mean (fun lf : Fin (NF (shapeR3 P acc n W)) → State =>
        if TouchLab3 (shapeR3 P acc n W) ((shapeR3 P acc n W).tapeEquiv.symm σ)
            (Kst3 (shapeR3 P acc n W) ((shapeR3 P acc n W).tapeEquiv.symm σ) vf lf H) m.val
            (viewS ((shapeR3 P acc n W).smp ((shapeR3 P acc n W).tapeEquiv.symm σ))
              ((shapeR3 P acc n W).cd ((shapeR3 P acc n W).tapeEquiv.symm σ))
              (Kst3 (shapeR3 P acc n W) ((shapeR3 P acc n W).tapeEquiv.symm σ) vf lf H) C m.val).1
        then (1 : ℚ) else 0))) ≤
      ((8 * (Q : ℚ)) / ((2 : ℚ) ^ 256 - 1) + (Q : ℚ) * 6291456 / (2 : ℚ) ^ 256) +
      ((8 * n).choose 2 : ℚ) / ((2 : ℚ) ^ 256 - 1) +
      ((n * 6291456).choose 2 : ℚ) / (2 : ℚ) ^ 256 := by
  have h := touch_mass3_free (shapeR3 P acc n W) (shapeR3_ok P acc W hW) H C D m Q budget
  have c : (Fintype.card (shapeR3 P acc n W).Car : ℚ) = (2 : ℚ) ^ 256 - 1 :=
    shapeR2'_card P acc n
  have e : (((shapeR3 P acc n W).nAtt * (shapeR3 P acc n W).nFam * 262144 : Nat) : ℚ) =
      6291456 := by
    show ((8 * 3 * 262144 : Nat) : ℚ) = 6291456
    norm_num
  have a : ((shapeR3 P acc n W).nAtt : ℚ) = 8 := by
    show ((8 : Nat) : ℚ) = 8
    norm_num
  have s : (shapeR3 P acc n W).nSeed = 8 * n := rfl
  have nf : NF (shapeR3 P acc n W) = n * 6291456 := by
    show n * 8 * 3 * 262144 = _
    ring
  refine le_trans h (le_of_eq ?_)
  rw [c, e, a, s, nf]

#print axioms vf_not_inj
#print axioms touch_mass3_free
#print axioms genN_touch_free
#print axioms genR2_touch_free
end AspisRR.RoundSalt10
end
