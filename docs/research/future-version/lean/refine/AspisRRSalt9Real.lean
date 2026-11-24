import AspisRRSalt9Mass

/-! RR-SALT round 9, item 2 (fifth link): the real-run terms of the probability half of
`TouchLab`.

`shapeN3_ok` (the model, `genN`, zero payload) and `shapeR3_ok` (the real run `genR2`, every
payload table `W` with `WOK W`: it does not depend on the oracle and reads the tape only through
the call's seeds) give `ShapeOK`. Then `touch_mass3` instantiates to:

* `genN_touch_mass3`: `Q / 2^256 + 262144 Q / 2^256`;
* `genR2_touch_mass3`: `8 Q / (2^256 - 1) + 6,291,456 Q / 2^256`,

for the mean over seeds, salts and labels of "injective seeds, injective salts, and the view
before call `m` on the staged oracle contains a leaf address of call `m`". `Q` bounds the number
of log entries before call `m` (a count, not a restriction on what is submitted or queried).

Not covered: payload tables that depend on the oracle (the challenge-dependent words of the real
prover's second and folded commitments); the non-injective branches (charged elsewhere); the
`NodeHit` probability half (it needs the lazy chain: for one fixed oracle table the event has
mass 1 for a table that answers every node address with a constant, so it is an average over the
lazily sampled node answers). -/
set_option autoImplicit false
noncomputable section
namespace AspisRR.RoundSalt9
open FS FS2 FS2.Duplex AspisV8PairedCommitment AspisR1
open AspisV8R19.DuplexFrames AspisV8R19.SourceDuplexStep
open AspisV8R19.MemoizedProgramLaw AspisV8R19.OracleProgramOps
open AspisV8R19.OracleResampling AspisRR.Repaired AspisRR.Operational AspisRR.VisitTrace
open PVSim.Round23 PVSim.Round23.Provenance
open OraclePortStoredExperimentC4
open AspisRR.Round196 AspisRR.RoundSalt3 AspisRR.RoundSalt4 AspisRR.RoundSalt6
open AspisRR.RoundSalt7 AspisRR.RoundSalt8
attribute [local instance] Classical.propDecidable
attribute [instance] CampaignShape2.carFin CampaignShape2.carNe

theorem shapeN3_ok (n : Nat) : ShapeOK (shapeN3 n) where
  deriveF_local := fun t t' a h k f p => (shapeN2 n).derive_local t t' a _ h
  pay_static := fun _ _ _ _ _ _ => rfl
  pay_local := fun _ _ _ _ _ _ _ => rfl

/-- Payload tables of the real run's shape that the staged oracle covers. -/
structure WOK {n : Nat}
    (W : (Fin (8 * n) → RoundSalt2.NZ) → (Bytes → State) → Nat → Fin 3 → Nat → Bytes) : Prop where
  static : ∀ t H H' m g u, W t H m g u = W t H' m g u
  local_ : ∀ t t' m, RoundSalt3.tapeOf t m = RoundSalt3.tapeOf t' m → ∀ H g u, W t H m g u = W t' H m g u

theorem shapeR3_ok (P : PubData) (acc : AccFn) {n : Nat}
    (W : (Fin (8 * n) → RoundSalt2.NZ) → (Bytes → State) → Nat → Fin 3 → Nat → Bytes)
    (hW : WOK W) : ShapeOK (shapeR3 P acc n W) where
  deriveF_local := fun t t' a h k f p => by
    show addrR P a (RoundSalt3.tapeOf t a) k (fin3 f) (finPos p) =
        addrR P a (RoundSalt3.tapeOf t' a) k (fin3 f) (finPos p)
    have h' : RoundSalt3.tapeOf t a = RoundSalt3.tapeOf t' a := h
    rw [h']
  pay_static := fun t H H' m f u => by
    show payFam f (W t H m (fin3 f)) u = payFam f (W t H' m (fin3 f)) u
    have : W t H m (fin3 f) = W t H' m (fin3 f) := funext (hW.static t H H' m _)
    rw [this]
  pay_local := fun t t' m h H f u => by
    show payFam f (W t H m (fin3 f)) u = payFam f (W t' H m (fin3 f)) u
    have h' : RoundSalt3.tapeOf t m = RoundSalt3.tapeOf t' m := h
    have : W t H m (fin3 f) = W t' H m (fin3 f) := funext (hW.local_ t t' m h' H _)
    rw [this]

theorem genN_touch_mass3 (n : Nat) (H : Bytes → State) (C : CampN n)
    (D : LiteralByteProtocol.Decoder) (m : Fin n) (Q : Nat)
    (budget : ∀ (t : (shapeN3 n).Tape) (H' : Bytes → State),
      (viewS ((shapeN3 n).smp t) ((shapeN3 n).cd t) H' C m.val).1.length ≤ Q) :
    mean (fun σ : Fin (shapeN3 n).nSeed → (shapeN3 n).Car => mean (fun vf : Fin (NF (shapeN3 n)) → State =>
      mean (fun lf : Fin (NF (shapeN3 n)) → State =>
        if Function.Injective σ ∧ Function.Injective vf ∧
          TouchLab3 (shapeN3 n) ((shapeN3 n).tapeEquiv.symm σ) (Kst3 (shapeN3 n) ((shapeN3 n).tapeEquiv.symm σ) vf lf H) m.val
            (viewS ((shapeN3 n).smp ((shapeN3 n).tapeEquiv.symm σ)) ((shapeN3 n).cd ((shapeN3 n).tapeEquiv.symm σ))
              (Kst3 (shapeN3 n) ((shapeN3 n).tapeEquiv.symm σ) vf lf H) C m.val).1
        then (1 : ℚ) else 0))) ≤
      (Q : ℚ) / (2 : ℚ) ^ 256 + (Q : ℚ) * 262144 / (2 : ℚ) ^ 256 := by
  have h := touch_mass3 (shapeN3 n) (shapeN3_ok n) H C D m Q budget
  have c : (Fintype.card (shapeN3 n).Car : ℚ) = (2 : ℚ) ^ 256 := by
    have := shapeN2_card n
    show (Fintype.card (shapeN2 n).Car : ℚ) = _
    rw [this]; norm_num
  have e : (((shapeN3 n).nAtt * (shapeN3 n).nFam * 262144 : Nat) : ℚ) = 262144 := by
    show ((1 * 1 * 262144 : Nat) : ℚ) = 262144
    norm_num
  have a : ((shapeN3 n).nAtt : ℚ) = 1 := rfl
  rw [c, e, a, one_mul] at h
  exact h

theorem genR2_touch_mass3 (P : PubData) (acc : AccFn) (n : Nat)
    (W : (Fin (8 * n) → RoundSalt2.NZ) → (Bytes → State) → Nat → Fin 3 → Nat → Bytes)
    (hW : WOK W) (H : Bytes → State) (C : CampN n)
    (D : LiteralByteProtocol.Decoder) (m : Fin n) (Q : Nat)
    (budget : ∀ (t : (shapeR3 P acc n W).Tape) (H' : Bytes → State),
      (viewS ((shapeR3 P acc n W).smp t) ((shapeR3 P acc n W).cd t) H' C m.val).1.length ≤ Q) :
    mean (fun σ : Fin (shapeR3 P acc n W).nSeed → (shapeR3 P acc n W).Car => mean (fun vf : Fin (NF (shapeR3 P acc n W)) → State =>
      mean (fun lf : Fin (NF (shapeR3 P acc n W)) → State =>
        if Function.Injective σ ∧ Function.Injective vf ∧
          TouchLab3 (shapeR3 P acc n W) ((shapeR3 P acc n W).tapeEquiv.symm σ) (Kst3 (shapeR3 P acc n W) ((shapeR3 P acc n W).tapeEquiv.symm σ) vf lf H) m.val
            (viewS ((shapeR3 P acc n W).smp ((shapeR3 P acc n W).tapeEquiv.symm σ)) ((shapeR3 P acc n W).cd ((shapeR3 P acc n W).tapeEquiv.symm σ))
              (Kst3 (shapeR3 P acc n W) ((shapeR3 P acc n W).tapeEquiv.symm σ) vf lf H) C m.val).1
        then (1 : ℚ) else 0))) ≤
      (8 * (Q : ℚ)) / ((2 : ℚ) ^ 256 - 1) + (Q : ℚ) * 6291456 / (2 : ℚ) ^ 256 := by
  have h := touch_mass3 (shapeR3 P acc n W) (shapeR3_ok P acc W hW) H C D m Q budget
  have c : (Fintype.card (shapeR3 P acc n W).Car : ℚ) = (2 : ℚ) ^ 256 - 1 :=
    shapeR2'_card P acc n
  have e : (((shapeR3 P acc n W).nAtt * (shapeR3 P acc n W).nFam * 262144 : Nat) : ℚ) =
      6291456 := by
    show ((8 * 3 * 262144 : Nat) : ℚ) = 6291456
    norm_num
  have a : ((shapeR3 P acc n W).nAtt : ℚ) = 8 := by
    show ((8 : Nat) : ℚ) = 8
    norm_num
  rw [c, e, a] at h
  exact h

#print axioms shapeN3_ok
#print axioms shapeR3_ok
#print axioms genN_touch_mass3
#print axioms genR2_touch_mass3
end AspisRR.RoundSalt9
end
