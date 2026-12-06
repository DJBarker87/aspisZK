import AspisRRSalt9Touch
import AspisRRSalt7Seeds

/-! RR-SALT round 9, item 2 (fourth link): the probability half of `TouchLab` over a shape.

`touch_mass3`: for a shape `S` with `ShapeOK S`, every background oracle `H`, campaign `C`,
decoder `D`, call `m` and view-length budget `Q` (the number of log entries before call `m`, for
every oracle and tape: a count, not a restriction on what the adversary submits or queries), the
mean over the seeds, the salts and the labels of

  "the seed vector is injective, the salts are injective, and the view before call `m` on the
   staged oracle `Kst3` contains a leaf address of call `m`"

is at most `nAtt * Q / |Car| + Q * (nAtt * nFam * 262144) / 2^256`.

Proof. By `touch_to_ref` the event implies that the reference view `Wref` (a list of at most `Q`
entries, independent of the seeds and salts of call `m`: `Wref_congr`) contains a derivation
address of call `m` (the address ends in the seed of its attempt: `deriveF_suffix`) or a leaf
address of call `m` (the address ends in the salt of its coordinate: `HA_suffix`). A union bound
over the `nAtt` seed coordinates and the `nAtt * nFam * 262144` salt coordinates of call `m`
reduces each to a one-coordinate guess against a list that does not depend on that coordinate
(`adaptive_guess_gen`, round 7).

`genN_touch_mass3` and `genR2_touch_mass3` are the instances: for the model
`Q / 2^256 + 262144 Q / 2^256`; for the real run `8 Q / (2^256 - 1) + 6,291,456 Q / 2^256`.
Hypotheses: `ShapeOK` (a fact about the address and payload tables, proved for the two
instances); the budget `Q`. The non-injective branches (a coincidence of two seeds, or of two
oracle-answer salts) are not part of this event; they are charged to the seed-collision term
(round 7) and to round 170's Collision term (round 199's `salt_noninj_collision`). No bit figure
is claimed. -/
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

theorem mean_sum_fin {X ι : Type} [Fintype X] [Fintype ι] (f : ι → X → ℚ) :
    mean (fun x => ∑ i, f i x) = ∑ i, mean (fun x => f i x) := by
  simp only [mean, Finset.sum_div]
  rw [Finset.sum_comm]

theorem mean3_add {X Y Z : Type} [Fintype X] [Nonempty X] [Fintype Y] [Nonempty Y] [Fintype Z]
    [Nonempty Z] (F G : X → Y → Z → ℚ) :
    mean (fun x => mean (fun y => mean (fun z => F x y z + G x y z))) =
      mean (fun x => mean (fun y => mean (fun z => F x y z))) +
      mean (fun x => mean (fun y => mean (fun z => G x y z))) := by
  simp only [mean_add']

section Mass
variable {n : Nat} (S : CampaignShape3 n)

/-- One seed coordinate of call `m` against the reference view. -/
theorem seed_one (hs : ShapeOK S) (H : Bytes → State) (C : CampN n) (m : Fin n) (Q : Nat)
    (budget : ∀ (t : S.Tape) (H' : Bytes → State),
      (viewS (S.smp t) (S.cd t) H' C m.val).1.length ≤ Q)
    (k : Fin S.nAtt) (vf lf : Fin (NF S) → State) :
    mean (fun σ : Fin S.nSeed → S.Car =>
      if ∃ q ∈ (Wref S C H m (S.tapeEquiv.symm σ) vf lf).1.map (fun e => S.seedOf e.1),
        bytes (S.seedVal (σ ⟨S.seedCoord m.val k.1, S.seedCoord_lt m.val k.1 m.isLt k.2⟩)) = q
      then (1 : ℚ) else 0) ≤ (Q : ℚ) / (Fintype.card S.Car : ℚ) := by
  have hfS : Function.Injective (fun c : S.Car => bytes (S.seedVal c)) := fun a b e =>
    S.seedVal_inj (ReadScope.bytes_injective e)
  have inv : ∀ (σ : Fin S.nSeed → S.Car) (s : S.Car),
      Wref S C H m (S.tapeEquiv.symm (Function.update σ
        ⟨S.seedCoord m.val k.1, S.seedCoord_lt m.val k.1 m.isLt k.2⟩ s)) vf lf =
        Wref S C H m (S.tapeEquiv.symm σ) vf lf := by
    intro σ s
    apply Wref_congr S hs C H m _ _ vf vf lf lf
    · intro a ha
      apply S.slot_local
      intro k' hk'
      have lt1 := S.seedCoord_lt a.val k' a.isLt hk'
      have ne : (⟨S.seedCoord a.val k', lt1⟩ : Fin S.nSeed) ≠
          ⟨S.seedCoord m.val k.1, S.seedCoord_lt m.val k.1 m.isLt k.2⟩ := by
        intro e
        have e' : S.seedCoord a.val k' = S.seedCoord m.val k.1 := congrArg Fin.val e
        have := (S.seedCoord_inj a.val m.val k' k.1 a.isLt m.isLt hk' k.2 e').1
        exact ha (Fin.ext this)
      rw [seedFun_at S.toCampaignShape2 _ _ lt1, seedFun_at S.toCampaignShape2 _ _ lt1]
      exact Function.update_of_ne ne s σ
    · intro c _; rfl
    · intro c _; rfl
  have g := adaptive_guess_gen (A := S.Car) (α := List (Bytes × State) × List VisitTrace.Origin)
    ⟨S.seedCoord m.val k.1, S.seedCoord_lt m.val k.1 m.isLt k.2⟩
    (fun c : S.Car => bytes (S.seedVal c)) hfS
    (fun σ => Wref S C H m (S.tapeEquiv.symm σ) vf lf) inv
    (fun w => w.1.map (fun e => S.seedOf e.1)) Q
    (fun σ => by rw [List.length_map]; exact budget _ _)
  refine le_trans (le_of_eq ?_) g
  apply congrArg mean
  funext σ
  congr

/-- One salt coordinate of call `m` against the reference view. -/
theorem leaf_one (hs : ShapeOK S) (H : Bytes → State) (C : CampN n) (m : Fin n) (Q : Nat)
    (budget : ∀ (t : S.Tape) (H' : Bytes → State),
      (viewS (S.smp t) (S.cd t) H' C m.val).1.length ≤ Q)
    (x : Fin S.nAtt × Fin S.nFam × Fin 262144) (σ : Fin S.nSeed → S.Car)
    (lf : Fin (NF S) → State) :
    mean (fun vf : Fin (NF S) → State =>
      if ∃ q ∈ (Wref S C H m (S.tapeEquiv.symm σ) vf lf).1.map
          (fun e => AspisRR.Round123.seedSuffix e.1), bytes (vf (ixE S (m, x))) = q
      then (1 : ℚ) else 0) ≤ (Q : ℚ) / (2 : ℚ) ^ 256 := by
  have inv : ∀ (vf : Fin (NF S) → State) (s : State),
      Wref S C H m (S.tapeEquiv.symm σ) (Function.update vf (ixE S (m, x)) s) lf =
        Wref S C H m (S.tapeEquiv.symm σ) vf lf := by
    intro vf s
    apply Wref_congr S hs C H m _ _ _ _ lf lf
    · intro a _; rfl
    · intro c hc
      unfold valsOf
      have ne : ixE S c ≠ ixE S (m, x) := by
        intro e
        have := (ixE S).injective e
        exact hc (by rw [this])
      rw [Function.update_of_ne ne]
    · intro c _; rfl
  have g := adaptive_guess_gen (A := State) (α := List (Bytes × State) × List VisitTrace.Origin)
    (ixE S (m, x)) (fun s : State => bytes s) (fun a b e => ReadScope.bytes_injective e)
    (fun vf => Wref S C H m (S.tapeEquiv.symm σ) vf lf) inv
    (fun w => w.1.map (fun e => AspisRR.Round123.seedSuffix e.1)) Q
    (fun vf => by rw [List.length_map]; exact budget _ _)
  rw [RoundSalt2.card_State] at g
  have e2 : (((2 ^ 256 : Nat)) : ℚ) = (2 : ℚ) ^ 256 := by norm_num
  rw [e2] at g
  refine le_trans (le_of_eq ?_) g
  apply congrArg mean
  funext vf
  congr

theorem touch_mass3 (hs : ShapeOK S) (H : Bytes → State) (C : CampN n)
    (D : LiteralByteProtocol.Decoder) (m : Fin n) (Q : Nat)
    (budget : ∀ (t : S.Tape) (H' : Bytes → State),
      (viewS (S.smp t) (S.cd t) H' C m.val).1.length ≤ Q) :
    mean (fun σ : Fin S.nSeed → S.Car => mean (fun vf : Fin (NF S) → State =>
      mean (fun lf : Fin (NF S) → State =>
        if Function.Injective σ ∧ Function.Injective vf ∧
          TouchLab3 S (S.tapeEquiv.symm σ) (Kst3 S (S.tapeEquiv.symm σ) vf lf H) m.val
            (viewS (S.smp (S.tapeEquiv.symm σ)) (S.cd (S.tapeEquiv.symm σ))
              (Kst3 S (S.tapeEquiv.symm σ) vf lf H) C m.val).1
        then (1 : ℚ) else 0))) ≤
      ((S.nAtt : ℚ) * Q) / (Fintype.card S.Car : ℚ) +
        ((Q : ℚ) * ((S.nAtt * S.nFam * 262144 : Nat) : ℚ)) / (2 : ℚ) ^ 256 := by
  let t0 : (Fin S.nSeed → S.Car) → S.Tape := fun σ => S.tapeEquiv.symm σ
  let J : Fin S.nAtt → Fin S.nSeed := fun k =>
    ⟨S.seedCoord m.val k.1, S.seedCoord_lt m.val k.1 m.isLt k.2⟩
  let jx : Fin S.nAtt × Fin S.nFam × Fin 262144 → Fin (NF S) := fun x => ixE S (m, x)
  let fS : S.Car → Bytes := fun c => bytes (S.seedVal c)
  have hfS : Function.Injective fS := fun a b e => S.seedVal_inj (ReadScope.bytes_injective e)
  let LW : (Fin S.nSeed → S.Car) → (Fin (NF S) → State) → (Fin (NF S) → State) →
      List (Bytes × State) := fun σ vf lf => (Wref S C H m (t0 σ) vf lf).1
  let SH : Fin S.nAtt → (Fin S.nSeed → S.Car) → (Fin (NF S) → State) → (Fin (NF S) → State) → ℚ :=
    fun k σ vf lf =>
      if ∃ q ∈ (LW σ vf lf).map (fun e => S.seedOf e.1), fS (σ (J k)) = q then 1 else 0
  let LH : Fin S.nAtt × Fin S.nFam × Fin 262144 → (Fin S.nSeed → S.Car) →
      (Fin (NF S) → State) → (Fin (NF S) → State) → ℚ :=
    fun x σ vf lf =>
      if ∃ q ∈ (LW σ vf lf).map (fun e => AspisRR.Round123.seedSuffix e.1),
        bytes (vf (jx x)) = q then 1 else 0
  have nnS : ∀ k σ vf lf, 0 ≤ SH k σ vf lf := fun k σ vf lf => by
    simp only [SH]; split <;> norm_num
  have nnL : ∀ x σ vf lf, 0 ≤ LH x σ vf lf := fun x σ vf lf => by
    simp only [LH]; split <;> norm_num
  -- the pointwise bound
  have pt : ∀ σ vf lf,
      (if Function.Injective σ ∧ Function.Injective vf ∧
          TouchLab3 S (S.tapeEquiv.symm σ) (Kst3 S (S.tapeEquiv.symm σ) vf lf H) m.val
            (viewS (S.smp (S.tapeEquiv.symm σ)) (S.cd (S.tapeEquiv.symm σ))
              (Kst3 S (S.tapeEquiv.symm σ) vf lf H) C m.val).1
        then (1 : ℚ) else 0) ≤
      (∑ k, SH k σ vf lf) + ∑ x, LH x σ vf lf := by
    intro σ vf lf
    have nA : 0 ≤ ∑ k, SH k σ vf lf := Finset.sum_nonneg (fun k _ => nnS k σ vf lf)
    have nB : 0 ≤ ∑ x, LH x σ vf lf := Finset.sum_nonneg (fun x _ => nnL x σ vf lf)
    by_cases h : Function.Injective σ ∧ Function.Injective vf ∧
          TouchLab3 S (S.tapeEquiv.symm σ) (Kst3 S (S.tapeEquiv.symm σ) vf lf H) m.val
            (viewS (S.smp (S.tapeEquiv.symm σ)) (S.cd (S.tapeEquiv.symm σ))
              (Kst3 S (S.tapeEquiv.symm σ) vf lf H) C m.val).1
    · rw [if_pos h]
      obtain ⟨hgi, hvi, touch⟩ := h
      have hg : Function.Injective (S.tapeEquiv (t0 σ)) := by
        simpa only [t0, Equiv.apply_symm_apply] using hgi
      obtain ⟨e, he, hh⟩ := touch_to_ref S hs C D H m (t0 σ) hg vf lf hvi touch
      rcases hh with ⟨c, hc1, hc2⟩ | ⟨c, hc1, hc2⟩
      · obtain ⟨c1, k, f, p⟩ := c
        simp only at hc1
        subst hc1
        have h1 : SH k σ vf lf = 1 := by
          simp only [SH]
          rw [if_pos]
          refine ⟨S.seedOf e.1, List.mem_map.mpr ⟨e, he, rfl⟩, ?_⟩
          rw [hc2]
          unfold DA
          rw [S.deriveF_suffix _ _ _ _ _ c1.isLt k.isLt f.isLt p.isLt]
          simp only [fS]
          congr 2
          exact (seedFun_at S.toCampaignShape2 σ _ (S.seedCoord_lt c1.val k.val c1.isLt k.isLt)).symm
        have one := Finset.single_le_sum (f := fun k : Fin S.nAtt => SH k σ vf lf)
          (fun k _ => nnS k σ vf lf) (Finset.mem_univ k)
        rw [h1] at one
        linarith
      · obtain ⟨c1, k, f, p⟩ := c
        simp only at hc1
        subst hc1
        have h1 : LH (k, f, p) σ vf lf = 1 := by
          simp only [LH]
          rw [if_pos]
          refine ⟨AspisRR.Round123.seedSuffix e.1, List.mem_map.mpr ⟨e, he, rfl⟩, ?_⟩
          rw [hc2, HA_suffix]
          rfl
        have one := Finset.single_le_sum (f := fun x : Fin S.nAtt × Fin S.nFam × Fin 262144 =>
          LH x σ vf lf) (fun x _ => nnL x σ vf lf) (Finset.mem_univ (k, f, p))
        rw [h1] at one
        linarith
    · rw [if_neg h]
      linarith
  have bud : ∀ σ vf lf, (LW σ vf lf).length ≤ Q := fun σ vf lf => budget _ _
  -- the two sums
  have hA : mean (fun σ : Fin S.nSeed → S.Car => mean (fun vf : Fin (NF S) → State =>
      mean (fun lf : Fin (NF S) → State => ∑ k, SH k σ vf lf))) ≤
      ((S.nAtt : ℚ) * Q) / (Fintype.card S.Car : ℚ) := by
    simp only [mean_sum_fin]
    have each : ∀ k : Fin S.nAtt, mean (fun σ : Fin S.nSeed → S.Car =>
        mean (fun vf : Fin (NF S) → State => mean (fun lf : Fin (NF S) → State =>
          SH k σ vf lf))) ≤ (Q : ℚ) / (Fintype.card S.Car : ℚ) := by
      intro k
      calc _ = mean (fun vf : Fin (NF S) → State => mean (fun σ : Fin S.nSeed → S.Car =>
              mean (fun lf : Fin (NF S) → State => SH k σ vf lf))) := mean_comm _
        _ = mean (fun vf : Fin (NF S) → State => mean (fun lf : Fin (NF S) → State =>
              mean (fun σ : Fin S.nSeed → S.Car => SH k σ vf lf))) :=
            mean_congr (fun vf => mean_comm _)
        _ ≤ mean (fun _vf : Fin (NF S) → State => mean (fun _lf : Fin (NF S) → State =>
              (Q : ℚ) / (Fintype.card S.Car : ℚ))) := by
            apply FS.mean_mono
            intro vf
            apply FS.mean_mono
            intro lf
            exact seed_one S hs H C m Q budget k vf lf
        _ = _ := by rw [mean_const, mean_const]
    calc _ ≤ ∑ _k : Fin S.nAtt, (Q : ℚ) / (Fintype.card S.Car : ℚ) :=
          Finset.sum_le_sum (fun k _ => each k)
      _ = _ := by
          rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
          ring
  have hB : mean (fun σ : Fin S.nSeed → S.Car => mean (fun vf : Fin (NF S) → State =>
      mean (fun lf : Fin (NF S) → State => ∑ x, LH x σ vf lf))) ≤
      ((Q : ℚ) * ((S.nAtt * S.nFam * 262144 : Nat) : ℚ)) / (2 : ℚ) ^ 256 := by
    simp only [mean_sum_fin]
    have each : ∀ x : Fin S.nAtt × Fin S.nFam × Fin 262144,
        mean (fun σ : Fin S.nSeed → S.Car => mean (fun vf : Fin (NF S) → State =>
          mean (fun lf : Fin (NF S) → State => LH x σ vf lf))) ≤ (Q : ℚ) / (2 : ℚ) ^ 256 := by
      intro x
      calc _ = mean (fun σ : Fin S.nSeed → S.Car => mean (fun lf : Fin (NF S) → State =>
              mean (fun vf : Fin (NF S) → State => LH x σ vf lf))) :=
            mean_congr (fun σ => mean_comm _)
        _ ≤ mean (fun _σ : Fin S.nSeed → S.Car => mean (fun _lf : Fin (NF S) → State =>
              (Q : ℚ) / (2 : ℚ) ^ 256)) := by
            apply FS.mean_mono
            intro σ
            apply FS.mean_mono
            intro lf
            exact leaf_one S hs H C m Q budget x σ lf
        _ = _ := by rw [mean_const, mean_const]
    calc _ ≤ ∑ _x : Fin S.nAtt × Fin S.nFam × Fin 262144, (Q : ℚ) / (2 : ℚ) ^ 256 :=
          Finset.sum_le_sum (fun x _ => each x)
      _ = _ := by
          rw [Finset.sum_const, Finset.card_univ]
          simp only [Fintype.card_prod, Fintype.card_fin, nsmul_eq_mul]
          push_cast
          ring
  calc _ ≤ mean (fun σ : Fin S.nSeed → S.Car => mean (fun vf : Fin (NF S) → State =>
          mean (fun lf : Fin (NF S) → State =>
            (∑ k, SH k σ vf lf) + ∑ x, LH x σ vf lf))) := by
        apply FS.mean_mono
        intro σ
        apply FS.mean_mono
        intro vf
        apply FS.mean_mono
        intro lf
        exact pt σ vf lf
    _ = mean (fun σ : Fin S.nSeed → S.Car => mean (fun vf : Fin (NF S) → State =>
          mean (fun lf : Fin (NF S) → State => ∑ k, SH k σ vf lf))) +
        mean (fun σ : Fin S.nSeed → S.Car => mean (fun vf : Fin (NF S) → State =>
          mean (fun lf : Fin (NF S) → State => ∑ x, LH x σ vf lf))) :=
        mean3_add (fun σ vf lf => ∑ k, SH k σ vf lf) (fun σ vf lf => ∑ x, LH x σ vf lf)
    _ ≤ _ := add_le_add hA hB

end Mass

#print axioms mean_sum_fin
#print axioms touch_mass3
end AspisRR.RoundSalt9
end
