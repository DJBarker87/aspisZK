import AspisRRSalt8Saved

/-! RR-SALT round 8, item 2 (part 2): the event `TouchLab3` over any `CampaignShape3`, and the
counting half of its mass, with the real run's multipliers.

`TouchLab3 S t H m W` (round 198's `TouchLab` over the shape): some entry of the list `W` (the view
before call `m`, of any origin) has as its input the leaf address `S.hidAddr t H m k f p` of some
attempt `k < nAtt`, family `f < nFam` and leaf `p < 262144` of call `m`; it is `IsHid`. It
includes the leaves 0 and 1 and all attempts and all families, so for `shapeN3` it contains
round 198's event (positions `p >= 2` of the one family).

`suffix_guess` (round 199's `hid_guess`, for any index type): if a family of addresses `A w c`
(`c` in a finite index type `iota`, `A` an ARBITRARY function of the whole uniform vector `w` of
independent salts, in particular a function of the payload tables, which may depend on all salts)
has the property that `A w c` ends in the salt `w (e c)` of its coordinate, then the mass of
"a fixed list `qs` contains some `A w c`" is at most `|qs| * |iota| / 2^256`. Nothing is assumed
about `qs`.

`hid_guess3`: the shape-level form. The salt coordinates of call `m` are indexed by attempt,
family and leaf (`nAtt * nFam * 262144` coordinates `nLeafC`); the leaf address of the tree of
attempt `k` and family `f` is `famAddr f (pay w f) (salts of (k, f)) p`; the mass that a fixed list
`qs` contains one of them is at most `|qs| * nLeafC / 2^256`.
Real run (`shapeR3`): `nLeafC = 8 * 3 * 262144 = 6,291,456`, that is eight attempts times three
families times `2^18` leaves. Model (`shapeN3`): `1 * 1 * 262144`. The old `hid_guess` had `262142`
(positions `p >= 2` only).

What this is NOT: the reduction of round 198's `TouchLab` on the staged oracle `Kst` to a fixed list
(`touch_to_ref`, `Kst_ref`, `Wst`, `tauStar`: the staged oracle that pre-samples the derivation
answers and the hidden labels of all attempts and families, and the reference view that does not
depend on call `m`'s coordinates) has not been restated for a shape, so no bound on the
probability of `TouchLab3` under the real experiment is claimed. -/
set_option autoImplicit false
noncomputable section
namespace AspisRR.RoundSalt8
open FS FS2 FS2.Duplex AspisV8PairedCommitment AspisR1
open AspisV8R19.DuplexFrames AspisV8R19.SourceDuplexStep
open AspisV8R19.MemoizedProgramLaw AspisV8R19.OracleProgramOps
open AspisV8R19.OracleResampling AspisRR.Repaired AspisRR.Operational AspisRR.VisitTrace
open PVSim.Round23 PVSim.Round23.Provenance
open OraclePortStoredExperimentC4
open AspisRR.Round196 AspisRR.RoundSalt3 AspisRR.RoundSalt4 AspisRR.RoundSalt6
open AspisRR.RoundSalt7
attribute [local instance] Classical.propDecidable

/-! ### The event over a shape -/

/-- The event `TouchLab` over a shape: some entry of the list `W` is a leaf address of call `m`. -/
def TouchLab3 {n : Nat} (S : CampaignShape3 n) (t : S.Tape) (H : Bytes → State) (m : Nat)
    (W : List (Bytes × State)) : Prop :=
  ∃ e ∈ W, S.IsHid t H m e.1

theorem touchLab3_of_mem {n : Nat} (S : CampaignShape3 n) (t : S.Tape) (H : Bytes → State)
    (m k f p : Nat) (W : List (Bytes × State)) (hk : k < S.nAtt) (hf : f < S.nFam)
    (hp : p < 262144) (e : Bytes × State) (he : e ∈ W) (h : e.1 = S.hidAddr t H m k f p) :
    TouchLab3 S t H m W :=
  ⟨e, he, k, f, p, hk, hf, hp, h⟩

/-! ### The counting half -/

theorem suffix_guess {N : Nat} {ι : Type} [Fintype ι] (e : ι → Fin N) (qs : List Bytes)
    (A : (Fin N → State) → ι → Bytes)
    (hA : ∀ w c, AspisRR.Round123.seedSuffix (A w c) = bytes (w (e c))) :
    mean (fun w : Fin N → State =>
      if ∃ q ∈ qs, ∃ c, q = A w c then (1 : ℚ) else 0) ≤
      (qs.length : ℚ) * (Fintype.card ι : ℚ) / (2 : ℚ)^256 := by
  have sub : ∀ w : Fin N → State,
      (if ∃ q ∈ qs, ∃ c, q = A w c then (1 : ℚ) else 0) ≤
      (if ∃ c : ι, ∃ q ∈ qs, bytes (w (e c)) = AspisRR.Round123.seedSuffix q then (1 : ℚ)
        else 0) := by
    intro w
    by_cases h : ∃ q ∈ qs, ∃ c, q = A w c
    · obtain ⟨q, hq, c, hc⟩ := h
      have : ∃ c : ι, ∃ q ∈ qs, bytes (w (e c)) = AspisRR.Round123.seedSuffix q :=
        ⟨c, q, hq, by rw [hc, hA]⟩
      rw [if_pos ⟨q, hq, c, hc⟩, if_pos this]
    · rw [if_neg h]
      split <;> norm_num
  have pw : ∀ w : Fin N → State,
      (if ∃ c : ι, ∃ q ∈ qs, bytes (w (e c)) = AspisRR.Round123.seedSuffix q then (1 : ℚ)
        else 0) ≤
      ∑ c : ι, (if ∃ q ∈ qs, bytes (w (e c)) = AspisRR.Round123.seedSuffix q then (1 : ℚ)
        else 0) := by
    intro w
    by_cases h : ∃ c : ι, ∃ q ∈ qs, bytes (w (e c)) = AspisRR.Round123.seedSuffix q
    · obtain ⟨c, hc⟩ := h
      rw [if_pos ⟨c, hc⟩]
      have one := Finset.single_le_sum (f := fun c : ι =>
        (if ∃ q ∈ qs, bytes (w (e c)) = AspisRR.Round123.seedSuffix q then (1 : ℚ) else 0))
        (fun _ _ => by split <;> norm_num) (Finset.mem_univ c)
      rw [if_pos hc] at one
      exact one
    · rw [if_neg h]
      exact Finset.sum_nonneg (fun _ _ => by split <;> norm_num)
  have swap : mean (fun w : Fin N → State => ∑ c : ι,
        (if ∃ q ∈ qs, bytes (w (e c)) = AspisRR.Round123.seedSuffix q then (1 : ℚ) else 0)) =
      ∑ c : ι, mean (fun w : Fin N → State =>
        (if ∃ q ∈ qs, bytes (w (e c)) = AspisRR.Round123.seedSuffix q then (1 : ℚ) else 0)) := by
    simp only [mean, Finset.sum_div]
    rw [Finset.sum_comm]
  calc _ ≤ mean (fun w : Fin N → State =>
          if ∃ c : ι, ∃ q ∈ qs, bytes (w (e c)) = AspisRR.Round123.seedSuffix q then (1 : ℚ)
            else 0) := FS.mean_mono sub
    _ ≤ mean (fun w : Fin N → State => ∑ c : ι,
          (if ∃ q ∈ qs, bytes (w (e c)) = AspisRR.Round123.seedSuffix q then (1 : ℚ)
          else 0)) := FS.mean_mono pw
    _ = ∑ c : ι, mean (fun w : Fin N → State =>
          if ∃ q ∈ qs, bytes (w (e c)) = AspisRR.Round123.seedSuffix q then (1 : ℚ)
          else 0) := swap
    _ = ∑ _c : ι, mean (fun s : State =>
          if ∃ q ∈ qs, bytes s = AspisRR.Round123.seedSuffix q then (1 : ℚ) else 0) := by
        apply Finset.sum_congr rfl
        intro c _
        exact AspisRR.Round123.mean_coordinate (e c) (fun s : State =>
          if ∃ q ∈ qs, bytes s = AspisRR.Round123.seedSuffix q then (1 : ℚ) else 0)
    _ ≤ ∑ _c : ι, (qs.length : ℚ) / (2 : ℚ)^256 :=
        Finset.sum_le_sum (fun _ _ => AspisRR.Round123.list_seed_guess qs)
    _ = _ := by
        simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
        ring

namespace CampaignShape3
variable {n : Nat} (S : CampaignShape3 n)

/-- The number of salt coordinates of one call: attempts times families times leaves. -/
def nLeafC : Nat := S.nAtt * S.nFam * 262144

/-- The coordinate of leaf `p` of family `f` of attempt `k`. -/
def coordIdx (x : Fin S.nAtt × Fin S.nFam × Fin 262144) : Fin S.nLeafC :=
  ⟨(x.1.val * S.nFam + x.2.1.val) * 262144 + x.2.2.val, by
    have h1 : x.1.val * S.nFam + x.2.1.val + 1 ≤ S.nAtt * S.nFam := by
      have a := x.1.isLt
      have b := x.2.1.isLt
      have : (x.1.val + 1) * S.nFam ≤ S.nAtt * S.nFam := Nat.mul_le_mul_right _ a
      nlinarith
    have h2 := x.2.2.isLt
    unfold nLeafC
    nlinarith⟩

/-- The salt vector of attempt `k` and family `f` read off the coordinates `w`. -/
def saltW (w : Fin S.nLeafC → State) (k : Fin S.nAtt) (f : Fin S.nFam) : Nat → State :=
  fun u => if h : u < 262144 then w (S.coordIdx (k, f, ⟨u, h⟩)) else 0

theorem nLeafC_eq : S.nLeafC = S.nAtt * S.nFam * 262144 := rfl

/-- The counting half of `TouchLab3`: for every payload table (any function of the salts), the
mass that a fixed list contains a leaf address of some attempt, family and leaf of one call is at
most `|qs| * nAtt * nFam * 262144 / 2^256`. -/
theorem hid_guess3 (qs : List Bytes) (pay : (Fin S.nLeafC → State) → Nat → Nat → Bytes) :
    mean (fun w : Fin S.nLeafC → State =>
      if ∃ q ∈ qs, ∃ (k : Fin S.nAtt) (f : Fin S.nFam) (p : Fin 262144),
        q = famAddr f.val (pay w f.val) (S.saltW w k f) p.val then (1 : ℚ) else 0) ≤
      (qs.length : ℚ) * ((S.nAtt * S.nFam * 262144 : Nat) : ℚ) / (2 : ℚ)^256 := by
  have h := suffix_guess (ι := Fin S.nAtt × Fin S.nFam × Fin 262144) S.coordIdx qs
    (fun w x => famAddr x.2.1.val (pay w x.2.1.val) (S.saltW w x.1 x.2.1) x.2.2.val)
    (fun w x => by
      rw [famAddr_suffix]
      simp only [saltW, x.2.2.isLt, dite_true])
  have hc : Fintype.card (Fin S.nAtt × Fin S.nFam × Fin 262144) = S.nAtt * S.nFam * 262144 := by
    simp only [Fintype.card_prod, Fintype.card_fin]
    ring
  rw [hc] at h
  refine le_trans (le_of_eq (congrArg mean (funext fun w => ?_))) h
  apply if_congr _ rfl rfl
  constructor
  · rintro ⟨q, hq, k, f, p, h⟩
    exact ⟨q, hq, (k, f, p), h⟩
  · rintro ⟨q, hq, x, h⟩
    exact ⟨q, hq, x.1, x.2.1, x.2.2, h⟩

end CampaignShape3

/-! ### Instances and the real run's multipliers -/

theorem shapeR3_nLeafC (P : PubData) (acc : AccFn) (n : Nat)
    (W : (Fin (8 * n) → RoundSalt2.NZ) → (Bytes → State) → Nat → Fin 3 → Nat → Bytes) :
    (shapeR3 P acc n W).nLeafC = 6291456 := by
  show 8 * 3 * 262144 = 6291456
  norm_num

theorem shapeN3_nLeafC (n : Nat) : (shapeN3 n).nLeafC = 262144 := by
  show 1 * 1 * 262144 = 262144
  norm_num

/-- The real run: the mass that a fixed list contains a leaf address of any of the 8 attempts and
3 families of one call is at most `6,291,456 |qs| / 2^256`. -/
theorem genR2_hid_guess (P : PubData) (acc : AccFn) (n : Nat)
    (W : (Fin (8 * n) → RoundSalt2.NZ) → (Bytes → State) → Nat → Fin 3 → Nat → Bytes)
    (qs : List Bytes)
    (pay : (Fin (shapeR3 P acc n W).nLeafC → State) → Nat → Nat → Bytes) :
    mean (fun w : Fin (shapeR3 P acc n W).nLeafC → State =>
      if ∃ q ∈ qs, ∃ (k : Fin 8) (f : Fin 3) (p : Fin 262144),
        q = famAddr f.val (pay w f.val) ((shapeR3 P acc n W).saltW w k f) p.val
      then (1 : ℚ) else 0) ≤ (qs.length : ℚ) * 6291456 / (2 : ℚ)^256 := by
  have h := (shapeR3 P acc n W).hid_guess3 qs pay
  have e : (((shapeR3 P acc n W).nAtt * (shapeR3 P acc n W).nFam * 262144 : Nat) : ℚ) =
      6291456 := by
    show ((8 * 3 * 262144 : Nat) : ℚ) = 6291456
    norm_num
  rw [e] at h
  exact h

/-- The model: the mass is at most `262144 |qs| / 2^256`. -/
theorem genN_hid_guess (n : Nat) (qs : List Bytes)
    (pay : (Fin (shapeN3 n).nLeafC → State) → Nat → Nat → Bytes) :
    mean (fun w : Fin (shapeN3 n).nLeafC → State =>
      if ∃ q ∈ qs, ∃ (k : Fin 1) (f : Fin 1) (p : Fin 262144),
        q = famAddr f.val (pay w f.val) ((shapeN3 n).saltW w k f) p.val
      then (1 : ℚ) else 0) ≤ (qs.length : ℚ) * 262144 / (2 : ℚ)^256 := by
  have h := (shapeN3 n).hid_guess3 qs pay
  have e : (((shapeN3 n).nAtt * (shapeN3 n).nFam * 262144 : Nat) : ℚ) = 262144 := by
    show ((1 * 1 * 262144 : Nat) : ℚ) = 262144
    norm_num
  rw [e] at h
  exact h

#print axioms suffix_guess
#print axioms CampaignShape3.hid_guess3
#print axioms genR2_hid_guess
#print axioms genN_hid_guess
#print axioms shapeR3_nLeafC
#print axioms shapeN3_nLeafC
end AspisRR.RoundSalt8
end
