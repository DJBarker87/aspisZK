import nkmodel.KeyTreeNK
import nkmodel.PrivacyNK

/-!
# Key-Tree and Viewer Security Games for `V2-PIN-8` / `NKSPLIT`

Proves the three viewer security properties of the split nullifier key architecture:

1. **Full viewer unspendability** (`viewer_spend_breaks_assumption`,
   `full_viewer_cannot_spend_ideal`, `full_viewer_cannot_spend_real`):
   a full viewer holding `(ak, full)` (and hence every derived `nk`, `incoming`, `xwingSeed`,
   `changeAead`, address, nullifier, and D1 output salt, but not `sk`) produces a valid spend
   witness for an account note with probability at most
   `2 * epsPrf (t + c0 + max c1 c2) 2 + compAdv + authPreAdv`,
   reducing explicitly to the named, bounded, cited assumptions `HkdfPrf`,
   `Poseidon2WitnessedOwnerCompCR`, and `Poseidon2AuthPreimageRes` (all 128-bit).

2. **Outsider and incoming-viewer privacy** (`incoming_viewer_privacy_nk`,
   `outsider_privacy_nk`):
   given public owner images `owner_i = splitOwner ak nk_i`, settled nullifiers, D1 salts,
   and STARK proof transcripts, an incoming viewer holding `(ak, incoming, xwingSeed)` (and
   a fortiori an outsider) has distinguishing advantage bounded by the sum of the HKDF-SHA256
   branch separation loss, the named `SplitNullifierSaltPR` advantage, and the NKSPLIT
   transcript privacy bound (`< 2^-130.24` per payment).

3. **Completeness of full-viewer spend detection** (`full_viewer_detects_spend`,
   `full_viewer_detects_resolved_spend`):
   for every recovered note whose owner resolves to `(ak, nk)` under `resolveNK`, every valid
   settled spend (`SpendRelationNK`) consuming that note either publishes the exact nullifier
   `nullifierNK nk salt` predicted by the full viewer (without requiring any change envelope
   or spending secret `sk`), or exhibits an explicit `NoteCommitCollision24` or
   `WitnessedOwnerCompCollision`.
-/

noncomputable section
namespace V2Model.NK.Viewer

open PMF V2.ZK V2.KeysProof V2.Funds.BoundedCollision V2.Funds.UtxoConservation24
open V2Model.NK V2Model.NK.KeyTree V2Model.NK.Privacy
open scoped Classical
set_option autoImplicit false

/-! ## 1. Full viewer cannot spend (exact algebraic and probabilistic reductions) -/

/-- Exact algebraic dichotomy for any spend witness targeting `splitOwner (authDigest sk0) nk0`:
either `(authDigest w.sk, w.nk) ≠ (authDigest sk0, nk0)` (an explicit witnessed owner
compression collision) or `authDigest w.sk = authDigest sk0` (an explicit authentication
digest preimage). -/
theorem viewer_spend_breaks_assumption {sk0 nk0 : Digest24} {w : SpendWitnessNK}
    (hOwner : w.owner = splitOwner (authDigest sk0) nk0) :
    WitnessedOwnerCompCollision ((w.sk, w.nk), (sk0, nk0)) ∨
    authDigest w.sk = authDigest sk0 := by
  by_cases hAk : authDigest w.sk = authDigest sk0
  · exact Or.inr hAk
  · left
    exact ⟨fun heq => hAk (congrArg Prod.fst heq), hOwner⟩

/-- Probability of a union of two events under any `PMF α`. -/
theorem yes_or_le {α : Type} (μ : PMF α) (P Q : α → Prop) :
    yes (μ.map fun a => decide (P a ∨ Q a)) ≤
      yes (μ.map fun a => decide (P a)) + yes (μ.map fun a => decide (Q a)) := by
  have hsum : (μ.map fun a => decide (P a ∨ Q a)) true ≤
      (μ.map fun a => decide (P a)) true + (μ.map fun a => decide (Q a)) true := by
    simp only [PMF.map_apply]
    rw [← tsum_add]
    refine tsum_le_tsum fun a => ?_
    by_cases hp : P a <;> by_cases hq : Q a <;> simp [hp, hq]
  unfold yes
  have hnt : ((μ.map fun a => decide (P a)) true + (μ.map fun a => decide (Q a)) true) ≠ ⊤ :=
    ENNReal.add_ne_top.mpr ⟨PMF.apply_ne_top _ _, PMF.apply_ne_top _ _⟩
  calc ((μ.map fun a => decide (P a ∨ Q a)) true).toReal
      ≤ ((μ.map fun a => decide (P a)) true + (μ.map fun a => decide (Q a)) true).toReal :=
        ENNReal.toReal_mono hnt hsum
    _ = ((μ.map fun a => decide (P a)) true).toReal +
        ((μ.map fun a => decide (Q a)) true).toReal :=
        ENNReal.toReal_add (PMF.apply_ne_top _ _) (PMF.apply_ne_top _ _)

/-- Probability monotonicity for event implication under any `PMF α`. -/
theorem yes_mono {α : Type} (μ : PMF α) {P Q : α → Prop} (h : ∀ a, P a → Q a) :
    yes (μ.map fun a => decide (P a)) ≤ yes (μ.map fun a => decide (Q a)) := by
  have hle : (μ.map fun a => decide (P a)) true ≤ (μ.map fun a => decide (Q a)) true := by
    simp only [PMF.map_apply]
    refine tsum_le_tsum fun a => ?_
    by_cases hp : P a
    · simp [hp, h a hp]
    · simp [hp]
  exact ENNReal.toReal_mono (PMF.apply_ne_top _ _) hle

/-- Full-viewer forgery event on a root pair `(authSeed, full)`: given `ak = authDigest (dk authSeed)`
and the entire full viewing root `full`, the adversary `A` outputs a spend witness `w` and a
chosen target note nullifier key `nkTarget` (derived from `full` by any function `chooseNk`)
satisfying `w.owner = splitOwner ak nkTarget`. -/
def viewerSpendGame (dk : B32 → Digest24) (chooseNk : B32 → Digest24)
    (A : Digest24 → B32 → PMF SpendWitnessNK) (p : B32 × B32) : PMF Bool :=
  let ak0 := authDigest (dk p.1)
  let nk0 := chooseNk p.2
  (A ak0 p.2).map fun w => decide (w.owner = splitOwner ak0 nk0)

/-- **Full viewer cannot spend (ideal root split)**: when `(authSeed, full)` are independent
uniform 32-byte keys, any full-viewer adversary `A` targeting `splitOwner (authDigest sk) (chooseNk full)`
succeeds with probability at most `compAdv + authPreAdv`, where `compAdv` and `authPreAdv` are
the bounded probabilities of breaking `Poseidon2WitnessedOwnerCompCR` and
`Poseidon2AuthPreimageRes` (both 128-bit). -/
theorem full_viewer_cannot_spend_ideal
    (dk : B32 → Digest24) (chooseNk : B32 → Digest24)
    (A : Digest24 → B32 → PMF SpendWitnessNK)
    {compAdv authPreAdv : ℝ}
    (hComp : ∀ p : B32 × B32,
      yes ((A (authDigest (dk p.1)) p.2).map fun w =>
        decide (WitnessedOwnerCompCollision ((w.sk, w.nk), (dk p.1, chooseNk p.2)))) ≤ compAdv)
    (hAuth :
      yes (idealRootPair.bind fun p =>
        (A (authDigest (dk p.1)) p.2).map fun w =>
          decide (authDigest w.sk = authDigest (dk p.1))) ≤ authPreAdv) :
    yes (idealRootPair.bind (viewerSpendGame dk chooseNk A)) ≤ compAdv + authPreAdv := by
  let μ : PMF ((B32 × B32) × SpendWitnessNK) :=
    idealRootPair.bind fun p => (A (authDigest (dk p.1)) p.2).map fun w => (p, w)
  have hEqMain : idealRootPair.bind (viewerSpendGame dk chooseNk A) =
      μ.map fun pw => decide (pw.2.owner = splitOwner (authDigest (dk pw.1.1)) (chooseNk pw.1.2)) := by
    simp only [μ, PMF.map_bind, PMF.map_comp, Function.comp_def]; rfl
  have hEqAuth : (idealRootPair.bind fun p =>
        (A (authDigest (dk p.1)) p.2).map fun w =>
          decide (authDigest w.sk = authDigest (dk p.1))) =
      μ.map fun pw => decide (authDigest pw.2.sk = authDigest (dk pw.1.1)) := by
    simp only [μ, PMF.map_bind, PMF.map_comp, Function.comp_def]
  have hEqComp : (idealRootPair.bind fun p =>
        (A (authDigest (dk p.1)) p.2).map fun w =>
          decide (WitnessedOwnerCompCollision ((w.sk, w.nk), (dk p.1, chooseNk p.2)))) =
      μ.map fun pw => decide (WitnessedOwnerCompCollision ((pw.2.sk, pw.2.nk),
        (dk pw.1.1, chooseNk pw.1.2))) := by
    simp only [μ, PMF.map_bind, PMF.map_comp, Function.comp_def]
  have hCompAvg : yes (μ.map fun pw =>
        decide (WitnessedOwnerCompCollision ((pw.2.sk, pw.2.nk),
          (dk pw.1.1, chooseNk pw.1.2)))) ≤ compAdv := by
    rw [← hEqComp, yes_bind]
    unfold avg
    calc ∑ p : B32 × B32, (idealRootPair p).toReal *
            yes ((A (authDigest (dk p.1)) p.2).map fun w =>
              decide (WitnessedOwnerCompCollision ((w.sk, w.nk), (dk p.1, chooseNk p.2))))
        ≤ ∑ p : B32 × B32, (idealRootPair p).toReal * compAdv :=
          Finset.sum_le_sum fun p _ => mul_le_mul_of_nonneg_left (hComp p) ENNReal.toReal_nonneg
      _ = (∑ p : B32 × B32, (idealRootPair p).toReal) * compAdv := (Finset.sum_mul ..).symm
      _ = 1 * compAdv := by
          have hm := V2.ZK.mass idealRootPair
          rw [hm]
      _ = compAdv := one_mul _
  rw [hEqMain]
  have hImplies := yes_mono μ
    (P := fun pw => pw.2.owner = splitOwner (authDigest (dk pw.1.1)) (chooseNk pw.1.2))
    (Q := fun pw => WitnessedOwnerCompCollision ((pw.2.sk, pw.2.nk), (dk pw.1.1, chooseNk pw.1.2)) ∨
      authDigest pw.2.sk = authDigest (dk pw.1.1))
    (fun pw hOw => viewer_spend_breaks_assumption hOw)
  have hUnion := yes_or_le μ
    (fun pw => WitnessedOwnerCompCollision ((pw.2.sk, pw.2.nk), (dk pw.1.1, chooseNk pw.1.2)))
    (fun pw => authDigest pw.2.sk = authDigest (dk pw.1.1))
  have hAuth' : yes (μ.map fun pw =>
        decide (authDigest pw.2.sk = authDigest (dk pw.1.1))) ≤ authPreAdv := by
    simpa only [← hEqAuth] using hAuth
  have hStep1 : yes (μ.map fun pw =>
        decide (pw.2.owner = splitOwner (authDigest (dk pw.1.1)) (chooseNk pw.1.2))) ≤
      yes (μ.map fun pw =>
        @decide (WitnessedOwnerCompCollision ((pw.2.sk, pw.2.nk), (dk pw.1.1, chooseNk pw.1.2)) ∨
          authDigest pw.2.sk = authDigest (dk pw.1.1)) (Classical.propDecidable _)) := by
    convert hImplies using 2 <;>
      (apply congrArg (fun f => μ.map f); funext pw; exact decide_eq_decide.mpr Iff.rfl)
  have hStep2 : yes (μ.map fun pw =>
        @decide (WitnessedOwnerCompCollision ((pw.2.sk, pw.2.nk), (dk pw.1.1, chooseNk pw.1.2)) ∨
          authDigest pw.2.sk = authDigest (dk pw.1.1)) (Classical.propDecidable _)) ≤
      yes (μ.map fun pw =>
        decide (WitnessedOwnerCompCollision ((pw.2.sk, pw.2.nk), (dk pw.1.1, chooseNk pw.1.2)))) +
      yes (μ.map fun pw =>
        decide (authDigest pw.2.sk = authDigest (dk pw.1.1))) := by
    convert hUnion using 2
    · apply congrArg (fun f => μ.map f); funext pw; exact decide_eq_decide.mpr Iff.rfl
    · apply congrArg (fun f => yes (μ.map f)); funext pw; exact decide_eq_decide.mpr Iff.rfl
  linarith

/-- **Full viewer cannot spend (real HKDF-SHA256 split key tree)**: starting from a uniform
32-byte master seed under `scope`, any full-viewer adversary holding `(ak, full)` whose game
test fits `W t (B32 × B32)` spends a target note with probability at most
`2 * epsPrf (t + max c1 c2) 2 + compAdv + authPreAdv`. -/
theorem full_viewer_cannot_spend_real
    {W : Cls} {H : Bytes → Bytes → B32} (prf : HkdfPrf W H) (scope : Bytes)
    (dk : B32 → Digest24) (chooseNk : B32 → Digest24)
    (A : Digest24 → B32 → PMF SpendWitnessNK)
    {t c1 c2 : ℕ} (cl : SplitRootClosure W H t c1 c2)
    (hMem : viewerSpendGame dk chooseNk A ∈ W t (B32 × B32))
    {compAdv authPreAdv : ℝ}
    (hComp : ∀ p : B32 × B32,
      yes ((A (authDigest (dk p.1)) p.2).map fun w =>
        decide (WitnessedOwnerCompCollision ((w.sk, w.nk), (dk p.1, chooseNk p.2)))) ≤ compAdv)
    (hAuth :
      yes (idealRootPair.bind fun p =>
        (A (authDigest (dk p.1)) p.2).map fun w =>
          decide (authDigest w.sk = authDigest (dk p.1))) ≤ authPreAdv) :
    yes ((realRootPair H scope).bind (viewerSpendGame dk chooseNk A)) ≤
      2 * epsPrf (t + max c1 c2) 2 + compAdv + authPreAdv := by
  have hTree := split_root_indist_symm prf scope cl (viewerSpendGame dk chooseNk A) hMem
  have hIdeal := full_viewer_cannot_spend_ideal dk chooseNk A hComp hAuth
  have hDiff : yes ((realRootPair H scope).bind (viewerSpendGame dk chooseNk A)) -
      yes (idealRootPair.bind (viewerSpendGame dk chooseNk A)) ≤ 2 * epsPrf (t + max c1 c2) 2 :=
    (abs_sub_le_iff.mp hTree).1
  linarith

/-! ## 2. Privacy against outsiders and incoming viewers given owner images -/

/-- **Incoming-viewer privacy (3-hybrid composition)**:
Given any incoming-viewer transcript game with:
1. `real` — real wallet using HKDF-derived `(incoming, nk_i)`, real `(nf_i, d1_i)`, and real
   STARK transcripts;
2. `hyb1` — `incoming` and `nk_i` replaced by independent uniform keys (bounded by
   `epsPrf (t + c_hkdf) m` via `full_branch_indist`);
3. `hyb2` — undisclosed `(nf_i, d1_change_i, d1_recip_i)` replaced by independent uniform
   digests given public `owner_i = splitOwner ak nk_i` (bounded by `prAdv` via
   `SplitNullifierSaltPR`);
4. `ideal` — real STARK proofs replaced by zero-knowledge simulated proofs (bounded by
   `D_NK n r + seedCollisionLossNK`, strictly below `2^-130.24` per payment).

The total distinguishing advantage of any incoming viewer (and hence any outsider) in class `T`
is at most `epsPrf (t + c_hkdf) m + prAdv + D_NK n r + seedCollisionLossNK`. -/
theorem incoming_viewer_privacy_nk {X : Type} {T : Set (X → PMF Bool)}
    {real hyb1 hyb2 ideal : PMF X} {t c_hkdf m n r : ℕ} {prAdv : ℝ}
    (h1 : AdvLe T real hyb1 (epsPrf (t + c_hkdf) m))
    (h2 : AdvLe T hyb1 hyb2 prAdv)
    (h3 : Close hyb2 ideal (D_NK n r + seedCollisionLossNK)) :
    AdvLe T real ideal (epsPrf (t + c_hkdf) m + prAdv + (D_NK n r + seedCollisionLossNK)) := by
  have h3' : AdvLe T hyb2 ideal (D_NK n r + seedCollisionLossNK) := advLe_of_close T h3
  simpa only [add_assoc] using (h1.trans h2).trans h3'

/-- Single-payment specialization: when `n = 1` and `r ≤ 1,369`, the transcript privacy term
in `incoming_viewer_privacy_nk` is bounded by `privacyLimitWithSeedNK < 2^-130.24`. -/
theorem incoming_viewer_privacy_single_nk {X : Type} {T : Set (X → PMF Bool)}
    {real hyb1 hyb2 ideal : PMF X} {t c_hkdf m r : ℕ} {prAdv : ℝ}
    (hr : r ≤ 1369)
    (h1 : AdvLe T real hyb1 (epsPrf (t + c_hkdf) m))
    (h2 : AdvLe T hyb1 hyb2 prAdv)
    (h3 : Close hyb2 ideal (D_NK 1 r + seedCollisionLossNK)) :
    AdvLe T real ideal (epsPrf (t + c_hkdf) m + prAdv + privacyLimitWithSeedNK) ∧
    privacyLimitWithSeedNK < (2 : ℝ) ^ (-(3256 : ℝ) / 25) :=
  ⟨(incoming_viewer_privacy_nk h1 h2 h3).mono (by
      have hle := privacy_single_nk hr; linarith),
   privacy_bits_nk⟩

/-- **Outsider privacy**: any outsider distinguishing test `k` that factors through the public
view projection `proj` (dropping `(ak, incoming, xwingSeed)`) inherits the exact same bound
`epsPrf (t + c_hkdf) m + prAdv + (D_NK n r + seedCollisionLossNK)`. -/
theorem outsider_privacy_nk {X Y : Type} {T_out : Set (Y → PMF Bool)} {T_inc : Set (X → PMF Bool)}
    (proj : X → Y) (hproj : ∀ k ∈ T_out, (fun x => k (proj x)) ∈ T_inc)
    {real hyb1 hyb2 ideal : PMF X} {t c_hkdf m n r : ℕ} {prAdv : ℝ}
    (h1 : AdvLe T_inc real hyb1 (epsPrf (t + c_hkdf) m))
    (h2 : AdvLe T_inc hyb1 hyb2 prAdv)
    (h3 : Close hyb2 ideal (D_NK n r + seedCollisionLossNK)) :
    AdvLe T_out (real.map proj) (ideal.map proj)
      (epsPrf (t + c_hkdf) m + prAdv + (D_NK n r + seedCollisionLossNK)) := by
  have hInc := incoming_viewer_privacy_nk h1 h2 h3
  intro k hk
  rw [PMF.bind_map, PMF.bind_map]
  exact hInc (k ∘ proj) (hproj k hk)

/-! ## 3. Full viewer detects every spend of a recovered note (completeness of detection) -/

/-- Explicit Poseidon2 note-commitment collision witness. -/
def NoteCommitCollisionNK (o1 : Digest24) (v1 a1 : M24) (s1 : Digest24)
    (o2 : Digest24) (v2 a2 : M24) (s2 : Digest24) : Prop :=
  modelPoseidon24Ops.noteCommitment o1 v1 a1 s1 =
    modelPoseidon24Ops.noteCommitment o2 v2 a2 s2 ∧
  (o1 ≠ o2 ∨ v1 ≠ v2 ∨ a1 ≠ a2 ∨ s1 ≠ s2)

/-- **Completeness of full-viewer spend detection**:
Suppose a full viewer has recovered a note `(owner0 = splitOwner ak0 nk0, val0, asset0, salt0)`
(without `sk` and without needing any change envelope at spend time) and precomputed its
predicted nullifier `nullifierNK nk0 salt0`. For EVERY valid settled split-key spend
(`SpendRelationNK pub w`) whose consumed input commitment equals this note's commitment:
- EITHER `pub.nullifier = nullifierNK nk0 salt0` (exact detection by the full viewer),
- OR the witness produces an explicit `NoteCommitCollisionNK`,
- OR the witness produces an explicit `WitnessedOwnerCompCollision`. -/
theorem full_viewer_detects_spend
    {sk0 nk0 salt0 : Digest24} {val0 asset0 : M24}
    {pub : PublicPayment24} {w : SpendWitnessNK}
    (hRel : SpendRelationNK pub w)
    (hConsumes : inputCommitmentNK pub w =
      modelPoseidon24Ops.noteCommitment (splitOwner (authDigest sk0) nk0) val0 asset0 salt0) :
    pub.nullifier = nullifierNK nk0 salt0 ∨
    NoteCommitCollisionNK w.owner w.inputValue.val pub.assetId w.salt
      (splitOwner (authDigest sk0) nk0) val0 asset0 salt0 ∨
    WitnessedOwnerCompCollision ((w.sk, w.nk), (sk0, nk0)) := by
  by_cases hNoteEq : w.owner = splitOwner (authDigest sk0) nk0 ∧
      (w.inputValue.val : M24) = val0 ∧ pub.assetId = asset0 ∧ w.salt = salt0
  · obtain ⟨hOwn, _, _, hSlt⟩ := hNoteEq
    by_cases hNkEq : w.nk = nk0
    · left
      rw [← hRel.nullifierEq, hNkEq, hSlt]
    · right; right
      exact ⟨fun heq => hNkEq (congrArg Prod.snd heq), hOwn⟩
  · right; left
    refine ⟨hConsumes, ?_⟩
    by_contra hAll
    push Not at hAll
    exact hNoteEq hAll

/-- **End-to-end resolver + detection completeness**:
Whenever `resolveNK H dk (authDigest sk0) full wDep wIss ⟨owner0, saltBytes⟩ = some (ref, nk0)`
resolves a note opening with salt `salt0`, EVERY valid settled spend consuming
`noteCommitment owner0 val0 asset0 salt0` publishes the exact nullifier `nullifierNK nk0 salt0`
predicted by the full viewer, unless either `NoteCommitCollisionNK` or
`WitnessedOwnerCompCollision` occurs. -/
theorem full_viewer_detects_resolved_spend
    (H : Bytes → Bytes → B32) (dk : B32 → Digest24)
    {sk0 : Digest24} {full : B32} {wDep wIss : ℕ} {o : OpeningNK}
    {ref : RefNK} {nk0 salt0 : Digest24} {val0 asset0 : M24}
    (hRes : resolveNK H dk (authDigest sk0) full wDep wIss o = some (ref, nk0))
    {pub : PublicPayment24} {w : SpendWitnessNK}
    (hRel : SpendRelationNK pub w)
    (hConsumes : inputCommitmentNK pub w =
      modelPoseidon24Ops.noteCommitment o.owner val0 asset0 salt0) :
    pub.nullifier = nullifierNK nk0 salt0 ∨
    NoteCommitCollisionNK w.owner w.inputValue.val pub.assetId w.salt
      (splitOwner (authDigest sk0) nk0) val0 asset0 salt0 ∨
    WitnessedOwnerCompCollision ((w.sk, w.nk), (sk0, nk0)) := by
  have hOwn := resolveNK_sound H dk (authDigest sk0) full wDep wIss o hRes
  rw [← hOwn] at hConsumes
  exact full_viewer_detects_spend hRel hConsumes

#print axioms viewer_spend_breaks_assumption
#print axioms full_viewer_cannot_spend_ideal
#print axioms full_viewer_cannot_spend_real
#print axioms incoming_viewer_privacy_nk
#print axioms incoming_viewer_privacy_single_nk
#print axioms outsider_privacy_nk
#print axioms full_viewer_detects_spend
#print axioms full_viewer_detects_resolved_spend
end V2Model.NK.Viewer
