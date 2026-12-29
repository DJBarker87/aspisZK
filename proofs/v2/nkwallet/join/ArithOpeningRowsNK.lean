import nkwallet.join.ArithOpeningLogNK
import ArithOpeningRows

/-!
# V2-PIN-8 Opening Rows (`30..34`), Folded Tree (`root 2`), Query Scan, and Merkle Openings (`ArithOpeningRowsNK`)

Ports `docs/v2-128/arith/ArithOpeningRows.lean` onto V2-PIN-8 (`NKSPLIT`, `FieldOrderNK.layoutNK`,
`pin8Oracle H`, `logOfNK`, `realArithNK`, `jointMatrixNK`, `jointVecNK`, `unrestrictedNK`, `wideNK`,
`freeMapNK`, `live12`, `neededNK`). Reuses the PIN-independent `Decic`/`Quintic` serialization
lemmas directly from `ArithOpeningRows`.
-/

noncomputable section
namespace V2.NKWallet.Join.ArithOpeningRowsNK

open Aeneas Aeneas.Std AspisV2Prover V2.Sound V2.Sound.IOP V2.Sound.RO V2.Sound.RO.Exchange
open V2.ProverRefine2 V2.ProverRefine3 V2.ProverRefine4 V2.ProverRefine5
open V2.ZK3 V2.ZK3.Honest V2.ZK3.Hybrid.Lazy V2.ZK3.Hybrid.Lazy.Forest.Derivation.Extended.Schedule
open V2.ZK3.Concrete
open V2.ZK3.Campaign.Seeded V2.ZK3.Campaign.Seeded.Online
open V2.ZK3.Campaign.Seeded.Online.Wire V2.ZK3.Campaign.Seeded.Online.Wire.Joint
open V2.Coupling.Fifteen V2.Coupling.Fifteen.Arith V2.Coupling.R3.FieldOrder V2.MultiRho3
open V2Model.NK.Rank
open V2.NKWallet.Arith
open V2.NKWallet.Mask.RealArithNK V2.NKWallet.Mask.CausalNK V2.NKWallet.Mask.HeaderTransport
open V2.NKWallet.Mask.RankUpper
open V2.Coupling.NK.R3.Stop12
open V2.NKWallet.Join.Normal12NK V2.NKWallet.Join.OnlineNK V2.NKWallet.Join.ReorderNK
open V2.NKWallet.Join.FieldOrderNK V2.NKWallet.Join.Helper3NK
open V2.NKWallet.Join.RealArithInstanceNK V2.NKWallet.Join.ArithLogNK
open V2.NKWallet.Join.ArithCommitLogNK V2.NKWallet.Join.ArithCommitOodNK
open V2.NKWallet.Join.ArithOpeningLogNK
open aspis_core.field aspis_core.field.quintic aspis_core.field.decic
open scoped Classical V2.Sound.Concrete

set_option autoImplicit false
set_option maxRecDepth 4096
set_option maxHeartbeats 1200000

local notation "e₀" => V2.Cost2.v2EquivF_comp

/-! ### 0. Transparent projection lemmas before marking `realArithNK` irreducible -/

private theorem proj3_eq_proj5 (c : Fin 5) (x : F) :
    V2.ZK3.Concrete.Fibre.Base.proj c x = V2.ZK5.Concrete.Fibre.Base.proj c x := rfl

private theorem realArithNK_body_row30 (a : Online.Input) (t : IOP.Witness M) (actOf : ActiveFnNK)
    (d : Observer.Expansion) (rawP : V2.ZK3.Campaign.Seeded.Online.Prefix) (k : ℕ) :
    let pts := pointsNK e₀ (challenges rawP)
    let v := jointVecNK e₀ d (actOf (X d) (copyCh e₀ rawP))
    let b := V2.ZK5.Concrete.full pts (V2.NKWallet.Mask.RealArithNK.freeMapNK (X d) + t)
    let y1 := (jointMatrixNK pts).mulVecLin v
    (realArithNK e₀ a t actOf).body d rawP 30 k =
      V2.ZK5.Concrete.Fibre.Base.proj (Fin.ofNat 5 k)
        (Wire.answerAt b y1 (4 + (k / 5) / 30) (Fin.ofNat 30 (k / 5))) := by
  unfold realArithNK pointsNK; dsimp only
  rw [ite_eq_left (by decide : 30 ≤ 30), ite_eq_right (by decide : 30 ≠ 16),
      ite_eq_right (by decide : ¬ 30 < 27), ite_eq_left rfl]

private theorem realArithNK_body_row32 (a : Online.Input) (t : IOP.Witness M) (actOf : ActiveFnNK)
    (d : Observer.Expansion) (rawP : V2.ZK3.Campaign.Seeded.Online.Prefix) (k : ℕ) :
    let pts := pointsNK e₀ (challenges rawP)
    let v := jointVecNK e₀ d (actOf (X d) (copyCh e₀ rawP))
    let vRest := (unrestrictedNK pts).mulVecLin
      (batchRest (pts3of5 pts) v + batchBase (mixers e₀ rawP) (V2.NKWallet.Mask.RealArithNK.freeMapNK (X d) + t))
    (realArithNK e₀ a t actOf).body d rawP 32 k =
      Wire.limb k (V2.ZK5.Concrete.Dependence.read (V2.ZK5.Concrete.Dependence.C (Wire.degree (k / 10))) vRest) := by
  unfold realArithNK pointsNK; dsimp only
  rw [ite_eq_right (by decide : ¬ 32 ≤ 30)]
  unfold wideNK; rw [ite_eq_left rfl]; rfl

private theorem realArithNK_body_row33 (a : Online.Input) (t : IOP.Witness M) (actOf : ActiveFnNK)
    (d : Observer.Expansion) (rawP : V2.ZK3.Campaign.Seeded.Online.Prefix) (k : ℕ) :
    let pts := pointsNK e₀ (challenges rawP)
    let v := jointVecNK e₀ d (actOf (X d) (copyCh e₀ rawP))
    let vRest := (unrestrictedNK pts).mulVecLin
      (batchRest (pts3of5 pts) v + batchBase (mixers e₀ rawP) (V2.NKWallet.Mask.RealArithNK.freeMapNK (X d) + t))
    (realArithNK e₀ a t actOf).body d rawP 33 k =
      Wire.limb k (V2.ZK5.Concrete.Dependence.read (V2.ZK5.Concrete.Dependence.E (Wire.degree (k / 10))) vRest) := by
  unfold realArithNK pointsNK; dsimp only
  rw [ite_eq_right (by decide : ¬ 33 ≤ 30)]
  unfold wideNK; rw [ite_eq_right (by decide : 33 ≠ 32), ite_eq_left rfl]; rfl

private theorem realArithNK_body_row34 (a : Online.Input) (t : IOP.Witness M) (actOf : ActiveFnNK)
    (d : Observer.Expansion) (rawP : V2.ZK3.Campaign.Seeded.Online.Prefix) (k : ℕ) :
    let pts := pointsNK e₀ (challenges rawP)
    let v := jointVecNK e₀ d (actOf (X d) (copyCh e₀ rawP))
    let vRest := (unrestrictedNK pts).mulVecLin
      (batchRest (pts3of5 pts) v + batchBase (mixers e₀ rawP) (V2.NKWallet.Mask.RealArithNK.freeMapNK (X d) + t))
    (realArithNK e₀ a t actOf).body d rawP 34 k =
      Wire.limb k (Wire.foldedMessage vRest (k / 10)) := by
  unfold realArithNK pointsNK; dsimp only
  rw [ite_eq_right (by decide : ¬ 34 ≤ 30)]
  unfold wideNK
  rw [ite_eq_right (by decide : 34 ≠ 32), ite_eq_right (by decide : 34 ≠ 33), ite_eq_left rfl]; rfl

private theorem realArithNK_folded (a : Online.Input) (t : IOP.Witness M) (actOf : ActiveFnNK)
    (d : Observer.Expansion) (rawP : V2.ZK3.Campaign.Seeded.Online.Prefix) (c : Fin 10) (j : Fin 256) :
    let pts := pointsNK e₀ (challenges rawP)
    let v := jointVecNK e₀ d (actOf (X d) (copyCh e₀ rawP))
    (realArithNK e₀ a t actOf).folded d rawP c j =
      Wire.limb c.val (reduced (pts3of5 pts)
        (batchRest (pts3of5 pts) v + batchBase (mixers e₀ rawP) (V2.NKWallet.Mask.RealArithNK.freeMapNK (X d) + t)) j) := by
  unfold realArithNK pointsNK; rfl

private theorem limb_eq_getElem_nk (q : Quintic) (k : Fin 5) :
    ProverRefine2.limb q k.val = q.val[k.val]'(by rw [q.property]; exact k.isLt) := by
  unfold ProverRefine2.limb
  rw [List.getElem?_eq_getElem (by rw [q.property]; exact k.isLt), Option.getD_some]

private theorem decicBasis_absG_nk (d : Decic) :
    decicBasis (absG d) = (absF d.lo, absF d.hi) := by
  have hsymm : ∀ {hp : Sound.quadratic F ≠ 0} (hdim : (AdjoinRoot.powerBasis hp).dim = 2) (f : Fin 2 → F),
      (AdjoinRoot.powerBasis hp).basis.equivFun.toEquiv.symm
        (((finCongr hdim).arrowCongr (Equiv.refl F)).symm f) =
      algebraMap F G (f 0) + algebraMap F G (f 1) * AdjoinRoot.root (Sound.quadratic F) := by
    intro hp hdim f
    let b := AdjoinRoot.powerBasis hp
    let e := finCongr hdim
    change b.basis.equivFun.symm (fun i => f (e i)) = _
    rw [Module.Basis.equivFun_symm_apply, ← Equiv.sum_comp e.symm]
    simp only [Equiv.apply_symm_apply, Fin.sum_univ_two, PowerBasis.basis_eq_pow, Algebra.smul_def]
    have h0 : (e.symm 0).val = 0 := rfl
    have h1 : (e.symm 1).val = 1 := rfl
    rw [h0, h1, pow_zero, pow_one, mul_one]; rfl
  apply decicBasis.symm.injective
  rw [Equiv.symm_apply_apply]
  unfold decicBasis Payload.basis
  simp only [Equiv.symm_trans_apply, Equiv.coe_fn_symm_mk]
  rw [hsymm]
  simp only [↓reduceIte, show (1 : Fin 2) ≠ 0 by decide]
  unfold absG; ring

private theorem flatten_ofFn_blocks_nk {α : Type} (m n : ℕ) (f : ℕ → List α)
    (_hf : ∀ k, k < m * n → True) :
    (List.ofFn fun i : Fin m => (List.ofFn fun j : Fin n => f (n * i.val + j.val)).flatten).flatten =
      (List.ofFn fun k : Fin (m * n) => f k.val).flatten := by
  induction m generalizing f with
  | zero => simp
  | succ m ih =>
    rw [List.ofFn_succ, List.flatten_cons]
    have hsplit : (List.ofFn fun k : Fin ((m + 1) * n) => f k.val) =
        (List.ofFn fun j : Fin n => f j.val) ++
        (List.ofFn fun k : Fin (m * n) => f (n + k.val)) := by
      apply List.ext_getElem (by simp; ring)
      intro idx h1 h2
      by_cases hlt : idx < n
      · rw [List.getElem_append_left (by simp; exact hlt), List.getElem_ofFn, List.getElem_ofFn]
      · rw [List.getElem_append_right (by simp; omega), List.getElem_ofFn, List.getElem_ofFn]
        simp only [List.length_ofFn]
        exact congrArg f (by omega)
    rw [hsplit, List.flatten_append]
    congr 1
    · congr 1; apply congrArg List.ofFn; funext j; simp
    · have htail := ih (fun k => f (n + k)) (fun _ _ => trivial)
      refine Eq.trans ?_ htail
      congr 1; apply congrArg List.ofFn; funext i; congr 1; apply congrArg List.ofFn; funext j
      exact congrArg f (by simp only [Fin.val_succ]; ring)

attribute [local irreducible] realArithNK logOfNK jointVecNK jointMatrixNK
  V2.ZK5.Concrete.full Wire.answerAt V2.NKWallet.Mask.RealArithNK.freeMapNK
  V2.ZK5.Concrete.column V2.ZK3.Concrete.column blocksNK
  Trial.pointsOf pointsNK Wire.points nextNK permSeed fullMerkleLayer

/-! ### 1. OOD evaluation and Row 30 (`ood_bytes`, `gp[0..29]`, `t1`) -/

private theorem circleBasisF_eq_concrete_weights_nk
    (pts : V2.ZK5.Concrete.Points) (zsf : Fin 3 → F × F)
    (hzsf : ∀ q : Fin 3, zsf q = ((1 - pts.t q ^ 2) / (1 + pts.t q ^ 2), 2 * pts.t q / (1 + pts.t q ^ 2)))
    (q : Fin 3) (j : ℕ) (hj : j < 1024) :
    circleBasisF (zsf q).1 (zsf q).2 j = V2.ZK5.Concrete.weights pts (4 + q.val) j := by
  have hraw := rawWeightFNK_eq_W_NK pts zsf hzsf (5 + q.val) j (by omega) hj
  have hlhs : rawWeightFNK pts.x zsf (5 + q.val) j = circleBasisF (zsf q).1 (zsf q).2 j := by
    unfold rawWeightFNK rawWeightF
    have h0 : 5 + q.val ≠ 0 := by omega
    have h1 : 5 + q.val ≠ 1 := by omega
    have h2 : 5 + q.val ≠ 2 := by omega
    have h3 : 5 + q.val ≠ 3 := by omega
    have h4 : 5 + q.val ≠ 4 := by omega
    have h57 : 5 ≤ 5 + q.val ∧ 5 + q.val ≤ 7 := by omega
    rw [ite_eq_right h0, ite_eq_right h0, ite_eq_right h1, ite_eq_right h2, ite_eq_right h3,
        ite_eq_right h4, dite_eq_left h57]
    have hqeq : (⟨5 + q.val - 5, by omega⟩ : Fin 3) = q := Fin.ext (by dsimp; omega)
    rw [hqeq]
  have hrhs : W_NK pts (5 + q.val) j = V2.ZK5.Concrete.weights pts (4 + q.val) j := by
    unfold W_NK
    rw [ite_eq_right (by omega : 5 + q.val ≠ 0), ite_eq_left (by omega : 5 + q.val < 8),
        show 5 + q.val - 1 = 4 + q.val by omega]
  rw [← hlhs, hraw, hrhs]

theorem ood_eval_eq_answerAt_nk
    (pts : V2.ZK5.Concrete.Points) (w : IOP.Witness M) (v : V F 3072)
    (base_coeffs : Array (Array M31 1024#usize) 27#usize)
    (h1_coeffs h2_coeffs d_coeffs : Array Quintic 1024#usize)
    (hbase : ∀ (c : Fin 27) (j : Fin 1024),
      absM31 ((base_coeffs.val[c.val]'(by rw [base_coeffs.property]; exact c.isLt)).val[j.val]'(by
        rw [(base_coeffs.val[c.val]'(by rw [base_coeffs.property]; exact c.isLt)).property]; exact j.isLt)) =
        coeffs w c j)
    (hh1 : ∀ j : Fin 1024, v (atCol 0 j) = absF (h1_coeffs.val[j.val]'(by rw [h1_coeffs.property]; exact j.isLt)))
    (hh2 : ∀ j : Fin 1024, v (atCol 1 j) = absF (h2_coeffs.val[j.val]'(by rw [h2_coeffs.property]; exact j.isLt)))
    (hd : ∀ j : Fin 1024, v (atCol 2 j) = absF (d_coeffs.val[j.val]'(by rw [d_coeffs.property]; exact j.isLt)))
    (zsf : Fin 3 → F × F)
    (hzsf : ∀ q : Fin 3, zsf q = ((1 - pts.t q ^ 2) / (1 + pts.t q ^ 2), 2 * pts.t q / (1 + pts.t q ^ 2)))
    (q : Fin 3) (l : Fin 30) :
    let coeffF : Fin 30 → Fin 1024 → F := fun c j =>
      if h27 : c.val < 27 then
        algebraMap M F (absM31 ((base_coeffs.val[c.val]'(by rw [base_coeffs.property]; exact h27)).val[j.val]'(by
          rw [(base_coeffs.val[c.val]'(by rw [base_coeffs.property]; exact h27)).property]; exact j.isLt)))
      else if c.val = 27 then absF (h1_coeffs.val[j.val]'(by rw [h1_coeffs.property]; exact j.isLt))
      else if c.val = 28 then absF (h2_coeffs.val[j.val]'(by rw [h2_coeffs.property]; exact j.isLt))
      else absF (d_coeffs.val[j.val]'(by rw [d_coeffs.property]; exact j.isLt))
    (∑ j : Fin 1024, coeffF l j * circleBasisF (zsf q).1 (zsf q).2 j.val) =
      Wire.answerAt (V2.ZK5.Concrete.full pts w) ((jointMatrixNK pts).mulVecLin v) (4 + q.val) l := by
  intro coeffF
  rw [answerAt_eq_weights_sum_nk pts w v (4 + q.val) (by omega) l]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [circleBasisF_eq_concrete_weights_nk pts zsf hzsf q j.val j.isLt, mul_comm]
  congr 1
  dsimp only [coeffF]
  by_cases h27 : l.val < 27
  · rw [dite_eq_left h27, dite_eq_left h27, hbase ⟨l.val, h27⟩ j]
  · rw [dite_eq_right h27, dite_eq_right h27]
    have hcases : l.val = 27 ∨ l.val = 28 ∨ l.val = 29 := by omega
    rcases hcases with h | h | h
    · rw [ite_eq_left h, show (⟨l.val - 27, by omega⟩ : Fin 3) = 0 from Fin.ext (by dsimp; omega), hh1 j]
    · rw [ite_eq_right (by omega), ite_eq_left h,
          show (⟨l.val - 27, by omega⟩ : Fin 3) = 1 from Fin.ext (by dsimp; omega), hh2 j]
    · rw [ite_eq_right (by omega), ite_eq_right (by omega),
          show (⟨l.val - 27, by omega⟩ : Fin 3) = 2 from Fin.ext (by dsimp; omega), hd j]

theorem ood_bytes_eq_body30_nk
    (_H : MultiRho3.Hash) (a : Online.Input) (t : IOP.Witness M) (actOf : ActiveFnNK)
    (W : Coins) (L : Online.Log) (i : Fin 8)
    (ev0 ev1 ev2 : Array Quintic 30#usize)
    (hev0_c : ∀ l : Fin 30, CanonF (ev0.val[l.val]'(by rw [ev0.property]; exact l.isLt)))
    (hev1_c : ∀ l : Fin 30, CanonF (ev1.val[l.val]'(by rw [ev1.property]; exact l.isLt)))
    (hev2_c : ∀ l : Fin 30, CanonF (ev2.val[l.val]'(by rw [ev2.property]; exact l.isLt)))
    (hev_v :
      let rawP := replies L i
      let pts := pointsNK e₀ (challenges rawP)
      let d := W.expansion i
      let v := jointVecNK e₀ d (actOf (X d) (copyCh e₀ rawP))
      let b := V2.ZK5.Concrete.full pts (V2.NKWallet.Mask.RealArithNK.freeMapNK (X d) + t)
      let y1 := (jointMatrixNK pts).mulVecLin v
      (∀ l : Fin 30, absF (ev0.val[l.val]'(by rw [ev0.property]; exact l.isLt)) = Wire.answerAt b y1 4 l) ∧
      (∀ l : Fin 30, absF (ev1.val[l.val]'(by rw [ev1.property]; exact l.isLt)) = Wire.answerAt b y1 5 l) ∧
      (∀ l : Fin 30, absF (ev2.val[l.val]'(by rw [ev2.property]; exact l.isLt)) = Wire.answerAt b y1 6 l)) :
    (ev0.val.map quinticBytes).flatten ++ (ev1.val.map quinticBytes).flatten ++
        (ev2.val.map quinticBytes).flatten =
      Online.body ⟨a.bytes, realArithNK e₀ a t actOf⟩ W L i 30 1800 := by
  let rawP := replies L i
  let pts := pointsNK e₀ (challenges rawP)
  let d := W.expansion i
  let v := jointVecNK e₀ d (actOf (X d) (copyCh e₀ rawP))
  let b := V2.ZK5.Concrete.full pts (V2.NKWallet.Mask.RealArithNK.freeMapNK (X d) + t)
  let y1 := (jointMatrixNK pts).mulVecLin v
  have hsingle : ∀ (ev : Array Quintic 30#usize) (q : Fin 3),
      (∀ l : Fin 30, CanonF (ev.val[l.val]'(by rw [ev.property]; exact l.isLt))) →
      (∀ l : Fin 30, absF (ev.val[l.val]'(by rw [ev.property]; exact l.isLt)) = Wire.answerAt b y1 (4 + q.val) l) →
      (ev.val.map quinticBytes).flatten =
        (List.ofFn fun k : Fin 150 =>
          le32 (V2.ZK5.Concrete.Fibre.Base.proj (Fin.ofNat 5 k.val)
            (Wire.answerAt b y1 (4 + q.val) (Fin.ofNat 30 (k.val / 5)))).val).flatten := by
    intro ev q hc hv
    have hm : ev.val.map quinticBytes =
        List.ofFn fun l : Fin 30 =>
          (List.ofFn fun j : Fin 5 =>
            le32 (V2.ZK5.Concrete.Fibre.Base.proj (Fin.ofNat 5 (5 * l.val + j.val))
              (Wire.answerAt b y1 (4 + q.val) (Fin.ofNat 30 ((5 * l.val + j.val) / 5)))).val).flatten := by
      apply List.ext_getElem (by simp [ev.property])
      intro l h1 h2
      have hl : l < 30 := by simpa [ev.property] using h1
      rw [List.getElem_map, List.getElem_ofFn, quinticBytes_eq_baseProj _ (hc ⟨l, hl⟩), hv ⟨l, hl⟩]
      congr 1; apply congrArg List.ofFn; funext j
      have hf5 : Fin.ofNat 5 (5 * l + j.val) = j := Fin.ext (by simp [Nat.mod_eq_of_lt j.isLt])
      have hf30 : Fin.ofNat 30 ((5 * l + j.val) / 5) = ⟨l, hl⟩ :=
        Fin.ext (by simp [show (5 * l + j.val) / 5 = l by omega, Nat.mod_eq_of_lt hl])
      rw [hf5, hf30, proj3_eq_proj5]
    rw [hm]
    exact flatten_ofFn_blocks_nk 30 5
      (fun k => le32 (V2.ZK5.Concrete.Fibre.Base.proj (Fin.ofNat 5 k)
        (Wire.answerAt b y1 (4 + q.val) (Fin.ofNat 30 (k / 5)))).val)
      (fun _ _ => trivial)
  rw [hsingle ev0 0 hev0_c hev_v.1, hsingle ev1 1 hev1_c hev_v.2.1, hsingle ev2 2 hev2_c hev_v.2.2]
  unfold Online.body Online.words
  rw [ite_eq_right (by decide : 30 ≠ 4), ite_eq_right (by decide : 30 ≠ 31),
      ite_eq_right (by decide : 30 ≠ 33)]
  rw [← List.flatten_append, ← List.flatten_append]
  apply congrArg List.flatten
  apply List.ext_getElem (by simp only [List.length_append, List.length_ofFn])
  intro k h1 h2
  have hk450 : k < 450 := by simpa only [List.length_ofFn] using h2
  rw [List.getElem_ofFn]
  have hbody := realArithNK_body_row30 a t actOf d rawP k
  change _ = le32 ((realArithNK e₀ a t actOf).body d rawP 30 k).val
  rw [hbody]
  by_cases h150 : k < 150
  · rw [List.getElem_append_left (by simp only [List.length_append, List.length_ofFn]; omega),
        List.getElem_append_left (by simp only [List.length_ofFn]; exact h150),
        List.getElem_ofFn]
    simp only [Fin.val_zero, show (k / 5) / 30 = 0 by omega, Nat.add_zero]; rfl
  · by_cases h300 : k < 300
    · rw [List.getElem_append_left (by simp only [List.length_append, List.length_ofFn]; omega),
          List.getElem_append_right (by simp only [List.length_ofFn]; omega),
          List.getElem_ofFn]
      simp only [List.length_ofFn, Fin.val_one,
        show Fin.ofNat 5 (k - 150) = Fin.ofNat 5 k from Fin.ext (by change (k - 150) % 5 = k % 5; omega),
        show Fin.ofNat 30 ((k - 150) / 5) = Fin.ofNat 30 (k / 5) from Fin.ext (by change ((k - 150) / 5) % 30 = (k / 5) % 30; omega),
        show (k / 5) / 30 = 1 by omega]; rfl
    · rw [List.getElem_append_right (by simp only [List.length_append, List.length_ofFn]; omega),
          List.getElem_ofFn]
      simp only [List.length_append, List.length_ofFn, Fin.val_two,
        show Fin.ofNat 5 (k - (150 + 150)) = Fin.ofNat 5 k from Fin.ext (by change (k - 300) % 5 = k % 5; omega),
        show Fin.ofNat 30 ((k - (150 + 150)) / 5) = Fin.ofNat 30 (k / 5) from Fin.ext (by change ((k - 300) / 5) % 30 = (k / 5) % 30; omega),
        show (k / 5) / 30 = 2 by omega]; rfl

private theorem reseed_eq_p3_domain_nk :
    transcriptP3Domain ++ [2] = Exchange.reseed := by
  unfold transcriptP3Domain Exchange.reseed; rfl

private theorem absorb_slot_eq_log_nk
    (H : MultiRho3.Hash) (a : Online.Input) (t : IOP.Witness M) (actOf : ActiveFnNK)
    (hv : ValidPaymentRowsNK a.statement t actOf) (W : Coins) (i : Fin 8)
    (L : Online.Log) (hL : L = logOfNK e₀ (pin8Oracle H) ⟨a.bytes, realArithNK e₀ a t actOf⟩ W)
    (hlive : live12 e₀ W L i)
    (hcirc : circles e₀ (challenges (replies L i)).1.1 ≠ none)
    (slot : Fin 245) (hslot_lt : slot.val < 221) (hslot_ne0 : slot.val ≠ 0)
    (row : U8) (n : ℕ) (hn_ne : 38 + n ≠ 2143) (parent_idx : Fin 245)
    (hop : operation (Online.stops e₀ (replies L i)) slot.val = .absorb row.val)
    (hpar : parentAt (Online.stops e₀ (replies L i)) slot.val = parent_idx.val)
    (hshape : Exchange.shape row.val = some ([], n))
    (payload : Slice U8) (hlen : payload.val.length = n)
    (hbody : ProverRefine2.bytes payload.val = Online.body ⟨a.bytes, realArithNK e₀ a t actOf⟩ W L i row.val n) :
    let rawP := replies L i
    (V2.Coupling.block ∘ H) (transcriptAbsorbKey (V2.Coupling.block (rawP parent_idx)) row payload) =
      V2.Coupling.block (rawP slot) ∧
    ProverRefine2.bytes payload.val = Wire.frame L i slot.val 38 := by
  intro rawP
  subst hL
  have hneed := neededNK_lt_221 W _ i hlive hcirc slot.val hslot_lt
  have hkey_eq : transcriptAbsorbKey (V2.Coupling.block (rawP parent_idx)) row payload =
      octets (rawP parent_idx) ++ [0, (160 + row.val).toUInt8] ++ [] ++ le32 n ++
        Online.body ⟨a.bytes, realArithNK e₀ a t actOf⟩ W
          (logOfNK e₀ (pin8Oracle H) ⟨a.bytes, realArithNK e₀ a t actOf⟩ W) i row.val n := by
    unfold transcriptAbsorbKey transcriptFrame
    rw [V2.Coupling.roundtrip, hlen, hbody]
    simp only [List.append_nil, List.append_assoc]
  have hnext : nextNK e₀ ⟨a.bytes, realArithNK e₀ a t actOf⟩ W
      (logOfNK e₀ (pin8Oracle H) ⟨a.bytes, realArithNK e₀ a t actOf⟩ W) (.inr (i, slot)) =
      some (transcriptAbsorbKey (V2.Coupling.block (rawP parent_idx)) row payload) := by
    unfold nextNK; dsimp only
    rw [ite_eq_left hneed]
    unfold Online.transcript; dsimp only
    rw [dite_eq_right hslot_ne0]
    have hp_fin : (⟨parentAt (Online.stops e₀ rawP) slot.val,
        (Forest.Derivation.Extended.Schedule.backwards _ _ hslot_ne0).trans slot.isLt⟩ : Fin 245) = parent_idx :=
      Fin.ext hpar
    change (match operation (Online.stops e₀ rawP) slot.val with | _ => _) = _
    rw [hop, hp_fin]
    dsimp only
    rw [hshape, Option.map_some, hkey_eq]
  have hrep := replies_logOfNK_eq H a t actOf hv W i slot _ hnext
  have hoct : (octets (rawP parent_idx)).length = 32 := by unfold octets; exact List.length_ofFn
  have hle4 : (le32 n).length = 4 := rfl
  have hpay_len : (ProverRefine2.bytes payload.val).length = n := by
    unfold ProverRefine2.bytes; rw [List.length_map, hlen]
  have hkey_len : (transcriptAbsorbKey (V2.Coupling.block (rawP parent_idx)) row payload).length ≠ 2143 := by
    rw [hkey_eq, ← hbody]
    simp only [List.length_append, List.length_cons, List.length_nil, hoct, hle4, hpay_len]
    omega
  have hrep1 : replies (logOfNK e₀ (pin8Oracle H) ⟨a.bytes, realArithNK e₀ a t actOf⟩ W) i slot =
      H (transcriptAbsorbKey (V2.Coupling.block (rawP parent_idx)) row payload) := by
    have h1 := hrep.1
    rw [pin8Oracle, swapHeader8_of_len_ne hkey_len] at h1
    exact h1
  refine ⟨by simp only [Function.comp_apply, ← hrep1]; rfl, ?_⟩
  unfold Wire.frame
  have hfin : Fin.ofNat 245 slot.val = slot := Fin.ext (Nat.mod_eq_of_lt slot.isLt)
  rw [hfin, hrep.2, hkey_eq]
  have hpref_len : (octets (rawP parent_idx) ++ [0, (160 + row.val).toUInt8] ++ le32 n).length = 38 := by
    simp only [List.length_append, List.length_cons, List.length_nil, hoct, hle4]
  simp only [List.append_nil]
  rw [List.append_assoc, List.append_assoc]
  rw [← List.append_assoc (octets (rawP parent_idx)) [0, (160 + row.val).toUInt8],
      ← List.append_assoc (octets (rawP parent_idx) ++ [0, (160 + row.val).toUInt8]) (le32 n),
      List.drop_append_of_le_length (by omega), List.drop_eq_nil_of_le (by omega), List.nil_append, hbody]

private theorem read_slot_eq_log_nk
    (H : MultiRho3.Hash) (a : Online.Input) (t : IOP.Witness M) (actOf : ActiveFnNK)
    (hv : ValidPaymentRowsNK a.statement t actOf) (W : Coins) (i : Fin 8)
    (L : Online.Log) (hL : L = logOfNK e₀ (pin8Oracle H) ⟨a.bytes, realArithNK e₀ a t actOf⟩ W)
    (hlive : live12 e₀ W L i)
    (hcirc : circles e₀ (challenges (replies L i)).1.1 ≠ none)
    (slot : Fin 245) (hslot_lt : slot.val < 221) (hslot_ne0 : slot.val ≠ 0)
    (tail : Bytes) (ht_ne : 32 + tail.length ≠ 2143) (parent_idx : Fin 245)
    (hop : operation (Online.stops e₀ (replies L i)) slot.val = .readAt tail)
    (hpar : parentAt (Online.stops e₀ (replies L i)) slot.val = parent_idx.val) :
    let rawP := replies L i
    (V2.Coupling.block ∘ H) (octets (value (V2.Coupling.block (rawP parent_idx))) ++ tail) =
      V2.Coupling.block (rawP slot) := by
  intro rawP
  subst hL
  have hneed := neededNK_lt_221 W _ i hlive hcirc slot.val hslot_lt
  have hnext : nextNK e₀ ⟨a.bytes, realArithNK e₀ a t actOf⟩ W
      (logOfNK e₀ (pin8Oracle H) ⟨a.bytes, realArithNK e₀ a t actOf⟩ W) (.inr (i, slot)) =
      some (octets (rawP parent_idx) ++ tail) := by
    unfold nextNK; dsimp only
    rw [ite_eq_left hneed]
    unfold Online.transcript; dsimp only
    rw [dite_eq_right hslot_ne0]
    have hp_fin : (⟨parentAt (Online.stops e₀ rawP) slot.val,
        (Forest.Derivation.Extended.Schedule.backwards _ _ hslot_ne0).trans slot.isLt⟩ : Fin 245) = parent_idx :=
      Fin.ext hpar
    change (match operation (Online.stops e₀ rawP) slot.val with | _ => _) = _
    rw [hop, hp_fin]
  have hrep := (replies_logOfNK_eq H a t actOf hv W i slot _ hnext).1
  have hlen_ne : (octets (rawP parent_idx) ++ tail).length ≠ 2143 := by
    rw [List.length_append, show (octets (rawP parent_idx)).length = 32 by unfold octets; exact List.length_ofFn]
    exact ht_ne
  rw [pin8Oracle, swapHeader8_of_len_ne hlen_ne] at hrep
  simp only [Function.comp_apply, V2.Coupling.roundtrip, ← hrep]; rfl

private theorem pairAt_eq_unpack_nk (z : Trial.Pool) (j : Fin 10) :
    Trial.pairAt e₀ (Trial.remaining z) j =
      Concrete.unpack (Honest.value e₀ ⟨2 * j.val + 1, by omega⟩ z.2,
                       Honest.value e₀ ⟨2 * j.val + 2, by omega⟩ z.2) := by
  unfold Trial.pairAt Trial.component Trial.remaining Honest.value Honest.other Concrete.unpack Concrete.pair
  simp only [LinearMap.add_apply, LinearMap.smulRight_apply, LinearMap.fst_apply,
    LinearMap.snd_apply, Algebra.smul_def, mul_one, mul_comm (AdjoinRoot.root _)]
  rfl

private theorem points_g_eq_unpack_nk (z : Trial.Pool) (k : Fin 3) :
    (Wire.points e₀ z).g k =
      Concrete.unpack (Honest.value e₀ ⟨15 + 2 * k.val, by omega⟩ z.2,
                       Honest.value e₀ ⟨15 + (2 * k.val + 1), by omega⟩ z.2) := by
  have hg : (Wire.points e₀ z).g k = Trial.pairAt e₀ (Trial.remaining z) ⟨7 + k.val, by omega⟩ := by
    unfold Wire.points Trial.pointsOf; rfl
  rw [hg, pairAt_eq_unpack_nk]
  exact congrArg Concrete.unpack (Prod.ext
    (congrArg (fun idx => Honest.value e₀ idx z.2) (Fin.ext (by dsimp; omega)))
    (congrArg (fun idx => Honest.value e₀ idx z.2) (Fin.ext (by dsimp; omega))))

private theorem points_kappa_eq_value_nk (z : Trial.Pool) :
    (Wire.points e₀ z).kappa = Honest.value e₀ ⟨10, by decide⟩ z.2 := by
  have hk : (Wire.points e₀ z).kappa = Trial.component e₀ (Trial.remaining z) 10 := by
    unfold Wire.points Trial.pointsOf; rfl
  rw [hk]; unfold Trial.component Trial.remaining Honest.value Honest.other
  apply congrArg (RO.reduce e₀); apply congrArg z.2; decide

private theorem points_alpha_eq_unpack_nk (z : Trial.Pool) :
    (Wire.points e₀ z).alpha =
      Concrete.unpack (Honest.value e₀ ⟨11, by decide⟩ z.2, Honest.value e₀ ⟨12, by decide⟩ z.2) := by
  have ha : (Wire.points e₀ z).alpha = Trial.pairAt e₀ (Trial.remaining z) 5 := by
    unfold Wire.points Trial.pointsOf; rfl
  rw [ha, pairAt_eq_unpack_nk]; rfl

private theorem points_beta_eq_unpack_nk (z : Trial.Pool) :
    (Wire.points e₀ z).beta =
      Concrete.unpack (Honest.value e₀ ⟨13, by decide⟩ z.2, Honest.value e₀ ⟨14, by decide⟩ z.2) := by
  have hb : (Wire.points e₀ z).beta = Trial.pairAt e₀ (Trial.remaining z) 6 := by
    unfold Wire.points Trial.pointsOf; rfl
  rw [hb, pairAt_eq_unpack_nk]; rfl

theorem row30_eq_log_nk
    (H : MultiRho3.Hash) (a : Online.Input) (t : IOP.Witness M) (actOf : ActiveFnNK)
    (hv : ValidPaymentRowsNK a.statement t actOf) (W : Coins) (i : Fin 8)
    (L : Online.Log) (hL : L = logOfNK e₀ (pin8Oracle H) ⟨a.bytes, realArithNK e₀ a t actOf⟩ W)
    (hlive : live12 e₀ W L i)
    (hcirc : circles e₀ (challenges (replies L i)).1.1 ≠ none)
    (ob3 : Slice U8) (hob3_len : ob3.val.length = 1800)
    (hob3_body : ProverRefine2.bytes ob3.val = Online.body ⟨a.bytes, realArithNK e₀ a t actOf⟩ W L i 30 1800)
    (gp : Array Decic 30#usize) :
    let rawP := replies L i
    let z := challenges rawP
    let pts := Wire.points e₀ z
    let st0 := (V2.Coupling.block ∘ H) (transcriptP3Domain ++ [2] ++ octets (value (V2.Coupling.block (rawP 131))))
    let d30 := (V2.Coupling.block ∘ H) (transcriptAbsorbKey st0 30#u8 ob3)
    st0 = V2.Coupling.block (rawP 132) ∧
    d30 = V2.Coupling.block (rawP 133) ∧
    ProverRefine2.bytes ob3.val = Wire.frame L i 133 38 ∧
    (V2.Coupling.block ∘ H) (octets (value d30) ++ [2]) = V2.Coupling.block (rawP 192) ∧
    (AffineBatchInv (V2.Coupling.block ∘ H) d30 gp 30 →
      (∀ k : Fin 27, absG (gp.val[k.val]'(by rw [gp.property]; change k.val < 30; omega)) = mixers e₀ rawP k) ∧
      (∀ k : Fin 3, absG (gp.val[27 + k.val]'(by rw [gp.property]; change 27 + k.val < 30; omega)) = pts.g k) ∧
      absF (gp.val[27]'(by rw [gp.property]; decide)).lo = Honest.value e₀ 15 z.2 ∧
      absF (gp.val[27]'(by rw [gp.property]; decide)).hi = Honest.value e₀ 16 z.2 ∧
      absF (gp.val[28]'(by rw [gp.property]; decide)).lo = Honest.value e₀ 17 z.2 ∧
      absF (gp.val[28]'(by rw [gp.property]; decide)).hi = Honest.value e₀ 18 z.2) := by
  intro rawP z pts st0 d30
  have hst0 : st0 = V2.Coupling.block (rawP 132) := by
    subst hL
    have hneed := neededNK_lt_221 W _ i hlive hcirc 132 (by decide)
    have hnext : nextNK e₀ ⟨a.bytes, realArithNK e₀ a t actOf⟩ W
        (logOfNK e₀ (pin8Oracle H) ⟨a.bytes, realArithNK e₀ a t actOf⟩ W) (.inr (i, ⟨132, by decide⟩)) =
        some (Exchange.reseed ++ octets (rawP 131)) := by
      unfold nextNK; dsimp only
      rw [ite_eq_left hneed]
      unfold Online.transcript; dsimp only
      rw [dite_eq_right (by decide : (132 : ℕ) ≠ 0)]
      have hop : operation (Online.stops e₀ rawP) 132 = .reseedAt := by unfold operation; simp
      have hpar : parentAt (Online.stops e₀ rawP) 132 = 131 := by unfold parentAt beginAt; simp
      change (match operation (Online.stops e₀ rawP) 132 with | _ => _) = _
      rw [hop]
      have hp_fin : (⟨parentAt (Online.stops e₀ rawP) 132,
          (Forest.Derivation.Extended.Schedule.backwards _ _ (by decide)).trans (by decide)⟩ : Fin 245) = 131 :=
        Fin.ext hpar
      rw [hp_fin]
    have hrep := (replies_logOfNK_eq H a t actOf hv W i ⟨132, by decide⟩ _ hnext).1
    have hlen_ne : (Exchange.reseed ++ octets (rawP 131)).length ≠ 2143 := by
      rw [List.length_append, show (octets (rawP 131)).length = 32 by unfold octets; exact List.length_ofFn]
      decide
    rw [pin8Oracle, swapHeader8_of_len_ne hlen_ne] at hrep
    simp only [st0, Function.comp_apply, reseed_eq_p3_domain_nk, V2.Coupling.roundtrip, ← hrep]; rfl
  have h30 := absorb_slot_eq_log_nk H a t actOf hv W i L hL hlive hcirc
    ⟨133, by decide⟩ (by decide) (by decide) 30#u8 1800 (by decide) 132
    (by unfold operation; simp) (by unfold parentAt beginAt; simp) (by unfold Exchange.shape; simp)
    ob3 hob3_len hob3_body
  have hd30 : d30 = V2.Coupling.block (rawP 133) := by
    rw [show d30 = (V2.Coupling.block ∘ H) (transcriptAbsorbKey st0 30#u8 ob3) from rfl, hst0]
    exact h30.1
  have h192 : (V2.Coupling.block ∘ H) (octets (value d30) ++ [2]) = V2.Coupling.block (rawP 192) := by
    rw [hd30]
    exact read_slot_eq_log_nk H a t actOf hv W i L hL hlive hcirc
      ⟨192, by decide⟩ (by decide) (by decide) [2] (by decide) 133
      (by unfold operation; simp) (by unfold parentAt beginAt; simp)
  refine ⟨hst0, hd30, h30.2, h192, ?_⟩
  intro hgp_inv
  have hpair : ∀ (m : ℕ) (hm : 1 ≤ m ∧ m < 30),
      affineWeight (V2.Coupling.block ∘ H) d30 m =
        Concrete.unpack (scalar e₀ rawP (132 + 2 * m), scalar e₀ rawP (133 + 2 * m)) := by
    intro m hm
    have hlo : (V2.Coupling.block ∘ H) (affineKey d30 m 0) = V2.Coupling.block (rawP ⟨132 + 2 * m, by omega⟩) := by
      rw [affineKey, hd30]
      refine read_slot_eq_log_nk H a t actOf hv W i L hL hlive hcirc
        ⟨132 + 2 * m, by omega⟩ (by dsimp; omega) (by dsimp; omega) [1, m.toUInt8, 0] (by simp) 133 ?_ ?_
      · dsimp only; unfold operation
        have h134 : ¬ 132 + 2 * m < 131 := by omega
        have h192' : 132 + 2 * m < 192 := by omega
        rw [ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega), dite_eq_right h134,
            ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_left h192']
        have hd1 : (132 + 2 * m - 134) / 2 + 1 = m := by omega
        have hm1 : (132 + 2 * m - 134) % 2 = 0 := by omega
        rw [hd1, hm1]; rfl
      · dsimp only; unfold parentAt beginAt
        rw [ite_eq_left (by omega), ite_eq_right (by omega), ite_eq_right (by omega),
            ite_eq_right (by omega), ite_eq_right (by omega)]
        rfl
    have hhi : (V2.Coupling.block ∘ H) (affineKey d30 m 1) = V2.Coupling.block (rawP ⟨133 + 2 * m, by omega⟩) := by
      rw [affineKey, hd30]
      refine read_slot_eq_log_nk H a t actOf hv W i L hL hlive hcirc
        ⟨133 + 2 * m, by omega⟩ (by dsimp; omega) (by dsimp; omega) [1, m.toUInt8, 1] (by simp) 133 ?_ ?_
      · dsimp only; unfold operation
        have h134 : ¬ 133 + 2 * m < 131 := by omega
        have h192' : 133 + 2 * m < 192 := by omega
        rw [ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega), dite_eq_right h134,
            ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_left h192']
        have hd1 : (133 + 2 * m - 134) / 2 + 1 = m := by omega
        have hm1 : (133 + 2 * m - 134) % 2 = 1 := by omega
        rw [hd1, hm1]; rfl
      · dsimp only; unfold parentAt beginAt
        rw [ite_eq_left (by omega), ite_eq_right (by omega), ite_eq_right (by omega),
            ite_eq_right (by omega), ite_eq_right (by omega)]
        rfl
    rw [affineWeight, ite_eq_right (by omega : m ≠ 0), pairedCoin, hlo, hhi,
        V2.Coupling.roundtrip, V2.Coupling.roundtrip, reduce_sampleBasis_eq_e0, reduce_sampleBasis_eq_e0]
    have hsc0 : RO.reduce e₀ (rawP ⟨132 + 2 * m, by omega⟩) = scalar e₀ rawP (132 + 2 * m) := by
      unfold scalar; congr 1; apply congrArg rawP; apply Fin.ext; exact (Nat.mod_eq_of_lt (by omega)).symm
    have hsc1 : RO.reduce e₀ (rawP ⟨133 + 2 * m, by omega⟩) = scalar e₀ rawP (133 + 2 * m) := by
      unfold scalar; congr 1; apply congrArg rawP; apply Fin.ext; exact (Nat.mod_eq_of_lt (by omega)).symm
    rw [hsc0, hsc1]
    unfold Concrete.unpack Concrete.pair
    simp only [LinearMap.add_apply, LinearMap.smulRight_apply, LinearMap.fst_apply,
      LinearMap.snd_apply, Algebra.smul_def, mul_one, mul_comm (AdjoinRoot.root _)]
  have hgp_at : ∀ (m : ℕ) (hm : m < 30),
      absG (gp.val[m]'(by rw [gp.property]; exact hm)) = affineWeight (V2.Coupling.block ∘ H) d30 m := by
    intro m hm
    obtain ⟨w, hw_eq, _, hw_a⟩ := hgp_inv m hm
    rw [List.getElem?_eq_getElem (by rw [gp.property]; exact hm)] at hw_eq
    have hw' : w = gp.val[m]'(by rw [gp.property]; exact hm) := Option.some.inj hw_eq.symm
    rw [← hw', hw_a]
  have hmix : ∀ k : Fin 27, absG (gp.val[k.val]'(by rw [gp.property]; change k.val < 30; omega)) = mixers e₀ rawP k := by
    intro k
    rw [hgp_at k.val (by omega)]
    unfold mixers
    by_cases hk0 : k.val = 0
    · rw [ite_eq_left hk0, affineWeight, ite_eq_left hk0]
    · rw [ite_eq_right hk0]; exact hpair k.val (by omega)
  have hval_ord : ∀ (j : Fin 6),
      scalar e₀ rawP (186 + j.val) = Honest.value e₀ ⟨15 + j.val, by omega⟩ z.2 := by
    intro j
    unfold scalar Honest.value z challenges
    apply congrArg (RO.reduce e₀); apply congrArg rawP; apply Fin.ext
    unfold Forest.Derivation.Extended.Schedule.number Forest.Derivation.Extended.Schedule.ordinary
    dsimp only
    rw [ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega),
        ite_eq_right (by omega), ite_eq_left (by omega)]
    change (186 + j.val) % 245 = 186 + (15 + j.val - 15)
    rw [Nat.mod_eq_of_lt (by omega)]; omega
  have hptg : ∀ k : Fin 3,
      absG (gp.val[27 + k.val]'(by rw [gp.property]; change 27 + k.val < 30; omega)) = pts.g k := by
    intro k
    rw [hgp_at (27 + k.val) (by omega), hpair (27 + k.val) (by omega)]
    have h0 : 132 + 2 * (27 + k.val) = 186 + 2 * k.val := by omega
    have h1 : 133 + 2 * (27 + k.val) = 186 + (2 * k.val + 1) := by omega
    rw [h0, h1, hval_ord ⟨2 * k.val, by omega⟩, hval_ord ⟨2 * k.val + 1, by omega⟩,
        ← points_g_eq_unpack_nk z k]
  have hpair_lo_hi : ∀ (k : Fin 3),
      absF (gp.val[27 + k.val]'(by rw [gp.property]; change 27 + k.val < 30; omega)).lo =
        Honest.value e₀ ⟨15 + 2 * k.val, by omega⟩ z.2 ∧
      absF (gp.val[27 + k.val]'(by rw [gp.property]; change 27 + k.val < 30; omega)).hi =
        Honest.value e₀ ⟨15 + (2 * k.val + 1), by omega⟩ z.2 := by
    intro k
    have hdb := decicBasis_absG_nk (gp.val[27 + k.val]'(by rw [gp.property]; change 27 + k.val < 30; omega))
    have hge := hptg k
    rw [hge] at hdb
    have hunp : ∀ a b : F, decicBasis (Concrete.unpack (a, b)) = (a, b) := fun a b => by
      have hsymm : ∀ {hp : Sound.quadratic F ≠ 0} (hdim : (AdjoinRoot.powerBasis hp).dim = 2) (f : Fin 2 → F),
          (AdjoinRoot.powerBasis hp).basis.equivFun.toEquiv.symm
            (((finCongr hdim).arrowCongr (Equiv.refl F)).symm f) =
          algebraMap F G (f 0) + algebraMap F G (f 1) * AdjoinRoot.root (Sound.quadratic F) := by
        intro hp hdim f
        let pb := AdjoinRoot.powerBasis hp
        let ef := finCongr hdim
        change pb.basis.equivFun.symm (fun j => f (ef j)) = _
        rw [Module.Basis.equivFun_symm_apply, ← Equiv.sum_comp ef.symm]
        simp only [Equiv.apply_symm_apply, Fin.sum_univ_two, PowerBasis.basis_eq_pow, Algebra.smul_def]
        have h0 : (ef.symm 0).val = 0 := rfl
        have h1 : (ef.symm 1).val = 1 := rfl
        rw [h0, h1, pow_zero, pow_one, mul_one]; rfl
      apply decicBasis.symm.injective
      rw [Equiv.symm_apply_apply]
      unfold decicBasis Payload.basis Concrete.unpack Concrete.pair
      simp only [Equiv.symm_trans_apply, Equiv.coe_fn_symm_mk]
      rw [hsymm]
      simp only [↓reduceIte, show (1 : Fin 2) ≠ 0 by decide,
        LinearMap.add_apply, LinearMap.smulRight_apply, LinearMap.fst_apply,
        LinearMap.snd_apply, Algebra.smul_def, mul_one]
    rw [show pts.g k = _ from points_g_eq_unpack_nk z k, hunp] at hdb
    exact ⟨(Prod.mk.inj hdb).1.symm, (Prod.mk.inj hdb).2.symm⟩
  exact ⟨hmix, hptg, (hpair_lo_hi 0).1, (hpair_lo_hi 0).2, (hpair_lo_hi 1).1, (hpair_lo_hi 1).2⟩

/-! ### 2. Rows 31, 32, 33, 34 and Folded Tree (`root 2`, `missing 2`) -/

theorem row31_eq_log_nk
    (H : MultiRho3.Hash) (a : Online.Input) (t : IOP.Witness M) (actOf : ActiveFnNK)
    (hv : ValidPaymentRowsNK a.statement t actOf) (W : Coins) (i : Fin 8)
    (L : Online.Log) (hL : L = logOfNK e₀ (pin8Oracle H) ⟨a.bytes, realArithNK e₀ a t actOf⟩ W)
    (hlive : live12 e₀ W L i)
    (hcirc : circles e₀ (challenges (replies L i)).1.1 ≠ none)
    (inact_b : Slice U8) (hinact_len : inact_b.val.length = 40)
    (hinact_zero : ProverRefine2.bytes inact_b.val = List.replicate 40 0) :
    let rawP := replies L i
    let pts := Wire.points e₀ (challenges rawP)
    let d31 := (V2.Coupling.block ∘ H) (transcriptAbsorbKey (V2.Coupling.block (rawP 192)) 31#u8 inact_b)
    d31 = V2.Coupling.block (rawP 193) ∧
    ProverRefine2.bytes inact_b.val = Wire.frame L i 193 38 ∧
    RO.reduce sampleBasis (value ((V2.Coupling.block ∘ H) (octets (value d31) ++ [1]))) = pts.kappa ∧
    (V2.Coupling.block ∘ H) (octets (value d31) ++ [2]) = V2.Coupling.block (rawP 195) := by
  intro rawP pts d31
  have hbody31 : Online.body ⟨a.bytes, realArithNK e₀ a t actOf⟩ W L i 31 40 = List.replicate 40 0 := by
    unfold Online.body; simp
  have h31 := absorb_slot_eq_log_nk H a t actOf hv W i L hL hlive hcirc
    ⟨193, by decide⟩ (by decide) (by decide) 31#u8 40 (by decide) 192
    (by unfold operation tripleAt; simp) (by unfold parentAt middleAt; simp) (by unfold Exchange.shape; simp)
    inact_b hinact_len (hinact_zero.trans hbody31.symm)
  have hd31 : d31 = V2.Coupling.block (rawP 193) := h31.1
  have h194 : (V2.Coupling.block ∘ H) (octets (value d31) ++ [1]) = V2.Coupling.block (rawP 194) := by
    rw [hd31]
    exact read_slot_eq_log_nk H a t actOf hv W i L hL hlive hcirc
      ⟨194, by decide⟩ (by decide) (by decide) [1] (by decide) 193
      (by unfold operation tripleAt; simp) (by unfold parentAt middleAt; simp)
  have h195 : (V2.Coupling.block ∘ H) (octets (value d31) ++ [2]) = V2.Coupling.block (rawP 195) := by
    rw [hd31]
    exact read_slot_eq_log_nk H a t actOf hv W i L hL hlive hcirc
      ⟨195, by decide⟩ (by decide) (by decide) [2] (by decide) 193
      (by unfold operation tripleAt; simp) (by unfold parentAt middleAt; simp)
  refine ⟨hd31, h31.2, ?_, h195⟩
  rw [h194, V2.Coupling.roundtrip, reduce_sampleBasis_eq_e0,
      show pts.kappa = _ from points_kappa_eq_value_nk (challenges rawP)]
  unfold Honest.value challenges
  apply congrArg (RO.reduce e₀); apply congrArg rawP; apply Fin.ext
  unfold Forest.Derivation.Extended.Schedule.number Forest.Derivation.Extended.Schedule.ordinary
  simp

private theorem fold_scalar_g_eq_log_nk
    (H : MultiRho3.Hash) (a : Online.Input) (t : IOP.Witness M) (actOf : ActiveFnNK)
    (hv : ValidPaymentRowsNK a.statement t actOf) (W : Coins) (i : Fin 8)
    (L : Online.Log) (hL : L = logOfNK e₀ (pin8Oracle H) ⟨a.bytes, realArithNK e₀ a t actOf⟩ W)
    (hlive : live12 e₀ W L i)
    (hcirc : circles e₀ (challenges (replies L i)).1.1 ≠ none)
    (base : ℕ) (hbase : base = 196 ∨ base = 200) :
    let rawP := replies L i
    let d := V2.Coupling.block (rawP ⟨base, by omega⟩)
    pairedCoin ((V2.Coupling.block ∘ H) (octets (value d) ++ [1, 0]))
               ((V2.Coupling.block ∘ H) (octets (value d) ++ [1, 1])) =
      Concrete.unpack
        (RO.reduce e₀ (rawP ⟨base + 1, by omega⟩), RO.reduce e₀ (rawP ⟨base + 2, by omega⟩)) ∧
    (V2.Coupling.block ∘ H) (octets (value d) ++ [2]) = V2.Coupling.block (rawP ⟨base + 3, by omega⟩) := by
  intro rawP d
  have h1 : (V2.Coupling.block ∘ H) (octets (value d) ++ [1, 0]) = V2.Coupling.block (rawP ⟨base + 1, by omega⟩) := by
    refine read_slot_eq_log_nk H a t actOf hv W i L hL hlive hcirc
      ⟨base + 1, by omega⟩ (by dsimp; omega) (by dsimp; omega) [1, 0] (by decide) ⟨base, by omega⟩ ?_ ?_
    · rcases hbase with rfl | rfl <;> (dsimp only; unfold operation foldAt; simp)
    · rcases hbase with rfl | rfl <;> (dsimp only; unfold parentAt middleAt; simp)
  have h2 : (V2.Coupling.block ∘ H) (octets (value d) ++ [1, 1]) = V2.Coupling.block (rawP ⟨base + 2, by omega⟩) := by
    refine read_slot_eq_log_nk H a t actOf hv W i L hL hlive hcirc
      ⟨base + 2, by omega⟩ (by dsimp; omega) (by dsimp; omega) [1, 1] (by decide) ⟨base, by omega⟩ ?_ ?_
    · rcases hbase with rfl | rfl <;> (dsimp only; unfold operation foldAt; simp)
    · rcases hbase with rfl | rfl <;> (dsimp only; unfold parentAt middleAt; simp)
  have h3 : (V2.Coupling.block ∘ H) (octets (value d) ++ [2]) = V2.Coupling.block (rawP ⟨base + 3, by omega⟩) := by
    refine read_slot_eq_log_nk H a t actOf hv W i L hL hlive hcirc
      ⟨base + 3, by omega⟩ (by dsimp; omega) (by dsimp; omega) [2] (by decide) ⟨base, by omega⟩ ?_ ?_
    · rcases hbase with rfl | rfl <;> (dsimp only; unfold operation foldAt; simp)
    · rcases hbase with rfl | rfl <;> (dsimp only; unfold parentAt middleAt; simp)
  refine ⟨?_, h3⟩
  rw [pairedCoin, h1, h2, V2.Coupling.roundtrip, V2.Coupling.roundtrip,
      reduce_sampleBasis_eq_e0, reduce_sampleBasis_eq_e0]
  unfold Concrete.unpack Concrete.pair
  simp only [LinearMap.add_apply, LinearMap.smulRight_apply, LinearMap.fst_apply,
    LinearMap.snd_apply, Algebra.smul_def, mul_one, mul_comm (AdjoinRoot.root _)]

theorem row32_eq_log_nk
    (H : MultiRho3.Hash) (a : Online.Input) (t : IOP.Witness M) (actOf : ActiveFnNK)
    (hv : ValidPaymentRowsNK a.statement t actOf) (W : Coins) (i : Fin 8)
    (L : Online.Log) (hL : L = logOfNK e₀ (pin8Oracle H) ⟨a.bytes, realArithNK e₀ a t actOf⟩ W)
    (hlive : live12 e₀ W L i)
    (hcirc : circles e₀ (challenges (replies L i)).1.1 ≠ none)
    (c0_6 : Array Decic 6#usize)
    (hc0_c : ∀ k : Fin 6, CanonG (c0_6.val[k.val]'(by rw [c0_6.property]; exact k.isLt)))
    (hc0_v :
      let rawP := replies L i
      let pts := pointsNK e₀ (challenges rawP)
      let d := W.expansion i
      let v := jointVecNK e₀ d (actOf (X d) (copyCh e₀ rawP))
      let vRest := (unrestrictedNK pts).mulVecLin
        (batchRest (pts3of5 pts) v + batchBase (mixers e₀ rawP) (V2.NKWallet.Mask.RealArithNK.freeMapNK (X d) + t))
      ∀ k : Fin 6, absG (c0_6.val[k.val]'(by rw [c0_6.property]; exact k.isLt)) =
        V2.ZK5.Concrete.Dependence.read (V2.ZK5.Concrete.Dependence.C (Wire.degree k.val)) vRest)
    (c0_b : Slice U8) (hc0_len : c0_b.val.length = 240)
    (hc0_bytes : ProverRefine2.bytes c0_b.val = (c0_6.val.map decicBytes).flatten) :
    let rawP := replies L i
    let pts := Wire.points e₀ (challenges rawP)
    let d32 := (V2.Coupling.block ∘ H) (transcriptAbsorbKey (V2.Coupling.block (rawP 195)) 32#u8 c0_b)
    d32 = V2.Coupling.block (rawP 196) ∧
    ProverRefine2.bytes c0_b.val = Wire.frame L i 196 38 ∧
    pairedCoin ((V2.Coupling.block ∘ H) (octets (value d32) ++ [1, 0]))
               ((V2.Coupling.block ∘ H) (octets (value d32) ++ [1, 1])) = pts.alpha ∧
    (V2.Coupling.block ∘ H) (octets (value d32) ++ [2]) = V2.Coupling.block (rawP 199) := by
  intro rawP pts d32
  have hbody32 : ProverRefine2.bytes c0_b.val = Online.body ⟨a.bytes, realArithNK e₀ a t actOf⟩ W L i 32 240 := by
    rw [hc0_bytes]
    let d := W.expansion i
    let pts5 := pointsNK e₀ (challenges rawP)
    let v := jointVecNK e₀ d (actOf (X d) (copyCh e₀ rawP))
    let vRest := (unrestrictedNK pts5).mulVecLin
      (batchRest (pts3of5 pts5) v + batchBase (mixers e₀ rawP) (V2.NKWallet.Mask.RealArithNK.freeMapNK (X d) + t))
    rw [decicList_eq_limb_words 6 c0_6.val (by rw [c0_6.property]; rfl) hc0_c
        (fun k => V2.ZK5.Concrete.Dependence.read (V2.ZK5.Concrete.Dependence.C (Wire.degree k)) vRest) hc0_v]
    unfold Online.body Online.words
    rw [ite_eq_right (by decide : 32 ≠ 4), ite_eq_right (by decide : 32 ≠ 31),
        ite_eq_right (by decide : 32 ≠ 33)]
    apply congrArg List.flatten; apply congrArg List.ofFn; funext k
    change _ = le32 ((realArithNK e₀ a t actOf).body d rawP 32 k.val).val
    rw [realArithNK_body_row32]
  have h32 := absorb_slot_eq_log_nk H a t actOf hv W i L hL hlive hcirc
    ⟨196, by decide⟩ (by decide) (by decide) 32#u8 240 (by decide) 195
    (by unfold operation foldAt; simp) (by unfold parentAt middleAt; simp) (by unfold Exchange.shape; simp)
    c0_b hc0_len hbody32
  have hd32 : d32 = V2.Coupling.block (rawP 196) := h32.1
  have hfg := fold_scalar_g_eq_log_nk H a t actOf hv W i L hL hlive hcirc 196 (.inl rfl)
  refine ⟨hd32, h32.2, ?_, ?_⟩
  · rw [hd32]
    change pairedCoin ((V2.Coupling.block ∘ H) (octets (value (V2.Coupling.block (replies L i ⟨196, by decide⟩))) ++ [1, 0]))
                      ((V2.Coupling.block ∘ H) (octets (value (V2.Coupling.block (replies L i ⟨196, by decide⟩))) ++ [1, 1])) = pts.alpha
    rw [hfg.1, show pts.alpha = _ from points_alpha_eq_unpack_nk (challenges rawP)]
    unfold Honest.value challenges
    apply congrArg Concrete.unpack
    refine Prod.ext (congrArg (RO.reduce e₀) (congrArg rawP (Fin.ext ?_)))
                    (congrArg (RO.reduce e₀) (congrArg rawP (Fin.ext ?_))) <;>
      (unfold Forest.Derivation.Extended.Schedule.number Forest.Derivation.Extended.Schedule.ordinary; simp)
  · rw [hd32]; exact hfg.2

theorem folded_tree_and_row33_eq_log_nk
    (H : MultiRho3.Hash) (a : Online.Input) (t : IOP.Witness M) (actOf : ActiveFnNK)
    (hv : ValidPaymentRowsNK a.statement t actOf) (s : Digest) (i : Fin 8)
    (W : Coins) (hW : W = permSeed layoutNK e₀ a.bytes (H (List.ofFn a.bytes.bytes)) H s)
    (L : Online.Log) (hL : L = logOfNK e₀ (pin8Oracle H) ⟨a.bytes, realArithNK e₀ a t actOf⟩ W)
    (hlive : live12 e₀ W L i)
    (hcirc : circles e₀ (challenges (replies L i)).1.1 ≠ none)
    (q1 : Slice Decic) (hq1_len : q1.val.length = 256)
    (hq1_v :
      let rawP := replies L i
      let pts := pointsNK e₀ (challenges rawP)
      let d := W.expansion i
      let v := jointVecNK e₀ d (actOf (X d) (copyCh e₀ rawP))
      ∀ j : Fin 256, absG (q1.val[j.val]'(by rw [hq1_len]; exact j.isLt)) =
        reduced (pts3of5 pts) (batchRest (pts3of5 pts) v + batchBase (mixers e₀ rawP) (V2.NKWallet.Mask.RealArithNK.freeMapNK (X d) + t)) j)
    (c1_6 : Array Decic 6#usize)
    (hc1_c : ∀ k : Fin 6, CanonG (c1_6.val[k.val]'(by rw [c1_6.property]; exact k.isLt)))
    (hc1_v :
      let rawP := replies L i
      let pts := pointsNK e₀ (challenges rawP)
      let d := W.expansion i
      let v := jointVecNK e₀ d (actOf (X d) (copyCh e₀ rawP))
      let vRest := (unrestrictedNK pts).mulVecLin
        (batchRest (pts3of5 pts) v + batchBase (mixers e₀ rawP) (V2.NKWallet.Mask.RealArithNK.freeMapNK (X d) + t))
      ∀ k : Fin 6, absG (c1_6.val[k.val]'(by rw [c1_6.property]; exact k.isLt)) =
        V2.ZK5.Concrete.Dependence.read (V2.ZK5.Concrete.Dependence.E (Wire.degree k.val)) vRest)
    (payload33 : Slice U8) (hp33_len : payload33.val.length = 272)
    (hp33_bytes :
      let folded_root := fullMerkleLayer (V2.Coupling.block ∘ H)
        (foldedLeafDigest (V2.Coupling.block ∘ H) (rowBlk H a.bytes s i 9) (foldedCol10 q1 hq1_len)) 21 0
      ProverRefine2.bytes payload33.val = octets (value folded_root) ++ (c1_6.val.map decicBytes).flatten) :
    let rawP := replies L i
    let pts := Wire.points e₀ (challenges rawP)
    let leaves := foldedLeafDigest (V2.Coupling.block ∘ H) (rowBlk H a.bytes s i 9) (foldedCol10 q1 hq1_len)
    let folded_root := fullMerkleLayer (V2.Coupling.block ∘ H) leaves 21 0
    let d33 := (V2.Coupling.block ∘ H) (transcriptAbsorbKey (V2.Coupling.block (rawP 199)) 33#u8 payload33)
    (∀ u : Forest.Leaf, leaves u.val =
      V2.Coupling.block (H (treeKey ⟨a.bytes, realArithNK e₀ a t actOf⟩ W L (i, 2) (Forest.Derivation.Extended.vertex (.inl u))))) ∧
    folded_root = V2.Coupling.block (root L i 2) ∧
    (∀ (n : ℕ), n < 21 → ∀ (j : ℕ), j < 2 ^ (21 - n) →
      value (fullMerkleLayer (V2.Coupling.block ∘ H) leaves n j) = Wire.layer L i 2 n j) ∧
    d33 = V2.Coupling.block (rawP 200) ∧
    ProverRefine2.bytes payload33.val = Wire.frame L i 200 38 ∧
    pairedCoin ((V2.Coupling.block ∘ H) (octets (value d33) ++ [1, 0]))
               ((V2.Coupling.block ∘ H) (octets (value d33) ++ [1, 1])) = pts.beta ∧
    (V2.Coupling.block ∘ H) (octets (value d33) ++ [2]) = V2.Coupling.block (rawP 203) := by
  intro rawP pts leaves folded_root d33
  have hcol10 : foldedCol10 q1 hq1_len = (realArithNK e₀ a t actOf).folded (W.expansion i) rawP := by
    funext c j
    rw [realArithNK_folded]
    unfold foldedCol10
    dsimp only
    rw [← hq1_v j, wireLimb_absG]
    by_cases hc5 : c.val < 5
    · rw [dite_eq_left hc5, ite_eq_left (by omega : c.val / 5 % 2 = 0),
          show c.val % 5 = c.val from Nat.mod_eq_of_lt hc5,
          limb_eq_getElem_nk _ ⟨c.val, hc5⟩]
    · rw [dite_eq_right hc5, ite_eq_right (by omega : c.val / 5 % 2 ≠ 0),
          show c.val % 5 = c.val - 5 by omega,
          limb_eq_getElem_nk _ ⟨c.val - 5, by omega⟩]
  have hleaf : ∀ u : Forest.Leaf,
      leaves u.val = V2.Coupling.block (H (treeKey ⟨a.bytes, realArithNK e₀ a t actOf⟩ W L (i, 2)
        (Forest.Derivation.Extended.vertex (.inl u)))) := by
    intro u
    subst hW hL
    unfold leaves foldedLeafDigest
    rw [dite_eq_left u.isLt]
    have hld := V2.NKWallet.Join.ArithLogNK.leafDigest_eq_treeKey H a.bytes s i 2 u
      ⟨a.bytes, realArithNK e₀ a t actOf⟩
      (logOfNK e₀ (pin8Oracle H) ⟨a.bytes, realArithNK e₀ a t actOf⟩ _) layoutNK e₀
      (foldedLeafBytes (foldedCol10 q1 hq1_len) u.val u.isLt) (by
        unfold foldedLeafBytes; rw [hcol10]
        apply congrArg List.ofFn; funext k
        simp only [Online.leafBytes, show (2 : Fin 3) ≠ 0 by decide, show (2 : Fin 3) ≠ 1 by decide, ite_false]
        rfl)
    have h9 : (⟨7 + (2 : Fin 3).val, by decide⟩ : Fin 10) = 9 := rfl
    have ht2 : V2.NKWallet.Join.ArithLogNK.treeTag 2 = 114#u8 := rfl
    dsimp only at hld
    rw [h9, ht2] at hld
    exact hld
  have hneed200 : neededNK e₀ W L i 200 := by
    subst hL; exact neededNK_lt_221 W _ i hlive hcirc 200 (by decide)
  have hroot : folded_root = V2.Coupling.block (root L i 2) := by
    subst hL
    exact V2.NKWallet.Join.ArithLogNK.merkle_root_eq_log H a t actOf hv W i 2 leaves
      (by simpa only [ite_true] using hneed200) hleaf
  have hlayer : ∀ (n : ℕ) (hn : n < 21) (j : ℕ) (hj : j < 2 ^ (21 - n)),
      value (fullMerkleLayer (V2.Coupling.block ∘ H) leaves n j) = Wire.layer L i 2 n j := by
    intro n hn j hj
    subst hL
    exact V2.NKWallet.Join.ArithLogNK.merkle_sibling_layer_eq_log H a t actOf hv W i 2 leaves
      (by simpa only [ite_true] using hneed200) hleaf n hn j hj
  have hbody33 : ProverRefine2.bytes payload33.val = Online.body ⟨a.bytes, realArithNK e₀ a t actOf⟩ W L i 33 272 := by
    rw [hp33_bytes]
    change octets (value folded_root) ++ (c1_6.val.map decicBytes).flatten = _
    rw [hroot, V2.Coupling.roundtrip]
    let d := W.expansion i
    let pts5 := pointsNK e₀ (challenges rawP)
    let v := jointVecNK e₀ d (actOf (X d) (copyCh e₀ rawP))
    let vRest := (unrestrictedNK pts5).mulVecLin
      (batchRest (pts3of5 pts5) v + batchBase (mixers e₀ rawP) (V2.NKWallet.Mask.RealArithNK.freeMapNK (X d) + t))
    rw [decicList_eq_limb_words 6 c1_6.val (by rw [c1_6.property]; rfl) hc1_c
        (fun k => V2.ZK5.Concrete.Dependence.read (V2.ZK5.Concrete.Dependence.E (Wire.degree k)) vRest) hc1_v]
    unfold Online.body Online.words
    rw [ite_eq_right (by decide : 33 ≠ 4), ite_eq_right (by decide : 33 ≠ 31), ite_eq_left rfl]
    apply congrArg (octets (root L i 2) ++ ·); apply congrArg List.flatten; apply congrArg List.ofFn; funext k
    change _ = le32 ((realArithNK e₀ a t actOf).body d rawP 33 k.val).val
    rw [realArithNK_body_row33]
  have h33 := absorb_slot_eq_log_nk H a t actOf hv W i L hL hlive hcirc
    ⟨200, by decide⟩ (by decide) (by decide) 33#u8 272 (by decide) 199
    (by unfold operation foldAt; simp) (by unfold parentAt middleAt; simp) (by unfold Exchange.shape; simp)
    payload33 hp33_len hbody33
  have hd33 : d33 = V2.Coupling.block (rawP 200) := h33.1
  have hfg := fold_scalar_g_eq_log_nk H a t actOf hv W i L hL hlive hcirc 200 (.inr rfl)
  refine ⟨hleaf, hroot, hlayer, hd33, h33.2, ?_, ?_⟩
  · rw [hd33]
    change pairedCoin ((V2.Coupling.block ∘ H) (octets (value (V2.Coupling.block (replies L i ⟨200, by decide⟩))) ++ [1, 0]))
                      ((V2.Coupling.block ∘ H) (octets (value (V2.Coupling.block (replies L i ⟨200, by decide⟩))) ++ [1, 1])) = pts.beta
    rw [hfg.1, show pts.beta = _ from points_beta_eq_unpack_nk (challenges rawP)]
    unfold Honest.value challenges
    apply congrArg Concrete.unpack
    refine Prod.ext (congrArg (RO.reduce e₀) (congrArg rawP (Fin.ext ?_)))
                    (congrArg (RO.reduce e₀) (congrArg rawP (Fin.ext ?_))) <;>
      (unfold Forest.Derivation.Extended.Schedule.number Forest.Derivation.Extended.Schedule.ordinary; simp)
  · rw [hd33]; exact hfg.2

/-! ### 3. Row 34 and query scan (`scanList` ↔ `chooseSet` and `Wire.indices`) -/

private theorem scanList_append_of_len21_nk {α : Type} [DecidableEq α] :
    ∀ (m n : ℕ) (xs ys acc : List α),
      (scanList m xs acc).length = 21 →
      m ≤ xs.length →
      scanList (m + n) (xs ++ ys) acc = scanList m xs acc := by
  intro m
  induction m with
  | zero =>
    intro n xs ys acc h21 _
    simp only [scanList, Nat.zero_add] at h21 ⊢
    cases n with
    | zero => simp [scanList]
    | succ n =>
      cases hxy : xs ++ ys with
      | nil => simp [scanList]
      | cons c rest => simp only [scanList, h21, ↓reduceIte]
  | succ m ih =>
    intro n xs ys acc h21 hle
    cases xs with
    | nil => simp at hle
    | cons c rest =>
      rw [scanList] at h21
      rw [Nat.succ_add, List.cons_append, scanList, scanList]
      by_cases ha : acc.length = 21
      · simp only [ha, ↓reduceIte]
      · simp only [ha, ↓reduceIte] at h21 ⊢
        by_cases hc : c ∈ acc
        · simp only [hc, ↓reduceIte] at h21 ⊢
          exact ih n rest ys acc h21 (by simpa using hle)
        · simp only [hc, ↓reduceIte] at h21 ⊢
          exact ih n rest ys (acc ++ [c]) h21 (by simpa using hle)

private theorem scanList_length_eq_collect_nk {α : Type} [DecidableEq α] :
    ∀ (n : ℕ) (x : Fin n → α) (acc : List α),
      acc.Nodup → acc.length ≤ 21 →
      (scanList n (List.ofFn x) acc).length = (V2.Sound.RO.collect n x acc.toFinset).card ∧
      (scanList n (List.ofFn x) acc).toFinset = V2.Sound.RO.collect n x acc.toFinset ∧
      (scanList n (List.ofFn x) acc).Nodup := by
  intro n
  induction n with
  | zero =>
    intro x acc hnd _
    simp [scanList, V2.Sound.RO.collect, List.toFinset_card_of_nodup hnd, hnd]
  | succ n ih =>
    intro x acc hnd hle
    rw [List.ofFn_succ, scanList, V2.Sound.RO.collect]
    by_cases h21 : acc.length = 21
    · have hc21 : acc.toFinset.card = 21 := by rw [List.toFinset_card_of_nodup hnd, h21]
      simp only [h21, hc21, ↓reduceIte]
      exact ⟨trivial, trivial, hnd⟩
    · have hc21 : acc.toFinset.card ≠ 21 := by rw [List.toFinset_card_of_nodup hnd]; exact h21
      simp only [h21, hc21, ↓reduceIte]
      have htail : (List.ofFn fun i : Fin n => x i.succ) = List.ofFn (Fin.tail x) := rfl
      rw [htail]
      by_cases hmem : x 0 ∈ acc
      · simp only [hmem, ↓reduceIte]
        have hins : @insert α (Finset α) (@Finset.instInsert α (fun a b => Classical.propDecidable (a = b))) (x 0) acc.toFinset = acc.toFinset :=
          @Finset.insert_eq_of_mem α (fun a b => Classical.propDecidable (a = b)) _ _ (List.mem_toFinset.mpr hmem)
        rw [hins]
        exact ih (Fin.tail x) acc hnd hle
      · simp only [hmem, ↓reduceIte]
        have hnd' : (acc ++ [x 0]).Nodup := by
          rw [List.nodup_append]; exact ⟨hnd, List.nodup_singleton _, fun a ha b hb => by
            simp only [List.mem_singleton] at hb; subst hb; intro he; exact hmem (he ▸ ha)⟩
        have hle' : (acc ++ [x 0]).length ≤ 21 := by simp; omega
        have hfin : (acc ++ [x 0]).toFinset = @insert α (Finset α) (@Finset.instInsert α (fun a b => Classical.propDecidable (a = b))) (x 0) acc.toFinset := by
          ext a; simp [or_comm]
        rw [← hfin]
        exact ih (Fin.tail x) (acc ++ [x 0]) hnd' hle'

private theorem scanList_eq_pick_rev_nk {α : Type} [DecidableEq α] [Inhabited α] :
    ∀ (n k : ℕ) (x : Fin n → α) (acc : List α),
      acc.Nodup → acc.length + k = 21 →
      (V2.Sound.RO.collect n x acc.toFinset).card = 21 →
      scanList n (List.ofFn x) acc =
        acc ++ List.ofFn (fun j : Fin k => Trial.Lines.pick n k acc.toFinset x j.rev) := by
  intro n
  induction n with
  | zero =>
    intro k x acc hnd hsum hcard
    have hc : acc.length = 21 := by
      rw [V2.Sound.RO.collect, List.toFinset_card_of_nodup hnd] at hcard; exact hcard
    have hk0 : k = 0 := by omega
    subst hk0; simp [scanList]
  | succ n ih =>
    intro k x acc hnd hsum hcard
    cases k with
    | zero =>
      have h21 : acc.length = 21 := by omega
      rw [List.ofFn_succ, scanList]; simp only [h21, ↓reduceIte]; simp
    | succ k =>
      have hne21 : acc.length ≠ 21 := by omega
      have hcne21 : acc.toFinset.card ≠ 21 := by rw [List.toFinset_card_of_nodup hnd]; exact hne21
      rw [V2.Sound.RO.collect] at hcard; simp only [hcne21, ↓reduceIte] at hcard
      rw [List.ofFn_succ, scanList, Trial.Lines.pick]; simp only [hne21, ↓reduceIte]
      have htail : (List.ofFn fun i : Fin n => x i.succ) = List.ofFn (Fin.tail x) := rfl
      rw [htail]
      by_cases hmem : x 0 ∈ acc
      · simp only [hmem, ↓reduceIte]
        have hins : @insert α (Finset α) (@Finset.instInsert α (fun a b => Classical.propDecidable (a = b))) (x 0) acc.toFinset = acc.toFinset :=
          @Finset.insert_eq_of_mem α (fun a b => Classical.propDecidable (a = b)) _ _ (List.mem_toFinset.mpr hmem)
        rw [hins] at hcard
        have hsp := Trial.Lines.space n (Fin.tail x) acc.toFinset
        have hnk : n ≠ k := by rw [List.toFinset_card_of_nodup hnd] at hsp; omega
        have hmem_f : x 0 ∈ acc.toFinset := List.mem_toFinset.mpr hmem
        simp only [show (n ≠ k ∧ x 0 ∈ acc.toFinset) ↔ True from iff_true_intro ⟨hnk, hmem_f⟩, ↓reduceIte]
        exact ih (k + 1) (Fin.tail x) acc hnd hsum hcard
      · have hnotcond : ¬ (n ≠ k ∧ x 0 ∈ acc.toFinset) := fun h => hmem (List.mem_toFinset.mp h.2)
        simp only [hmem, hnotcond, ↓reduceIte]
        have hnd' : (acc ++ [x 0]).Nodup := by
          rw [List.nodup_append]; exact ⟨hnd, List.nodup_singleton _, fun a ha b hb => by
            simp only [List.mem_singleton] at hb; subst hb; intro he; exact hmem (he ▸ ha)⟩
        have hsum' : (acc ++ [x 0]).length + k = 21 := by simp; omega
        have hfin : (acc ++ [x 0]).toFinset = @insert α (Finset α) (@Finset.instInsert α (fun a b => Classical.propDecidable (a = b))) (x 0) acc.toFinset := by
          ext a; simp [or_comm]
        rw [← hfin] at hcard
        rw [ih k (Fin.tail x) (acc ++ [x 0]) hnd' hsum' hcard, hfin, List.append_assoc]
        congr 1
        rw [List.ofFn_succ]
        simp only [Fin.rev_zero, Fin.snoc_last, List.cons_append, List.nil_append]
        congr 1
        apply congrArg List.ofFn; funext j
        have hrev : j.succ.rev = j.rev.castSucc := Fin.ext (by simp [Fin.rev])
        rw [hrev, Fin.snoc_castSucc]

private theorem collect_card_eq_min_image_nk {α : Type} [DecidableEq α] :
    ∀ (n : ℕ) (x : Fin n → α) (s : Finset α),
      s.card ≤ 21 →
      (V2.Sound.RO.collect n x s).card = min 21 (s ∪ Finset.univ.image x).card := by
  intro n
  induction n with
  | zero =>
    intro x s hs
    simp [V2.Sound.RO.collect, Nat.min_eq_right hs]
  | succ n ih =>
    intro x s hs
    rw [V2.Sound.RO.collect]
    by_cases h21 : s.card = 21
    · simp only [h21, ↓reduceIte]
      have hle : 21 ≤ (s ∪ Finset.univ.image x).card := by
        rw [← h21]; exact Finset.card_le_card Finset.subset_union_left
      exact (Nat.min_eq_left hle).symm
    · simp only [h21, ↓reduceIte]
      have hs' : ∀ (d : DecidableEq α), (@insert α (Finset α) (@Finset.instInsert α d) (x 0) s).card ≤ 21 := by
        intro d; have := @Finset.card_insert_le α d (x 0) s; omega
      rw [ih (Fin.tail x) _ (hs' _)]
      congr 2
      ext a
      simp only [Finset.mem_union, Finset.mem_insert, Finset.mem_image, Finset.mem_univ, true_and]
      constructor
      · rintro ((rfl | ha) | ⟨j, rfl⟩)
        · exact Or.inr ⟨0, rfl⟩
        · exact Or.inl ha
        · exact Or.inr ⟨j.succ, rfl⟩
      · rintro (ha | ⟨j, rfl⟩)
        · exact Or.inl (Or.inr ha)
        · refine Fin.cases (Or.inl (Or.inl rfl)) (fun k => Or.inr ⟨k, rfl⟩) j

private theorem scanList_map_inj_nk {α β : Type} [DecidableEq α] [DecidableEq β]
    (f : α → β) (hf : Function.Injective f) :
    ∀ (n : ℕ) (xs acc : List α),
      scanList n (xs.map f) (acc.map f) = (scanList n xs acc).map f := by
  intro n
  induction n with
  | zero => intro xs acc; simp [scanList]
  | succ n ih =>
    intro xs acc
    cases xs with
    | nil => simp [scanList]
    | cons c rest =>
      simp only [List.map_cons, scanList, List.length_map]
      by_cases h21 : acc.length = 21
      · rw [ite_eq_left h21, ite_eq_left h21]
      · rw [ite_eq_right h21, ite_eq_right h21]
        have hmem : f c ∈ acc.map f ↔ c ∈ acc := List.mem_map_of_injective hf
        by_cases hc : c ∈ acc
        · rw [ite_eq_left (hmem.mpr hc), ite_eq_left hc]; exact ih rest acc
        · rw [ite_eq_right (mt hmem.mp hc), ite_eq_right hc, ← List.map_singleton, ← List.map_append]
          exact ih rest (acc ++ [c])

private theorem queryOutputs_split_nk (O : Bytes → Block) :
    ∀ (m q : ℕ) (x : Block),
      queryOutputs O (m + q) x = queryOutputs O m x ++ queryOutputs O q (queryAfterBlocks O m x) := by
  intro m
  induction m with
  | zero => intro q x; simp [queryOutputs, queryAfterBlocks]
  | succ m ih =>
    intro q x
    rw [Nat.succ_add, queryOutputs, queryOutputs, queryAfterBlocks, ih, List.append_assoc]

private theorem queryOutputs_length_nk (O : Bytes → Block) :
    ∀ (m : ℕ) (x : Block), (queryOutputs O m x).length = 8 * m := by
  intro m
  induction m with
  | zero => intro x; rfl
  | succ m ih =>
    intro x
    rw [queryOutputs, List.length_append, ih]
    have h8 : (queryWords (O (octets (value x) ++ [1])) 0#usize 8).length = 8 := rfl
    omega

private theorem earliest_spec_nk {n : ℕ} (p : Fin (n + 1) → Prop) (h : (Online.earliest p).val ≠ n) :
    p (Online.earliest p) := by
  unfold Online.earliest at h ⊢
  by_cases hne : (Finset.univ.filter p).Nonempty
  · rw [dite_eq_left hne]; exact (Finset.mem_filter.mp (Finset.min'_mem _ hne)).2
  · rw [dite_eq_right hne] at h; exact absurd rfl h

theorem row34_and_scan_eq_log_nk
    (H : MultiRho3.Hash) (a : Online.Input) (t : IOP.Witness M) (actOf : ActiveFnNK)
    (hv : ValidPaymentRowsNK a.statement t actOf) (W : Coins) (i : Fin 8)
    (L : Online.Log) (hL : L = logOfNK e₀ (pin8Oracle H) ⟨a.bytes, realArithNK e₀ a t actOf⟩ W)
    (hlive : live12 e₀ W L i)
    (hcirc : circles e₀ (challenges (replies L i)).1.1 ≠ none)
    (fm : alloc.vec.Vec Decic) (hfm_len : fm.val.length = 64)
    (hfm_c : ∀ j : Fin 64, CanonG (fm.val[j.val]'(by rw [hfm_len]; exact j.isLt)))
    (hfm_v :
      let rawP := replies L i
      let pts := pointsNK e₀ (challenges rawP)
      let d := W.expansion i
      let v := jointVecNK e₀ d (actOf (X d) (copyCh e₀ rawP))
      let vRest := (unrestrictedNK pts).mulVecLin
        (batchRest (pts3of5 pts) v + batchBase (mixers e₀ rawP) (V2.NKWallet.Mask.RealArithNK.freeMapNK (X d) + t))
      ∀ j : Fin 64, absG (fm.val[j.val]'(by rw [hfm_len]; exact j.isLt)) = Wire.foldedMessage vRest j.val)
    (fm_b : Slice U8) (hfm_blen : fm_b.val.length = 2560)
    (hfm_bytes : ProverRefine2.bytes fm_b.val = (fm.val.map decicBytes).flatten) :
    let rawP := replies L i
    let z := challenges rawP
    let d_q := (V2.Coupling.block ∘ H) (transcriptAbsorbKey (V2.Coupling.block (rawP 203)) 34#u8 fm_b)
    let scanned := scanList 64 (queryOutputs (V2.Coupling.block ∘ H) 8 d_q) []
    d_q = V2.Coupling.block (rawP 204) ∧
    ProverRefine2.bytes fm_b.val = Wire.frame L i 204 38 ∧
    (scanned.length < 21 ↔ chooseSet z.1.2 = none) ∧
    (∀ q, chooseSet z.1.2 = some q →
      ∃ hlen : scanned.length = 21,
        ∀ j : Fin 21, (scanned[j.val]'(by rw [hlen]; exact j.isLt)).val = (Exchange.line (Wire.indices L i j)).val) := by
  intro rawP z d_q scanned
  have hbody34 : ProverRefine2.bytes fm_b.val = Online.body ⟨a.bytes, realArithNK e₀ a t actOf⟩ W L i 34 2560 := by
    rw [hfm_bytes]
    let d := W.expansion i
    let pts5 := pointsNK e₀ z
    let v := jointVecNK e₀ d (actOf (X d) (copyCh e₀ rawP))
    let vRest := (unrestrictedNK pts5).mulVecLin
      (batchRest (pts3of5 pts5) v + batchBase (mixers e₀ rawP) (V2.NKWallet.Mask.RealArithNK.freeMapNK (X d) + t))
    rw [decicList_eq_limb_words 64 fm.val hfm_len hfm_c (Wire.foldedMessage vRest) hfm_v]
    unfold Online.body Online.words
    rw [ite_eq_right (by decide : 34 ≠ 4), ite_eq_right (by decide : 34 ≠ 31),
        ite_eq_right (by decide : 34 ≠ 33)]
    apply congrArg List.flatten; apply congrArg List.ofFn; funext k
    change _ = le32 ((realArithNK e₀ a t actOf).body d rawP 34 k.val).val
    rw [realArithNK_body_row34]
  have h34 := absorb_slot_eq_log_nk H a t actOf hv W i L hL hlive hcirc
    ⟨204, by decide⟩ (by decide) (by decide) 34#u8 2560 (by decide) 203
    (by unfold operation; simp) (by unfold parentAt endAt; simp) (by unfold Exchange.shape; simp)
    fm_b hfm_blen hbody34
  have hd_q : d_q = V2.Coupling.block (rawP 204) := h34.1
  let s := (Online.stops e₀ rawP).scan
  let m : ℕ := 8 * (s.val + 1)
  have hm_le : m ≤ 64 := by have := s.isLt; omega
  let pref : Fin m → Line₁ := fun k => z.1.2 ⟨k.val, by omega⟩
  have hqout_pref : queryOutputs (V2.Coupling.block ∘ H) (s.val + 1) d_q = (List.ofFn pref).map lineIndex := by
    rw [hd_q]
    have hq_all := queryOutputs_eq_challenges_nk H a t actOf hv W i L hL hlive hcirc
    have hrec : ∀ (k : ℕ) (hk : k ≤ s.val + 1),
        queryOutputs (V2.Coupling.block ∘ H) k (V2.Coupling.block (rawP 204)) =
          (List.ofFn fun idx : Fin (8 * k) => z.1.2 ⟨idx.val, by have := s.isLt; omega⟩).map lineIndex := by
      intro k
      induction k with
      | zero => intro _; simp [queryOutputs]
      | succ k ih =>
        intro hk
        rw [queryOutputs_split_nk (V2.Coupling.block ∘ H) k 1 (V2.Coupling.block (rawP 204)),
            ih (by omega), queryOutputs, queryOutputs, List.append_nil]
        have hkb : k ≤ s.val := by omega
        have hk8 : k < 8 := by have := s.isLt; omega
        have hblk := (hq_all k hkb).2 hk8
        rw [hblk]
        have hli : (List.ofFn fun j : Fin 8 =>
              UScalar.ofNatCore (Exchange.line (z.1.2 (finProdFinEquiv (m := 8) (n := 8) (⟨k, hk8⟩, j)))).val
                (by have := (Exchange.line (z.1.2 (finProdFinEquiv (m := 8) (n := 8) (⟨k, hk8⟩, j)))).isLt; change _ < 2 ^ 32; omega)) =
            (List.ofFn fun j : Fin 8 => z.1.2 ⟨8 * k + j.val, by have := j.isLt; omega⟩).map lineIndex := by
          apply List.ext_getElem (by simp)
          intro j h1 h2
          have hj8 : j < 8 := by simpa using h1
          rw [List.getElem_ofFn, List.getElem_map, List.getElem_ofFn]
          apply UScalar.val_eq_imp
          have hfp : finProdFinEquiv (m := 8) (n := 8) (⟨k, hk8⟩, ⟨j, hj8⟩) = ⟨8 * k + j, by omega⟩ := by
            apply Fin.ext; simp [finProdFinEquiv]; omega
          simp only [UScalar.ofNatCore_val_eq, lineIndex]
          rw [hfp]; rfl
        rw [hli, ← List.map_append]
        congr 1
        apply List.ext_getElem (by simp only [List.length_append, List.length_ofFn]; omega)
        intro idx h1 h2
        by_cases hlt : idx < 8 * k
        · rw [List.getElem_append_left (by simp only [List.length_ofFn]; exact hlt),
              List.getElem_ofFn, List.getElem_ofFn]
        · rw [List.getElem_append_right (by simp only [List.length_ofFn]; omega),
              List.getElem_ofFn, List.getElem_ofFn]
          simp only [List.length_ofFn]
          exact congrArg z.1.2 (Fin.ext (by dsimp only; omega))
    exact hrec (s.val + 1) le_rfl
  have hscan_pref : scanList m (queryOutputs (V2.Coupling.block ∘ H) (s.val + 1) d_q) [] =
      (scanList m (List.ofFn pref) []).map lineIndex := by
    rw [hqout_pref]
    exact scanList_map_inj_nk lineIndex lineIndex.injective m (List.ofFn pref) []
  have hfull_eq_pref : ∀ (hcard : (V2.Sound.RO.collect m pref ∅).card = 21),
      scanned = (scanList 64 (List.ofFn z.1.2) []).map lineIndex := by
    intro hcard
    have hlen_m : (scanList m (List.ofFn pref) []).length = 21 := by
      have h := (scanList_length_eq_collect_nk m pref [] List.nodup_nil (by simp)).1
      simpa only [List.toFinset_nil] using h.trans hcard
    have hlen_m_u32 : (scanList m (queryOutputs (V2.Coupling.block ∘ H) (s.val + 1) d_q) []).length = 21 := by
      rw [hscan_pref, List.length_map, hlen_m]
    have h64 : 64 = m + (64 - m) := by omega
    have hq8_split : queryOutputs (V2.Coupling.block ∘ H) 8 d_q =
        queryOutputs (V2.Coupling.block ∘ H) (s.val + 1) d_q ++
        queryOutputs (V2.Coupling.block ∘ H) (7 - s.val) (queryAfterBlocks (V2.Coupling.block ∘ H) (s.val + 1) d_q) := by
      have h8 : 8 = (s.val + 1) + (7 - s.val) := by have := s.isLt; omega
      conv_lhs => rw [h8]
      exact queryOutputs_split_nk (V2.Coupling.block ∘ H) (s.val + 1) (7 - s.val) d_q
    have hsc1 : scanned = scanList m (queryOutputs (V2.Coupling.block ∘ H) (s.val + 1) d_q) [] := by
      change scanList 64 (queryOutputs (V2.Coupling.block ∘ H) 8 d_q) [] = _
      rw [h64, hq8_split]
      exact scanList_append_of_len21_nk m (64 - m) _ _ [] hlen_m_u32 (by rw [queryOutputs_length_nk])
    have hsc2 : scanList 64 (List.ofFn z.1.2) [] = scanList m (List.ofFn pref) [] := by
      have hsplit : List.ofFn z.1.2 = List.ofFn pref ++ List.ofFn (fun k : Fin (64 - m) => z.1.2 ⟨m + k.val, by omega⟩) := by
        apply List.ext_getElem (by simp only [List.length_append, List.length_ofFn]; omega)
        intro idx h1 h2
        by_cases hlt : idx < m
        · rw [List.getElem_append_left (by simp only [List.length_ofFn]; exact hlt),
              List.getElem_ofFn, List.getElem_ofFn]
        · rw [List.getElem_append_right (by simp only [List.length_ofFn]; omega),
              List.getElem_ofFn, List.getElem_ofFn]
          simp only [List.length_ofFn]
          exact congrArg z.1.2 (Fin.ext (by dsimp only; omega))
      rw [hsplit]
      conv_lhs => arg 1; rw [h64]
      exact scanList_append_of_len21_nk m (64 - m) _ _ [] hlen_m (by simp only [List.length_ofFn]; exact le_rfl)
    rw [hsc1, hscan_pref, hsc2]
  have hscan_eq_all : scanned = (scanList 64 (List.ofFn z.1.2) []).map lineIndex := by
    by_cases hs7 : s.val = 7
    · have hm64 : m = 64 := by omega
      have hs8 : s.val + 1 = 8 := by omega
      have hq64 : queryOutputs (V2.Coupling.block ∘ H) 8 d_q = (List.ofFn z.1.2).map lineIndex := by
        have hq' : queryOutputs (V2.Coupling.block ∘ H) (s.val + 1) d_q = (List.ofFn z.1.2).map lineIndex := by
          rw [hqout_pref]
          congr 1; apply List.ext_getElem (by simp only [List.length_ofFn]; exact hm64)
          intro idx h1 h2; rw [List.getElem_ofFn, List.getElem_ofFn]
        simpa only [hs8] using hq'
      change scanList 64 (queryOutputs (V2.Coupling.block ∘ H) 8 d_q) [] = _
      rw [hq64]
      exact scanList_map_inj_nk lineIndex lineIndex.injective 64 (List.ofFn z.1.2) []
    · have hge21_raw := earliest_spec_nk (n := 7) _ hs7
      have hge21 : 21 ≤ ((Finset.univ.filter (fun j : Fin 64 => j.val < 8 * s.val + 7)).image z.1.2).card := by
        convert hge21_raw
        exact rfl
      have hsub : (Finset.univ.filter (fun j : Fin 64 => j.val < 8 * s.val + 7)).image z.1.2 ⊆
          Finset.univ.image pref := by
        intro x hx
        rcases Finset.mem_image.mp hx with ⟨j, hj, rfl⟩
        have hjlt : j.val < 8 * s.val + 7 := (Finset.mem_filter.mp hj).2
        exact Finset.mem_image.mpr ⟨⟨j.val, by omega⟩, Finset.mem_univ _, rfl⟩
      have hcard_pref : 21 ≤ (Finset.univ.image pref).card := hge21.trans (Finset.card_le_card hsub)
      have hcoll : (V2.Sound.RO.collect m pref ∅).card = 21 := by
        rw [collect_card_eq_min_image_nk m pref ∅ (by simp), Finset.empty_union]
        exact Nat.min_eq_left hcard_pref
      exact hfull_eq_pref hcoll
  have hlen_coll : scanned.length = (V2.Sound.RO.collect 64 z.1.2 ∅).card := by
    rw [hscan_eq_all, List.length_map]
    simpa only [List.toFinset_nil] using (scanList_length_eq_collect_nk 64 z.1.2 [] List.nodup_nil (by simp)).1
  have hcard_le : (V2.Sound.RO.collect 64 z.1.2 ∅).card ≤ 21 := by
    rw [collect_card_eq_min_image_nk 64 z.1.2 ∅ (by simp)]; exact Nat.min_le_left _ _
  refine ⟨hd_q, h34.2, ?_, ?_⟩
  · rw [hlen_coll]
    unfold chooseSet
    by_cases h21 : (V2.Sound.RO.collect 64 z.1.2 ∅).card = 21
    · rw [dite_eq_left h21]; constructor <;> intro h <;> [omega; cases h]
    · rw [dite_eq_right h21]; constructor <;> intro _ <;> [rfl; omega]
  · intro q hq
    have h21 : (V2.Sound.RO.collect 64 z.1.2 ∅).card = 21 := by
      unfold chooseSet at hq
      by_cases h : (V2.Sound.RO.collect 64 z.1.2 ∅).card = 21
      · exact h
      · rw [dite_eq_right h] at hq; cases hq
    have hslen : scanned.length = 21 := hlen_coll.trans h21
    refine ⟨hslen, fun j => ?_⟩
    have hpick := scanList_eq_pick_rev_nk 64 21 z.1.2 [] List.nodup_nil (by simp)
      (by simpa only [List.toFinset_nil] using h21)
    rw [List.nil_append, List.toFinset_nil] at hpick
    have helem : scanned[j.val]'(by rw [hslen]; exact j.isLt) =
        lineIndex (Wire.indices L i j) := by
      simp only [hscan_eq_all, hpick, List.getElem_map, List.getElem_ofFn]
      rfl
    rw [helem]; rfl

/-! ### 4. Openings and Merkle multiproofs match `Wire.opening` and `Wire.missing` -/

private theorem tree0_leaf_eq_log_nk
    (H : MultiRho3.Hash) (a : Online.Input) (s : Digest) (i : Fin 8)
    (t : IOP.Witness M) (actOf : ActiveFnNK)
    (base_coeffs : Array (Array M31 1024#usize) 27#usize) (d_coeffs : Array Quintic 1024#usize)
    (W : Coins) (_hW : W = permSeed layoutNK e₀ a.bytes (H (List.ofFn a.bytes.bytes)) H s)
    (L : Online.Log)
    (hcols : ∀ c j, c1Col32 base_coeffs d_coeffs c j = (realArithNK e₀ a t actOf).first (W.expansion i) c j)
    (u : Forest.Leaf) :
    c1LeafBytes (c1Col32 base_coeffs d_coeffs) u.val u.isLt =
      List.ofFn (Online.leafBytes (realArithNK e₀ a t actOf) (W.expansion i) (replies L i) (i, 0) u) := by
  unfold c1LeafBytes
  have hfe : c1Col32 base_coeffs d_coeffs = (realArithNK e₀ a t actOf).first (W.expansion i) :=
    funext fun c => funext fun j => hcols c j
  rw [hfe]
  apply congrArg List.ofFn; funext k
  simp only [Online.leafBytes, ite_true]

private theorem tree1_leaf_eq_log_nk
    (H : MultiRho3.Hash) (a : Online.Input) (s : Digest) (i : Fin 8)
    (t : IOP.Witness M) (actOf : ActiveFnNK)
    (a1 a2 : Array Quintic 1024#usize)
    (W : Coins) (_hW : W = permSeed layoutNK e₀ a.bytes (H (List.ofFn a.bytes.bytes)) H s)
    (L : Online.Log)
    (hcols : ∀ c j, c2Col10 a1 a2 c j = (realArithNK e₀ a t actOf).second (W.expansion i) (replies L i) c j)
    (u : Forest.Leaf) :
    c2LeafBytes (c2Col10 a1 a2) u.val u.isLt =
      List.ofFn (Online.leafBytes (realArithNK e₀ a t actOf) (W.expansion i) (replies L i) (i, 1) u) := by
  unfold c2LeafBytes
  have hfe : c2Col10 a1 a2 = (realArithNK e₀ a t actOf).second (W.expansion i) (replies L i) :=
    funext fun c => funext fun j => hcols c j
  rw [hfe]
  apply congrArg List.ofFn; funext k
  simp only [Online.leafBytes, show (1 : Fin 3) ≠ 0 by decide, ite_false, ite_true]

private theorem dataAt_eq_leaf_salt_nk
    (H : MultiRho3.Hash) (a : Online.Input) (s : Digest) (i : Fin 8)
    (t : IOP.Witness M) (actOf : ActiveFnNK) (hv : ValidPaymentRowsNK a.statement t actOf)
    (W : Coins) (hW : W = permSeed layoutNK e₀ a.bytes (H (List.ofFn a.bytes.bytes)) H s)
    (L : Online.Log) (hL : L = logOfNK e₀ (pin8Oracle H) ⟨a.bytes, realArithNK e₀ a t actOf⟩ W)
    (tr : Fin 3) (hneed : neededNK e₀ W L i (if tr = 2 then 200 else 0))
    (j : Fin 21) :
    let u : Forest.Leaf := ⟨Online.location tr (Wire.indices L i j), by
      fin_cases tr
      · exact (Exchange.line (Wire.indices L i j)).isLt
      · exact (Exchange.line (Wire.indices L i j)).isLt
      · exact (Wire.indices L i j).1.isLt.trans (by decide)⟩
    Wire.dataAt L i j tr =
      List.ofFn (Online.leafBytes (realArithNK e₀ a t actOf) (W.expansion i) (replies L i) (i, tr) u) ++
      octets (value (saltBlock (V2.Coupling.block ∘ H) (rowBlk H a.bytes s i ⟨7 + tr.val, by omega⟩) u.val)) := by
  intro u
  haveI : NeZero (2 * V2.Sound.N - 1) := ⟨by decide⟩
  have hv_eq : Fin.ofNat (2 * V2.Sound.N - 1) (V2.Sound.N + u.val - 1) = Forest.Derivation.Extended.vertex (.inl u) := by
    apply Fin.ext
    change (2097152 + u.val - 1) % (2 * 2097152 - 1) = (2097152 - 1) + u.val
    have hu : u.val < 2097152 := u.isLt
    rw [Nat.mod_eq_of_lt (by omega)]; omega
  have hfix := logOf_fixpoint e₀ (pin8Oracle H) a t actOf hv W (.inl ((i, tr), Forest.Derivation.Extended.vertex (.inl u)))
  dsimp only at hfix
  have hkey : Wire.heap L i tr (V2.Sound.N + Online.location tr (Wire.indices L i j)) =
      treeKey ⟨a.bytes, realArithNK e₀ a t actOf⟩ W L (i, tr) (Forest.Derivation.Extended.vertex (.inl u)) := by
    subst hL
    unfold Wire.heap Wire.keyAt
    change (((logOfNK e₀ (pin8Oracle H) ⟨a.bytes, realArithNK e₀ a t actOf⟩ W
      (.inl ((i, tr), Fin.ofNat (2 * V2.Sound.N - 1) (V2.Sound.N + u.val - 1)))).map Prod.fst).getD []) = _
    rw [hv_eq, hfix, nextNK, ite_eq_left hneed]
    rfl
  rw [Wire.dataAt, hkey, treeKey, Equiv.symm_apply_apply]
  have hs := V2.NKWallet.Join.ArithLogNK.saltBlock_eq_saltWord H a.bytes s i tr u
  dsimp only at hs
  rw [hs, V2.Coupling.roundtrip, hW]
  simp only [List.cons_append, List.nil_append, List.drop_succ_cons, List.drop_zero, permSeed]

private theorem foldedOpeningBytes_eq_leafBytes_nk
    (q1f : Fin 256 → G) (col10 : Fin 10 → Online.Folded)
    (hcol : ∀ (c : Fin 10) (k : Fin 256), col10 c k = Wire.limb c.val (q1f k))
    (u : ℕ) (hu : u < V2.Sound.N) :
    (List.ofFn (fun s : Fin 4 =>
      let evalG : G := ∑ j : Fin 256, q1f j *
        algebraMap F G (algebraMap M F (V2.ZK3.Concrete.line (2 * (Trial.Domain.factored (4 * (u / 4) + s.val)).1 ^ 2 - 1) j.val 8))
      let lo : F := (decicBasis evalG).1
      let hi : F := (decicBasis evalG).2
      (List.ofFn (fun i : Fin 5 => le32 (Payload.quinticBasis lo i).val)).flatten ++
      (List.ofFn (fun i : Fin 5 => le32 (Payload.quinticBasis hi i).val)).flatten)).flatten =
    foldedLeafBytes col10 (u / 4) (by omega) := by
  have hlt_q : u / 4 < V2.Sound.N / 4 := by
    change u / 4 < 2097152 / 4; change u < 2097152 at hu; omega
  have heval_limb : ∀ (s : Fin 4) (c : Fin 10),
      Wire.limb c.val (∑ j : Fin 256, q1f j *
        algebraMap F G (algebraMap M F (V2.ZK3.Concrete.line (2 * (Trial.Domain.factored (4 * (u / 4) + s.val)).1 ^ 2 - 1) j.val 8))) =
      Online.foldedAt ⟨u / 4, by omega⟩ (col10 c) s.val := by
    intro s c
    rw [map_sum]
    unfold Online.foldedAt
    rw [ite_eq_left hlt_q]
    refine Finset.sum_congr rfl fun j _ => ?_
    have halg : q1f j * algebraMap F G (algebraMap M F (V2.ZK3.Concrete.line (2 * (Trial.Domain.factored (4 * (u / 4) + s.val)).1 ^ 2 - 1) j.val 8)) =
        (V2.ZK3.Concrete.line (2 * (Trial.Domain.factored (4 * (u / 4) + s.val)).1 ^ 2 - 1) j.val 8) • q1f j := by
      rw [Algebra.smul_def, mul_comm]; rfl
    rw [halg, map_smul, smul_eq_mul, hcol c j, mul_comm]
  have hinner : ∀ (s : Fin 4),
      let evalG : G := ∑ j : Fin 256, q1f j *
        algebraMap F G (algebraMap M F (V2.ZK3.Concrete.line (2 * (Trial.Domain.factored (4 * (u / 4) + s.val)).1 ^ 2 - 1) j.val 8))
      let lo : F := (decicBasis evalG).1
      let hi : F := (decicBasis evalG).2
      (List.ofFn (fun i : Fin 5 => le32 (Payload.quinticBasis lo i).val)).flatten ++
      (List.ofFn (fun i : Fin 5 => le32 (Payload.quinticBasis hi i).val)).flatten =
      List.ofFn fun b : Fin 40 =>
        Online.octet (Online.foldedAt ⟨u / 4, by omega⟩ (col10 (Fin.ofNat 10 (b.val / 4))) s.val) b.val := by
    intro s evalG lo hi
    have henc := encG_eq_limbs evalG
    change (List.ofFn (fun i : Fin 5 => le32 (Payload.quinticBasis lo i).val)).flatten ++
      (List.ofFn (fun i : Fin 5 => le32 (Payload.quinticBasis hi i).val)).flatten = _
    have hlhs_eq : (List.ofFn (fun i : Fin 5 => le32 (Payload.quinticBasis lo i).val)).flatten ++
        (List.ofFn (fun i : Fin 5 => le32 (Payload.quinticBasis hi i).val)).flatten =
        (List.ofFn fun c : Fin 10 => le32 (Wire.limb c.val evalG).val).flatten := henc
    rw [hlhs_eq]
    have h4 : ∀ (c : Fin 10), le32 (Wire.limb c.val evalG).val =
        List.ofFn fun r : Fin 4 => Online.octet (Online.foldedAt ⟨u / 4, by omega⟩ (col10 c) s.val) (4 * c.val + r.val) := by
      intro c
      rw [heval_limb s c]
      apply List.ext_getElem (by simp [le32])
      intro r h1 h2
      have hr4 : r < 4 := by simpa [le32] using h1
      rw [List.getElem_ofFn]
      unfold le32 Online.octet
      have hmod : (4 * c.val + r) % 4 = r := by omega
      rw [hmod]
      interval_cases r <;> simp [Nat.div_one]
    have h10 : (List.ofFn fun c : Fin 10 => le32 (Wire.limb c.val evalG).val).flatten =
        (List.ofFn fun c : Fin 10 =>
          (List.ofFn fun r : Fin 4 => [Online.octet (Online.foldedAt ⟨u / 4, by omega⟩ (col10 c) s.val) (4 * c.val + r.val)]).flatten).flatten := by
      apply congrArg List.flatten; apply congrArg List.ofFn; funext c
      rw [h4 c]
      have hfl : ∀ {α : Type} (n : ℕ) (g : Fin n → α),
          (List.ofFn fun i : Fin n => [g i]).flatten = List.ofFn g := by
        intro α n g; induction n with
        | zero => simp
        | succ n ih => simp [List.ofFn_succ, ih]
      rw [hfl]
    rw [h10]
    have hflat := flatten_ofFn_blocks_nk 10 4
      (fun b => [Online.octet (Online.foldedAt ⟨u / 4, by omega⟩ (col10 (Fin.ofNat 10 (b / 4))) s.val) b])
      (fun _ _ => trivial)
    have hmatch : (List.ofFn fun c : Fin 10 =>
        (List.ofFn fun r : Fin 4 => [Online.octet (Online.foldedAt ⟨u / 4, by omega⟩ (col10 c) s.val) (4 * c.val + r.val)]).flatten).flatten =
        (List.ofFn fun b : Fin 40 =>
          [Online.octet (Online.foldedAt ⟨u / 4, by omega⟩ (col10 (Fin.ofNat 10 (b.val / 4))) s.val) b.val]).flatten := by
      refine Eq.trans ?_ hflat
      apply congrArg List.flatten; apply congrArg List.ofFn; funext c
      apply congrArg List.flatten; apply congrArg List.ofFn; funext r
      have hfc : Fin.ofNat 10 ((4 * c.val + r.val) / 4) = c :=
        Fin.ext (by simp [show (4 * c.val + r.val) / 4 = c.val by omega])
      rw [hfc]
    rw [hmatch]
    have hfl : ∀ {α : Type} (n : ℕ) (g : Fin n → α),
        (List.ofFn fun i : Fin n => [g i]).flatten = List.ofFn g := by
      intro α n g; induction n with
      | zero => simp
      | succ n ih => simp [List.ofFn_succ, ih]
    exact hfl 40 _
  have houter : (List.ofFn (fun s : Fin 4 =>
      let evalG : G := ∑ j : Fin 256, q1f j *
        algebraMap F G (algebraMap M F (V2.ZK3.Concrete.line (2 * (Trial.Domain.factored (4 * (u / 4) + s.val)).1 ^ 2 - 1) j.val 8))
      let lo : F := (decicBasis evalG).1
      let hi : F := (decicBasis evalG).2
      (List.ofFn (fun i : Fin 5 => le32 (Payload.quinticBasis lo i).val)).flatten ++
      (List.ofFn (fun i : Fin 5 => le32 (Payload.quinticBasis hi i).val)).flatten)).flatten =
      (List.ofFn fun s : Fin 4 =>
        (List.ofFn fun b : Fin 40 =>
          [Online.octet (Online.foldedAt ⟨u / 4, by omega⟩ (col10 (Fin.ofNat 10 ((40 * s.val + b.val) / 4))) ((40 * s.val + b.val) / 40)) (40 * s.val + b.val)]).flatten).flatten := by
    apply congrArg List.flatten; apply congrArg List.ofFn; funext s
    rw [hinner s]
    have hfl : ∀ {α : Type} (n : ℕ) (g : Fin n → α),
        (List.ofFn fun i : Fin n => [g i]).flatten = List.ofFn g := by
      intro α n g; induction n with
      | zero => simp
      | succ n ih => simp [List.ofFn_succ, ih]
    rw [hfl]
    apply congrArg List.ofFn; funext b
    have hdiv40 : (40 * s.val + b.val) / 40 = s.val := by omega
    have hdiv4 : Fin.ofNat 10 ((40 * s.val + b.val) / 4) = Fin.ofNat 10 (b.val / 4) :=
      Fin.ext (by change ((40 * s.val + b.val) / 4) % 10 = (b.val / 4) % 10; omega)
    have hmod4 : (40 * s.val + b.val) % 4 = b.val % 4 := by omega
    rw [hdiv40, hdiv4]
    unfold Online.octet; rw [hmod4]
  rw [houter]
  have hflat := flatten_ofFn_blocks_nk 4 40
    (fun k => [Online.octet (Online.foldedAt ⟨u / 4, by omega⟩ (col10 (Fin.ofNat 10 (k / 4))) (k / 40)) k])
    (fun _ _ => trivial)
  rw [hflat]
  have hfl : ∀ {α : Type} (n : ℕ) (g : Fin n → α),
      (List.ofFn fun i : Fin n => [g i]).flatten = List.ofFn g := by
    intro α n g; induction n with
    | zero => simp
    | succ n ih => simp [List.ofFn_succ, ih]
  exact hfl 160 _

private theorem siblings_congr_nk (u : Exchange.Strict.Run.Locations) (hu : ∀ j, u j < 2 ^ 21)
    (a1 a2 : Exchange.Strict.Run.Layers)
    (heq : ∀ n < 21, ∀ idx < 2 ^ (21 - n), a1 n idx = a2 n idx) :
    Exchange.Strict.Run.siblings u a1 = Exchange.Strict.Run.siblings u a2 := by
  unfold Exchange.Strict.Run.siblings
  rw [List.flatMap_def, List.flatMap_def]
  apply congrArg List.flatten
  apply List.map_congr_left
  intro n hn
  have hn21 : n < 21 := List.mem_range.mp hn
  rw [List.flatMap_def, List.flatMap_def]
  apply congrArg List.flatten
  apply List.map_congr_left
  intro idx hidx
  have hmem : idx ∈ (Exchange.Strict.Run.active u n).image Exchange.Strict.Run.sibling := by
    have h1 := (Finset.mem_sort (· ≤ ·)).mp hidx
    exact (Finset.mem_sdiff.mp h1).1
  rcases Finset.mem_image.mp hmem with ⟨x, hx, rfl⟩
  unfold Exchange.Strict.Run.active at hx
  rcases Finset.mem_image.mp hx with ⟨j, _, rfl⟩
  have hpow : 2 ^ 21 = 2 ^ n * 2 ^ (21 - n) := by rw [← pow_add]; congr 1; omega
  have hx_lt : u j / 2 ^ n < 2 ^ (21 - n) := by
    have := hu j
    rw [Nat.div_lt_iff_lt_mul (Nat.two_pow_pos n)]
    rw [mul_comm, ← hpow]; exact this
  have h2_ge : 2 ≤ 2 ^ (21 - n) := by
    have h1 : 1 ≤ 21 - n := by omega
    calc 2 = 2 ^ 1 := by decide
      _ ≤ 2 ^ (21 - n) := Nat.pow_le_pow_right (by decide) h1
  have heven : 2 ∣ 2 ^ (21 - n) := by
    rw [show 21 - n = (20 - n) + 1 by omega, pow_succ]; exact dvd_mul_left 2 _
  have hsib_lt : Exchange.Strict.Run.sibling (u j / 2 ^ n) < 2 ^ (21 - n) := by
    unfold Exchange.Strict.Run.sibling
    rcases heven with ⟨k, hk⟩
    split_ifs <;> omega
  exact congrArg octets (heq n hn21 _ hsib_lt)

theorem openingBytes_and_missing_eq_wire_nk
    (H : MultiRho3.Hash) (a : Online.Input) (s : Digest) (i : Fin 8)
    (t : IOP.Witness M) (actOf : ActiveFnNK) (hv : ValidPaymentRowsNK a.statement t actOf)
    (W : Coins) (hW : W = permSeed layoutNK e₀ a.bytes (H (List.ofFn a.bytes.bytes)) H s)
    (L : Online.Log) (hL : L = logOfNK e₀ (pin8Oracle H) ⟨a.bytes, realArithNK e₀ a t actOf⟩ W)
    (hlive : live12 e₀ W L i)
    (hcirc : circles e₀ (challenges (replies L i)).1.1 ≠ none)
    (base_coeffs : Array (Array M31 1024#usize) 27#usize)
    (h1_coeffs h2_coeffs d_coeffs : Array Quintic 1024#usize)
    (q1 : Slice Decic) (hq1_len : q1.val.length = 256)
    (hc1_cols : ∀ c j, c1Col32 base_coeffs d_coeffs c j = (realArithNK e₀ a t actOf).first (W.expansion i) c j)
    (hc2_cols : ∀ c j, c2Col10 h1_coeffs h2_coeffs c j = (realArithNK e₀ a t actOf).second (W.expansion i) (replies L i) c j)
    (hq1_v :
      let rawP := replies L i
      let pts := pointsNK e₀ (challenges rawP)
      let d := W.expansion i
      let v := jointVecNK e₀ d (actOf (X d) (copyCh e₀ rawP))
      ∀ j : Fin 256, absG (q1.val[j.val]'(by rw [hq1_len]; exact j.isLt)) =
        reduced (pts3of5 pts) (batchRest (pts3of5 pts) v + batchBase (mixers e₀ rawP) (V2.NKWallet.Mask.RealArithNK.freeMapNK (X d) + t)) j) :
    let q1f : Fin 256 → G := fun k => absG (q1.val[k.val]'(by rw [hq1_len]; exact k.isLt))
    let salt1 := rowBlk H a.bytes s i 7
    let salt2 := rowBlk H a.bytes s i 8
    let salt3 := rowBlk H a.bytes s i 9
    let u_c : Exchange.Strict.Run.Locations := fun j => (Exchange.line (Wire.indices L i j)).val
    let u_f : Exchange.Strict.Run.Locations := fun j => (Wire.indices L i j).1.val
    (∀ j : Fin 21,
      openingBytes (V2.Coupling.block ∘ H) base_coeffs h1_coeffs h2_coeffs d_coeffs q1f salt1 salt2 salt3
        (Exchange.line (Wire.indices L i j)).val (Exchange.line (Wire.indices L i j)).isLt =
      Wire.opening L i j) ∧
    Exchange.Strict.Run.siblings u_c (fun n j => value (fullMerkleLayer (V2.Coupling.block ∘ H) (c1LeafDigest (V2.Coupling.block ∘ H) salt1 (c1Col32 base_coeffs d_coeffs)) n j)) = Wire.missing L i 0 ∧
    Exchange.Strict.Run.siblings u_c (fun n j => value (fullMerkleLayer (V2.Coupling.block ∘ H) (c2LeafDigest (V2.Coupling.block ∘ H) salt2 (c2Col10 h1_coeffs h2_coeffs)) n j)) = Wire.missing L i 1 ∧
    Exchange.Strict.Run.siblings u_f (fun n j => value (fullMerkleLayer (V2.Coupling.block ∘ H) (foldedLeafDigest (V2.Coupling.block ∘ H) salt3 (foldedCol10 q1 hq1_len)) n j)) = Wire.missing L i 2 := by
  intro q1f salt1 salt2 salt3 u_c u_f
  have hneed0 : neededNK e₀ W L i 0 := neededNK_lt_99 e₀ W L i hlive 0 (by decide)
  have hneed200 : neededNK e₀ W L i 200 := by
    subst hL; exact neededNK_lt_221 W _ i hlive hcirc 200 (by decide)
  have hcol10 : foldedCol10 q1 hq1_len = (realArithNK e₀ a t actOf).folded (W.expansion i) (replies L i) := by
    funext c j
    rw [realArithNK_folded]
    unfold foldedCol10; dsimp only
    rw [← hq1_v j, wireLimb_absG]
    by_cases hc5 : c.val < 5
    · rw [dite_eq_left hc5, ite_eq_left (by omega : c.val / 5 % 2 = 0),
          show c.val % 5 = c.val from Nat.mod_eq_of_lt hc5, limb_eq_getElem_nk _ ⟨c.val, hc5⟩]
    · rw [dite_eq_right hc5, ite_eq_right (by omega : c.val / 5 % 2 ≠ 0),
          show c.val % 5 = c.val - 5 by omega, limb_eq_getElem_nk _ ⟨c.val - 5, by omega⟩]
  have hcol10_limb : ∀ (c : Fin 10) (k : Fin 256), foldedCol10 q1 hq1_len c k = Wire.limb c.val (q1f k) := by
    intro c k; rw [hcol10, realArithNK_folded]; rw [← hq1_v k]
  refine ⟨fun j => ?_, ?_, ?_, ?_⟩
  · have hd0 := dataAt_eq_leaf_salt_nk H a s i t actOf hv W hW L hL 0 (by simpa using hneed0) j
    have hd1 := dataAt_eq_leaf_salt_nk H a s i t actOf hv W hW L hL 1 (by simpa using hneed0) j
    have hd2 := dataAt_eq_leaf_salt_nk H a s i t actOf hv W hW L hL 2 (by simpa using hneed200) j
    have hloc0 : Online.location 0 (Wire.indices L i j) = (Exchange.line (Wire.indices L i j)).val := rfl
    have hloc1 : Online.location 1 (Wire.indices L i j) = (Exchange.line (Wire.indices L i j)).val := rfl
    have hloc2 : Online.location 2 (Wire.indices L i j) = (Wire.indices L i j).1.val := rfl
    have hdiv4 : (Exchange.line (Wire.indices L i j)).val / 4 = (Wire.indices L i j).1.val := by
      unfold Exchange.line; simp [finProdFinEquiv]; omega
    have hb0 : c1LeafBytes (c1Col32 base_coeffs d_coeffs) (Exchange.line (Wire.indices L i j)).val
        (Exchange.line (Wire.indices L i j)).isLt =
        List.ofFn (Online.leafBytes (realArithNK e₀ a t actOf) (W.expansion i) (replies L i) (i, 0)
          ⟨Online.location 0 (Wire.indices L i j), (Exchange.line (Wire.indices L i j)).isLt⟩) :=
      tree0_leaf_eq_log_nk H a s i t actOf base_coeffs d_coeffs W hW L hc1_cols _
    have hb1 : c2LeafBytes (c2Col10 h1_coeffs h2_coeffs) (Exchange.line (Wire.indices L i j)).val
        (Exchange.line (Wire.indices L i j)).isLt =
        List.ofFn (Online.leafBytes (realArithNK e₀ a t actOf) (W.expansion i) (replies L i) (i, 1)
          ⟨Online.location 1 (Wire.indices L i j), (Exchange.line (Wire.indices L i j)).isLt⟩) :=
      tree1_leaf_eq_log_nk H a s i t actOf h1_coeffs h2_coeffs W hW L hc2_cols _
    have hb2 : foldedLeafBytes (foldedCol10 q1 hq1_len) ((Exchange.line (Wire.indices L i j)).val / 4)
        (by have := (Exchange.line (Wire.indices L i j)).isLt; change _ < 2097152 at this; change _ < 2097152; omega) =
        List.ofFn (Online.leafBytes (realArithNK e₀ a t actOf) (W.expansion i) (replies L i) (i, 2)
          ⟨Online.location 2 (Wire.indices L i j), (Wire.indices L i j).1.isLt.trans (by decide)⟩) := by
      unfold foldedLeafBytes
      rw [hcol10]
      apply congrArg List.ofFn; funext k
      simp only [Online.leafBytes, show (2 : Fin 3) ≠ 0 by decide, show (2 : Fin 3) ≠ 1 by decide, ite_false]
      congr 1; congr 1; apply Fin.ext; exact hdiv4
    have hlen0 : (c1LeafBytes (c1Col32 base_coeffs d_coeffs)
        (Exchange.line (Wire.indices L i j)).val (Exchange.line (Wire.indices L i j)).isLt).length = 512 := by
      unfold c1LeafBytes; exact List.length_ofFn
    have hlen1 : (c2LeafBytes (c2Col10 h1_coeffs h2_coeffs)
        (Exchange.line (Wire.indices L i j)).val (Exchange.line (Wire.indices L i j)).isLt).length = 160 := by
      unfold c2LeafBytes; exact List.length_ofFn
    have htake0 : (Wire.dataAt L i j 0).take 512 = c1LeafBytes (c1Col32 base_coeffs d_coeffs)
        (Exchange.line (Wire.indices L i j)).val (Exchange.line (Wire.indices L i j)).isLt := by
      rw [hd0, ← hb0, List.take_append_of_le_length (by omega), List.take_of_length_le (by omega)]
    have hdrop0 : (Wire.dataAt L i j 0).drop 512 =
        octets (value (saltBlock (V2.Coupling.block ∘ H) salt1 (Exchange.line (Wire.indices L i j)).val)) := by
      rw [hd0, ← hb0, List.drop_append_of_le_length (by omega), List.drop_eq_nil_of_le (by omega), List.nil_append]
      have h7 : (⟨7 + (0 : Fin 3).val, by decide⟩ : Fin 10) = 7 := rfl
      rw [h7]; rfl
    have htake1 : (Wire.dataAt L i j 1).take 160 = c2LeafBytes (c2Col10 h1_coeffs h2_coeffs)
        (Exchange.line (Wire.indices L i j)).val (Exchange.line (Wire.indices L i j)).isLt := by
      rw [hd1, ← hb1, List.take_append_of_le_length (by omega), List.take_of_length_le (by omega)]
    have hdrop1 : (Wire.dataAt L i j 1).drop 160 =
        octets (value (saltBlock (V2.Coupling.block ∘ H) salt2 (Exchange.line (Wire.indices L i j)).val)) := by
      rw [hd1, ← hb1, List.drop_append_of_le_length (by omega), List.drop_eq_nil_of_le (by omega), List.nil_append]
      have h8 : (⟨7 + (1 : Fin 3).val, by decide⟩ : Fin 10) = 8 := rfl
      rw [h8]; rfl
    have hfl2 := foldedOpeningBytes_eq_leafBytes_nk q1f (foldedCol10 q1 hq1_len) hcol10_limb
      (Exchange.line (Wire.indices L i j)).val (Exchange.line (Wire.indices L i j)).isLt
    have h9 : (⟨7 + (2 : Fin 3).val, by decide⟩ : Fin 10) = 9 := rfl
    rw [h9] at hd2
    dsimp only [openingBytes, Wire.opening]
    rw [htake0, hdrop0, htake1, hdrop1, hd2, ← hb2, ← hfl2]
    simp only [saltBlock, hloc2, hdiv4, salt1, salt2, salt3, List.append_assoc]
    rfl
  · have hleaf0 : ∀ u : Forest.Leaf,
        c1LeafDigest (V2.Coupling.block ∘ H) salt1 (c1Col32 base_coeffs d_coeffs) u.val =
          V2.Coupling.block (H (treeKey ⟨a.bytes, realArithNK e₀ a t actOf⟩ W L (i, 0) (Forest.Derivation.Extended.vertex (.inl u)))) := by
      intro u; subst hW
      unfold c1LeafDigest; rw [dite_eq_left u.isLt]
      exact V2.NKWallet.Join.ArithLogNK.leafDigest_eq_treeKey H a.bytes s i 0 u ⟨a.bytes, realArithNK e₀ a t actOf⟩ L
        layoutNK e₀ _ (tree0_leaf_eq_log_nk H a s i t actOf base_coeffs d_coeffs _ rfl L hc1_cols u)
    unfold Wire.missing
    exact siblings_congr_nk u_c (fun j => (Exchange.line (Wire.indices L i j)).isLt) _ _ fun n hn idx hidx => by
      subst hL
      exact V2.NKWallet.Join.ArithLogNK.merkle_sibling_layer_eq_log H a t actOf hv W i 0 _
        (by simpa using hneed0) hleaf0 n hn idx hidx
  · have hleaf1 : ∀ u : Forest.Leaf,
        c2LeafDigest (V2.Coupling.block ∘ H) salt2 (c2Col10 h1_coeffs h2_coeffs) u.val =
          V2.Coupling.block (H (treeKey ⟨a.bytes, realArithNK e₀ a t actOf⟩ W L (i, 1) (Forest.Derivation.Extended.vertex (.inl u)))) := by
      intro u; subst hW
      unfold c2LeafDigest; rw [dite_eq_left u.isLt]
      exact V2.NKWallet.Join.ArithLogNK.leafDigest_eq_treeKey H a.bytes s i 1 u ⟨a.bytes, realArithNK e₀ a t actOf⟩ L
        layoutNK e₀ _ (tree1_leaf_eq_log_nk H a s i t actOf h1_coeffs h2_coeffs _ rfl L hc2_cols u)
    unfold Wire.missing
    exact siblings_congr_nk u_c (fun j => (Exchange.line (Wire.indices L i j)).isLt) _ _ fun n hn idx hidx => by
      subst hL
      exact V2.NKWallet.Join.ArithLogNK.merkle_sibling_layer_eq_log H a t actOf hv W i 1 _
        (by simpa using hneed0) hleaf1 n hn idx hidx
  · have hleaf2 : ∀ u : Forest.Leaf,
        foldedLeafDigest (V2.Coupling.block ∘ H) salt3 (foldedCol10 q1 hq1_len) u.val =
          V2.Coupling.block (H (treeKey ⟨a.bytes, realArithNK e₀ a t actOf⟩ W L (i, 2) (Forest.Derivation.Extended.vertex (.inl u)))) := by
      intro u; subst hW
      unfold foldedLeafDigest; rw [dite_eq_left u.isLt]
      refine V2.NKWallet.Join.ArithLogNK.leafDigest_eq_treeKey H a.bytes s i 2 u ⟨a.bytes, realArithNK e₀ a t actOf⟩ L
        layoutNK e₀ _ ?_
      unfold foldedLeafBytes; rw [hcol10]
      apply congrArg List.ofFn; funext k
      simp only [Online.leafBytes, show (2 : Fin 3) ≠ 0 by decide, show (2 : Fin 3) ≠ 1 by decide, ite_false]
    unfold Wire.missing
    exact siblings_congr_nk u_f (fun j => (Wire.indices L i j).1.isLt.trans (by decide)) _ _ fun n hn idx hidx => by
      subst hL
      exact V2.NKWallet.Join.ArithLogNK.merkle_sibling_layer_eq_log H a t actOf hv W i 2 _
        (by simpa using hneed200) hleaf2 n hn idx hidx

#print axioms ood_eval_eq_answerAt_nk
#print axioms ood_bytes_eq_body30_nk
#print axioms row30_eq_log_nk
#print axioms row31_eq_log_nk
#print axioms row32_eq_log_nk
#print axioms folded_tree_and_row33_eq_log_nk
#print axioms row34_and_scan_eq_log_nk
#print axioms openingBytes_and_missing_eq_wire_nk
end V2.NKWallet.Join.ArithOpeningRowsNK
