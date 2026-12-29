import nkwallet.join.ArithCommitMathNK
import nkwallet.arith.CommitHelpersProverNK
import ArithCommitLog

/-!
# V2-PIN-8 Transcript Prefix (`0..81`) and Sumcheck Trace Agreement (`ArithCommitLogNK`)

Ports `docs/v2-128/arith/ArithCommitLog.lean` onto V2-PIN-8 (`NKSPLIT`, `FieldOrderNK.layoutNK`,
`pin8Oracle H`, `pin8Header`, `semInitStateNK`, `logOfNK`, `realArithNK`, and `NKCopy` 139-link
terminal `terminalNK`).
-/

noncomputable section
namespace V2.NKWallet.Join.ArithCommitLogNK

open Aeneas Aeneas.Std AspisV2Prover V2.Sound V2.Sound.IOP V2.Sound.IOP.Payment.NKCopy
open V2.Sound.RO V2.Sound.RO.Exchange
open V2.ProverRefine2 V2.ProverRefine3 V2.ProverRefine4 V2.ProverRefine5
open V2.ZK3 V2.ZK3.Hybrid.Lazy V2.ZK3.Hybrid.Lazy.Forest.Derivation.Extended.Schedule
open V2.ZK3.Campaign.Seeded.Online Wire Wire.Joint V2.MultiRho3 V2.Coupling.R3.FieldOrder
open V2.Coupling.Fifteen.Arith
open V2Model.NK.Rank
open V2.NKWallet.Arith
open V2.NKWallet.Mask.RealArithNK V2.NKWallet.Mask.AttemptedNK V2.NKWallet.Mask.CausalNK V2.NKWallet.Mask.HeaderTransport
open V2.Coupling.NK.R3.Stop12
open V2.NKWallet.Join.OnlineNK V2.NKWallet.Join.ReorderNK V2.NKWallet.Join.FieldOrderNK V2.NKWallet.Join.Helper3NK
open V2.NKWallet.Join.RealArithInstanceNK V2.NKWallet.Join.RealCausalNK
open V2.NKWallet.Join.ArithLogNK V2.NKWallet.Join.ArithExactMasksNK V2.NKWallet.Join.ArithCommitMathNK
open aspis_core.field.quintic
open scoped Classical V2.Sound.Concrete

set_option autoImplicit false
set_option maxRecDepth 4096
set_option maxHeartbeats 800000

local notation "e₀" => Cost2.v2EquivF_comp

/-- Mathematical 139-link NK terminal evaluator consumed by `CommitHelpersProverNK`. -/
def terminalNK (s : Payment.Statement)
    (claims : Fin 3 → Fin 30 → F) (x : Fin 10 → F) (wide : Fin 17 → F) : F :=
  let a : Payment.Opening := V2.Prover7.extend claims
  let z : IOP.Challenges F := V2.Prover7.copyCoins wide
  let y : Fin 10 → F := fun i => wide ⟨i.val, by omega⟩
  let mu : F := wide 10
  let theta : F := wide 12
  (∏ i : Fin 10, ((1 - y i) * (1 - x i) + y i * x i)) *
    (Polynomial.ofFn 33 (atPointNK s z x a)).eval theta +
  (mu + mu ^ 2 * (1 - activeAtNK x)) * (a 0 27 + mu ^ 2 * a 0 28)

theorem terminalNK_opened (s : Payment.Statement) (t : IOP.Trace F)
    (x : Fin 10 → F) (wide : Fin 17 → F) :
    terminalNK s (fun i c => Payment.openedAt t x ⟨i.val, by omega⟩ c) x wide =
      rowTermNK s t (V2.Prover7.copyCoins wide) (wide 12) (V2.Prover7.equalityPoint wide) x +
        helperTermNK t (wide 10) x := by
  unfold terminalNK rowTermNK helperTermNK
  dsimp only
  have hext0 : ∀ c : IOP.Col,
      V2.Prover7.extend (fun i c => Payment.openedAt t x ⟨i.val, by omega⟩ c) 0 c =
        Payment.openedAt t x 0 c := fun c => by unfold V2.Prover7.extend; rw [dite_eq_left (by decide)]
  have hext1 : ∀ c : IOP.Col,
      V2.Prover7.extend (fun i c => Payment.openedAt t x ⟨i.val, by omega⟩ c) 1 c =
        Payment.openedAt t x 1 c := fun c => by unfold V2.Prover7.extend; rw [dite_eq_left (by decide)]
  have hext2 : ∀ c : IOP.Col,
      V2.Prover7.extend (fun i c => Payment.openedAt t x ⟨i.val, by omega⟩ c) 2 c =
        Payment.openedAt t x 2 c := fun c => by unfold V2.Prover7.extend; rw [dite_eq_left (by decide)]
  have hpt : atPointNK s (V2.Prover7.copyCoins wide) x
      (V2.Prover7.extend (fun i c => Payment.openedAt t x ⟨i.val, by omega⟩ c)) =
      atPointNK s (V2.Prover7.copyCoins wide) x (Payment.openedAt t x) := by
    funext j; unfold atPointNK
    have hst0 : (fun m => V2.Prover7.extend
        (fun i c => Payment.openedAt t x ⟨i.val, by omega⟩ c) 0 (IOP.baseCol ⟨m % 27, by omega⟩)) =
        (fun m => Payment.openedAt t x 0 (IOP.baseCol ⟨m % 27, by omega⟩)) := funext fun m => hext0 _
    have hst1 : (fun m => V2.Prover7.extend
        (fun i c => Payment.openedAt t x ⟨i.val, by omega⟩ c) 1 (IOP.baseCol ⟨m % 27, by omega⟩)) =
        (fun m => Payment.openedAt t x 1 (IOP.baseCol ⟨m % 27, by omega⟩)) := funext fun m => hext1 _
    have hst2 : (fun m => V2.Prover7.extend
        (fun i c => Payment.openedAt t x ⟨i.val, by omega⟩ c) 2 (IOP.baseCol ⟨m % 27, by omega⟩)) =
        (fun m => Payment.openedAt t x 2 (IOP.baseCol ⟨m % 27, by omega⟩)) := funext fun m => hext2 _
    have hslot (s0 : Payment.Edge → Payment.Endpoint) (k : ℕ) (ch : F × F) :
        atSlotNK s x (V2.Prover7.extend (fun i c => Payment.openedAt t x ⟨i.val, by omega⟩ c)) s0 k ch =
          atSlotNK s x (Payment.openedAt t x) s0 k ch := by
      unfold atSlotNK; dsimp only
      refine Prod.ext (congrArg (ch.2 - ·) (Finset.sum_congr rfl fun i _ => congrArg (_ * ·) ?_)) rfl
      have hbase : (fun (c : Fin 27) (_ : IOP.Row) =>
          V2.Prover7.extend (fun i c => Payment.openedAt t x ⟨i.val, by omega⟩ c) 0 (IOP.baseCol c)) =
          (fun (c : Fin 27) (_ : IOP.Row) => Payment.openedAt t x 0 (IOP.baseCol c)) :=
        funext fun c => funext fun _ => hext0 (IOP.baseCol c)
      exact congrArg (fun fn => Polynomial.eval ch.1 (Payment.patternNK fn i (s0 (Payment.edgeNK i)))) hbase
    dsimp only; simp only [hst0, hst1, hst2]
    split_ifs
    · rfl
    · rfl
    · unfold helperAtNK; dsimp only; rw [hslot, hslot, hslot, hslot, hext0 27]
    · unfold helperAtNK; dsimp only; rw [hslot, hslot, hslot, hslot, hext0 28]
  rw [hpt, hext0 27, hext0 28]
  rfl

theorem d_coeffs_maskEval_eq_fullTraceNK
    (H : MultiRho3.Hash) (p : Forest.Derivation.Public) (s : Digest) (i : Fin 8)
    (ok : usable e₀ (layoutNK (fun j => expansionWord H p (H (List.ofFn p.bytes)) s (i, j))))
    (d_rows d_coeffs : Array Quintic 1024#usize)
    (hd_exact : ∀ r : Fin 1024,
      absF (d_rows.val[r.val]'(by rw [d_rows.property]; exact r.isLt)) =
        if r.val = 960 then
          (drawAt H p s i ⟨2048 + r.val, by omega⟩).get (allRowsNK H p s i ok _) -
            ∑ t ∈ Finset.univ.filter (fun t : Fin 1024 => !isActiveMask24NK t.val),
              (drawAt H p s i ⟨2048 + t.val, by omega⟩).get (allRowsNK H p s i ok _)
        else (drawAt H p s i ⟨2048 + r.val, by omega⟩).get (allRowsNK H p s i ok _))
    (hd_coeff : ∀ j : Fin 1024,
      d_coeffs.val[j.val]'(by rw [d_coeffs.property]; exact j.isLt) =
        d_rows.val[(Payment.swapDigits j).val]'(by rw [d_rows.property]; exact (Payment.swapDigits j).isLt))
    (pts : V2.ZK5.Concrete.Points) (fix : FixedNK) (q : Payment.Point) :
    let raw := fun j => expansionWord H p (H (List.ofFn p.bytes)) s (i, j)
    let u := V2.NKWallet.Mask.RealArithNK.correctedNK pts (takeNK (Ydraw e₀ (layoutNK raw)))
    maskEval (fun j => absF (d_coeffs.val[j.val]'(by rw [d_coeffs.property]; exact j.isLt))) q =
      Payment.openedAt (fullTraceNK pts fix u) q 3 29 := by
  intro raw u
  have okL : usable e₀ (layout raw) := (sameTestNK e₀ raw).mp ok
  have h7 := V2.NKWallet.Arith.d_coeffs_maskEval_eq_fullTrace_nk H p s i okL d_rows d_coeffs
    hd_exact hd_coeff defaultPoints ⟨0, 0, 0, ((0, 0), (0, 0)), 0, 0, 0⟩ q
  dsimp only at h7
  rw [fullTrace_openedAt_mask] at h7
  rw [fullTraceNK_openedAt_mask, h7]
  have hm : (V2.ZK3.Concrete.corrected defaultPoints (PrivateDraws.take (Ydraw e₀ (layout raw)))).val.2 =
      u.val.2 := by
    funext k
    have h1 : (V2.ZK3.Concrete.corrected defaultPoints (PrivateDraws.take (Ydraw e₀ (layout raw)))).val.2 k =
        (PrivateDraws.take (Ydraw e₀ (layout raw))).2 k := by
      simp [V2.ZK3.Concrete.selectedUnchanged]
    have h2 : u.val.2 k = (takeNK (Ydraw e₀ (layoutNK raw))).2 k :=
      congrFun (selectedUnchangedNK pts _) k
    rw [h1, h2]
    have hs7 := V2.Coupling.R3.FieldOrder.selectedValue H p s i okL k
    have hs8 := selectedValueNK H p s i ok k
    have hmc : logical (V2.ZK3.Concrete.maskCol k) = logical (V2.ZK5.Concrete.maskCol k) := rfl
    rw [hmc] at hs7
    exact Option.some.inj (hs7.symm.trans hs8)
  rw [hm]
  exact (maskEvalNK_eq_maskFunction pts u q).symm

attribute [local irreducible] V2.ZK5.Concrete.column blocksNK V2.NKWallet.Mask.RealArithNK.correctedNK
  V2.NKWallet.Mask.RealArithNK.freeMapNK nextNK Wire.points permSeed logOfNK fullMerkleLayer sumcheckTrace drawAt

/-! ### 1. Exact V2-PIN-8 log helpers for slots `0..82` -/

theorem sem_header_eq_pin8 :
    ProverRefine2.bytes r1_wire.DOMAIN.val ++
      ProverRefine2.bytes AspisV2ProverPin8.f5w24_format.DOMAIN_TAG.val ++
      [0] ++ le32 2037 = pin8Header := by
  rw [r1_wire.DOMAIN, AspisV2ProverPin8.f5w24_format.DOMAIN_TAG]
  rfl

theorem neededNK_lt_99 (e : Fin orderF ≃ F) (w : Coins) (l : Log) (i : Fin 8)
    (hlive : live12 e w l i) (t : ℕ) (ht : t < 99) :
    neededNK e w l i t := by
  refine ⟨hlive, fun j hj => by omega, fun h => by omega, fun h => by omega, fun h => by omega⟩

theorem replies_logOfNK_eq
    (H : V2.MultiRho3.Hash) (a : V2.ZK3.Campaign.Seeded.Online.Input) (t : IOP.Witness M)
    (actOf : ActiveFnNK) (hv : ValidPaymentRowsNK a.statement t actOf) (W : Coins) (i : Fin 8)
    (j : Fin 245) (b : Bytes)
    (hnext : nextNK e₀ ⟨a.bytes, realArithNK e₀ a t actOf⟩ W
      (logOfNK e₀ (pin8Oracle H) ⟨a.bytes, realArithNK e₀ a t actOf⟩ W) (.inr (i, j)) = some b) :
    let L := logOfNK e₀ (pin8Oracle H) ⟨a.bytes, realArithNK e₀ a t actOf⟩ W
    replies L i j = pin8Oracle H b ∧ Wire.keyAt L (.inr (i, j)) = b := by
  intro L
  have hfix := logOf_fixpoint e₀ (pin8Oracle H) a t actOf hv W (.inr (i, j))
  dsimp only at hfix
  rw [hnext] at hfix
  simp only [Option.map_some] at hfix
  change L (.inr (i, j)) = some (b, pin8Oracle H b) at hfix
  exact ⟨by unfold replies answer; rw [hfix]; rfl, by unfold Wire.keyAt; rw [hfix]; rfl⟩

theorem semInitStateNK_eq_log
    (H : V2.MultiRho3.Hash) (a : V2.ZK3.Campaign.Seeded.Online.Input) (t : IOP.Witness M)
    (actOf : ActiveFnNK) (hv : ValidPaymentRowsNK a.statement t actOf) (W : Coins) (i : Fin 8)
    (hlive : live12 e₀ W (logOfNK e₀ (pin8Oracle H) ⟨a.bytes, realArithNK e₀ a t actOf⟩ W) i)
    (pub_bytes : alloc.vec.Vec U8)
    (hpub_bytes : ProverRefine2.bytes pub_bytes.val = List.ofFn a.bytes.bytes) :
    let L := logOfNK e₀ (pin8Oracle H) ⟨a.bytes, realArithNK e₀ a t actOf⟩ W
    semInitStateNK (V2.Coupling.block ∘ H) (alloc.vec.Vec.deref pub_bytes) (V2.Coupling.block (root L i 0)) =
      V2.Coupling.block (replies L i 0) := by
  intro L
  have hlen : (alloc.vec.Vec.deref pub_bytes).val.length = 2037 := by
    have h1 : (ProverRefine2.bytes pub_bytes.val).length = pub_bytes.val.length := by
      simp [ProverRefine2.bytes]
    rw [alloc.vec.Vec.deref, Slice.from_val, ← h1, hpub_bytes, List.length_ofFn]
  have hkey : nextNK e₀ ⟨a.bytes, realArithNK e₀ a t actOf⟩ W L (.inr (i, 0)) =
      some (initialKey a.bytes ++ octets (root L i 0)) := by
    rw [nextNK, Fin.val_zero, ite_eq_left (neededNK_lt_99 e₀ W L i hlive 0 (by decide))]
    unfold V2.ZK3.Campaign.Seeded.Online.transcript
    simp only [Fin.val_zero, operation]
    rfl
  obtain ⟨hrep, _⟩ := replies_logOfNK_eq H a t actOf hv W i 0 _ hkey
  change semInitStateNK (V2.Coupling.block ∘ H) (alloc.vec.Vec.deref pub_bytes) (V2.Coupling.block (root L i 0)) =
    V2.Coupling.block (replies L i 0)
  rw [hrep]
  unfold semInitStateNK pin8Oracle
  rw [hlen]
  simp only [Function.comp_apply, alloc.vec.Vec.deref, Slice.from_val, hpub_bytes, V2.Coupling.roundtrip]
  apply congrArg (fun bs => V2.Coupling.block (H bs))
  have hswap : swapHeader8 (initialKey a.bytes ++ octets (root L i 0)) =
      pin8Header ++ (List.ofFn a.bytes.bytes ++ octets (root L i 0)) := by
    have hpin := swapHeader8_pin8Initial (List.ofFn a.bytes.bytes) (octets (root L i 0))
      (by simp only [List.length_ofFn]) (by simp only [octets, List.length_ofFn])
    have hinv := congrArg swapHeader8 hpin
    rw [swapHeader8_involutive] at hinv
    unfold initialKey
    rw [← pin7Header_eq_header]
    simpa only [List.append_assoc] using hinv.symm
  rw [hswap, ← sem_header_eq_pin8]
  simp only [List.append_assoc]

theorem semAbsorbSampleStep_eq_logNK
    (H : V2.MultiRho3.Hash) (a : V2.ZK3.Campaign.Seeded.Online.Input) (t : IOP.Witness M)
    (actOf : ActiveFnNK) (hv : ValidPaymentRowsNK a.statement t actOf) (W : Coins) (i : Fin 8)
    (hlive : live12 e₀ W (logOfNK e₀ (pin8Oracle H) ⟨a.bytes, realArithNK e₀ a t actOf⟩ W) i)
    (r : ℕ) (hr : r < 27) (tag : Bytes) (n : ℕ) (hsh : Exchange.shape r = some (tag, n))
    (bs : Bytes) :
    let req : V2.ZK3.Campaign.Seeded.Online.Request := ⟨a.bytes, realArithNK e₀ a t actOf⟩
    let L := logOfNK e₀ (pin8Oracle H) req W
    let recB : Bytes := tag ++ le32 n ++ V2.ZK3.Campaign.Seeded.Online.body req W L i r n
    let step := semAbsorbSampleStep (V2.Coupling.block ∘ H) r recB (V2.Coupling.block (replies L i ⟨3 * r, by omega⟩)) bs
    step.1 = V2.Coupling.block (replies L i ⟨3 * r + 3, by omega⟩) ∧
    step.2.1 = bs ++ Wire.frame L i (1 + 3 * r) 34 ∧
    step.2.2 = scalar e₀ (replies L i) (2 + 3 * r) := by
  intro req L recB step
  have hlen_rec : recB.length < 1000 := by
    have hsh_b : tag.length < 10 ∧ n ≤ 540 := by
      unfold Exchange.shape at hsh
      split_ifs at hsh
      · cases hsh; exact ⟨by decide, by decide⟩
      · cases hsh; exact ⟨by decide, by decide⟩
      · cases hsh; exact ⟨by decide, by decide⟩
      · cases hsh; exact ⟨by decide, by decide⟩
      · omega
      · omega
      · omega
    have hbody_len : (V2.ZK3.Campaign.Seeded.Online.body req W L i r n).length ≤ 540 := by
      unfold V2.ZK3.Campaign.Seeded.Online.body
      split_ifs
      · simp [octets]
      · omega
      · omega
      · unfold V2.ZK3.Campaign.Seeded.Online.words
        rw [List.length_flatten, List.map_ofFn, List.sum_ofFn]
        have hl : ∀ j : Fin (n / 4),
            (le32 ((req.arithmetic.body (W.expansion i) (replies L i) r j.val).val)).length = 4 :=
          fun _ => by simp [le32]
        simp only [Function.comp_apply, hl, Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul]
        omega
    have hle4 : (le32 n).length = 4 := by simp [le32]
    simp only [recB, List.length_append, hle4]; omega
  -- Slot `1 + 3*r`: absorb row `r`
  have hop1 : operation (V2.ZK3.Campaign.Seeded.Online.stops e₀ (replies L i)) (1 + 3 * r) = Op.absorb r := by
    unfold operation
    rw [ite_eq_right (by omega), ite_eq_left (by omega)]
    have hm : (1 + 3 * r - 1) % 3 = 0 := by omega
    have hd : (1 + 3 * r - 1) / 3 = r := by omega
    rw [hm, hd]; rfl
  have hpar1 : parentAt (V2.ZK3.Campaign.Seeded.Online.stops e₀ (replies L i)) (1 + 3 * r) = 3 * r := by
    unfold parentAt beginAt
    rw [ite_eq_left (by omega), ite_eq_left (by omega)]
    have hm : (1 + 3 * r - 1) % 3 = 0 := by omega
    rw [hm, ite_eq_right (by decide : ¬ 0 = 2)]; omega
  have hnext1 : nextNK e₀ req W L (.inr (i, ⟨1 + 3 * r, by omega⟩)) =
      some (octets (replies L i ⟨3 * r, by omega⟩) ++ [0, (160 + r).toUInt8] ++ recB) := by
    rw [nextNK, ite_eq_left (neededNK_lt_99 e₀ W L i hlive (1 + 3 * r) (by omega))]
    unfold V2.ZK3.Campaign.Seeded.Online.transcript
    dsimp only
    rw [dite_eq_right (by omega), hop1]
    dsimp only
    rw [hsh, Option.map_some]
    have hidx : (⟨parentAt (V2.ZK3.Campaign.Seeded.Online.stops e₀ (replies L i)) (1 + 3 * r),
        (Forest.Derivation.Extended.Schedule.backwards _ _ (by omega)).trans (by omega)⟩ : Fin 245) =
        ⟨3 * r, by omega⟩ := Fin.ext hpar1
    rw [hidx]; simp only [recB, List.append_assoc]
  obtain ⟨hrep1, hkey1⟩ := replies_logOfNK_eq H a t actOf hv W i ⟨1 + 3 * r, by omega⟩ _ hnext1
  have hrep1' : replies L i ⟨1 + 3 * r, by omega⟩ =
      H (octets (replies L i ⟨3 * r, by omega⟩) ++ [0, (160 + r).toUInt8] ++ recB) := by
    rw [hrep1]; unfold pin8Oracle; rw [swapHeader8_of_len_ne]
    simp only [List.length_append, List.length_cons, List.length_nil, octets, List.length_ofFn]; omega
  -- Slot `2 + 3*r`: challenge readAt [1]
  have hop2 : operation (V2.ZK3.Campaign.Seeded.Online.stops e₀ (replies L i)) (2 + 3 * r) = Op.readAt [1] := by
    unfold operation
    rw [ite_eq_right (by omega), ite_eq_left (by omega)]
    have hm : (2 + 3 * r - 1) % 3 = 1 := by omega
    rw [hm]; rfl
  have hpar2 : parentAt (V2.ZK3.Campaign.Seeded.Online.stops e₀ (replies L i)) (2 + 3 * r) = 1 + 3 * r := by
    unfold parentAt beginAt
    rw [ite_eq_left (by omega), ite_eq_left (by omega)]
    have hm : (2 + 3 * r - 1) % 3 = 1 := by omega
    rw [hm, ite_eq_right (by decide : ¬ 1 = 2)]; omega
  have hnext2 : nextNK e₀ req W L (.inr (i, ⟨2 + 3 * r, by omega⟩)) =
      some (octets (replies L i ⟨1 + 3 * r, by omega⟩) ++ [1]) := by
    rw [nextNK, ite_eq_left (neededNK_lt_99 e₀ W L i hlive (2 + 3 * r) (by omega))]
    unfold V2.ZK3.Campaign.Seeded.Online.transcript; dsimp only
    rw [dite_eq_right (by omega), hop2]
    have hidx : (⟨parentAt (V2.ZK3.Campaign.Seeded.Online.stops e₀ (replies L i)) (2 + 3 * r),
        (Forest.Derivation.Extended.Schedule.backwards _ _ (by omega)).trans (by omega)⟩ : Fin 245) =
        ⟨1 + 3 * r, by omega⟩ := Fin.ext hpar2
    rw [hidx]
  obtain ⟨hrep2, _⟩ := replies_logOfNK_eq H a t actOf hv W i ⟨2 + 3 * r, by omega⟩ _ hnext2
  have hrep2' : replies L i ⟨2 + 3 * r, by omega⟩ =
      H (octets (replies L i ⟨1 + 3 * r, by omega⟩) ++ [1]) := by
    rw [hrep2]; unfold pin8Oracle; rw [swapHeader8_of_len_ne]
    simp only [List.length_append, List.length_cons, List.length_nil, octets, List.length_ofFn]; decide
  -- Slot `3 + 3*r`: next state readAt [2]
  have hop3 : operation (V2.ZK3.Campaign.Seeded.Online.stops e₀ (replies L i)) (3 * r + 3) = Op.readAt [2] := by
    unfold operation
    rw [ite_eq_right (by omega), ite_eq_left (by omega)]
    have hm : (3 * r + 3 - 1) % 3 = 2 := by omega
    rw [hm]; rfl
  have hpar3 : parentAt (V2.ZK3.Campaign.Seeded.Online.stops e₀ (replies L i)) (3 * r + 3) = 1 + 3 * r := by
    unfold parentAt beginAt
    rw [ite_eq_left (by omega), ite_eq_left (by omega)]
    have hm : (3 * r + 3 - 1) % 3 = 2 := by omega
    rw [hm, ite_eq_left rfl]; omega
  have hnext3 : nextNK e₀ req W L (.inr (i, ⟨3 * r + 3, by omega⟩)) =
      some (octets (replies L i ⟨1 + 3 * r, by omega⟩) ++ [2]) := by
    rw [nextNK, ite_eq_left (neededNK_lt_99 e₀ W L i hlive (3 * r + 3) (by omega))]
    unfold V2.ZK3.Campaign.Seeded.Online.transcript; dsimp only
    rw [dite_eq_right (by omega), hop3]
    have hidx : (⟨parentAt (V2.ZK3.Campaign.Seeded.Online.stops e₀ (replies L i)) (3 * r + 3),
        (Forest.Derivation.Extended.Schedule.backwards _ _ (by omega)).trans (by omega)⟩ : Fin 245) =
        ⟨1 + 3 * r, by omega⟩ := Fin.ext hpar3
    rw [hidx]
  obtain ⟨hrep3, _⟩ := replies_logOfNK_eq H a t actOf hv W i ⟨3 * r + 3, by omega⟩ _ hnext3
  have hrep3' : replies L i ⟨3 * r + 3, by omega⟩ =
      H (octets (replies L i ⟨1 + 3 * r, by omega⟩) ++ [2]) := by
    rw [hrep3]; unfold pin8Oracle; rw [swapHeader8_of_len_ne]
    simp only [List.length_append, List.length_cons, List.length_nil, octets, List.length_ofFn]; decide
  -- Assemble all three outputs
  have hfin1 : Fin.ofNat 245 (1 + 3 * r) = ⟨1 + 3 * r, by omega⟩ := Fin.ext (Nat.mod_eq_of_lt (by omega))
  have hfin2 : Fin.ofNat 245 (2 + 3 * r) = ⟨2 + 3 * r, by omega⟩ := Fin.ext (Nat.mod_eq_of_lt (by omega))
  have hframe : Wire.frame L i (1 + 3 * r) 34 = recB := by
    unfold Wire.frame
    rw [hfin1, hkey1]
    have hlen : (octets (replies L i ⟨3 * r, by omega⟩) ++ [0, (160 + r).toUInt8]).length = 34 := by
      simp [octets]
    rw [List.drop_append_of_le_length (by omega), List.drop_eq_nil_of_le (by omega), List.nil_append]
  refine ⟨?_, ?_, ?_⟩
  · change V2.Coupling.block (H (octets (value (V2.Coupling.block (H (octets (value (V2.Coupling.block (replies L i ⟨3 * r, by omega⟩))) ++
      [0, (160 + r).toUInt8] ++ recB)))) ++ [2])) = _
    rw [V2.Coupling.roundtrip, V2.Coupling.roundtrip, ← hrep1', ← hrep3']
  · change bs ++ recB = bs ++ Wire.frame L i (1 + 3 * r) 34
    rw [hframe]
  · change RO.reduce sampleBasis (value (V2.Coupling.block (H (octets (value (V2.Coupling.block (H
      (octets (value (V2.Coupling.block (replies L i ⟨3 * r, by omega⟩))) ++ [0, (160 + r).toUInt8] ++ recB)))) ++ [1])))) = _
    rw [V2.Coupling.roundtrip, V2.Coupling.roundtrip, V2.Coupling.roundtrip, ← hrep1', ← hrep2',
      reduce_sampleBasis_eq_e0]
    simp only [scalar, hfin2]

/-! ### 2. Exact row 16 (`cubeSumF`) and rows `17..26` (`sumcheckTrace`) -/

private theorem cubeSumF_eq_sum_maskEval_nk (df : Fin 1024 → F) :
    cubeSumF df = ∑ b : IOP.Bits, maskEval df (Payment.bitPoint b) := by
  have hbit : ∀ (k : ℕ), (hk : k < 10) →
      ((Finset.univ : Finset IOP.Bits).filter (fun b => b ⟨k, hk⟩ = true)).card = 512 := by
    intro k hk
    let f : IOP.Bits → IOP.Bits := fun b j => if j = ⟨k, hk⟩ then !b j else b j
    let S := (Finset.univ : Finset IOP.Bits).filter (fun b => b ⟨k, hk⟩ = true)
    let T := (Finset.univ : Finset IOP.Bits).filter (fun b => b ⟨k, hk⟩ = false)
    have hst : S.card = T.card := by
      refine Finset.card_bij (fun b _ => f b) ?_ ?_ ?_
      · intro b hb; simp only [S, T, f, Finset.mem_filter, Finset.mem_univ, true_and, ite_true] at hb ⊢
        rw [hb]; rfl
      · intro b₁ _ b₂ _ h; funext j
        have hj := congrFun h j
        by_cases hjk : j = ⟨k, hk⟩
        · simp only [f, hjk, ite_true] at hj; cases hb1 : b₁ ⟨k, hk⟩ <;> cases hb2 : b₂ ⟨k, hk⟩ <;> simp_all
        · simp only [f, hjk, ite_false] at hj; exact hj
      · intro b hb; refine ⟨f b, ?_, ?_⟩
        · simp only [S, T, f, Finset.mem_filter, Finset.mem_univ, true_and, ite_true] at hb ⊢
          rw [hb]; rfl
        · funext j; by_cases hjk : j = ⟨k, hk⟩ <;> simp [f, hjk]
    have hdisj : Disjoint S T := by
      rw [Finset.disjoint_left]; intro b h1 h2
      simp only [S, T, Finset.mem_filter] at h1 h2; rw [h1.2] at h2; cases h2.2
    have hun : S ∪ T = Finset.univ := by
      ext b; simp only [S, T, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and]
      cases b ⟨k, hk⟩ <;> simp
    have htot : S.card + T.card = 1024 := by
      rw [← Finset.card_union_of_disjoint hdisj, hun, Finset.card_univ]; simp [IOP.Bits]
    change S.card = 512; omega
  have hpow : ∀ (i : Fin 10) (j : Fin 28),
      ∑ b : IOP.Bits, (Payment.bitPoint b i) ^ j.val =
        (512 : F) * (1 + if j.val = 0 then (1 : F) else 0) := by
    intro i j
    let S := (Finset.univ : Finset IOP.Bits).filter (fun b => b i = true)
    let T := (Finset.univ : Finset IOP.Bits).filter (fun b => b i = false)
    have hdisj : Disjoint S T := by
      rw [Finset.disjoint_left]; intro b h1 h2
      simp only [S, T, Finset.mem_filter] at h1 h2; rw [h1.2] at h2; cases h2.2
    have hun : S ∪ T = Finset.univ := by
      ext b; simp only [S, T, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and]
      cases b i <;> simp
    have hcS : S.card = 512 := hbit i.val i.isLt
    have hcT : T.card = 512 := by
      have htot : S.card + T.card = 1024 := by
        rw [← Finset.card_union_of_disjoint hdisj, hun, Finset.card_univ]; simp [IOP.Bits]
      omega
    have hsplit : (∑ b : IOP.Bits, (Payment.bitPoint b i) ^ j.val) =
        (∑ b ∈ S, (1 : F)) + (∑ b ∈ T, (0 : F) ^ j.val) := by
      rw [← hun, Finset.sum_union hdisj]
      congr 1
      · apply Finset.sum_congr rfl; intro b hb
        simp only [S, Finset.mem_filter] at hb; simp [Payment.bitPoint, hb.2]
      · apply Finset.sum_congr rfl; intro b hb
        simp only [T, Finset.mem_filter] at hb; simp [Payment.bitPoint, hb.2]
    rw [hsplit, Finset.sum_const, Finset.sum_const, hcS, hcT, nsmul_eq_mul, nsmul_eq_mul]
    by_cases hj0 : j.val = 0
    · simp [hj0]; ring
    · simp [hj0, zero_pow hj0]
  unfold cubeSumF; symm
  calc ∑ b : IOP.Bits, maskEval df (Payment.bitPoint b)
      = ∑ i : Fin 10, ∑ j : Fin 28,
          df ⟨maskSlot i.val j.val, maskSlot_lt i.val j.val i.isLt j.isLt⟩ *
            ∑ b : IOP.Bits, (Payment.bitPoint b i) ^ j.val := by
        unfold maskEval
        rw [Finset.sum_comm]; apply Finset.sum_congr rfl; intro i _
        rw [Finset.sum_comm]; apply Finset.sum_congr rfl; intro j _
        rw [← Finset.mul_sum]
    _ = ∑ i : Fin 10, ∑ j : Fin 28,
          df ⟨maskSlot i.val j.val, maskSlot_lt i.val j.val i.isLt j.isLt⟩ *
            ((512 : F) * (1 + if j.val = 0 then (1 : F) else 0)) := by
        apply Finset.sum_congr rfl; intro i _; apply Finset.sum_congr rfl; intro j _; rw [hpow]
    _ = (512 : F) * ∑ i : Fin 10,
          ((∑ j : Fin 28, df ⟨maskSlot i.val j.val, maskSlot_lt i.val j.val i.isLt j.isLt⟩) +
            df ⟨maskSlot i.val 0, maskSlot_lt i.val 0 i.isLt (by decide)⟩) := by
        rw [Finset.mul_sum]; apply Finset.sum_congr rfl; intro i _
        have h0 : ∑ j : Fin 28,
            df ⟨maskSlot i.val j.val, maskSlot_lt i.val j.val i.isLt j.isLt⟩ *
              (if j.val = 0 then (1 : F) else 0) =
            df ⟨maskSlot i.val 0, maskSlot_lt i.val 0 i.isLt (by decide)⟩ := by
          rw [Finset.sum_eq_single ⟨0, by decide⟩]
          · simp
          · intro j _ hj; have : j.val ≠ 0 := fun h => hj (Fin.ext h); simp [this]
          · intro h; exact absurd (Finset.mem_univ _) h
        calc ∑ j : Fin 28, df ⟨maskSlot i.val j.val, maskSlot_lt i.val j.val i.isLt j.isLt⟩ *
                ((512 : F) * (1 + if j.val = 0 then (1 : F) else 0))
            = (512 : F) * ((∑ j : Fin 28, df ⟨maskSlot i.val j.val, maskSlot_lt i.val j.val i.isLt j.isLt⟩) +
                ∑ j : Fin 28, df ⟨maskSlot i.val j.val, maskSlot_lt i.val j.val i.isLt j.isLt⟩ *
                  (if j.val = 0 then (1 : F) else 0)) := by
              rw [← Finset.sum_add_distrib, Finset.mul_sum]
              apply Finset.sum_congr rfl; intro j _; ring
          _ = _ := by rw [h0]

theorem cubeSumF_eq_body16NK
    (H : V2.MultiRho3.Hash) (a : V2.ZK3.Campaign.Seeded.Online.Input) (s : Digest) (i : Fin 8)
    (t : IOP.Witness M) (actOf : ActiveFnNK) (hv : ValidPaymentRowsNK a.statement t actOf)
    (ok : usable e₀ (layoutNK (fun j => expansionWord H a.bytes (H (List.ofFn a.bytes.bytes)) s (i, j))))
    (d_rows d_coeffs : Array Quintic 1024#usize)
    (hd_exact : ∀ r : Fin 1024,
      absF (d_rows.val[r.val]'(by rw [d_rows.property]; exact r.isLt)) =
        if r.val = 960 then
          (drawAt H a.bytes s i ⟨2048 + r.val, by omega⟩).get (allRowsNK H a.bytes s i ok _) -
            ∑ u ∈ Finset.univ.filter (fun u : Fin 1024 => !isActiveMask24NK u.val),
              (drawAt H a.bytes s i ⟨2048 + u.val, by omega⟩).get (allRowsNK H a.bytes s i ok _)
        else (drawAt H a.bytes s i ⟨2048 + r.val, by omega⟩).get (allRowsNK H a.bytes s i ok _))
    (hd_coeff : ∀ j : Fin 1024,
      d_coeffs.val[j.val]'(by rw [d_coeffs.property]; exact j.isLt) =
        d_rows.val[(Payment.swapDigits j).val]'(by rw [d_rows.property]; exact (Payment.swapDigits j).isLt)) :
    let req : V2.ZK3.Campaign.Seeded.Online.Request := ⟨a.bytes, realArithNK e₀ a t actOf⟩
    let W := permSeed layoutNK e₀ a.bytes (H (List.ofFn a.bytes.bytes)) H s
    let L := logOfNK e₀ (pin8Oracle H) req W
    let df : Fin 1024 → F := fun j => absF (d_coeffs.val[j.val]'(by rw [d_coeffs.property]; exact j.isLt))
    encF (cubeSumF df) = V2.ZK3.Campaign.Seeded.Online.body req W L i 16 20 := by
  intro req W L df
  have hW : W.expansion i = layoutNK (fun j => expansionWord H a.bytes (H (List.ofFn a.bytes.bytes)) s (i, j)) := by
    unfold W permSeed; rfl
  have hval : cubeSumF df =
      ∑ b : IOP.Bits, Payment.maskFunction (balCoinsNK e₀ (W.expansion i)).2 (Payment.bitPoint b) := by
    rw [hW, cubeSumF_eq_sum_maskEval_nk]
    apply Finset.sum_congr rfl; intro b _
    have hd := d_coeffs_maskEval_eq_fullTraceNK H a.bytes s i ok d_rows d_coeffs hd_exact hd_coeff
      defaultPointsNK ⟨0, 0, 0, ((0, 0), (0, 0)), 0, 0, 0⟩ (Payment.bitPoint b)
    rw [hd, fullTraceNK_openedAt_mask, maskEvalNK_eq_maskFunction]; rfl
  have hbw := backward10NK_indep e₀ a t actOf hv (W.expansion i) (replies L i)
  have hbody : V2.ZK3.Campaign.Seeded.Online.body req W L i 16 20 = V2.ZK3.Campaign.Seeded.Online.words req W L i 16 5 := by
    unfold V2.ZK3.Campaign.Seeded.Online.body; rfl
  rw [hbody, V2.ZK3.Campaign.Seeded.Online.words, encF]
  apply congrArg List.flatten
  apply List.ext_getElem (by simp)
  intro k h1 h2
  simp only [List.getElem_ofFn]
  have hk5 : k < 5 := by rw [List.length_ofFn] at h1; exact h1
  have hreal : (realArithNK e₀ a t actOf).body (W.expansion i) (replies L i) 16 k =
      V2.ZK5.Concrete.Fibre.Base.proj (Fin.ofNat 5 k) (cubeSumF df) := by
    have hbody16 : (realArithNK e₀ a t actOf).body (W.expansion i) (replies L i) 16 k =
        V2.ZK5.Concrete.Fibre.Base.proj (Fin.ofNat 5 k)
          (backward (Wire.points e₀ (challenges (replies L i)))
            (messageNK (pts5of3 (Wire.points e₀ (challenges (replies L i)))) a.statement
              (realFixedNK e₀ t (X (W.expansion i)) (replies L i) (actOf (X (W.expansion i)) (copyCh e₀ (replies L i))))
              (Honest.value e₀ 21 (challenges (replies L i)).2)
              (V2.NKWallet.Mask.RealArithNK.correctedNK (pts5of3 (Wire.points e₀ (challenges (replies L i))))
                (takeNK (Ydraw e₀ (W.expansion i)))))
            (terminalAtNK a.statement
              (realFixedNK e₀ t (X (W.expansion i)) (replies L i) (actOf (X (W.expansion i)) (copyCh e₀ (replies L i)))).z
              (realFixedNK e₀ t (X (W.expansion i)) (replies L i) (actOf (X (W.expansion i)) (copyCh e₀ (replies L i)))).theta
              (realFixedNK e₀ t (X (W.expansion i)) (replies L i) (actOf (X (W.expansion i)) (copyCh e₀ (replies L i)))).y
              (realFixedNK e₀ t (X (W.expansion i)) (replies L i) (actOf (X (W.expansion i)) (copyCh e₀ (replies L i)))).mu
              (Honest.value e₀ 21 (challenges (replies L i)).2)
              (pts5of3 (Wire.points e₀ (challenges (replies L i)))).x
              (varyNK (pts5of3 (Wire.points e₀ (challenges (replies L i))))
                (realFixedNK e₀ t (X (W.expansion i)) (replies L i) (actOf (X (W.expansion i)) (copyCh e₀ (replies L i))))
                (V2.NKWallet.Mask.RealArithNK.correctedNK (pts5of3 (Wire.points e₀ (challenges (replies L i))))
                  (takeNK (Ydraw e₀ (W.expansion i))))
                (pts5of3 (Wire.points e₀ (challenges (replies L i)))).x))
            10) := by
      unfold realArithNK; dsimp only
      rw [ite_eq_left (by decide : (16 : ℕ) ≤ 30), ite_eq_left rfl]
    rw [hbody16, hbw, ← hval]
  change le32 (Payload.quinticBasis (cubeSumF df) ⟨k, hk5⟩).val =
    le32 ((realArithNK e₀ a t actOf).body (W.expansion i) (replies L i) 16 k).val
  rw [hreal]
  have hfin : Fin.ofNat 5 k = ⟨k, hk5⟩ := Fin.ext (Nat.mod_eq_of_lt hk5)
  rw [hfin]; rfl

private theorem sumcheckRoundEval_eq_partialPoly_nk
    (cols : f5w24_prover.ColumnsRef) (df : Fin 1024 → F)
    (termFn : (Fin 3 → Fin 30 → F) → (Fin 10 → F) → (Fin 17 → F) → F)
    (wf : Fin 17 → F)
    (f : Payment.Point → F) (hf : Payment.Individual f)
    (heq : sumcheckIntegrand cols df termFn wf = f)
    (x : Payment.Point) (k : ℕ) (hk : k < 10) (t : F) :
    sumcheckRoundEval cols df termFn wf k hk (fun j : Fin k => x ⟨j.val, by omega⟩) t =
      (Payment.partialPoly hf ⟨k, hk⟩ (V2.Sound.prefixAt ⟨k, hk⟩ x)).val.eval t := by
  rw [Payment.partialEval hf ⟨k, hk⟩ x t]
  unfold sumcheckRoundEval Payment.remainingSum
  rw [heq]
  let fromBits : (Fin (9 - k) → Bool) → ℕ :=
    fun b => ∑ m : Fin (9 - k), if b m then 2 ^ (9 - k - 1 - m.val) else 0
  have hgeom_sum : ∀ n : ℕ, ∑ r ∈ Finset.range n, 2 ^ r + 1 = 2 ^ n := by
    intro n; induction n with
    | zero => simp
    | succ r ihr => rw [Finset.sum_range_succ, pow_succ, mul_two]; omega
  have htest_from : ∀ (b : Fin (9 - k) → Bool) (j : ℕ),
      (fromBits b).testBit j = if h : j < 9 - k then b ⟨9 - k - 1 - j, by omega⟩ else false := by
    intro b j
    have haux : ∀ (n : ℕ) (c : ℕ → Bool) (j : ℕ),
        (∑ m ∈ Finset.range n, if c m then 2 ^ m else 0).testBit j =
          if j < n then c j else false := by
      intro n
      induction n with
      | zero => intro c j; simp
      | succ n ih =>
        intro c j
        rw [Finset.sum_range_succ]
        have hlt : ∑ m ∈ Finset.range n, (if c m then 2 ^ m else 0) < 2 ^ n := by
          have hle : ∑ m ∈ Finset.range n, (if c m then 2 ^ m else 0) ≤
              ∑ m ∈ Finset.range n, 2 ^ m :=
            Finset.sum_le_sum fun m _ => by split_ifs <;> [exact le_rfl; exact Nat.zero_le _]
          have hg := hgeom_sum n; omega
        by_cases hcn : c n = true
        · rw [ite_eq_left hcn]
          by_cases hj : j < n
          · have hdiv : 2 ^ j ∣ 2 ^ n := Nat.pow_dvd_pow 2 (by omega)
            rw [ite_eq_left (by omega : j < n + 1)]
            rw [Nat.testBit_eq_decide_div_mod_eq, Nat.add_div_of_dvd_left hdiv]
            have heven : 2 ∣ 2 ^ n / 2 ^ j := by
              rw [Nat.pow_div (by omega) (by decide), show n - j = (n - j - 1) + 1 by omega, pow_succ]
              exact dvd_mul_left 2 _
            rw [Nat.add_mod, Nat.mod_eq_zero_of_dvd heven, add_zero, Nat.mod_mod]
            rw [← Nat.testBit_eq_decide_div_mod_eq, ih c j, ite_eq_left hj]
          · by_cases hjn : j = n
            · subst hjn
              rw [ite_eq_left (by omega : j < j + 1), hcn]
              rw [Nat.testBit_eq_decide_div_mod_eq]
              have hd : (∑ m ∈ Finset.range j, if c m then 2 ^ m else 0) + 2 ^ j =
                  (∑ m ∈ Finset.range j, if c m then 2 ^ m else 0) + 1 * 2 ^ j := by ring
              rw [hd, Nat.add_mul_div_right _ _ (Nat.two_pow_pos j), Nat.div_eq_of_lt hlt]
              decide
            · rw [ite_eq_right (by omega : ¬ j < n + 1)]
              have hlt2 : (∑ m ∈ Finset.range n, if c m then 2 ^ m else 0) + 2 ^ n < 2 ^ j := by
                have hle2 : 2 ^ (n + 1) ≤ 2 ^ j := Nat.pow_le_pow_right (by decide) (by omega)
                rw [pow_succ, mul_two] at hle2; omega
              exact Nat.testBit_lt_two_pow hlt2
        · rw [ite_eq_right hcn, add_zero, ih c j]
          by_cases hjn : j = n
          · subst hjn
            have hcf : c j = false := by cases hc : c j <;> simp_all
            rw [ite_eq_right (by omega), ite_eq_left (by omega), hcf]
          · by_cases hj : j < n
            · rw [ite_eq_left hj, ite_eq_left (by omega)]
            · rw [ite_eq_right hj, ite_eq_right (by omega)]
    have hsum_eq : fromBits b =
        ∑ m ∈ Finset.range (9 - k), if (fun r => if hr : r < 9 - k then b ⟨9 - k - 1 - r, by omega⟩ else false) m
          then 2 ^ m else 0 := by
      unfold fromBits
      refine Finset.sum_bij (fun m _ => 9 - k - 1 - m.val) ?_ ?_ ?_ ?_
      · intro m _; exact Finset.mem_range.mpr (by omega)
      · intro m₁ _ m₂ _ h; exact Fin.ext (by omega)
      · intro r hr; have hr' := Finset.mem_range.mp hr
        refine ⟨⟨9 - k - 1 - r, by omega⟩, Finset.mem_univ _, by dsimp; omega⟩
      · intro m _
        have hlt : 9 - k - 1 - m.val < 9 - k := by omega
        have hidx : (⟨9 - k - 1 - (9 - k - 1 - m.val), by omega⟩ : Fin (9 - k)) = m :=
          Fin.ext (by dsimp; omega)
        simp only [dite_eq_left hlt, hidx]
    rw [hsum_eq, haux]
    by_cases hj : j < 9 - k
    · rw [ite_eq_left hj, dite_eq_left hj]
    · rw [ite_eq_right hj, dite_eq_right hj]
  have hlt_from : ∀ b : Fin (9 - k) → Bool, fromBits b < 2 ^ (9 - k) := by
    intro b
    have hle : fromBits b ≤ ∑ m : Fin (9 - k), 2 ^ (9 - k - 1 - m.val) :=
      Finset.sum_le_sum fun m _ => by split_ifs <;> [exact le_rfl; exact Nat.zero_le _]
    have hsum : ∑ m : Fin (9 - k), 2 ^ (9 - k - 1 - m.val) = ∑ r ∈ Finset.range (9 - k), 2 ^ r := by
      refine Finset.sum_bij (fun m _ => 9 - k - 1 - m.val) ?_ ?_ ?_ ?_
      · intro m _; exact Finset.mem_range.mpr (by omega)
      · intro m₁ _ m₂ _ h; exact Fin.ext (by omega)
      · intro r hr; have hr' := Finset.mem_range.mp hr
        exact ⟨⟨9 - k - 1 - r, by omega⟩, Finset.mem_univ _, by dsimp; omega⟩
      · intro m _; rfl
    have hg := hgeom_sum (9 - k)
    omega
  have hpow_ne : ((2 : F) ^ (k + 1)) ≠ 0 := by
    apply pow_ne_zero
    intro h2
    have hm : (2 : M) = 0 := (algebraMap M F).injective (by rw [map_ofNat, map_zero]; exact h2)
    have hv := congrArg ZMod.val hm
    change ((2 : ℕ) : M).val = (0 : M).val at hv
    rw [ZMod.val_natCast, ZMod.val_zero, Nat.mod_eq_of_lt (show 2 < V2.Sound.p by unfold V2.Sound.p; omega)] at hv
    exact Nat.succ_ne_zero 1 hv
  rw [eq_div_iff hpow_ne]
  have hcard : ((Finset.univ : Finset (Fin (k + 1) → Bool)).card : F) = (2 : F) ^ (k + 1) := by
    simp [Finset.card_univ]
  rw [← hcard, mul_comm, ← nsmul_eq_mul, ← Finset.sum_const, ← Finset.sum_product']
  let enc : (Fin (k + 1) → Bool) × ℕ → IOP.Bits := fun ⟨p, a⟩ c =>
    if h : c.val < k + 1 then p ⟨c.val, h⟩ else a.testBit (9 - c.val)
  refine Finset.sum_bij (fun pa _ => enc pa) ?_ ?_ ?_ ?_
  · intro _ _; exact Finset.mem_univ _
  · intro pa₁ h1 pa₂ h2 heq_b
    have hr1 := Finset.mem_range.mp (Finset.mem_product.mp h1).2
    have hr2 := Finset.mem_range.mp (Finset.mem_product.mp h2).2
    apply Prod.ext
    · funext m
      have hm := congrFun heq_b ⟨m.val, by omega⟩
      simpa only [enc, dite_eq_left m.isLt] using hm
    · apply Nat.eq_of_testBit_eq; intro j
      by_cases hj : j < 9 - k
      · have hm := congrFun heq_b ⟨9 - j, by omega⟩
        simp only [enc, dite_eq_right (show ¬ (9 - j < k + 1) by omega)] at hm
        have h9 : 9 - (9 - j) = j := by omega
        rw [h9] at hm; exact hm
      · rw [Nat.testBit_lt_two_pow (hr1.trans_le (Nat.pow_le_pow_right (by decide) (by omega))),
            Nat.testBit_lt_two_pow (hr2.trans_le (Nat.pow_le_pow_right (by decide) (by omega)))]
  · intro b _
    let pref : Fin (k + 1) → Bool := fun m => b ⟨m.val, by omega⟩
    let suff : Fin (9 - k) → Bool := fun m => b ⟨k + 1 + m.val, by omega⟩
    refine ⟨(pref, fromBits suff), Finset.mem_product.mpr ⟨Finset.mem_univ _, Finset.mem_range.mpr (hlt_from suff)⟩, ?_⟩
    funext c
    simp only [enc]
    by_cases hc : c.val < k + 1
    · rw [dite_eq_left hc]
    · rw [dite_eq_right hc, htest_from, dite_eq_left (show 9 - c.val < 9 - k by omega)]
      exact congrArg b (Fin.ext (by dsimp; omega))
  · intro pa _
    apply congrArg f
    funext c
    unfold Payment.splice
    by_cases hc : c.val < k + 1
    · rw [ite_eq_left hc]
      by_cases hltk : c.val < k
      · have hne : c ≠ ⟨k, hk⟩ := fun eq => by have hv : c.val = k := congrArg Fin.val eq; omega
        rw [dite_eq_left hltk, Function.update_of_ne hne]
      · have heqk : c = ⟨k, hk⟩ := Fin.ext (show c.val = k by omega)
        rw [dite_eq_right hltk, ite_eq_left (show c.val = k by omega), heqk, Function.update_self]
    · rw [ite_eq_right hc, dite_eq_right (by omega : ¬ c.val < k), ite_eq_right (by omega : c.val ≠ k)]
      unfold Payment.bitPoint
      simp only [enc, dite_eq_right hc]

private theorem coeff_finset_sum_poly_nk {ι : Type} [DecidableEq ι] (s : Finset ι)
    (g : ι → Polynomial F) (n : ℕ) :
    (∑ m ∈ s, g m).coeff n = ∑ m ∈ s, (g m).coeff n := by
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih => rw [Finset.sum_insert ha, Finset.sum_insert ha, Polynomial.coeff_add, ih]

private theorem interp28_eq_poly_coeff_nk (q : Polynomial F) (hd : q.natDegree ≤ 27)
    (vals : Fin 28 → F) (hv : ∀ t : Fin 28, vals t = q.eval (t.val : F)) :
    ∀ j : Fin 28, interp28 vals j = q.coeff j.val := by
  have hex : ∃ c : Fin 28 → F, ∀ t : Fin 28, evalPoly28 c (t.val : F) = vals t := by
    refine ⟨fun j => q.coeff j.val, fun t => ?_⟩
    rw [hv t, Polynomial.eval_eq_sum_range' (show q.natDegree < 28 by omega), evalPoly28,
      ← Fin.sum_univ_eq_sum_range]
  have he : ∀ t : Fin 28, evalPoly28 (interp28 vals) (t.val : F) = q.eval (t.val : F) := fun t => by
    rw [← hv t, interp28, dite_eq_left hex]
    exact Classical.choose_spec hex t
  let p : Polynomial F := ∑ j : Fin 28, Polynomial.C (interp28 vals j) * Polynomial.X ^ j.val
  have hp_eval : ∀ x : F, p.eval x = evalPoly28 (interp28 vals) x := fun x => by
    simp only [p, Polynomial.eval_finsetSum, Polynomial.eval_mul, Polynomial.eval_C,
      Polynomial.eval_pow, Polynomial.eval_X, evalPoly28]
  have hp_deg : p.natDegree ≤ 27 := by
    apply Polynomial.natDegree_sum_le_of_forall_le; intro j _
    apply Polynomial.natDegree_mul_le.trans
    rw [Polynomial.natDegree_C, Polynomial.natDegree_X_pow]; omega
  have hinj : Function.Injective (fun t : Fin 28 => (t.val : F)) := by
    intro a b hab
    have hnat : (a.val : M) = (b.val : M) := (algebraMap M F).injective (by simpa using hab)
    have hz := congrArg ZMod.val hnat
    rw [ZMod.val_natCast, ZMod.val_natCast] at hz
    change a.val % 2147483647 = b.val % 2147483647 at hz
    have ha := a.isLt; have hb := b.isLt
    exact Fin.ext (by omega)
  have hpeq : p = q := uniqueOn _ hinj (S := Finset.univ) (d := 27) (by simp) hp_deg hd
    (fun t _ => by rw [hp_eval, he])
  intro j
  rw [← hpeq]
  symm
  change (∑ m ∈ (Finset.univ : Finset (Fin 28)), Polynomial.C (interp28 vals m) * Polynomial.X ^ m.val).coeff j.val = _
  rw [coeff_finset_sum_poly_nk, Finset.sum_eq_single j]
  · rw [Polynomial.coeff_C_mul, Polynomial.coeff_X_pow, ite_eq_left rfl, mul_one]
  · intro m _ hne
    rw [Polynomial.coeff_C_mul, Polynomial.coeff_X_pow, ite_eq_right (fun h => hne (Fin.ext h.symm)), mul_zero]
  · intro h; exact absurd (Finset.mem_univ j) h

private theorem sumcheckTrace_step_nk (O : Bytes → Block)
    (cols : f5w24_prover.ColumnsRef) (df : Fin 1024 → F)
    (termFn : (Fin 3 → Fin 30 → F) → (Fin 10 → F) → (Fin 17 → F) → F)
    (wf : Fin 17 → F) (st0 : Block) (k : ℕ) (hk : k + 1 ≤ 10)
    (st : Block) (bs : Bytes) (pref : Fin k → F)
    (hprev : sumcheckTrace O cols df termFn wf st0 k (by omega) = (st, bs, pref))
    (payload : Bytes)
    (hpay : let vals := fun t : Fin 28 => sumcheckRoundEval cols df termFn wf k (by omega) pref (t.val : F)
            encF (interp28 vals 0) ++ (List.ofFn (fun j : Fin 26 => encF (interp28 vals ⟨j.val + 2, by omega⟩))).flatten = payload) :
    sumcheckTrace O cols df termFn wf st0 (k + 1) hk =
      let step := semAbsorbSampleStep O (17 + k) ([2] ++ le32 540 ++ payload) st bs
      (step.1, step.2.1, fun c : Fin (k + 1) => if hc : c.val < k then pref ⟨c.val, hc⟩ else step.2.2) := by
  conv_lhs => unfold sumcheckTrace
  rw [hprev]
  dsimp only [semAbsorbSampleStep]
  change (let vals := fun t : Fin 28 => sumcheckRoundEval cols df termFn wf k (by omega) pref (t.val : F)
          let coeffF := interp28 vals
          let payload0 := encF (coeffF 0) ++ (List.ofFn (fun j : Fin 26 => encF (coeffF ⟨j.val + 2, by omega⟩))).flatten
          let recBytes := [2] ++ le32 540 ++ payload0
          let absorbed := O (octets (value st) ++ [0, (160 + (17 + k)).toUInt8] ++ recBytes)
          let xk := RO.reduce sampleBasis (value (O (octets (value absorbed) ++ [1])))
          let st1 := O (octets (value absorbed) ++ [2])
          (st1, bs ++ recBytes, fun c : Fin (k + 1) => if hc : c.val < k then pref ⟨c.val, hc⟩ else xk)) = _
  dsimp only at hpay ⊢
  rw [hpay]

private theorem realArithNK_body_sumcheck
    (e : Fin orderF ≃ F) (a : V2.ZK3.Campaign.Seeded.Online.Input) (t : IOP.Witness M)
    (actOf : ActiveFnNK) (d : Observer.Expansion) (rawP : Prefix)
    (k : ℕ) (hk : k < 10) (j : ℕ) (hj : j < 135) :
    let z := challenges rawP
    let p3 := Wire.points e z
    let p := pointsNK e z
    let act := actOf (X d) (copyCh e rawP)
    let fix := realFixedNK e t (X d) rawP act
    let u := V2.NKWallet.Mask.RealArithNK.correctedNK p (takeNK (Ydraw e d))
    let y2 := messageNK p a.statement fix (Honest.value e 21 z.2) u
    let last := terminalAtNK a.statement fix.z fix.theta fix.y fix.mu
      (Honest.value e 21 z.2) p.x (varyNK p fix u p.x)
    (realArithNK e a t actOf).body d rawP (17 + k) j =
      V2.ZK5.Concrete.Fibre.Base.proj (Fin.ofNat 5 j) (sentAt p3 y2 last ⟨k, hk⟩ ⟨j / 5, by omega⟩) := by
  intro z p3 p act fix u y2 last
  unfold realArithNK; dsimp only
  rw [ite_eq_left (by omega : 17 + k ≤ 30), ite_eq_right (by omega : 17 + k ≠ 16),
      ite_eq_left (by omega : 17 + k < 27)]
  have hkfin : Fin.ofNat 10 (17 + k - 17) = ⟨k, hk⟩ := Fin.ext (by
    change (17 + k - 17) % 10 = k; rw [Nat.add_sub_cancel_left]; exact Nat.mod_eq_of_lt hk)
  have hjfin : Fin.ofNat 27 (j / 5) = ⟨j / 5, by omega⟩ := Fin.ext (Nat.mod_eq_of_lt (by omega))
  rw [hkfin, hjfin]; rfl

private theorem realArithNK_body_sumcheck_eq
    (e : Fin orderF ≃ F) (a : V2.ZK3.Campaign.Seeded.Online.Input) (t : IOP.Witness M)
    (actOf : ActiveFnNK) (d : Observer.Expansion) (rawP : Prefix)
    (k : ℕ) (hk : k < 10) (j : ℕ) (hj : j < 135)
    (p3 : V2.ZK3.Concrete.Points) (hp3 : p3 = Wire.points e (challenges rawP))
    (p : V2.ZK5.Concrete.Points) (hp : p = pointsNK e (challenges rawP))
    (fix : FixedNK) (hfix : fix = realFixedNK e t (X d) rawP (actOf (X d) (copyCh e rawP)))
    (u : V2Model.NK.Privacy.BalancedNK p)
    (hu : u = V2.NKWallet.Mask.RealArithNK.correctedNK p (takeNK (Ydraw e d)))
    (y2 : V F 270) (hy2 : y2 = messageNK p a.statement fix (Honest.value e 21 (challenges rawP).2) u)
    (last : F) (hlast : last = terminalAtNK a.statement fix.z fix.theta fix.y fix.mu
      (Honest.value e 21 (challenges rawP).2) p.x (varyNK p fix u p.x)) :
    (realArithNK e a t actOf).body d rawP (17 + k) j =
      V2.ZK5.Concrete.Fibre.Base.proj (Fin.ofNat 5 j) (sentAt p3 y2 last ⟨k, hk⟩ ⟨j / 5, by omega⟩) := by
  subst hp3 hp hfix hu hy2 hlast
  exact realArithNK_body_sumcheck e a t actOf d rawP k hk j hj

private theorem proj3_eq_proj5 (c : Fin 5) (x : F) :
    V2.ZK3.Concrete.Fibre.Base.proj c x = V2.ZK5.Concrete.Fibre.Base.proj c x := rfl

private theorem pointsNK_x (e : Fin orderF ≃ F) (z : Honest.Trial.Pool) :
    (pointsNK e z).x = (Wire.points e z).x := rfl

attribute [local irreducible] encF sentAt messageNK interp28 sumcheckRoundEval semAbsorbSampleStep
  terminalAtNK maskEval Payment.openedAt fullTraceNK pointsNK realArithNK

/-- Exact induction for `sumcheckTrace` against `logOfNK` slots `51..81` (rows `17..26`). -/
theorem sumcheckTrace_eq_logNK
    (H : V2.MultiRho3.Hash) (a : V2.ZK3.Campaign.Seeded.Online.Input) (s : Digest) (i : Fin 8)
    (t : IOP.Witness M) (actOf : ActiveFnNK) (hv : ValidPaymentRowsNK a.statement t actOf)
    (W : Coins)
    (hW : W.expansion i = layoutNK (fun j => expansionWord H a.bytes (H (List.ofFn a.bytes.bytes)) s (i, j)))
    (ok : usable e₀ (layoutNK (fun j => expansionWord H a.bytes (H (List.ofFn a.bytes.bytes)) s (i, j))))
    (L : V2.ZK3.Campaign.Seeded.Online.Log) (hL : L = logOfNK e₀ (pin8Oracle H) ⟨a.bytes, realArithNK e₀ a t actOf⟩ W)
    (cols : f5w24_prover.ColumnsRef)
    (a1 a2 d_rows d_coeffs : Array Quintic 1024#usize)
    (wf : Fin 17 → F)
    (hbase_row : ∀ (c : Fin 27) (r : Fin 1024),
      let raw := fun k => expansionWord H a.bytes (H (List.ofFn a.bytes.bytes)) s (i, k)
      absM31 ((cols.base.val[c.val]'(by rw [cols.base.property]; exact c.isLt)).val[r.val]'(by
        rw [(cols.base.val[c.val]'(by rw [cols.base.property]; exact c.isLt)).property]; exact r.isLt)) =
        (V2.NKWallet.Mask.RealArithNK.freeMapNK (X (layoutNK raw)) + t) c (Payment.rowOrder r))
    (ha1_row : ∀ j : Fin 1024, a1.val[j.val]'(by rw [a1.property]; exact j.isLt) =
      cols.h1.val[(Payment.swapDigits j).val]'(by rw [cols.h1.property]; exact (Payment.swapDigits j).isLt))
    (ha2_row : ∀ j : Fin 1024, a2.val[j.val]'(by rw [a2.property]; exact j.isLt) =
      cols.h2.val[(Payment.swapDigits j).val]'(by rw [cols.h2.property]; exact (Payment.swapDigits j).isLt))
    (hd_exact : ∀ r : Fin 1024,
      absF (d_rows.val[r.val]'(by rw [d_rows.property]; exact r.isLt)) =
        if r.val = 960 then
          (drawAt H a.bytes s i ⟨2048 + r.val, by omega⟩).get (allRowsNK H a.bytes s i ok _) -
            ∑ u ∈ Finset.univ.filter (fun u : Fin 1024 => !isActiveMask24NK u.val),
              (drawAt H a.bytes s i ⟨2048 + u.val, by omega⟩).get (allRowsNK H a.bytes s i ok _)
        else (drawAt H a.bytes s i ⟨2048 + r.val, by omega⟩).get (allRowsNK H a.bytes s i ok _))
    (hd_coeff : ∀ j : Fin 1024,
      d_coeffs.val[j.val]'(by rw [d_coeffs.property]; exact j.isLt) =
        d_rows.val[(Payment.swapDigits j).val]'(by rw [d_rows.property]; exact (Payment.swapDigits j).isLt))
    (hj0 : ∀ j : Fin 1024,
      let raw := fun k => expansionWord H a.bytes (H (List.ofFn a.bytes.bytes)) s (i, k)
      jointVecNK e₀ (layoutNK raw) (actOf (X (layoutNK raw)) (copyCh e₀ (replies L i))) (atCol 0 j) =
        absF (a1.val[j.val]'(by rw [a1.property]; exact j.isLt)))
    (hj1 : ∀ j : Fin 1024,
      let raw := fun k => expansionWord H a.bytes (H (List.ofFn a.bytes.bytes)) s (i, k)
      jointVecNK e₀ (layoutNK raw) (actOf (X (layoutNK raw)) (copyCh e₀ (replies L i))) (atCol 1 j) =
        absF (a2.val[j.val]'(by rw [a2.property]; exact j.isLt)))
    (hlive : live12 e₀ W L i)
    (hwf :
      (∀ m : Fin 10, wf ⟨m.val, by omega⟩ = scalar e₀ (replies L i) (17 + 3 * m.val)) ∧
      wf 10 = scalar e₀ (replies L i) 47 ∧
      wf 11 = scalar e₀ (replies L i) 50 ∧
      wf 12 = scalar e₀ (replies L i) 14 ∧
      wf 13 = scalar e₀ (replies L i) 2 ∧
      wf 14 = scalar e₀ (replies L i) 5 ∧
      wf 15 = scalar e₀ (replies L i) 8 ∧
      wf 16 = scalar e₀ (replies L i) 11) :
    let df : Fin 1024 → F := fun j => absF (d_coeffs.val[j.val]'(by rw [d_coeffs.property]; exact j.isLt))
    ∀ (k : ℕ) (hk : k ≤ 10),
      let tr := sumcheckTrace (V2.Coupling.block ∘ H) cols df (terminalNK a.statement) wf
        (V2.Coupling.block (replies L i 51)) k hk
      tr.1 = V2.Coupling.block (replies L i ⟨51 + 3 * k, by omega⟩) ∧
      tr.2.1 = (List.range k).flatMap (fun r => Wire.frame L i (1 + 3 * (17 + r)) 34) ∧
      ∀ j : Fin k, tr.2.2 j = scalar e₀ (replies L i) (53 + 3 * j.val) := by
  intro df
  let req : V2.ZK3.Campaign.Seeded.Online.Request := ⟨a.bytes, realArithNK e₀ a t actOf⟩
  let raw := fun k => expansionWord H a.bytes (H (List.ofFn a.bytes.bytes)) s (i, k)
  let rawP := replies L i
  let z := challenges rawP
  let p3 := Wire.points e₀ z
  let p := pointsNK e₀ z
  let act := actOf (X (layoutNK raw)) (copyCh e₀ rawP)
  let fix := realFixedNK e₀ t (X (layoutNK raw)) rawP act
  let u := V2.NKWallet.Mask.RealArithNK.correctedNK p (takeNK (Ydraw e₀ (layoutNK raw)))
  have heta : wf 11 = Honest.value e₀ 21 z.2 :=
    hwf.2.2.1.trans (value21_eq_scalar50 rawP).symm
  have hcopy : V2.Prover7.copyCoins wf = fix.z := by
    have h13 : wf 13 = scalar e₀ rawP 2 := hwf.2.2.2.2.1
    have h14 : wf 14 = scalar e₀ rawP 5 := hwf.2.2.2.2.2.1
    have h15 : wf 15 = scalar e₀ rawP 8 := hwf.2.2.2.2.2.2.1
    have h16 : wf 16 = scalar e₀ rawP 11 := hwf.2.2.2.2.2.2.2
    show ((wf 13, wf 14), wf 15, wf 16) = ((scalar e₀ rawP 2, scalar e₀ rawP 5), scalar e₀ rawP 8, scalar e₀ rawP 11)
    rw [h13, h14, h15, h16]
  have heqpt : V2.Prover7.equalityPoint wf = fix.y := by
    funext m; exact hwf.1 m
  have hth : wf 12 = fix.theta := hwf.2.2.2.1
  have hmu : wf 10 = fix.mu := hwf.2.1
  have hint_eq : sumcheckIntegrand cols df (terminalNK a.statement) wf =
      summandNK a.statement (fullTraceNK p fix u) fix.z fix.theta fix.y fix.mu
        (Honest.value e₀ 21 z.2) := by
    funext q
    unfold sumcheckIntegrand summandNK terminalAtNK
    have hmask : maskEval df q = Payment.openedAt (fullTraceNK p fix u) q 3 29 :=
      d_coeffs_maskEval_eq_fullTraceNK H a.bytes s i ok d_rows d_coeffs hd_exact hd_coeff p fix q
    have hterm :
        terminalNK a.statement (fun i c => mleEval (colsEval cols c)
          (if i.val = 0 then q else if i.val = 1 then succPointF q else xor12PointF q)) q wf =
          rowTermNK a.statement (fullTraceNK p fix u) fix.z fix.theta fix.y q +
            helperTermNK (fullTraceNK p fix u) fix.mu q := by
      change terminalNK a.statement (fun i c => mleEval (colsEval cols c) (V2.Prover7.shift q i)) q wf = _
      rw [V2.Prover7.openings]
      unfold V2.Prover7.firstThree
      rw [terminalNK_opened, hcopy, hth, heqpt, hmu]
      exact terminalNK_congr_lt29 a.statement (V2.Prover7.fromCols cols) (fullTraceNK p fix u)
        (fun c hc r => fromCols_eq_fullTraceNK_lt29 H a s i t actOf rawP p cols a1 a2
          hbase_row ha1_row ha2_row hj0 hj1 c hc r) fix.z fix.theta fix.y fix.mu q
    exact congrArg₂ (· + ·) hmask (congrArg₂ (· * ·) heta hterm)
  have hind : Payment.Individual
      (summandNK a.statement (fullTraceNK p fix u) fix.z fix.theta fix.y fix.mu
        (Honest.value e₀ 21 z.2)) :=
    individualNK _ _ _ _ _ _ _
  have hpx : ∀ m : Fin 10, p.x m = scalar e₀ rawP (53 + 3 * m.val) := by
    intro m
    have h1 : p.x m = (Wire.points e₀ z).x m := congrFun (pointsNK_x e₀ z) m
    rw [h1]
    exact points_x_eq_scalar rawP m
  intro k
  induction k with
  | zero =>
    intro hk
    have h0 : sumcheckTrace (V2.Coupling.block ∘ H) cols df (terminalNK a.statement) wf
        (V2.Coupling.block (replies L i 51)) 0 hk = (V2.Coupling.block (replies L i 51), [], Fin.elim0) := by
      unfold sumcheckTrace; rfl
    rw [h0]
    exact ⟨rfl, rfl, fun j => Fin.elim0 j⟩
  | succ k ih =>
    intro hk
    obtain ⟨hst_k, hbs_k, hpref_k⟩ := ih (by omega)
    have hsh : Exchange.shape (17 + k) = some ([2], 540) := by
      unfold Exchange.shape
      rw [ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega),
          ite_eq_left (by omega)]
    have hstep_log :
        let recB : Bytes := [2] ++ le32 540 ++ V2.ZK3.Campaign.Seeded.Online.body req W L i (17 + k) 540
        let step := semAbsorbSampleStep (V2.Coupling.block ∘ H) (17 + k) recB
          (V2.Coupling.block (replies L i ⟨3 * (17 + k), by omega⟩))
          (sumcheckTrace (V2.Coupling.block ∘ H) cols df (terminalNK a.statement) wf
            (V2.Coupling.block (replies L i 51)) k (by omega)).2.1
        step.1 = V2.Coupling.block (replies L i ⟨3 * (17 + k) + 3, by omega⟩) ∧
        step.2.1 = (sumcheckTrace (V2.Coupling.block ∘ H) cols df (terminalNK a.statement) wf
            (V2.Coupling.block (replies L i 51)) k (by omega)).2.1 ++ Wire.frame L i (1 + 3 * (17 + k)) 34 ∧
        step.2.2 = scalar e₀ (replies L i) (2 + 3 * (17 + k)) := by
      have hl' : live12 e₀ W (logOfNK e₀ (pin8Oracle H) req W) i := by rw [← hL]; exact hlive
      have hs := semAbsorbSampleStep_eq_logNK H a t actOf hv W i hl' (17 + k) (by omega)
        [2] 540 hsh (sumcheckTrace (V2.Coupling.block ∘ H) cols df (terminalNK a.statement) wf
          (V2.Coupling.block (replies L i 51)) k (by omega)).2.1
      dsimp only at hs
      rw [← hL] at hs
      exact hs
    let f := summandNK a.statement (fullTraceNK p fix u) fix.z fix.theta fix.y fix.mu
      (Honest.value e₀ 21 z.2)
    have ht29 : ∀ r, fix.t 29 r = 0 := by
      intro r
      change V2.NKWallet.Mask.RealArithNK.realTraceNK t (X (layoutNK raw)) act 29 r = 0
      unfold V2.NKWallet.Mask.RealArithNK.realTraceNK
      rw [dite_eq_right (by decide : ¬ (29 : IOP.Col).val < 27),
        ite_eq_right (by decide : (29 : IOP.Col).val ≠ 27),
        ite_eq_right (by decide : (29 : IOP.Col).val ≠ 28)]
    have hf_eq : (fun pt => terminalAtNK a.statement fix.z fix.theta fix.y fix.mu
        (Honest.value e₀ 21 z.2) pt (varyNK p fix u pt)) = f :=
      funext (terminalAtNK_varyNK_eq a.statement p fix ht29 u _)
    let y2 := messageNK p a.statement fix (Honest.value e₀ 21 z.2) u
    let last := terminalAtNK a.statement fix.z fix.theta fix.y fix.mu
      (Honest.value e₀ 21 z.2) p.x (varyNK p fix u p.x)
    have hpx3 : p.x = p3.x := pointsNK_x e₀ z
    have hy2 : y2 = Payment.coefficients p3.x f := by
      unfold y2; rw [messageNK_eq_coefficients, hf_eq, hpx3]
    have hlast : last = f p3.x := by rw [← hpx3]; exact congrFun hf_eq p.x
    have hpref_eq : (sumcheckTrace (V2.Coupling.block ∘ H) cols df (terminalNK a.statement) wf
        (V2.Coupling.block (replies L i 51)) k (by omega)).2.2 = fun j : Fin k => p3.x ⟨j.val, by omega⟩ := by
      funext j; rw [hpref_k j, ← hpx3, hpx ⟨j.val, by omega⟩]
    let vals : Fin 28 → F := fun t =>
      sumcheckRoundEval cols df (terminalNK a.statement) wf k (by omega)
        (sumcheckTrace (V2.Coupling.block ∘ H) cols df (terminalNK a.statement) wf
          (V2.Coupling.block (replies L i 51)) k (by omega)).2.2 (t.val : F)
    let qpoly := Payment.partialPoly hind ⟨k, by omega⟩ (V2.Sound.prefixAt ⟨k, by omega⟩ p3.x)
    have hvals_eq : ∀ t : Fin 28, vals t = qpoly.val.eval (t.val : F) := fun t => by
      simp only [vals, hpref_eq]
      exact sumcheckRoundEval_eq_partialPoly_nk cols df (terminalNK a.statement) wf f hind
        hint_eq p3.x k (by omega) (t.val : F)
    have hcoeff_eq : ∀ j : Fin 28, interp28 vals j = qpoly.val.coeff j.val :=
      interp28_eq_poly_coeff_nk qpoly.val qpoly.property vals hvals_eq
    have hrec := (V2.ZK3.Campaign.Seeded.Online.Wire.recoverRounds p3 hind ⟨k, by omega⟩).2
    have hsent : ∀ m : Fin 27,
        (if m.val = 0 then interp28 vals 0 else interp28 vals ⟨m.val + 1, by omega⟩) =
          sentAt p3 y2 last ⟨k, by omega⟩ m := by
      intro m
      unfold sentAt
      by_cases hm0 : m.val = 0
      · rw [ite_eq_left hm0, ite_eq_left hm0, hcoeff_eq 0, hy2, hlast]
        exact hrec.symm
      · rw [ite_eq_right hm0, ite_eq_right hm0, hcoeff_eq ⟨m.val + 1, by omega⟩, hy2,
          Payment.recovers p3.x hind]
        have hround : Payment.roundAt ⟨27 * k + m.val, by omega⟩ = ⟨k, by omega⟩ := by
          apply Fin.ext; simp only [Payment.roundAt]; omega
        have hmod : (27 * k + m.val) % 27 = m.val := by omega
        simp only [hround, hmod]; rfl
    have hpayload :
        encF (interp28 vals 0) ++ (List.ofFn (fun j : Fin 26 => encF (interp28 vals ⟨j.val + 2, by omega⟩))).flatten =
          V2.ZK3.Campaign.Seeded.Online.body req W L i (17 + k) 540 := by
      have hlhs : encF (interp28 vals 0) ++ (List.ofFn (fun j : Fin 26 => encF (interp28 vals ⟨j.val + 2, by omega⟩))).flatten =
          (List.ofFn (fun m : Fin 27 => encF (sentAt p3 y2 last ⟨k, by omega⟩ m))).flatten := by
        have hcons : (List.ofFn (fun m : Fin 27 => encF (sentAt p3 y2 last ⟨k, by omega⟩ m))) =
            encF (sentAt p3 y2 last ⟨k, by omega⟩ 0) ::
              List.ofFn (fun j : Fin 26 => encF (sentAt p3 y2 last ⟨k, by omega⟩ j.succ)) :=
          List.ofFn_succ
        rw [hcons, List.flatten_cons]
        refine congrArg₂ (· ++ ·) ?_ ?_
        · have h0 := hsent 0; simp only [Fin.val_zero, ite_true] at h0; exact congrArg encF h0
        · apply congrArg List.flatten; apply congrArg List.ofFn; funext j
          have hj : interp28 vals ⟨j.val + 2, by omega⟩ = sentAt p3 y2 last ⟨k, by omega⟩ j.succ := by
            have h1 := hsent j.succ
            simp only [Fin.val_succ, Nat.succ_ne_zero, ite_false] at h1
            exact h1
          exact congrArg encF hj
      rw [hlhs, flatten_encF_eq_words]
      have hbody : V2.ZK3.Campaign.Seeded.Online.body req W L i (17 + k) 540 =
          V2.ZK3.Campaign.Seeded.Online.words req W L i (17 + k) 135 := by
        unfold V2.ZK3.Campaign.Seeded.Online.body
        rw [ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega)]
      rw [hbody, V2.ZK3.Campaign.Seeded.Online.words]
      apply congrArg List.flatten
      apply congrArg List.ofFn
      funext j
      have hreal : (realArithNK e₀ a t actOf).body (W.expansion i) (replies L i) (17 + k) j.val =
          V2.ZK5.Concrete.Fibre.Base.proj (Fin.ofNat 5 j.val) (sentAt p3 y2 last ⟨k, by omega⟩ ⟨j.val / 5, by omega⟩) := by
        have hW' : W.expansion i = layoutNK raw := hW
        rw [hW']
        exact realArithNK_body_sumcheck_eq e₀ a t actOf (layoutNK raw) rawP k (by omega) j.val j.isLt
          p3 rfl p rfl fix rfl u rfl y2 rfl last rfl
      rw [proj3_eq_proj5]
      exact congrArg (fun m : M => le32 m.val) hreal.symm
    let prev := sumcheckTrace (V2.Coupling.block ∘ H) cols df (terminalNK a.statement) wf
      (V2.Coupling.block (replies L i 51)) k (by omega)
    have hsucc := sumcheckTrace_step_nk (V2.Coupling.block ∘ H) cols df (terminalNK a.statement) wf
      (V2.Coupling.block (replies L i 51)) k hk prev.1 prev.2.1 prev.2.2 rfl
      (V2.ZK3.Campaign.Seeded.Online.body req W L i (17 + k) 540) hpayload
    have hidx51 : (⟨51 + 3 * k, by omega⟩ : Fin 245) = ⟨3 * (17 + k), by omega⟩ := Fin.ext (by dsimp; omega)
    have hidx54 : (⟨51 + 3 * (k + 1), by omega⟩ : Fin 245) = ⟨3 * (17 + k) + 3, by omega⟩ := Fin.ext (by dsimp; omega)
    have hst_k' : prev.1 = V2.Coupling.block (replies L i ⟨3 * (17 + k), by omega⟩) := hst_k.trans (by rw [hidx51])
    dsimp only
    rw [hsucc]
    dsimp only
    rw [hst_k']
    refine ⟨?_, ?_, ?_⟩
    · rw [hidx54]; exact hstep_log.1
    · rw [hstep_log.2.1, hbs_k, List.range_succ, List.flatMap_append, List.flatMap_cons,
          List.flatMap_nil, List.append_nil]
    · intro j
      by_cases hj : j.val < k
      · rw [dite_eq_left hj]; exact hpref_k ⟨j.val, hj⟩
      · rw [dite_eq_right hj, hstep_log.2.2]
        have hjk : j.val = k := by omega
        rw [hjk]; congr 1; omega

#print axioms terminalNK_opened
#print axioms d_coeffs_maskEval_eq_fullTraceNK
#print axioms sem_header_eq_pin8
#print axioms semInitStateNK_eq_log
#print axioms semAbsorbSampleStep_eq_logNK
#print axioms cubeSumF_eq_body16NK
#print axioms sumcheckTrace_eq_logNK
end V2.NKWallet.Join.ArithCommitLogNK
