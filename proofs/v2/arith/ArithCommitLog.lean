import ArithCommitMath
import CommitHelpersRefine
import Referee.XCost2Probe

noncomputable section
namespace V2.Coupling.Fifteen.Arith

open Aeneas Aeneas.Std AspisV2Prover V2.Sound V2.Sound.IOP V2.Sound.RO V2.Sound.RO.Exchange
open V2.ProverRefine2 V2.ProverRefine3 V2.ProverRefine4 V2.ProverRefine5
open V2.ZK3 V2.ZK3.Honest V2.ZK3.Hybrid.Lazy V2.ZK3.Concrete
open V2.ZK3.Campaign.Seeded V2.ZK3.Campaign.Seeded.Online
open V2.ZK3.Campaign.Seeded.Online.Wire V2.ZK3.Campaign.Seeded.Online.Wire.Joint
open V2.Coupling.Fifteen V2.Coupling.R3.FieldOrder V2.Helper3 V2.MultiRho3
open Forest.Derivation.Extended.Schedule
open aspis_core.field aspis_core.field.quintic
open scoped Classical V2.Sound.Concrete

set_option autoImplicit false
set_option maxRecDepth 4096
set_option maxHeartbeats 1200000

local notation "e₀" => V2.Cost2.v2EquivF_comp

/-! ### 0. Tiny transparent coordinate projections before `local irreducible` -/

theorem reduce_sampleBasis_eq_e0 (v : Digest) :
    RO.reduce sampleBasis v = RO.reduce e₀ v := by
  have hsb : sampleBasis = V2.Sound.GeomDec.baseP5Equiv.trans Payload.quinticBasis.symm := by
    apply Equiv.symm_bijective.injective
    apply Equiv.ext; intro x; apply Fin.ext
    change (@finFunctionFinEquiv p 5
        (fun i : Fin 5 => (ZMod.finEquiv p).symm (Payload.quinticBasis x i))).val =
      (V2.Sound.GeomDec.baseP5Equiv.symm (Payload.quinticBasis x)).val
    rw [finFunctionFinEquiv_apply]
    change (∑ i : Fin 5, ((ZMod.finEquiv p).symm (Payload.quinticBasis x i)).val * p ^ i.val) =
      V2.Sound.GeomDec.digits5ToNat (Payload.quinticBasis x)
    unfold V2.Sound.GeomDec.digits5ToNat
    simp only [Fin.sum_univ_succ, Fin.val_zero, Fin.val_succ, Finset.univ_eq_empty,
      Finset.sum_empty, add_zero]
    have hval : ∀ z : M, ((ZMod.finEquiv p).symm z).val = z.val := fun _ => rfl
    simp only [hval,
      show Fin.succ (0 : Fin 4) = (1 : Fin 5) from rfl,
      show (Fin.succ (0 : Fin 3)).succ = (2 : Fin 5) from rfl,
      show (Fin.succ (0 : Fin 2)).succ.succ = (3 : Fin 5) from rfl,
      show (Fin.succ (0 : Fin 1)).succ.succ.succ = (4 : Fin 5) from rfl]
    ring
  have heq : (finCongr V2.Cost2.orderF_eq_p5).trans sampleBasis = e₀ := by
    apply Equiv.ext; intro i
    rw [V2.Cost2.Referee.v2EquivF_comp_eq_v2EquivFDec i]
    simp only [Equiv.trans_apply, hsb]
    rfl
  rw [← heq]
  unfold RO.reduce
  simp only [Equiv.trans_apply]
  apply congrArg sampleBasis
  apply Fin.ext
  change v.val % (p ^ 5) = v.val % RO.orderF
  rw [V2.Cost2.orderF_eq_p5]

theorem points_x_eq_scalar (raw : Prefix) (m : Fin 10) :
    (Wire.points e₀ (challenges raw)).x m = scalar e₀ raw (53 + 3 * m.val) := by
  unfold Wire.points Trial.pointsOf Trial.remaining challenges scalar
  apply congrArg (RO.reduce e₀)
  apply congrArg raw
  apply Fin.ext
  unfold Forest.Derivation.Extended.Schedule.number Forest.Derivation.Extended.Schedule.ordinary
  change (if m.val < 10 then 53 + 3 * m.val else _) = (53 + 3 * m.val) % 245
  rw [ite_eq_left m.isLt]
  exact (Nat.mod_eq_of_lt (by omega)).symm

theorem value21_eq_scalar50 (raw : Prefix) :
    Honest.value e₀ 21 (challenges raw).2 = scalar e₀ raw 50 := by
  unfold Honest.value challenges scalar
  change RO.reduce e₀ (raw (Forest.Derivation.Extended.Schedule.ordinary ⟨21, by decide⟩)) =
    RO.reduce e₀ (raw (Fin.ofNat 245 50))
  apply congrArg (RO.reduce e₀)
  exact congrArg raw (by decide)

theorem permSeed_expansion (H : MultiRho3.Hash) (a : Forest.Derivation.Public) (s : Digest) (i : Fin 8) :
    (permSeed R3.FieldOrder.layout e₀ a (H (List.ofFn a.bytes)) H s).expansion i =
      layout (fun j => expansionWord H a (H (List.ofFn a.bytes)) s (i, j)) := rfl

attribute [local irreducible] Concrete.column Concrete.blocks Concrete.corrected Concrete.full
  Concrete.freeMap Concrete.displacement Concrete.balance Trial.model Trial.pointsOf Online.next
  Wire.points permSeed MultiRho3.logOf fullMerkleLayer sumcheckTrace drawAt

/-! ### 1. Exact log helpers for slots `0..82` -/

theorem sem_header_eq :
    ProverRefine2.bytes r1_wire.DOMAIN.val ++ ProverRefine2.bytes f5w24_format.DOMAIN_TAG.val ++
      [0] ++ le32 2037 = Exchange.header := by
  rw [r1_wire.DOMAIN, f5w24_format.DOMAIN_TAG]
  rfl

theorem needed_lt_99 (e : Fin orderF ≃ F) (w : Coins) (l : Log) (i : Fin 8)
    (hlive : Online.live e w l i) (t : ℕ) (ht : t < 99) :
    Online.needed e w l i t := by
  refine ⟨hlive, fun j hj => by omega, fun h => by omega, fun h => by omega, fun h => by omega⟩

theorem replies_logOf_eq
    (H : V2.MultiRho3.Hash) (a : Online.Input) (t : IOP.Witness M) (actOf : ActiveFn)
    (hv : ValidPayment a t actOf) (W : Coins) (i : Fin 8)
    (j : Fin 245) (b : Bytes)
    (hnext : Online.next e₀ ⟨a.bytes, realArith e₀ a t actOf⟩ W
      (MultiRho3.logOf e₀ H ⟨a.bytes, realArith e₀ a t actOf⟩ W) (.inr (i, j)) = some b) :
    let L := MultiRho3.logOf e₀ H ⟨a.bytes, realArith e₀ a t actOf⟩ W
    replies L i j = H b ∧ Wire.keyAt L (.inr (i, j)) = b := by
  intro L
  have hfix := logOf_fixpoint e₀ H a t actOf hv W (.inr (i, j))
  dsimp only at hfix
  rw [hnext] at hfix
  simp only [Option.map_some] at hfix
  change L (.inr (i, j)) = some (b, H b) at hfix
  exact ⟨by unfold replies answer; rw [hfix]; rfl, by unfold Wire.keyAt; rw [hfix]; rfl⟩

theorem semInitState_eq_log
    (H : V2.MultiRho3.Hash) (a : Online.Input) (t : IOP.Witness M) (actOf : ActiveFn)
    (hv : ValidPayment a t actOf) (W : Coins) (i : Fin 8)
    (hlive : Online.live e₀ W (MultiRho3.logOf e₀ H ⟨a.bytes, realArith e₀ a t actOf⟩ W) i)
    (pub_bytes : alloc.vec.Vec U8)
    (hpub_bytes : ProverRefine2.bytes pub_bytes.val = List.ofFn a.bytes.bytes) :
    let L := MultiRho3.logOf e₀ H ⟨a.bytes, realArith e₀ a t actOf⟩ W
    semInitState (block ∘ H) (alloc.vec.Vec.deref pub_bytes) (block (root L i 0)) =
      block (replies L i 0) := by
  intro L
  have hlen : (alloc.vec.Vec.deref pub_bytes).val.length = 2037 := by
    have h1 : (ProverRefine2.bytes pub_bytes.val).length = pub_bytes.val.length := by
      simp [ProverRefine2.bytes]
    rw [alloc.vec.Vec.deref, Slice.from_val, ← h1, hpub_bytes, List.length_ofFn]
  have hkey : Online.next e₀ ⟨a.bytes, realArith e₀ a t actOf⟩ W L (.inr (i, 0)) =
      some (initialKey a.bytes ++ octets (root L i 0)) := by
    rw [Online.next, Fin.val_zero, ite_eq_left (needed_lt_99 e₀ W L i hlive 0 (by decide))]
    unfold Online.transcript
    simp only [Fin.val_zero, operation]
    rfl
  obtain ⟨hrep, _⟩ := replies_logOf_eq H a t actOf hv W i 0 _ hkey
  change semInitState (block ∘ H) (alloc.vec.Vec.deref pub_bytes) (block (root L i 0)) = block (replies L i 0)
  rw [hrep]
  unfold semInitState
  rw [hlen]
  simp only [Function.comp_apply, alloc.vec.Vec.deref, Slice.from_val, hpub_bytes, roundtrip]
  apply congrArg (fun bs => block (H bs))
  rw [initialKey, ← sem_header_eq]

theorem semAbsorbSampleStep_eq_log
    (H : V2.MultiRho3.Hash) (a : Online.Input) (t : IOP.Witness M) (actOf : ActiveFn)
    (hv : ValidPayment a t actOf) (W : Coins) (i : Fin 8)
    (hlive : Online.live e₀ W (MultiRho3.logOf e₀ H ⟨a.bytes, realArith e₀ a t actOf⟩ W) i)
    (r : ℕ) (hr : r < 27) (tag : Bytes) (n : ℕ) (hsh : Exchange.shape r = some (tag, n))
    (bs : Bytes) :
    let req : Online.Request := ⟨a.bytes, realArith e₀ a t actOf⟩
    let L := MultiRho3.logOf e₀ H req W
    let recB : Bytes := tag ++ le32 n ++ Online.body req W L i r n
    let step := semAbsorbSampleStep (block ∘ H) r recB (block (replies L i ⟨3 * r, by omega⟩)) bs
    step.1 = block (replies L i ⟨3 * r + 3, by omega⟩) ∧
    step.2.1 = bs ++ Wire.frame L i (1 + 3 * r) 34 ∧
    step.2.2 = scalar e₀ (replies L i) (2 + 3 * r) := by
  intro req L recB step
  -- Slot `1 + 3*r`: absorb row `r`
  have hop1 : operation (Online.stops e₀ (replies L i)) (1 + 3 * r) = Op.absorb r := by
    unfold operation
    rw [ite_eq_right (by omega), ite_eq_left (by omega)]
    have hm : (1 + 3 * r - 1) % 3 = 0 := by omega
    have hd : (1 + 3 * r - 1) / 3 = r := by omega
    rw [hm, hd]; rfl
  have hpar1 : parentAt (Online.stops e₀ (replies L i)) (1 + 3 * r) = 3 * r := by
    unfold parentAt beginAt
    rw [ite_eq_left (by omega), ite_eq_left (by omega)]
    have hm : (1 + 3 * r - 1) % 3 = 0 := by omega
    rw [hm, ite_eq_right (by decide : ¬ 0 = 2)]; omega
  have hnext1 : Online.next e₀ req W L (.inr (i, ⟨1 + 3 * r, by omega⟩)) =
      some (octets (replies L i ⟨3 * r, by omega⟩) ++ [0, (160 + r).toUInt8] ++ recB) := by
    rw [Online.next, ite_eq_left (needed_lt_99 e₀ W L i hlive (1 + 3 * r) (by omega))]
    unfold Online.transcript
    dsimp only
    rw [dite_eq_right (by omega), hop1]
    dsimp only
    rw [hsh, Option.map_some]
    have hidx : (⟨parentAt (Online.stops e₀ (replies L i)) (1 + 3 * r),
        (Forest.Derivation.Extended.Schedule.backwards _ _ (by omega)).trans (by omega)⟩ : Fin 245) =
        ⟨3 * r, by omega⟩ := Fin.ext hpar1
    rw [hidx]; simp only [recB, List.append_assoc]
  obtain ⟨hrep1, hkey1⟩ := replies_logOf_eq H a t actOf hv W i ⟨1 + 3 * r, by omega⟩ _ hnext1
  -- Slot `2 + 3*r`: challenge readAt [1]
  have hop2 : operation (Online.stops e₀ (replies L i)) (2 + 3 * r) = Op.readAt [1] := by
    unfold operation
    rw [ite_eq_right (by omega), ite_eq_left (by omega)]
    have hm : (2 + 3 * r - 1) % 3 = 1 := by omega
    rw [hm]; rfl
  have hpar2 : parentAt (Online.stops e₀ (replies L i)) (2 + 3 * r) = 1 + 3 * r := by
    unfold parentAt beginAt
    rw [ite_eq_left (by omega), ite_eq_left (by omega)]
    have hm : (2 + 3 * r - 1) % 3 = 1 := by omega
    rw [hm, ite_eq_right (by decide : ¬ 1 = 2)]; omega
  have hnext2 : Online.next e₀ req W L (.inr (i, ⟨2 + 3 * r, by omega⟩)) =
      some (octets (replies L i ⟨1 + 3 * r, by omega⟩) ++ [1]) := by
    rw [Online.next, ite_eq_left (needed_lt_99 e₀ W L i hlive (2 + 3 * r) (by omega))]
    unfold Online.transcript; dsimp only
    rw [dite_eq_right (by omega), hop2]
    have hidx : (⟨parentAt (Online.stops e₀ (replies L i)) (2 + 3 * r),
        (Forest.Derivation.Extended.Schedule.backwards _ _ (by omega)).trans (by omega)⟩ : Fin 245) =
        ⟨1 + 3 * r, by omega⟩ := Fin.ext hpar2
    rw [hidx]
  obtain ⟨hrep2, _⟩ := replies_logOf_eq H a t actOf hv W i ⟨2 + 3 * r, by omega⟩ _ hnext2
  -- Slot `3 + 3*r`: next state readAt [2]
  have hop3 : operation (Online.stops e₀ (replies L i)) (3 * r + 3) = Op.readAt [2] := by
    unfold operation
    rw [ite_eq_right (by omega), ite_eq_left (by omega)]
    have hm : (3 * r + 3 - 1) % 3 = 2 := by omega
    rw [hm]; rfl
  have hpar3 : parentAt (Online.stops e₀ (replies L i)) (3 * r + 3) = 1 + 3 * r := by
    unfold parentAt beginAt
    rw [ite_eq_left (by omega), ite_eq_left (by omega)]
    have hm : (3 * r + 3 - 1) % 3 = 2 := by omega
    rw [hm, ite_eq_left rfl]; omega
  have hnext3 : Online.next e₀ req W L (.inr (i, ⟨3 * r + 3, by omega⟩)) =
      some (octets (replies L i ⟨1 + 3 * r, by omega⟩) ++ [2]) := by
    rw [Online.next, ite_eq_left (needed_lt_99 e₀ W L i hlive (3 * r + 3) (by omega))]
    unfold Online.transcript; dsimp only
    rw [dite_eq_right (by omega), hop3]
    have hidx : (⟨parentAt (Online.stops e₀ (replies L i)) (3 * r + 3),
        (Forest.Derivation.Extended.Schedule.backwards _ _ (by omega)).trans (by omega)⟩ : Fin 245) =
        ⟨1 + 3 * r, by omega⟩ := Fin.ext hpar3
    rw [hidx]
  obtain ⟨hrep3, _⟩ := replies_logOf_eq H a t actOf hv W i ⟨3 * r + 3, by omega⟩ _ hnext3
  -- Assemble all three outputs
  have hfin1 : Fin.ofNat 245 (1 + 3 * r) = ⟨1 + 3 * r, by omega⟩ := Fin.ext (Nat.mod_eq_of_lt (by omega))
  have hfin2 : Fin.ofNat 245 (2 + 3 * r) = ⟨2 + 3 * r, by omega⟩ := Fin.ext (Nat.mod_eq_of_lt (by omega))
  have hframe : Wire.frame L i (1 + 3 * r) 34 = recB := by
    unfold Wire.frame
    rw [hfin1, hkey1]
    have hlen : (octets (replies L i ⟨3 * r, by omega⟩) ++ [0, (160 + r).toUInt8]).length = 34 := by
      simp [octets]
    rw [List.drop_append_of_le_length (by omega), List.drop_eq_nil_of_le (by omega),
      List.nil_append]
  refine ⟨?_, ?_, ?_⟩
  · change block (H (octets (value (block (H (octets (value (block (replies L i ⟨3 * r, by omega⟩))) ++
      [0, (160 + r).toUInt8] ++ recB)))) ++ [2])) = _
    rw [roundtrip, roundtrip, ← hrep1, ← hrep3]
  · change bs ++ recB = bs ++ Wire.frame L i (1 + 3 * r) 34
    rw [hframe]
  · change RO.reduce sampleBasis (value (block (H (octets (value (block (H
      (octets (value (block (replies L i ⟨3 * r, by omega⟩))) ++ [0, (160 + r).toUInt8] ++ recB)))) ++ [1])))) = _
    rw [roundtrip, roundtrip, roundtrip, ← hrep1, ← hrep2, reduce_sampleBasis_eq_e0]
    simp only [scalar, hfin2]
    rfl

/-! ### 2. Exact row 16 (`cubeSumF`) and rows `17..26` (`sumcheckTrace`) -/

private theorem cubeSumF_eq_sum_maskEval' (df : Fin 1024 → F) :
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
      rw [← Finset.card_union_of_disjoint hdisj, hun, Finset.card_univ]
      simp [IOP.Bits]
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

theorem cubeSumF_eq_body16
    (H : V2.MultiRho3.Hash) (a : Online.Input) (s : Digest) (i : Fin 8)
    (t : IOP.Witness M) (actOf : ActiveFn) (hv : ValidPayment a t actOf)
    (ok : usable e₀ (layout (fun j => expansionWord H a.bytes (H (List.ofFn a.bytes.bytes)) s (i, j))))
    (d_rows d_coeffs : Array Quintic 1024#usize)
    (hd_exact : ∀ r : Fin 1024,
      absF (d_rows.val[r.val]'(by rw [d_rows.property]; exact r.isLt)) =
        if r.val = 0 then
          (drawAt H a.bytes s i ⟨2048 + r.val, by omega⟩).get (allRows H a.bytes s i ok _) -
            ∑ u ∈ Finset.univ.filter (fun u : Fin 1024 => !isActiveMask24 u.val),
              (drawAt H a.bytes s i ⟨2048 + u.val, by omega⟩).get (allRows H a.bytes s i ok _)
        else (drawAt H a.bytes s i ⟨2048 + r.val, by omega⟩).get (allRows H a.bytes s i ok _))
    (hd_coeff : ∀ j : Fin 1024,
      d_coeffs.val[j.val]'(by rw [d_coeffs.property]; exact j.isLt) =
        d_rows.val[(Payment.swapDigits j).val]'(by rw [d_rows.property]; exact (Payment.swapDigits j).isLt)) :
    let req : Online.Request := ⟨a.bytes, realArith e₀ a t actOf⟩
    let W := permSeed R3.FieldOrder.layout e₀ a.bytes (H (List.ofFn a.bytes.bytes)) H s
    let L := MultiRho3.logOf e₀ H req W
    let df : Fin 1024 → F := fun j => absF (d_coeffs.val[j.val]'(by rw [d_coeffs.property]; exact j.isLt))
    encF (cubeSumF df) = Online.body req W L i 16 20 := by
  intro req W L df
  have hval : cubeSumF df =
      ∑ b : IOP.Bits, Payment.maskFunction (balCoins e₀ (W.expansion i)).2 (Payment.bitPoint b) := by
    rw [permSeed_expansion, cubeSumF_eq_sum_maskEval']
    apply Finset.sum_congr rfl; intro b _
    have hd := d_coeffs_maskEval_eq_fullTrace H a.bytes s i ok d_rows d_coeffs hd_exact hd_coeff
      defaultPoints ⟨0, 0, 0, ((0, 0), (0, 0)), 0, 0, 0⟩ (Payment.bitPoint b)
    rw [hd, fullTrace_openedAt_mask]; rfl
  have hbw := backward10_indep e₀ a t actOf hv (W.expansion i) (replies L i)
  have hbody : Online.body req W L i 16 20 = Online.words req W L i 16 5 := by
    unfold Online.body; rfl
  rw [hbody, Online.words, encF]
  apply congrArg List.flatten
  apply List.ext_getElem (by simp)
  intro k h1 h2
  simp only [List.getElem_ofFn]
  have hk5 : k < 5 := by rw [List.length_ofFn] at h1; exact h1
  have hreal : (realArith e₀ a t actOf).body (W.expansion i) (replies L i) 16 k =
      Concrete.Fibre.Base.proj (Fin.ofNat 5 k) (cubeSumF df) := by
    have hbody16 : (realArith e₀ a t actOf).body (W.expansion i) (replies L i) 16 k =
        Concrete.Fibre.Base.proj (Fin.ofNat 5 k)
          (backward (Wire.points e₀ (challenges (replies L i)))
            (Trial.message (Wire.points e₀ (challenges (replies L i))) a.statement
              (realFixed e₀ t (X (W.expansion i)) (replies L i) (actOf (X (W.expansion i)) (copyCh e₀ (replies L i))))
              (Honest.value e₀ 21 (challenges (replies L i)).2)
              (Concrete.corrected (Wire.points e₀ (challenges (replies L i))) (PrivateDraws.take (Ydraw e₀ (W.expansion i)))))
            (Payment.Pin3.terminalAt a.statement
              (realFixed e₀ t (X (W.expansion i)) (replies L i) (actOf (X (W.expansion i)) (copyCh e₀ (replies L i)))).z
              (realFixed e₀ t (X (W.expansion i)) (replies L i) (actOf (X (W.expansion i)) (copyCh e₀ (replies L i)))).theta
              (realFixed e₀ t (X (W.expansion i)) (replies L i) (actOf (X (W.expansion i)) (copyCh e₀ (replies L i)))).y
              (realFixed e₀ t (X (W.expansion i)) (replies L i) (actOf (X (W.expansion i)) (copyCh e₀ (replies L i)))).mu
              (Honest.value e₀ 21 (challenges (replies L i)).2)
              (Wire.points e₀ (challenges (replies L i))).x
              (Trial.vary (Wire.points e₀ (challenges (replies L i)))
                (realFixed e₀ t (X (W.expansion i)) (replies L i) (actOf (X (W.expansion i)) (copyCh e₀ (replies L i))))
                (Concrete.corrected (Wire.points e₀ (challenges (replies L i))) (PrivateDraws.take (Ydraw e₀ (W.expansion i))))
                (Wire.points e₀ (challenges (replies L i))).x))
            10) := by
      unfold realArith; dsimp only
      rw [ite_eq_left (by decide : (16 : ℕ) ≤ 30), ite_eq_left rfl]
    rw [hbody16, hbw, ← hval]
  change le32 (Payload.quinticBasis (cubeSumF df) ⟨k, hk5⟩).val =
    le32 ((realArith e₀ a t actOf).body (W.expansion i) (replies L i) 16 k).val
  rw [hreal]
  have hfin : Fin.ofNat 5 k = ⟨k, hk5⟩ := Fin.ext (Nat.mod_eq_of_lt hk5)
  rw [hfin]; rfl

/-- Exact equality between `sumcheckRoundEval` on `f = Pin3.summand ...` and
`(Payment.partialPoly hf ⟨k, hk⟩ (prefixAt ⟨k, hk⟩ p.x)).val.eval t`. -/
private theorem sumcheckRoundEval_eq_partialPoly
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
  let toBits : (a : ℕ) → a ∈ Finset.range (2 ^ (9 - k)) → (Fin (9 - k) → Bool) :=
    fun a _ m => a.testBit (9 - k - 1 - m.val)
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
  -- `Payment.remainingSum f (k+1) y` averages over all `b : Fin 10 → Bool` and divides by `2^(k+1)`.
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
  rw [← hcard, mul_comm, ← nsmul_eq_mul, ← Finset.sum_const]
  -- Biject `(Fin (k+1) → Bool) × Finset.range (2^(9-k))` with `IOP.Bits = Fin 10 → Bool`
  rw [← Finset.sum_product']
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

private theorem coeff_finset_sum_poly {ι : Type} [DecidableEq ι] (s : Finset ι)
    (g : ι → Polynomial F) (n : ℕ) :
    (∑ m ∈ s, g m).coeff n = ∑ m ∈ s, (g m).coeff n := by
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih => rw [Finset.sum_insert ha, Finset.sum_insert ha, Polynomial.coeff_add, ih]

/-- Uniqueness of polynomial coefficients on 28 evaluation points `0..27`. -/
private theorem interp28_eq_poly_coeff (q : Polynomial F) (hd : q.natDegree ≤ 27)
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
  rw [coeff_finset_sum_poly, Finset.sum_eq_single j]
  · rw [Polynomial.coeff_C_mul, Polynomial.coeff_X_pow, ite_eq_left rfl, mul_one]
  · intro m _ hne
    rw [Polynomial.coeff_C_mul, Polynomial.coeff_X_pow, ite_eq_right (fun h => hne (Fin.ext h.symm)), mul_zero]
  · intro h; exact absurd (Finset.mem_univ j) h

private theorem sumcheckTrace_step (O : Bytes → Block)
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
  dsimp only
  have henc_eq : (fun x : F => (List.ofFn (fun i : Fin 5 => le32 (Payload.quinticBasis x i).val)).flatten) = encF := rfl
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

private theorem realArith_body_sumcheck
    (e : Fin orderF ≃ F) (a : Online.Input) (t : IOP.Witness M) (actOf : ActiveFn)
    (d : Observer.Expansion) (rawP : Prefix) (k : ℕ) (hk : k < 10) (j : ℕ) (hj : j < 135) :
    let z := challenges rawP
    let p := Wire.points e z
    let act := actOf (X d) (copyCh e rawP)
    let fix := realFixed e t (X d) rawP act
    let u := Concrete.corrected p (PrivateDraws.take (Ydraw e d))
    let y2 := Trial.message p a.statement fix (Honest.value e 21 z.2) u
    let last := Payment.Pin3.terminalAt a.statement fix.z fix.theta fix.y fix.mu
      (Honest.value e 21 z.2) p.x (Trial.vary p fix u p.x)
    (realArith e a t actOf).body d rawP (17 + k) j =
      Concrete.Fibre.Base.proj (Fin.ofNat 5 j) (sentAt p y2 last ⟨k, hk⟩ ⟨j / 5, by omega⟩) := by
  intro z p act fix u y2 last
  unfold realArith; dsimp only
  rw [ite_eq_left (by omega : 17 + k ≤ 30), ite_eq_right (by omega : 17 + k ≠ 16),
      ite_eq_left (by omega : 17 + k < 27)]
  have hkfin : Fin.ofNat 10 (17 + k - 17) = ⟨k, hk⟩ := Fin.ext (by
    change (17 + k - 17) % 10 = k; rw [Nat.add_sub_cancel_left]; exact Nat.mod_eq_of_lt hk)
  have hjfin : Fin.ofNat 27 (j / 5) = ⟨j / 5, by omega⟩ := Fin.ext (Nat.mod_eq_of_lt (by omega))
  rw [hkfin, hjfin]

private theorem realArith_body_sumcheck_eq
    (e : Fin orderF ≃ F) (a : Online.Input) (t : IOP.Witness M) (actOf : ActiveFn)
    (d : Observer.Expansion) (rawP : Prefix) (k : ℕ) (hk : k < 10) (j : ℕ) (hj : j < 135)
    (p : Points) (hp : p = Wire.points e (challenges rawP))
    (fix : Trial.Fixed) (hfix : fix = realFixed e t (X d) rawP (actOf (X d) (copyCh e rawP)))
    (u : (Concrete.blocks p).balanced Concrete.balance)
    (hu : u = Concrete.corrected p (PrivateDraws.take (Ydraw e d)))
    (y2 : V F 270) (hy2 : y2 = Trial.message p a.statement fix (Honest.value e 21 (challenges rawP).2) u)
    (last : F) (hlast : last = Payment.Pin3.terminalAt a.statement fix.z fix.theta fix.y fix.mu
      (Honest.value e 21 (challenges rawP).2) p.x (Trial.vary p fix u p.x)) :
    (realArith e a t actOf).body d rawP (17 + k) j =
      Concrete.Fibre.Base.proj (Fin.ofNat 5 j) (sentAt p y2 last ⟨k, hk⟩ ⟨j / 5, by omega⟩) := by
  subst hp hfix hu hy2 hlast
  exact realArith_body_sumcheck e a t actOf d rawP k hk j hj

attribute [local irreducible] encF sentAt Trial.message interp28 sumcheckRoundEval semAbsorbSampleStep
  Payment.Pin3.terminalAt maskEval Payment.openedAt fullTrace

/-- Exact induction for `sumcheckTrace` against `L` slots `51..81` (rows `17..26`). -/
theorem sumcheckTrace_eq_log
    (H : V2.MultiRho3.Hash) (a : Online.Input) (s : Digest) (i : Fin 8)
    (t : IOP.Witness M) (actOf : ActiveFn) (hv : ValidPayment a t actOf)
    (W : Coins)
    (hW : W.expansion i = layout (fun j => expansionWord H a.bytes (H (List.ofFn a.bytes.bytes)) s (i, j)))
    (ok : usable e₀ (layout (fun j => expansionWord H a.bytes (H (List.ofFn a.bytes.bytes)) s (i, j))))
    (L : Online.Log) (hL : L = MultiRho3.logOf e₀ H ⟨a.bytes, realArith e₀ a t actOf⟩ W)
    (cols : f5w24_prover.ColumnsRef)
    (a1 a2 d_rows d_coeffs : Array Quintic 1024#usize)
    (wf : Fin 17 → F)
    (hbase_row : ∀ (c : Fin 27) (r : Fin 1024),
      let raw := fun k => expansionWord H a.bytes (H (List.ofFn a.bytes.bytes)) s (i, k)
      absM31 ((cols.base.val[c.val]'(by rw [cols.base.property]; exact c.isLt)).val[r.val]'(by
        rw [(cols.base.val[c.val]'(by rw [cols.base.property]; exact c.isLt)).property]; exact r.isLt)) =
        (freeMap (X (layout raw)) + t) c (Payment.rowOrder r))
    (ha1_row : ∀ j : Fin 1024, a1.val[j.val]'(by rw [a1.property]; exact j.isLt) =
      cols.h1.val[(Payment.swapDigits j).val]'(by rw [cols.h1.property]; exact (Payment.swapDigits j).isLt))
    (ha2_row : ∀ j : Fin 1024, a2.val[j.val]'(by rw [a2.property]; exact j.isLt) =
      cols.h2.val[(Payment.swapDigits j).val]'(by rw [cols.h2.property]; exact (Payment.swapDigits j).isLt))
    (hd_exact : ∀ r : Fin 1024,
      absF (d_rows.val[r.val]'(by rw [d_rows.property]; exact r.isLt)) =
        if r.val = 0 then
          (drawAt H a.bytes s i ⟨2048 + r.val, by omega⟩).get (allRows H a.bytes s i ok _) -
            ∑ u ∈ Finset.univ.filter (fun u : Fin 1024 => !isActiveMask24 u.val),
              (drawAt H a.bytes s i ⟨2048 + u.val, by omega⟩).get (allRows H a.bytes s i ok _)
        else (drawAt H a.bytes s i ⟨2048 + r.val, by omega⟩).get (allRows H a.bytes s i ok _))
    (hd_coeff : ∀ j : Fin 1024,
      d_coeffs.val[j.val]'(by rw [d_coeffs.property]; exact j.isLt) =
        d_rows.val[(Payment.swapDigits j).val]'(by rw [d_rows.property]; exact (Payment.swapDigits j).isLt))
    (hj0 : ∀ j : Fin 1024,
      let raw := fun k => expansionWord H a.bytes (H (List.ofFn a.bytes.bytes)) s (i, k)
      jointVec e₀ (layout raw) (actOf (X (layout raw)) (copyCh e₀ (replies L i))) (atCol 0 j) =
        absF (a1.val[j.val]'(by rw [a1.property]; exact j.isLt)))
    (hj1 : ∀ j : Fin 1024,
      let raw := fun k => expansionWord H a.bytes (H (List.ofFn a.bytes.bytes)) s (i, k)
      jointVec e₀ (layout raw) (actOf (X (layout raw)) (copyCh e₀ (replies L i))) (atCol 1 j) =
        absF (a2.val[j.val]'(by rw [a2.property]; exact j.isLt)))
    (hlive : Online.live e₀ W L i)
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
      let tr := sumcheckTrace (block ∘ H) cols df (V2.Prover7.terminal a.statement) wf
        (block (replies L i 51)) k hk
      tr.1 = block (replies L i ⟨51 + 3 * k, by omega⟩) ∧
      tr.2.1 = (List.range k).flatMap (fun r => Wire.frame L i (1 + 3 * (17 + r)) 34) ∧
      ∀ j : Fin k, tr.2.2 j = scalar e₀ (replies L i) (53 + 3 * j.val) := by
  intro df
  let req : Online.Request := ⟨a.bytes, realArith e₀ a t actOf⟩
  let raw := fun k => expansionWord H a.bytes (H (List.ofFn a.bytes.bytes)) s (i, k)
  let rawP := replies L i
  let z := challenges rawP
  let p := Wire.points e₀ z
  let act := actOf (X (layout raw)) (copyCh e₀ rawP)
  let fix := realFixed e₀ t (X (layout raw)) rawP act
  let u := Concrete.corrected p (PrivateDraws.take (Ydraw e₀ (layout raw)))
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
  have hint_eq : sumcheckIntegrand cols df (V2.Prover7.terminal a.statement) wf =
      Payment.Pin3.summand a.statement (fullTrace p fix u) fix.z fix.theta fix.y fix.mu
        (Honest.value e₀ 21 z.2) := by
    funext q
    unfold sumcheckIntegrand Payment.Pin3.summand Payment.Pin3.terminalAt
    have hmask : maskEval df q = Payment.openedAt (fullTrace p fix u) q 3 29 :=
      d_coeffs_maskEval_eq_fullTrace H a.bytes s i ok d_rows d_coeffs hd_exact hd_coeff p fix q
    have hterm :
        V2.Prover7.terminal a.statement (fun i c => mleEval (colsEval cols c)
          (if i.val = 0 then q else if i.val = 1 then succPointF q else xor12PointF q)) q wf =
          Payment.Pin3.rowTerm a.statement (fullTrace p fix u) fix.z fix.theta fix.y q +
            Payment.Pin3.helperTerm (fullTrace p fix u) fix.mu q := by
      change V2.Prover7.terminal a.statement (fun i c => mleEval (colsEval cols c) (V2.Prover7.shift q i)) q wf = _
      rw [V2.Prover7.openings, V2.Prover7.terminal_opened, hcopy, hth, heqpt, hmu]
      exact terminal_congr_lt29 a.statement (V2.Prover7.fromCols cols) (fullTrace p fix u)
        (fun c hc r => fromCols_eq_fullTrace_lt29 H a s i t actOf rawP p cols a1 a2
          hbase_row ha1_row ha2_row hj0 hj1 c hc r) fix.z fix.theta fix.y fix.mu q
    exact congrArg₂ (· + ·) hmask (congrArg₂ (· * ·) heta hterm)
  have hind : Payment.Individual
      (Payment.Pin3.summand a.statement (fullTrace p fix u) fix.z fix.theta fix.y fix.mu
        (Honest.value e₀ 21 z.2)) :=
    Payment.Pin3.individual _ _ _ _ _ _ _
  have hpx : ∀ m : Fin 10, p.x m = scalar e₀ rawP (53 + 3 * m.val) :=
    points_x_eq_scalar rawP
  intro k
  induction k with
  | zero =>
    intro hk
    have h0 : sumcheckTrace (block ∘ H) cols df (V2.Prover7.terminal a.statement) wf
        (block (replies L i 51)) 0 hk = (block (replies L i 51), [], Fin.elim0) := by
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
        let recB : Bytes := [2] ++ le32 540 ++ Online.body req W L i (17 + k) 540
        let step := semAbsorbSampleStep (block ∘ H) (17 + k) recB
          (block (replies L i ⟨3 * (17 + k), by omega⟩))
          (sumcheckTrace (block ∘ H) cols df (V2.Prover7.terminal a.statement) wf
            (block (replies L i 51)) k (by omega)).2.1
        step.1 = block (replies L i ⟨3 * (17 + k) + 3, by omega⟩) ∧
        step.2.1 = (sumcheckTrace (block ∘ H) cols df (V2.Prover7.terminal a.statement) wf
            (block (replies L i 51)) k (by omega)).2.1 ++ Wire.frame L i (1 + 3 * (17 + k)) 34 ∧
        step.2.2 = scalar e₀ (replies L i) (2 + 3 * (17 + k)) := by
      have hl' : Online.live e₀ W (MultiRho3.logOf e₀ H req W) i := by rw [← hL]; exact hlive
      have hs := semAbsorbSampleStep_eq_log H a t actOf hv W i hl' (17 + k) (by omega)
        [2] 540 hsh (sumcheckTrace (block ∘ H) cols df (V2.Prover7.terminal a.statement) wf
          (block (replies L i 51)) k (by omega)).2.1
      dsimp only at hs
      rw [← hL] at hs
      exact hs
    let f := Payment.Pin3.summand a.statement (fullTrace p fix u) fix.z fix.theta fix.y fix.mu
      (Honest.value e₀ 21 z.2)
    have ht29 : ∀ r, fix.t 29 r = 0 := by
      intro r
      change realTrace t (X (layout raw)) act 29 r = 0
      unfold realTrace
      rw [dite_eq_right (by decide : ¬ (29 : IOP.Col).val < 27),
        ite_eq_right (by decide : (29 : IOP.Col).val ≠ 27),
        ite_eq_right (by decide : (29 : IOP.Col).val ≠ 28)]
    have hf_eq : (fun pt => Payment.Pin3.terminalAt a.statement fix.z fix.theta fix.y fix.mu
        (Honest.value e₀ 21 z.2) pt (Trial.vary p fix u pt)) = f :=
      funext (terminalAt_vary_eq_summand a.statement p fix ht29 u _)
    let y2 := Trial.message p a.statement fix (Honest.value e₀ 21 z.2) u
    let last := Payment.Pin3.terminalAt a.statement fix.z fix.theta fix.y fix.mu
      (Honest.value e₀ 21 z.2) p.x (Trial.vary p fix u p.x)
    have hy2 : y2 = Payment.coefficients p.x f := by
      unfold y2 Trial.message; rw [hf_eq]
    have hlast : last = f p.x := congrFun hf_eq p.x
    have hpref_eq : (sumcheckTrace (block ∘ H) cols df (V2.Prover7.terminal a.statement) wf
        (block (replies L i 51)) k (by omega)).2.2 = fun j : Fin k => p.x ⟨j.val, by omega⟩ := by
      funext j; rw [hpref_k j, hpx ⟨j.val, by omega⟩]
    let vals : Fin 28 → F := fun t =>
      sumcheckRoundEval cols df (V2.Prover7.terminal a.statement) wf k (by omega)
        (sumcheckTrace (block ∘ H) cols df (V2.Prover7.terminal a.statement) wf
          (block (replies L i 51)) k (by omega)).2.2 (t.val : F)
    let qpoly := Payment.partialPoly hind ⟨k, by omega⟩ (V2.Sound.prefixAt ⟨k, by omega⟩ p.x)
    have hvals_eq : ∀ t : Fin 28, vals t = qpoly.val.eval (t.val : F) := fun t => by
      simp only [vals, hpref_eq]
      exact sumcheckRoundEval_eq_partialPoly cols df (V2.Prover7.terminal a.statement) wf f hind
        hint_eq p.x k (by omega) (t.val : F)
    have hcoeff_eq : ∀ j : Fin 28, interp28 vals j = qpoly.val.coeff j.val :=
      interp28_eq_poly_coeff qpoly.val qpoly.property vals hvals_eq
    have hrec := (recoverRounds p hind ⟨k, by omega⟩).2
    have hsent : ∀ m : Fin 27,
        (if m.val = 0 then interp28 vals 0 else interp28 vals ⟨m.val + 1, by omega⟩) =
          sentAt p y2 last ⟨k, by omega⟩ m := by
      intro m
      unfold sentAt
      by_cases hm0 : m.val = 0
      · rw [ite_eq_left hm0, ite_eq_left hm0, hcoeff_eq 0, hy2, hlast, hrec]; rfl
      · rw [ite_eq_right hm0, ite_eq_right hm0, hcoeff_eq ⟨m.val + 1, by omega⟩, hy2,
          Payment.recovers p.x hind]
        have hround : Payment.roundAt ⟨27 * k + m.val, by omega⟩ = ⟨k, by omega⟩ := by
          apply Fin.ext; simp only [Payment.roundAt]; omega
        have hmod : (27 * k + m.val) % 27 = m.val := by omega
        simp only [hround, hmod]; rfl
    have hpayload :
        encF (interp28 vals 0) ++ (List.ofFn (fun j : Fin 26 => encF (interp28 vals ⟨j.val + 2, by omega⟩))).flatten =
          Online.body req W L i (17 + k) 540 := by
      have hlhs : encF (interp28 vals 0) ++ (List.ofFn (fun j : Fin 26 => encF (interp28 vals ⟨j.val + 2, by omega⟩))).flatten =
          (List.ofFn (fun m : Fin 27 => encF (sentAt p y2 last ⟨k, by omega⟩ m))).flatten := by
        have hcons : (List.ofFn (fun m : Fin 27 => encF (sentAt p y2 last ⟨k, by omega⟩ m))) =
            encF (sentAt p y2 last ⟨k, by omega⟩ 0) ::
              List.ofFn (fun j : Fin 26 => encF (sentAt p y2 last ⟨k, by omega⟩ j.succ)) :=
          List.ofFn_succ
        rw [hcons, List.flatten_cons]
        refine congrArg₂ (· ++ ·) ?_ ?_
        · have h0 := hsent 0; simp only [Fin.val_zero, ite_true] at h0; exact congrArg encF h0
        · apply congrArg List.flatten; apply congrArg List.ofFn; funext j
          have hj : interp28 vals ⟨j.val + 2, by omega⟩ = sentAt p y2 last ⟨k, by omega⟩ j.succ := by
            have h1 := hsent j.succ
            simp only [Fin.val_succ, Nat.succ_ne_zero, ite_false] at h1
            exact h1
          exact congrArg encF hj
      rw [hlhs, flatten_encF_eq_words]
      have hbody : Online.body req W L i (17 + k) 540 = Online.words req W L i (17 + k) 135 := by
        unfold Online.body
        rw [ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega)]
      rw [hbody, Online.words]
      apply congrArg List.flatten
      apply congrArg List.ofFn
      funext j
      have hreal : (realArith e₀ a t actOf).body (W.expansion i) (replies L i) (17 + k) j.val =
          Concrete.Fibre.Base.proj (Fin.ofNat 5 j.val) (sentAt p y2 last ⟨k, by omega⟩ ⟨j.val / 5, by omega⟩) := by
        rw [hW]
        exact realArith_body_sumcheck_eq e₀ a t actOf (layout raw) (replies L i) k (by omega) j.val j.isLt
          p rfl fix rfl u rfl y2 rfl last rfl
      exact congrArg (fun m : M => le32 m.val) hreal.symm
    let prev := sumcheckTrace (block ∘ H) cols df (V2.Prover7.terminal a.statement) wf
      (block (replies L i 51)) k (by omega)
    have hsucc := sumcheckTrace_step (block ∘ H) cols df (V2.Prover7.terminal a.statement) wf
      (block (replies L i 51)) k hk prev.1 prev.2.1 prev.2.2 rfl
      (Online.body req W L i (17 + k) 540) hpayload
    have hidx51 : (⟨51 + 3 * k, by omega⟩ : Fin 245) = ⟨3 * (17 + k), by omega⟩ := Fin.ext (by dsimp; omega)
    have hidx54 : (⟨51 + 3 * (k + 1), by omega⟩ : Fin 245) = ⟨3 * (17 + k) + 3, by omega⟩ := Fin.ext (by dsimp; omega)
    have hst_k' : prev.1 = block (replies L i ⟨3 * (17 + k), by omega⟩) := hst_k.trans (by rw [hidx51])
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

#print axioms points_x_eq_scalar
#print axioms value21_eq_scalar50
#print axioms sem_header_eq
#print axioms semInitState_eq_log
#print axioms semAbsorbSampleStep_eq_log
#print axioms cubeSumF_eq_body16
#print axioms sumcheckTrace_eq_log
end V2.Coupling.Fifteen.Arith
