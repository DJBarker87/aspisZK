import ArithCommitOod
import ArithGateSplit
import ArithGeneralise
import HonestSum6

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
set_option maxHeartbeats 2000000

local notation "e₀" => V2.Cost2.v2EquivF_comp

/-! ### 1. Inactive rows of `rustHelperRow` vanish, and `emptyRowsTrace` matches `L` -/

private theorem all_edges_active :
    Payment.Pin3.edges.all (fun e => isActiveMask24 e.src.r && isActiveMask24 e.dst.r) = true := by
  decide +kernel

private theorem rustHelperRow_inactive_zero (s : Payment.Statement) (a : Payment.BaseTrace)
    (z : F × F) (r : ℕ) (hinact : isActiveMask24 r = false) :
    V2.Helper3.rustHelperRow s a z r = 0 := by
  unfold V2.Helper3.rustHelperRow
  have hedge : ∀ i : Link3,
      isActiveMask24 (Payment.Pin3.edge i).src.r = true ∧
      isActiveMask24 (Payment.Pin3.edge i).dst.r = true := by
    intro i
    have hmem : Payment.Pin3.edge i ∈ Payment.Pin3.edges := List.getElem_mem _
    have hall := List.all_eq_true.mp all_edges_active (Payment.Pin3.edge i) hmem
    exact Bool.and_eq_true_iff.mp hall
  have h1 : ∀ i : Link3, (Payment.Pin3.edge i).src.r ≠ r := by
    intro i h; have := (hedge i).1; rw [h, hinact] at this; cases this
  have h2 : ∀ i : Link3, (Payment.Pin3.edge i).dst.r ≠ r := by
    intro i h; have := (hedge i).2; rw [h, hinact] at this; cases this
  have hs1 : (∑ i : Link3,
      if (Payment.Pin3.edge i).src.r = r then rustSkipTerm s a z i Payment.Edge.src else 0) = 0 :=
    Finset.sum_eq_zero fun i _ => ite_eq_right (h1 i)
  have hs2 : (∑ i : Link3,
      if (Payment.Pin3.edge i).dst.r = r then rustSkipTerm s a z i Payment.Edge.dst else 0) = 0 :=
    Finset.sum_eq_zero fun i _ => ite_eq_right (h2 i)
  rw [hs1, hs2, sub_self]

private theorem cubeSumF_eq_sum_maskEval' (df : Fin 1024 → F) :
    cubeSumF df = ∑ a ∈ Finset.range 1024,
      maskEval df (fun c : Fin 10 => if a.testBit (9 - c.val) then 1 else 0) := by
  have hbit_cnt : ∀ (k : ℕ), k < 10 →
      ((Finset.range 1024).filter (fun a => a.testBit k = true)).card = 512 := by
    intro k hk
    let S := (Finset.range 1024).filter (fun a => a.testBit k = true)
    let T := (Finset.range 1024).filter (fun a => a.testBit k = false)
    have hst : S.card = T.card := by
      refine Finset.card_bij (fun a _ => a ^^^ (1 <<< k)) ?_ ?_ ?_
      · intro a ha
        simp only [S, T, Finset.mem_filter, Finset.mem_range] at ha ⊢
        refine ⟨?_, by simp [Nat.testBit_xor, Nat.testBit_shiftLeft, ha.2]⟩
        have ha' : a < 2 ^ 10 := ha.1
        have hk' : 1 <<< k < 2 ^ 10 := by rw [Nat.shiftLeft_eq, one_mul]; exact Nat.pow_lt_pow_right (by decide : 1 < 2) hk
        exact Nat.xor_lt_two_pow ha' hk'
      · intro a₁ _ a₂ _ h; have := congrArg (· ^^^ (1 <<< k)) h; simpa using this
      · intro b hb
        refine ⟨b ^^^ (1 <<< k), ?_, by simp⟩
        simp only [S, T, Finset.mem_filter, Finset.mem_range] at hb ⊢
        refine ⟨?_, by simp [Nat.testBit_xor, Nat.testBit_shiftLeft, hb.2]⟩
        have hb' : b < 2 ^ 10 := hb.1
        have hk' : 1 <<< k < 2 ^ 10 := by rw [Nat.shiftLeft_eq, one_mul]; exact Nat.pow_lt_pow_right (by decide : 1 < 2) hk
        exact Nat.xor_lt_two_pow hb' hk'
    have hdisj : Disjoint S T := by
      rw [Finset.disjoint_left]; intro a h1 h2
      simp only [S, T, Finset.mem_filter] at h1 h2; rw [h1.2] at h2; cases h2.2
    have hun : S ∪ T = Finset.range 1024 := by
      ext a; simp only [S, T, Finset.mem_union, Finset.mem_filter, Finset.mem_range]
      cases a.testBit k <;> simp
    have htot : S.card + T.card = 1024 := by
      rw [← Finset.card_union_of_disjoint hdisj, hun, Finset.card_range]
    change S.card = 512; omega
  have hpow_sum : ∀ (i : Fin 10) (j : Fin 28),
      ∑ a ∈ Finset.range 1024, (if a.testBit (9 - i.val) then (1 : F) else 0) ^ j.val =
        (512 : F) * (1 + if j.val = 0 then (1 : F) else 0) := by
    intro i j
    let S := (Finset.range 1024).filter (fun a => a.testBit (9 - i.val) = true)
    let T := (Finset.range 1024).filter (fun a => a.testBit (9 - i.val) = false)
    have hdisj : Disjoint S T := by
      rw [Finset.disjoint_left]; intro a h1 h2
      simp only [S, T, Finset.mem_filter] at h1 h2; rw [h1.2] at h2; cases h2.2
    have hun : S ∪ T = Finset.range 1024 := by
      ext a; simp only [S, T, Finset.mem_union, Finset.mem_filter, Finset.mem_range]
      cases a.testBit (9 - i.val) <;> simp
    have hcS : S.card = 512 := hbit_cnt (9 - i.val) (by omega)
    have hcT : T.card = 512 := by
      have htot : S.card + T.card = 1024 := by
        rw [← Finset.card_union_of_disjoint hdisj, hun, Finset.card_range]
      omega
    have hsplit : ∑ a ∈ Finset.range 1024, (if a.testBit (9 - i.val) then (1 : F) else 0) ^ j.val =
        (∑ a ∈ S, (1 : F)) + (∑ a ∈ T, (0 : F) ^ j.val) := by
      rw [← hun, Finset.sum_union hdisj]
      congr 1
      · refine Finset.sum_congr rfl fun a ha => ?_
        simp only [S, Finset.mem_filter] at ha; simp [ha.2]
      · refine Finset.sum_congr rfl fun a ha => ?_
        simp only [T, Finset.mem_filter] at ha; simp [ha.2]
    rw [hsplit, Finset.sum_const, Finset.sum_const, hcS, hcT, nsmul_eq_mul, nsmul_eq_mul]
    by_cases hj0 : j.val = 0
    · simp [hj0]; norm_num
    · simp [hj0, zero_pow hj0]
  unfold cubeSumF
  symm
  calc ∑ a ∈ Finset.range 1024, maskEval df (fun c => if a.testBit (9 - c.val) then 1 else 0)
      = ∑ i : Fin 10, ∑ j : Fin 28,
          df ⟨maskSlot i.val j.val, maskSlot_lt i.val j.val i.isLt j.isLt⟩ *
            ∑ a ∈ Finset.range 1024, (if a.testBit (9 - i.val) then (1 : F) else 0) ^ j.val := by
        unfold maskEval
        rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun i _ => ?_
        rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun j _ => ?_
        rw [← Finset.mul_sum]
    _ = ∑ i : Fin 10, ∑ j : Fin 28,
          df ⟨maskSlot i.val j.val, maskSlot_lt i.val j.val i.isLt j.isLt⟩ *
            ((512 : F) * (1 + if j.val = 0 then (1 : F) else 0)) := by
        refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by rw [hpow_sum]
    _ = (512 : F) * ∑ i : Fin 10,
          ((∑ j : Fin 28, df ⟨maskSlot i.val j.val, maskSlot_lt i.val j.val i.isLt j.isLt⟩) +
            df ⟨maskSlot i.val 0, maskSlot_lt i.val 0 i.isLt (by decide)⟩) := by
        rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun i _ => ?_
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
              refine Finset.sum_congr rfl fun j _ => by ring
          _ = _ := by rw [h0]

private theorem sumcheckTrace_bytes_length' (O : Bytes → Block)
    (cols : f5w24_prover.ColumnsRef) (df : Fin 1024 → F)
    (termFn : (Fin 3 → Fin 30 → F) → (Fin 10 → F) → (Fin 17 → F) → F)
    (wf : Fin 17 → F) (st0 : Block) :
    ∀ (k : ℕ) (hk : k ≤ 10), (sumcheckTrace O cols df termFn wf st0 k hk).2.1.length = 545 * k
  | 0, _ => rfl
  | k + 1, hk => by
    have ih := sumcheckTrace_bytes_length' O cols df termFn wf st0 k (by omega)
    have henc : ∀ x : F, (List.ofFn (fun i : Fin 5 => le32 (Payload.quinticBasis x i).val)).flatten.length = 20 := by
      intro x; rw [List.length_flatten]; simp [le32]
    change ((sumcheckTrace O cols df termFn wf st0 k (by omega)).2.1 ++
      ([2] ++ le32 540 ++ _)).length = 545 * (k + 1)
    rw [List.length_append, ih]
    simp only [List.length_append, List.length_cons, List.length_nil, le32, List.length_flatten,
      List.map_ofFn, Function.comp_def, List.sum_ofFn, Finset.sum_const, Finset.card_univ,
      Fintype.card_fin, smul_eq_mul]
    have _ := henc
    omega

attribute [local irreducible] Concrete.column Concrete.blocks Concrete.corrected Concrete.full
  Concrete.freeMap Concrete.displacement Concrete.balance Trial.model Trial.pointsOf Online.next
  Wire.points permSeed MultiRho3.logOf fullMerkleLayer sumcheckTrace emptyRowsTrace drawAt
  encF extraClaim answerAt jointMatrix Concrete.weights semAbsorbSampleStep maskEval
  Payment.openedAt fullTrace c1LeafDigest c2LeafDigest c1Col32 c2Col10 rowBlk
  semInitState

private theorem emptyRowsTrace_step (O : Bytes → Block) (st0 : Block) (k : ℕ)
    (st : Block) (bs : Bytes) (ch : Fin k → F)
    (hprev : emptyRowsTrace O st0 k = (st, bs, ch)) :
    let step := semAbsorbSampleStep O (5 + k) ([0] ++ le32 0) st bs
    emptyRowsTrace O st0 (k + 1) =
      (step.1, step.2.1, fun i : Fin (k + 1) => if hi : i.val < k then ch ⟨i.val, hi⟩ else step.2.2) := by
  unfold emptyRowsTrace semAbsorbSampleStep
  rw [hprev]

theorem emptyRowsTrace_eq_log
    (H : V2.MultiRho3.Hash) (a : Online.Input) (t : IOP.Witness M) (actOf : ActiveFn)
    (hv : ValidPayment a t actOf) (W : Coins) (i : Fin 8)
    (L : Online.Log) (hL : L = MultiRho3.logOf e₀ H ⟨a.bytes, realArith e₀ a t actOf⟩ W)
    (hlive : Online.live e₀ W L i) :
    ∀ (k : ℕ) (hk : k ≤ 11),
      let tr := emptyRowsTrace (block ∘ H) (block (replies L i 15)) k
      tr.1 = block (replies L i ⟨15 + 3 * k, by omega⟩) ∧
      tr.2.1 = (List.range k).flatMap (fun r => Wire.frame L i (1 + 3 * (5 + r)) 34) ∧
      ∀ j : Fin k, tr.2.2 j = scalar e₀ (replies L i) (17 + 3 * j.val) := by
  intro k
  induction k with
  | zero =>
    intro _
    have h0 : emptyRowsTrace (block ∘ H) (block (replies L i 15)) 0 =
        (block (replies L i 15), [], Fin.elim0) := by unfold emptyRowsTrace; rfl
    rw [h0]
    exact ⟨rfl, rfl, fun j => Fin.elim0 j⟩
  | succ k ih =>
    intro hk
    obtain ⟨hst_k, hbs_k, hch_k⟩ := ih (by omega)
    let prev := emptyRowsTrace (block ∘ H) (block (replies L i 15)) k
    have hsh : Exchange.shape (5 + k) = some ([0], 0) := by
      unfold Exchange.shape
      rw [ite_eq_left (by omega)]
    have hbody0 : Online.body ⟨a.bytes, realArith e₀ a t actOf⟩ W L i (5 + k) 0 = [] := by
      unfold Online.body
      rw [ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega)]
      unfold Online.words; rfl
    have hstep := semAbsorbSampleStep_eq_log H a t actOf hv W i (by rw [← hL]; exact hlive)
      (5 + k) (by omega) [0] 0 hsh prev.2.1
    dsimp only at hstep
    rw [← hL, hbody0, List.append_nil] at hstep
    have hsucc := emptyRowsTrace_step (block ∘ H) (block (replies L i 15)) k prev.1 prev.2.1 prev.2.2 rfl
    have hidx15 : (⟨15 + 3 * k, by omega⟩ : Fin 245) = ⟨3 * (5 + k), by omega⟩ := Fin.ext (by dsimp; omega)
    have hidx18 : (⟨15 + 3 * (k + 1), by omega⟩ : Fin 245) = ⟨3 * (5 + k) + 3, by omega⟩ := Fin.ext (by dsimp; omega)
    have hst_k' : prev.1 = block (replies L i ⟨3 * (5 + k), by omega⟩) := hst_k.trans (by rw [hidx15])
    dsimp only
    rw [hsucc]; dsimp only; rw [hst_k']
    refine ⟨?_, ?_, ?_⟩
    · rw [hidx18]; exact hstep.1
    · rw [hstep.2.1, hbs_k, List.range_succ, List.flatMap_append, List.flatMap_cons,
          List.flatMap_nil, List.append_nil]
    · intro j
      by_cases hj : j.val < k
      · rw [dite_eq_left hj]; exact hch_k ⟨j.val, hj⟩
      · rw [dite_eq_right hj, hstep.2.2]
        have hjk : j.val = k := by omega
        rw [hjk]; congr 1; omega

/-! ### 2. Helper: `Wire.semantic` decomposition into `0..3`, `4`, `5..15`, `16`, `17..26`, `27` -/

private theorem range_flatMap_add {α : Type} (a b : ℕ) (f : ℕ → List α) :
    (List.range (a + b)).flatMap f =
      (List.range a).flatMap f ++ (List.range b).flatMap (fun k => f (a + k)) := by
  induction b with
  | zero => simp
  | succ b ih =>
    rw [← Nat.add_assoc, List.range_succ, List.flatMap_append, List.flatMap_cons,
        List.flatMap_nil, List.append_nil, ih, List.range_succ, List.flatMap_append,
        List.flatMap_cons, List.flatMap_nil, List.append_nil, List.append_assoc]

private theorem semantic_split (L : Online.Log) (i : Fin 8) :
    Wire.semantic L i =
      Wire.frame L i 1 34 ++ Wire.frame L i 4 34 ++ Wire.frame L i 7 34 ++ Wire.frame L i 10 34 ++
      Wire.frame L i 13 34 ++
      (List.range 11).flatMap (fun r => Wire.frame L i (1 + 3 * (5 + r)) 34) ++
      Wire.frame L i 49 34 ++
      (List.range 10).flatMap (fun r => Wire.frame L i (1 + 3 * (17 + r)) 34) ++
      Wire.frame L i 82 34 := by
  unfold V2.ZK3.Campaign.Seeded.Online.Wire.semantic
  let f : ℕ → Bytes := fun r => Wire.frame L i (1 + 3 * r) 34
  change (List.range 28).flatMap f = _
  rw [show (28 : ℕ) = 27 + 1 from rfl, range_flatMap_add 27 1 f]
  rw [show (27 : ℕ) = 17 + 10 from rfl, range_flatMap_add 17 10 f]
  rw [show (17 : ℕ) = 16 + 1 from rfl, range_flatMap_add 16 1 f]
  rw [show (16 : ℕ) = 5 + 11 from rfl, range_flatMap_add 5 11 f]
  rw [show (5 : ℕ) = 4 + 1 from rfl, range_flatMap_add 4 1 f]
  simp only [List.range_succ, List.range_zero, List.nil_append, List.flatMap_append,
    List.flatMap_cons, List.flatMap_nil, List.append_nil, f, List.append_assoc]

/-! ### 3. Stage 2 exact refinement (`commit_helpers_exact`, non-`OpenHash` -> `abstractHash`) -/

private theorem array1024_len {α : Type} (a : Array α 1024#usize) : a.val.length = 1024 := a.property
private theorem array27_len {α : Type} (a : Array α 27#usize) : a.val.length = 27 := a.property
private theorem array17_len {α : Type} (a : Array α 17#usize) : a.val.length = 17 := a.property
private theorem array10_len {α : Type} (a : Array α 10#usize) : a.val.length = 10 := a.property
private theorem array30_len {α : Type} (a : Array α 30#usize) : a.val.length = 30 := a.property
private theorem array32_len {α : Type} (a : Array α 32#usize) : a.val.length = 32 := a.property
private theorem array20_len {α : Type} (a : Array α 20#usize) : a.val.length = 20 := a.property
private theorem array5_len {α : Type} (a : Array α 5#usize) : a.val.length = 5 := a.property
private theorem array4_len {α : Type} (a : Array α 4#usize) : a.val.length = 4 := a.property
private theorem array3_len {α : Type} (a : Array α 3#usize) : a.val.length = 3 := a.property

private theorem lt1024 {α : Type} (a : Array α 1024#usize) {n : ℕ} (h : n < 1024) : n < a.val.length :=
  (array1024_len a).symm ▸ h
private theorem lt27 {α : Type} (a : Array α 27#usize) {n : ℕ} (h : n < 27) : n < a.val.length :=
  (array27_len a).symm ▸ h
private theorem lt10 {α : Type} (a : Array α 10#usize) {n : ℕ} (h : n < 10) : n < a.val.length :=
  (array10_len a).symm ▸ h
private theorem lt30 {α : Type} (a : Array α 30#usize) {n : ℕ} (h : n < 30) : n < a.val.length :=
  (array30_len a).symm ▸ h
private theorem lt17 {α : Type} (a : Array α 17#usize) {n : ℕ} (h : n < 17) : n < a.val.length :=
  (array17_len a).symm ▸ h
private theorem lt3 {α : Type} (a : Array α 3#usize) {n : ℕ} (h : n < 3) : n < a.val.length :=
  (array3_len a).symm ▸ h

private theorem bytes_len (l : List U8) : (ProverRefine2.bytes l).length = l.length := by
  simp [ProverRefine2.bytes]

private theorem usize_val_11 : (11#usize).val = 11 := by simp
private theorem usize_val_12 : (12#usize).val = 12 := by simp
private theorem usize_val_13 : (13#usize).val = 13 := by simp
private theorem usize_val_14 : (14#usize).val = 14 := by simp
private theorem usize_val_15 : (15#usize).val = 15 := by simp
private theorem usize_val_16 : (16#usize).val = 16 := by simp
private theorem usize_val_20 : (20#usize).val = 20 := by simp
private theorem usize_val_32 : (32#usize).val = 32 := by simp
private theorem usize_lt17_11 : (11#usize).val < 17 := by simp
private theorem usize_lt17_12 : (12#usize).val < 17 := by simp
private theorem usize_lt17_13 : (13#usize).val < 17 := by simp
private theorem usize_lt17_14 : (14#usize).val < 17 := by simp
private theorem usize_lt17_15 : (15#usize).val < 17 := by simp
private theorem usize_lt17_16 : (16#usize).val < 17 := by simp

private theorem array3_make_idx {α : Type} (z0 z1 z2 : α) :
    Array.index_usize (Array.make 3#usize [z0, z1, z2]) 0#usize = Result.ok z0 ∧
    Array.index_usize (Array.make 3#usize [z0, z1, z2]) 1#usize = Result.ok z1 ∧
    Array.index_usize (Array.make 3#usize [z0, z1, z2]) 2#usize = Result.ok z2 := by
  refine ⟨?_, ?_, ?_⟩ <;> simp [Array.index_usize, Array.make_val]

private theorem array_index_ok' {α : Type} {n : Usize} (a : Array α n) (i : Usize) (hi : i.val < a.val.length) :
    Array.index_usize a i = Result.ok (a.val[i.val]'hi) := by
  simp [Array.index_usize, List.getElem?_eq_getElem hi]

private theorem array_index_mut_ok' {α : Type} {n : Usize} (a : Array α n) (i : Usize) (hi : i.val < a.val.length) :
    Array.index_mut_usize a i = Result.ok (a.val[i.val]'hi, fun v => Aeneas.Std.Array.set a i v) := by
  simp [Array.index_mut_usize, Array.index_usize, List.getElem?_eq_getElem hi]

private theorem array_update_ok' {α : Type} {n : Usize} (a : Array α n) (i : Usize) (x : α)
    (hi : i.val < a.val.length) :
    ∃ a' : Array α n, Array.update a i x = Result.ok a' ∧ a'.val = a.val.set i.val x := by
  refine ⟨Aeneas.Std.Array.set a i x, by simp [Array.update, Aeneas.Std.Array.set, List.getElem?_eq_getElem hi], by simp⟩

private theorem array_repeat_get {α : Type} {n : Usize} (x : α) (i : ℕ) (hi : i < (Array.repeat n x).val.length) :
    (Array.repeat n x).val[i]'hi = x := by
  have h : (Array.repeat n x).val[i]? = some x := by
    rw [Array.repeat_val, List.getElem?_replicate, ite_eq_left (by simpa [Array.repeat_val] using hi)]
  rw [List.getElem?_eq_getElem hi] at h
  exact Option.some.inj h

private theorem vec_deref_val' {α : Type} (v : alloc.vec.Vec α) :
    (alloc.vec.Vec.deref v).val = v.val :=
  Slice.from_val _ _

private theorem bind_step {α β : Type} {e : Result α} {v : α} {k : α → Result β} {r : Result β}
    (he : e = Result.ok v) (hk : k v = r) : Std.bind e k = r := by rw [he, bind_ok, hk]

private theorem lift_step {α β : Type} {v : α} {k : α → Result β} {r : Result β}
    (hk : k v = r) : Std.bind (lift v) k = r := by rw [bind_lift, hk]

private theorem row_shape_empty_lo (row : U8) (h : row.val ≤ 3) :
    f5w24_format.row_shape_f5 row = Result.ok (some (0#u8, 0#usize)) := by
  unfold f5w24_format.row_shape_f5
  rw [ite_eq_left (show 0#u8 ≤ row from Nat.zero_le _), ite_eq_left (show row ≤ 3#u8 from h)]

private theorem row_shape_4 : f5w24_format.row_shape_f5 4#u8 = Result.ok (some (1#u8, 32#usize)) := by
  unfold f5w24_format.row_shape_f5
  rw [ite_eq_left (by decide : 0#u8 ≤ 4#u8), ite_eq_right (by decide : ¬ 4#u8 ≤ 3#u8),
      ite_eq_right (by decide : ¬ 5#u8 ≤ 4#u8)]
  rfl

private theorem row_shape_16 : f5w24_format.row_shape_f5 16#u8 = Result.ok (some (2#u8, 20#usize)) := by
  unfold f5w24_format.row_shape_f5
  rw [ite_eq_left (by decide : 0#u8 ≤ 16#u8), ite_eq_right (by decide : ¬ 16#u8 ≤ 3#u8),
      ite_eq_left (by decide : 5#u8 ≤ 16#u8), ite_eq_right (by decide : ¬ 16#u8 ≤ 15#u8)]
  change Result.ok (some (2#u8, f5w24_format.F_BYTES)) = Result.ok (some (2#u8, 20#usize))
  rw [f5w24_format.F_BYTES]

private theorem row_shape_27 : f5w24_format.row_shape_f5 27#u8 = Result.ok (some (3#u8, 2400#usize)) := by
  unfold f5w24_format.row_shape_f5
  rw [ite_eq_left (by decide : 0#u8 ≤ 27#u8), ite_eq_right (by decide : ¬ 27#u8 ≤ 3#u8),
      ite_eq_left (by decide : 5#u8 ≤ 27#u8), ite_eq_right (by decide : ¬ 27#u8 ≤ 15#u8)]
  change (do let i ← lift (Usize.wrapping_mul 4#usize f5w24_format.COLS)
             let i1 ← lift (Usize.wrapping_mul i f5w24_format.F_BYTES)
             Result.ok (some (3#u8, i1))) = Result.ok (some (3#u8, 2400#usize))
  rw [bind_lift, bind_lift]
  refine congrArg (fun x => Result.ok (some (3#u8, x))) (UScalar.val_eq_imp _ _ ?_)
  rw [f5w24_format.COLS, f5w24_format.F_BYTES]
  have h1 : (Usize.wrapping_mul 4#usize 30#usize).val = 120 := by
    rw [Usize.wrapping_mul_val_eq, UScalar.size_def]
    exact Nat.mod_eq_of_lt (usize_lt_pow_big 120 (by decide))
  rw [Usize.wrapping_mul_val_eq, UScalar.size_def, h1]
  exact Nat.mod_eq_of_lt (usize_lt_pow_big 2400 (by decide))

private theorem semantic_bytes_eq : f5w24_format.SEMANTIC_BYTES = Result.ok 8024#usize := by
  have hle : ∀ (a b : Usize) (h : a.val + b.val ≤ 2 ^ 30),
      a + b = Result.ok (UScalar.ofNatCore (a.val + b.val) (usize_lt_pow_big _ h)) := by
    intro a b h
    have hlt : a.val + b.val < 2 ^ System.Platform.numBits := usize_lt_pow_big _ h
    have hcb : UScalar.check_bounds UScalarTy.Usize (Add.add a.val b.val) = true := by
      simp [UScalar.check_bounds]; exact hlt
    simp only [HAdd.hAdd, UScalar.add, UScalar.tryMk, UScalar.tryMkOpt]
    rw [dite_eq_left hcb]; rfl
  have hmul : ∀ (a b : Usize) (h : a.val * b.val ≤ 2 ^ 30),
      a * b = Result.ok (UScalar.ofNatCore (a.val * b.val) (usize_lt_pow_big _ h)) := by
    intro a b h
    have hlt : a.val * b.val < 2 ^ System.Platform.numBits := usize_lt_pow_big _ h
    have hcb : UScalar.check_bounds UScalarTy.Usize (Mul.mul a.val b.val) = true := by
      simp [UScalar.check_bounds]; exact hlt
    simp only [HMul.hMul, UScalar.mul, UScalar.tryMk, UScalar.tryMkOpt]
    rw [dite_eq_left hcb]; rfl
  unfold f5w24_format.SEMANTIC_BYTES f5w24_format.SEMANTIC_PREFIX_BYTES
    f5w24_format.SEM_ROUND_COEFFS f5w24_format.F_BYTES f5w24_format.COLS
  rw [hmul 28#usize 5#usize (by decide), bind_ok,
      hle 32#usize _ (by decide), bind_ok,
      hle _ 32#usize (by decide), bind_ok,
      hle _ 20#usize (by decide), bind_ok,
      hmul 27#usize 20#usize (by decide), bind_ok,
      hmul 10#usize _ (by decide), bind_ok,
      hle _ _ (by decide), bind_ok,
      hmul 4#usize 30#usize (by decide), bind_ok,
      hmul _ 20#usize (by decide), bind_ok,
      hle _ _ (by decide)]
  exact congrArg Result.ok (UScalar.val_eq_imp _ _ rfl)

private theorem limbs_of_canonF (q : Quintic) (hq : CanonF q) :
    ∀ k : Fin 5, CanonM31 (q.val[k.val]'((q.property).symm ▸ k.isLt)) := by
  intro k; unfold CanonF ProverRefine2.limb at hq
  rcases hq with ⟨h0, h1, h2, h3, h4⟩
  have hg (n : ℕ) (hn : n < 5) :
      q.val[n]?.getD default = q.val[n]'((q.property).symm ▸ hn) := by
    rw [List.getElem?_eq_getElem ((q.property).symm ▸ hn)]; rfl
  fin_cases k
  · simpa [hg 0 (by decide)] using h0
  · simpa [hg 1 (by decide)] using h1
  · simpa [hg 2 (by decide)] using h2
  · simpa [hg 3 (by decide)] using h3
  · simpa [hg 4 (by decide)] using h4

private theorem hok_inj {α : Type} {a b : α} (h : Result.ok a = Result.ok b) : a = b := by
  rw [Result.ok.injEq] at h; exact h

private def fin0 (r : Fin 1024) : Fin 3072 := ⟨r.val, by have := r.isLt; omega⟩
private def fin1 (r : Fin 1024) : Fin 3072 := ⟨1024 + r.val, by have := r.isLt; omega⟩
private def fin2 (r : Fin 1024) : Fin 3072 := ⟨2048 + r.val, by have := r.isLt; omega⟩
private theorem sub27_lt3 (c : Fin 30) : c.val - 27 < 3 := by have := c.isLt; omega
private theorem sub27_eq0 (c : Fin 30) (h : c.val = 27) : (⟨c.val - 27, sub27_lt3 c⟩ : Fin 3) = 0 := Fin.ext (by dsimp; omega)
private theorem sub27_eq1 (c : Fin 30) (h : c.val = 28) : (⟨c.val - 27, sub27_lt3 c⟩ : Fin 3) = 1 := Fin.ext (by dsimp; omega)
private theorem sub27_eq2 (c : Fin 30) (hc : ¬ c.val < 27) (h27 : c.val ≠ 27) (h28 : c.val ≠ 28) :
    (⟨c.val - 27, sub27_lt3 c⟩ : Fin 3) = 2 := Fin.ext (by have := c.isLt; dsimp; omega)

private theorem c1Col32_eq_first_rows
    (H : V2.MultiRho3.Hash) (a : Online.Input) (s : Digest) (i : Fin 8)
    (t : IOP.Witness M) (actOf : ActiveFn)
    (ok : usable e₀ (layout (fun k => expansionWord H a.bytes (H (List.ofFn a.bytes.bytes)) s (i, k))))
    (base_rows base_coeffs : Array (Array M31 1024#usize) 27#usize)
    (d_rows d_coeffs : Array Quintic 1024#usize)
    (hd_c : ∀ j : Fin 1024, CanonF (d_coeffs.val[j.val]'(lt1024 _ j.isLt)))
    (hbase_row : ∀ (c : Fin 27) (r : Fin 1024),
      let raw := fun k => expansionWord H a.bytes (H (List.ofFn a.bytes.bytes)) s (i, k)
      absM31 ((base_rows.val[c.val]'(lt27 _ c.isLt)).val[r.val]'(lt1024 _ r.isLt)) =
        (freeMap (X (layout raw)) + t) c (Payment.rowOrder r))
    (hbase_perm : ∀ (c : Fin 27) (j : Fin 1024),
      (base_coeffs.val[c.val]'(lt27 _ c.isLt)).val[j.val]'(lt1024 _ j.isLt) =
      (base_rows.val[c.val]'(lt27 _ c.isLt)).val[(Payment.swapDigits j).val]'(lt1024 _ (Payment.swapDigits j).isLt))
    (hd_exact : ∀ r : Fin 1024,
      absF (d_rows.val[r.val]'(lt1024 _ r.isLt)) =
        if r.val = 0 then
          (drawAt H a.bytes s i (fin2 r)).get (allRows H a.bytes s i ok (fin2 r)) -
            ∑ u ∈ Finset.univ.filter (fun u : Fin 1024 => !isActiveMask24 u.val),
              (drawAt H a.bytes s i (fin2 u)).get (allRows H a.bytes s i ok (fin2 u))
        else (drawAt H a.bytes s i (fin2 r)).get (allRows H a.bytes s i ok (fin2 r)))
    (hd_coeff : ∀ j : Fin 1024,
      d_coeffs.val[j.val]'(lt1024 _ j.isLt) =
        d_rows.val[(Payment.swapDigits j).val]'(lt1024 _ (Payment.swapDigits j).isLt)) :
    let W := permSeed R3.FieldOrder.layout e₀ a.bytes (H (List.ofFn a.bytes.bytes)) H s
    ∀ (c : Fin 32) (j : Fin 1024),
      c1Col32 base_coeffs d_coeffs c j = (realArith e₀ a t actOf).first (W.expansion i) c j := by
  intro W c j
  unfold c1Col32 realArith
  dsimp only
  by_cases hc : c.val < 27
  · rw [dite_eq_left hc, dite_eq_left hc, hbase_perm ⟨c.val, hc⟩ j, hbase_row ⟨c.val, hc⟩ (Payment.swapDigits j)]
    have hro : Payment.rowOrder (Payment.swapDigits j) = Payment.number.symm j := by
      apply Payment.number.injective; rw [Equiv.apply_symm_apply]; apply Fin.ext
      rw [Payment.rowNumber]; exact congrArg Fin.val (Payment.involution j)
    have hWe : W.expansion i = layout (fun k => expansionWord H a.bytes (H (List.ofFn a.bytes.bytes)) s (i, k)) := by
      dsimp only [W]; unfold permSeed; rfl
    rw [hro, Online.Wire.coeffs, ← hWe]
  · rw [dite_eq_right hc, dite_eq_right hc, Online.Wire.coeffs, face, Equiv.apply_symm_apply]
    have hj2 : jointVec e₀ (layout (fun k => expansionWord H a.bytes (H (List.ofFn a.bytes.bytes)) s (i, k))) 0 (atCol 2 j) =
        absF (d_coeffs.val[j.val]'(lt1024 _ j.isLt)) :=
      jointVec_block2_eq_dc H a.bytes s i ok d_rows d_coeffs hd_exact hd_coeff 0 j
    have hWe : W.expansion i = layout (fun k => expansionWord H a.bytes (H (List.ofFn a.bytes.bytes)) s (i, k)) := by
      dsimp only [W]; unfold permSeed; rfl
    rw [hWe, hj2]
    exact (quinticBasis_absF (d_coeffs.val[j.val]'(lt1024 _ j.isLt)) ⟨c.val - 27, by omega⟩).symm

private theorem c1_root_eq_log
    (H : V2.MultiRho3.Hash) (a : Online.Input) (s : Digest) (i : Fin 8)
    (t : IOP.Witness M) (actOf : ActiveFn) (hv : ValidPayment a t actOf)
    (base_coeffs : Array (Array M31 1024#usize) 27#usize) (d_coeffs : Array Quintic 1024#usize)
    (W : Coins) (hW : W = permSeed R3.FieldOrder.layout e₀ a.bytes (H (List.ofFn a.bytes.bytes)) H s)
    (L : Online.Log) (hL : L = MultiRho3.logOf e₀ H ⟨a.bytes, realArith e₀ a t actOf⟩ W)
    (hlive : Online.live e₀ W L i)
    (hcols : ∀ c j, c1Col32 base_coeffs d_coeffs c j = (realArith e₀ a t actOf).first (W.expansion i) c j) :
    fullMerkleLayer (block ∘ H)
      (c1LeafDigest (block ∘ H) (rowBlk H a.bytes s i 7) (c1Col32 base_coeffs d_coeffs)) 21 0 =
        block (root L i 0) := by
  subst hW hL
  refine merkle_root_eq_log H a t actOf hv _ i 0 _ ?_ ?_
  · rw [ite_eq_right (by decide : (0 : Fin 3) ≠ 2)]; exact needed_lt_99 e₀ _ _ i hlive 0 (by decide)
  · intro u
    unfold c1LeafDigest
    rw [dite_eq_left u.isLt]
    refine leafDigest_eq_treeKey H a.bytes s i 0 u ⟨a.bytes, realArith e₀ a t actOf⟩
      (MultiRho3.logOf e₀ H ⟨a.bytes, realArith e₀ a t actOf⟩ _) R3.FieldOrder.layout e₀ _ ?_
    unfold c1LeafBytes
    have hfe : c1Col32 base_coeffs d_coeffs = (realArith e₀ a t actOf).first
        ((permSeed R3.FieldOrder.layout e₀ a.bytes (H (List.ofFn a.bytes.bytes)) H s).expansion i) :=
      funext fun c => funext fun j => hcols c j
    rw [hfe]
    apply congrArg List.ofFn; funext k
    simp only [Online.leafBytes, ite_true]

private theorem c2_root_eq_log
    (H : V2.MultiRho3.Hash) (a : Online.Input) (s : Digest) (i : Fin 8)
    (t : IOP.Witness M) (actOf : ActiveFn) (hv : ValidPayment a t actOf)
    (a1 a2 : Array Quintic 1024#usize)
    (W : Coins) (hW : W = permSeed R3.FieldOrder.layout e₀ a.bytes (H (List.ofFn a.bytes.bytes)) H s)
    (L : Online.Log) (hL : L = MultiRho3.logOf e₀ H ⟨a.bytes, realArith e₀ a t actOf⟩ W)
    (hlive : Online.live e₀ W L i)
    (hcols : ∀ c j, c2Col10 a1 a2 c j = (realArith e₀ a t actOf).second (W.expansion i) (replies L i) c j) :
    fullMerkleLayer (block ∘ H)
      (c2LeafDigest (block ∘ H) (rowBlk H a.bytes s i 8) (c2Col10 a1 a2)) 21 0 =
        block (root L i 1) := by
  subst hW hL
  refine merkle_root_eq_log H a t actOf hv _ i 1 _ ?_ ?_
  · rw [ite_eq_right (by decide : (1 : Fin 3) ≠ 2)]; exact needed_lt_99 e₀ _ _ i hlive 0 (by decide)
  · intro u
    unfold c2LeafDigest
    rw [dite_eq_left u.isLt]
    refine leafDigest_eq_treeKey H a.bytes s i 1 u ⟨a.bytes, realArith e₀ a t actOf⟩
      (MultiRho3.logOf e₀ H ⟨a.bytes, realArith e₀ a t actOf⟩ _) R3.FieldOrder.layout e₀ _ ?_
    unfold c2LeafBytes
    have hfe : c2Col10 a1 a2 = (realArith e₀ a t actOf).second
        ((permSeed R3.FieldOrder.layout e₀ a.bytes (H (List.ofFn a.bytes.bytes)) H s).expansion i)
        (replies (MultiRho3.logOf e₀ H ⟨a.bytes, realArith e₀ a t actOf⟩ _) i) :=
      funext fun c => funext fun j => hcols c j
    rw [hfe]
    apply congrArg List.ofFn; funext k
    simp only [Online.leafBytes, show (1 : Fin 3) ≠ 0 by decide, ite_false, ite_true]

private theorem array_set_get {α : Type} (a : Array α 17#usize) (i : Usize) {k : ℕ} (hi : i.val = k) (x : α)
    (j : ℕ) (hj : j < 17) :
    (Aeneas.Std.Array.set a i x).val[j]'(lt17 _ hj) =
      if j = k then x else a.val[j]'(lt17 _ hj) := by
  simp only [Aeneas.Std.Array.set_val_eq, hi]
  by_cases h : j = k
  · subst h; rw [ite_eq_left rfl]; exact List.getElem_set_self _
  · rw [ite_eq_right h]; exact List.getElem_set_ne (Ne.symm h) _

private theorem array_update_get {α : Type} {a a' : Array α 17#usize} {i : Usize} {x : α} {k : ℕ}
    (hv : a'.val = a.val.set i.val x) (hi : i.val = k) (j : ℕ) (hj : j < 17) :
    a'.val[j]'(lt17 _ hj) = if j = k then x else a.val[j]'(lt17 _ hj) := by
  simp only [hv, hi]
  by_cases h : j = k
  · subst h; rw [ite_eq_left rfl]; exact List.getElem_set_self _
  · rw [ite_eq_right h]; exact List.getElem_set_ne (Ne.symm h) _

private theorem wide4_get (w0 : Array Quintic 17#usize)
    (hw0 : ∀ (j : ℕ) (hj : j < 17), w0.val[j]'(lt17 _ hj) = Quintic.ZERO)
    (q13 q14 q15 q16 : Quintic) :
    let w1 := Aeneas.Std.Array.set w0 13#usize q13
    let w2 := Aeneas.Std.Array.set w1 14#usize q14
    let w3 := Aeneas.Std.Array.set w2 15#usize q15
    let w4 := Aeneas.Std.Array.set w3 16#usize q16
    (∀ (j : ℕ) (hj : j < 17),
      w4.val[j]'(lt17 _ hj) =
        if j = 16 then q16 else if j = 15 then q15 else if j = 14 then q14
        else if j = 13 then q13 else Quintic.ZERO) ∧
    Array.index_mut_usize w0 13#usize = Result.ok (Quintic.ZERO, fun v => Aeneas.Std.Array.set w0 13#usize v) ∧
    Array.index_mut_usize w1 14#usize = Result.ok (Quintic.ZERO, fun v => Aeneas.Std.Array.set w1 14#usize v) ∧
    Array.index_mut_usize w2 15#usize = Result.ok (Quintic.ZERO, fun v => Aeneas.Std.Array.set w2 15#usize v) ∧
    Array.index_mut_usize w3 16#usize = Result.ok (Quintic.ZERO, fun v => Aeneas.Std.Array.set w3 16#usize v) := by
  intro w1 w2 w3 w4
  have h13v : (13#usize).val = 13 := by simp
  have h14v : (14#usize).val = 14 := by simp
  have h15v : (15#usize).val = 15 := by simp
  have h16v : (16#usize).val = 16 := by simp
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro j hj
    refine (array_set_get w3 16#usize h16v q16 j hj).trans ?_
    by_cases h16 : j = 16
    · simp only [h16, ↓reduceIte]
    · simp only [h16, ↓reduceIte]
      refine (array_set_get w2 15#usize h15v q15 j hj).trans ?_
      by_cases h15 : j = 15
      · simp only [h15, ↓reduceIte]
      · simp only [h15, ↓reduceIte]
        refine (array_set_get w1 14#usize h14v q14 j hj).trans ?_
        by_cases h14 : j = 14
        · simp only [h14, ↓reduceIte]
        · simp only [h14, ↓reduceIte]
          refine (array_set_get w0 13#usize h13v q13 j hj).trans ?_
          by_cases h13 : j = 13
          · simp only [h13, ↓reduceIte]
          · simp only [h13, ↓reduceIte]; exact hw0 j hj
  · rw [array_index_mut_ok' w0 13#usize (lt17 _ (by simp))]
    exact congrArg (fun x => Result.ok (x, fun v => Aeneas.Std.Array.set w0 13#usize v)) (hw0 13 (by decide))
  · rw [array_index_mut_ok' w1 14#usize (lt17 _ (by simp))]
    have e1 := array_set_get w0 13#usize h13v q13 14 (by decide)
    rw [ite_eq_right (by decide : (14 : ℕ) ≠ 13), hw0 14 (by decide)] at e1
    exact congrArg (fun x => Result.ok (x, fun v => Aeneas.Std.Array.set w1 14#usize v)) e1
  · rw [array_index_mut_ok' w2 15#usize (lt17 _ (by simp))]
    have e2 := array_set_get w1 14#usize h14v q14 15 (by decide)
    have e1 := array_set_get w0 13#usize h13v q13 15 (by decide)
    rw [ite_eq_right (by decide : (15 : ℕ) ≠ 13), hw0 15 (by decide)] at e1
    rw [ite_eq_right (by decide : (15 : ℕ) ≠ 14)] at e2
    exact congrArg (fun x => Result.ok (x, fun v => Aeneas.Std.Array.set w2 15#usize v)) (e2.trans e1)
  · rw [array_index_mut_ok' w3 16#usize (lt17 _ (by simp))]
    have e3 := array_set_get w2 15#usize h15v q15 16 (by decide)
    have e2 := array_set_get w1 14#usize h14v q14 16 (by decide)
    have e1 := array_set_get w0 13#usize h13v q13 16 (by decide)
    rw [ite_eq_right (by decide : (16 : ℕ) ≠ 13), hw0 16 (by decide)] at e1
    rw [ite_eq_right (by decide : (16 : ℕ) ≠ 14)] at e2
    rw [ite_eq_right (by decide : (16 : ℕ) ≠ 15)] at e3
    exact congrArg (fun x => Result.ok (x, fun v => Aeneas.Std.Array.set w3 16#usize v)) (e3.trans (e2.trans e1))

private theorem wide5_hi_eq {w4 w5 w7 : Array Quintic 17#usize} {q12 q13 q14 q15 q16 : Quintic}
    (hw4 : ∀ (j : ℕ) (hj : j < 17), w4.val[j]'(lt17 _ hj) =
      if j = 16 then q16 else if j = 15 then q15 else if j = 14 then q14
      else if j = 13 then q13 else Quintic.ZERO)
    (hw5 : w5.val = w4.val.set (12#usize).val q12)
    (hge12 : ∀ (j : Fin 17), 12 ≤ j.val → w7.val[j.val]'(lt17 _ j.isLt) = w5.val[j.val]'(lt17 _ j.isLt)) :
    w7.val[12]'(lt17 _ (by decide)) = q12 ∧
    w7.val[13]'(lt17 _ (by decide)) = q13 ∧
    w7.val[14]'(lt17 _ (by decide)) = q14 ∧
    w7.val[15]'(lt17 _ (by decide)) = q15 ∧
    w7.val[16]'(lt17 _ (by decide)) = q16 := by
  have g5 := fun j hj => array_update_get hw5 usize_val_12 j hj
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · exact (hge12 12 (by decide)).trans ((g5 12 (by decide)).trans (ite_eq_left rfl))
  · exact (hge12 13 (by decide)).trans ((g5 13 (by decide)).trans ((ite_eq_right (by decide)).trans (hw4 13 (by decide))))
  · exact (hge12 14 (by decide)).trans ((g5 14 (by decide)).trans ((ite_eq_right (by decide)).trans (hw4 14 (by decide))))
  · exact (hge12 15 (by decide)).trans ((g5 15 (by decide)).trans ((ite_eq_right (by decide)).trans (hw4 15 (by decide))))
  · exact (hge12 16 (by decide)).trans ((g5 16 (by decide)).trans ((ite_eq_right (by decide)).trans (hw4 16 (by decide))))

/-- Exact Stage-2 refinement of `beforeOpening` and `commit_helpers` against the online log `L`
under `V2.Prover9.Joint inst hash (block ∘ H)`. Lifted to `OpenHash` below via `abstractHash`. -/
theorem commit_helpers_exact {H_t : Type}
    (inst : aspis_core.digest.Digest32 H_t) (hash : H_t)
    (H : V2.MultiRho3.Hash) (hO : V2.Prover9.Joint inst hash (block ∘ H))
    (hopt : OptionTrySpec) (htr : TryReserveExactSpec) (htrunc : VecTruncateSpec)
    (hclr : VecClearSpec) (hrev : U32ReverseBitsExactSpec) (hrev8 : U8ReverseBitsExactSpec)
    (hdrop : CoreMemDropSpec)
    (pub : aspis_statement.pool_v1.f5w24_types.PairForestTerminalStatement24)
    (a : Online.Input) (s : Digest) (i : Fin 8)
    (t : IOP.Witness M) (hv : ValidPayment a t (V2.Helper3.rustActOf a.statement t))
    (hvar : match pub.payment with
      | .PrivateTransfer _ => rustVariantOf a.statement = aspis_statement.pool_v1.f5w24_copy.Variant24.PrivateTransfer
      | .Withdrawal _ => rustVariantOf a.statement = aspis_statement.pool_v1.f5w24_copy.Variant24.Withdrawal)
    (happ : a.statement.appendIndex = pub.transition.live_snapshot.next_pair_index.val)
    (hterm : TerminalF5W24Spec pub (V2.Prover7.terminal a.statement))
    (W : Coins)
    (hW_eq : W = permSeed R3.FieldOrder.layout e₀ a.bytes (H (List.ofFn a.bytes.bytes)) H s)
    (ok : usable e₀ (layout (fun j => expansionWord H a.bytes (H (List.ofFn a.bytes.bytes)) s (i, j))))
    (L : Online.Log)
    (hL : L = MultiRho3.logOf e₀ H ⟨a.bytes, realArith e₀ a t (V2.Helper3.rustActOf a.statement t)⟩ W)
    (hlive : Online.live e₀ W L i)
    (shared1024 shared256 : f5w24_prover.SharedLoPoints)
    (hsh1024 : SharedLoPointsInv 1024 shared1024)
    (folded_salt_seed : Block)
    (c1_tree : f5w24_prover.PrunedArityTree)
    (base_coeffs : Array (Array M31 1024#usize) 27#usize)
    (d_coeffs : Array Quintic 1024#usize)
    (hc1 : TreeCommitted (block ∘ H)
      (c1LeafDigest (block ∘ H) (rowBlk H a.bytes s i 7) (c1Col32 base_coeffs d_coeffs)) c1_tree)
    (hbase_c : ∀ (l : Fin 27) (j : Fin 1024),
      CanonM31 ((base_coeffs.val[l.val]'(lt27 _ l.isLt)).val[j.val]'(lt1024 _ j.isLt)))
    (hd_c : ∀ j : Fin 1024, CanonF (d_coeffs.val[j.val]'(lt1024 _ j.isLt)))
    (public_bytes : alloc.vec.Vec U8)
    (hpub_bytes : ProverRefine2.bytes public_bytes.val = List.ofFn a.bytes.bytes)
    (noised : aspis_statement.pool_v1.f5w24_trace.Trace24)
    (htr_ref : TraceStateRefines noised.state
      (Payment.base (realTrace t (X (layout (fun j => expansionWord H a.bytes (H (List.ofFn a.bytes.bytes)) s (i, j)))) 0)))
    (base_rows : Array (Array M31 1024#usize) 27#usize)
    (d_rows h1_pad_rows h2_pad_rows : Array Quintic 1024#usize)
    (hbase_r : ∀ (l : Fin 27) (j : Fin 1024),
      CanonM31 ((base_rows.val[l.val]'(lt27 _ l.isLt)).val[j.val]'(lt1024 _ j.isLt)))
    (hd_r : ∀ j : Fin 1024, CanonF (d_rows.val[j.val]'(lt1024 _ j.isLt)))
    (hh1_p : ∀ r : ℕ, (hr : r < 1024) → CanonF (h1_pad_rows.val[r]'(lt1024 _ hr)))
    (hh2_p : ∀ r : ℕ, (hr : r < 1024) → CanonF (h2_pad_rows.val[r]'(lt1024 _ hr)))
    (hh1_z : ∀ r : ℕ, (hr : r < 1024) → isActiveMask24 r = true →
      absF (h1_pad_rows.val[r]'(lt1024 _ hr)) = 0)
    (hh2_z : ∀ r : ℕ, (hr : r < 1024) → isActiveMask24 r = true →
      absF (h2_pad_rows.val[r]'(lt1024 _ hr)) = 0)
    (hbase_row : ∀ (c : Fin 27) (r : Fin 1024),
      let raw := fun k => expansionWord H a.bytes (H (List.ofFn a.bytes.bytes)) s (i, k)
      absM31 ((base_rows.val[c.val]'(lt27 _ c.isLt)).val[r.val]'(lt1024 _ r.isLt)) =
        (freeMap (X (layout raw)) + t) c (Payment.rowOrder r))
    (hbase_perm : ∀ (c : Fin 27) (j : Fin 1024),
      (base_coeffs.val[c.val]'(lt27 _ c.isLt)).val[j.val]'(lt1024 _ j.isLt) =
      (base_rows.val[c.val]'(lt27 _ c.isLt)).val[(Payment.swapDigits j).val]'(lt1024 _ (Payment.swapDigits j).isLt))
    (hd_exact : ∀ r : Fin 1024,
      absF (d_rows.val[r.val]'(lt1024 _ r.isLt)) =
        if r.val = 0 then
          (drawAt H a.bytes s i (fin2 r)).get (allRows H a.bytes s i ok (fin2 r)) -
            ∑ u ∈ Finset.univ.filter (fun u : Fin 1024 => !isActiveMask24 u.val),
              (drawAt H a.bytes s i (fin2 u)).get (allRows H a.bytes s i ok (fin2 u))
        else (drawAt H a.bytes s i (fin2 r)).get (allRows H a.bytes s i ok (fin2 r)))
    (hd_coeff : ∀ j : Fin 1024,
      d_coeffs.val[j.val]'(lt1024 _ j.isLt) =
        d_rows.val[(Payment.swapDigits j).val]'(lt1024 _ (Payment.swapDigits j).isLt))
    (hh1_exact : ∀ r : Fin 1024, isActiveMask24 r.val = false →
      absF (h1_pad_rows.val[r.val]'(lt1024 _ r.isLt)) =
        if r.val = 1023 then
          (drawAt H a.bytes s i (fin0 r)).get (allRows H a.bytes s i ok (fin0 r)) -
            ∑ u ∈ Finset.univ.filter (fun u : Fin 1024 => !isActiveMask24 u.val),
              (drawAt H a.bytes s i (fin0 u)).get (allRows H a.bytes s i ok (fin0 u))
        else (drawAt H a.bytes s i (fin0 r)).get (allRows H a.bytes s i ok (fin0 r)))
    (hh2_exact : ∀ r : Fin 1024, isActiveMask24 r.val = false →
      absF (h2_pad_rows.val[r.val]'(lt1024 _ r.isLt)) =
        if r.val = 1023 then
          (drawAt H a.bytes s i (fin1 r)).get (allRows H a.bytes s i ok (fin1 r)) -
            ∑ u ∈ Finset.univ.filter (fun u : Fin 1024 => !isActiveMask24 u.val),
              (drawAt H a.bytes s i (fin1 u)).get (allRows H a.bytes s i ok (fin1 u))
        else (drawAt H a.bytes s i (fin1 r)).get (allRows H a.bytes s i ok (fin1 r))) :
    let raw := fun k => expansionWord H a.bytes (H (List.ofFn a.bytes.bytes)) s (i, k)
    let actOf := V2.Helper3.rustActOf a.statement t
    let rawP := replies L i
    let z := challenges rawP
    let pts := Wire.points e₀ z
    let c1_salt := rowBlk H a.bytes s i 7
    let c2_salt := rowBlk H a.bytes s i 8
    (circles e₀ z.1.1 = none →
      beforeOpening inst pub hash true shared1024 shared256
        c1_salt c2_salt folded_salt_seed c1_tree base_coeffs d_coeffs
        public_bytes noised base_rows d_rows h1_pad_rows h2_pad_rows =
          Result.ok (core.result.Result.Err verifier.Error.Rejected) ∧
      f5w24_prover.commit_helpers inst pub hash true shared1024 shared256
        c1_salt c2_salt folded_salt_seed c1_tree base_coeffs d_coeffs
        public_bytes noised base_rows d_rows h1_pad_rows h2_pad_rows =
          Result.ok (core.result.Result.Err verifier.Error.Rejected)) ∧
    (circles e₀ z.1.1 ≠ none →
      ∃ o : OpeningIn,
        beforeOpening inst pub hash true shared1024 shared256
          c1_salt c2_salt folded_salt_seed c1_tree base_coeffs d_coeffs
          public_bytes noised base_rows d_rows h1_pad_rows h2_pad_rows =
            Result.ok (core.result.Result.Ok o) ∧
        f5w24_prover.commit_helpers inst pub hash true shared1024 shared256
          c1_salt c2_salt folded_salt_seed c1_tree base_coeffs d_coeffs
          public_bytes noised base_rows d_rows h1_pad_rows h2_pad_rows =
            f5w24_prover.prove_opening inst pub hash true shared1024 shared256
              c1_salt c2_salt folded_salt_seed c1_tree base_coeffs d_coeffs
              o.c2 o.a1 o.a2 o.sem o.state o.alpha o.z0 o.z1 o.z2 ∧
        TreeCommitted (block ∘ H) (c2LeafDigest (block ∘ H) c2_salt (c2Col10 o.a1 o.a2)) o.c2 ∧
        (∀ j : Fin 1024, CanonF (o.a1.val[j.val]'(lt1024 _ j.isLt))) ∧
        (∀ j : Fin 1024, CanonF (o.a2.val[j.val]'(lt1024 _ j.isLt))) ∧
        (∀ j : Fin 1024,
          jointVec e₀ (layout raw) (actOf (X (layout raw)) (copyCh e₀ rawP)) (atCol 0 j) =
            absF (o.a1.val[j.val]'(lt1024 _ j.isLt))) ∧
        (∀ j : Fin 1024,
          jointVec e₀ (layout raw) (actOf (X (layout raw)) (copyCh e₀ rawP)) (atCol 1 j) =
            absF (o.a2.val[j.val]'(lt1024 _ j.isLt))) ∧
        o.sem.val.length = 8024 ∧
        ProverRefine2.bytes o.sem.val = octets (root L i 0) ++ Wire.semantic L i ∧
        o.state = block (rawP 131) ∧
        (∀ m : Fin 10, CanonF (o.alpha.val[m.val]'(lt10 _ m.isLt))) ∧
        (∀ m : Fin 10, absF (o.alpha.val[m.val]'(lt10 _ m.isLt)) = pts.x m) ∧
        OnCircleF (pts.t 0) o.z0 ∧ OnCircleF (pts.t 1) o.z1 ∧ OnCircleF (pts.t 2) o.z2) := by
  intro raw actOf rawP z pts c1_salt c2_salt
  let req : Online.Request := ⟨a.bytes, realArith e₀ a t actOf⟩
  have hW : W.expansion i = layout raw := by rw [hW_eq]; unfold permSeed; rfl
  have hlive' : Online.live e₀ W (MultiRho3.logOf e₀ H req W) i := by rw [← hL]; exact hlive
  have hpub_len : public_bytes.val.length = 2037 := by
    have h1 : (ProverRefine2.bytes public_bytes.val).length = public_bytes.val.length := by
      simp [ProverRefine2.bytes]
    rw [← h1, hpub_bytes, List.length_ofFn]
  -- Tree 0 root = `block (root L i 0)`
  have hj2 : ∀ j : Fin 1024,
      jointVec e₀ (layout raw) (actOf (X (layout raw)) (copyCh e₀ rawP)) (atCol 2 j) =
        absF (d_coeffs.val[j.val]'(lt1024 _ j.isLt)) := fun j =>
    jointVec_block2_eq_dc H a.bytes s i ok d_rows d_coeffs hd_exact hd_coeff _ j
  have hc1_cols : ∀ (c : Fin 32) (j : Fin 1024),
      c1Col32 base_coeffs d_coeffs c j = (realArith e₀ a t actOf).first (W.expansion i) c j := by
    rw [hW_eq]
    exact c1Col32_eq_first_rows H a s i t actOf ok base_rows base_coeffs d_rows d_coeffs
      hd_c hbase_row hbase_perm hd_exact hd_coeff
  let c1_root := fullMerkleLayer (block ∘ H) (c1LeafDigest (block ∘ H) c1_salt (c1Col32 base_coeffs d_coeffs)) 21 0
  have hc1_root_log : c1_root = block (root L i 0) :=
    c1_root_eq_log H a s i t actOf hv base_coeffs d_coeffs W hW_eq L hL hlive hc1_cols
  have hc1_root : f5w24_prover.PrunedArityTree.root c1_tree = Result.ok c1_root :=
    tree_root_refines (block ∘ H) _ c1_tree hc1
  let sem0 := alloc.vec.Vec.with_capacity U8 8024#usize
  obtain ⟨sem1, hsem1_ext, hsem1_v⟩ := vec_extend_u8 sem0 (Array.to_slice c1_root)
    (by simp [sem0, alloc.vec.Vec.with_capacity, alloc.vec.Vec.new, Array.val_to_slice, array32_len c1_root])
  have hsem1_len : sem1.val.length = 32 := by
    rw [hsem1_v]; simp [sem0, alloc.vec.Vec.with_capacity, alloc.vec.Vec.new, Array.val_to_slice, array32_len c1_root]
  have hsem1_b : ProverRefine2.bytes sem1.val = octets (root L i 0) := by
    rw [hsem1_v]; simp [sem0, alloc.vec.Vec.with_capacity, alloc.vec.Vec.new, Array.val_to_slice]
    rw [hc1_root_log, ← octets_value, roundtrip]
  let st0 := semInitState (block ∘ H) (alloc.vec.Vec.deref public_bytes) c1_root
  have hst0_log : st0 = block (rawP 0) := by
    dsimp only [st0]; rw [hc1_root_log]
    have hsi := semInitState_eq_log H a t actOf hv W i hlive' public_bytes hpub_bytes
    dsimp only at hsi; rw [← hL] at hsi; exact hsi
  have hst0_dig : inst.digest hash (Array.to_slice (Array.make 6#usize
      [r1_wire.DOMAIN, f5w24_format.DOMAIN_TAG, Array.to_slice (Array.make 1#usize [0#u8]),
       Array.to_slice (core.num.U32.to_le_bytes (UScalar.cast .U32 (alloc.vec.Vec.len public_bytes))),
       alloc.vec.Vec.deref public_bytes, Array.to_slice c1_root])) = Result.ok st0 := by
    rw [hO.digest.1]
    have hkey6 : keyBytes (Array.to_slice (Array.make 6#usize
        [r1_wire.DOMAIN, f5w24_format.DOMAIN_TAG, Array.to_slice (Array.make 1#usize [0#u8]),
         Array.to_slice (core.num.U32.to_le_bytes (UScalar.cast .U32 (alloc.vec.Vec.len public_bytes))),
         alloc.vec.Vec.deref public_bytes, Array.to_slice c1_root])) =
        ProverRefine2.bytes r1_wire.DOMAIN.val ++ ProverRefine2.bytes f5w24_format.DOMAIN_TAG.val ++
        [0] ++ le32 (alloc.vec.Vec.deref public_bytes).val.length ++
        ProverRefine2.bytes (alloc.vec.Vec.deref public_bytes).val ++ octets (value c1_root) := by
      simp only [keyBytes, Array.val_to_slice, Array.make_val, List.flatMap_cons, List.flatMap_nil,
        List.append_nil, List.append_assoc, octets_value]
      have hlen_u32 : (UScalar.cast .U32 (alloc.vec.Vec.len public_bytes)).val = public_bytes.val.length :=
        UScalar.cast_val_mod_pow_of_inBounds_eq _ _ (by change public_bytes.val.length < 2 ^ 32; omega)
      have h0 : ProverRefine2.bytes [0#u8] = [0] := rfl
      have hle' : ProverRefine2.bytes (core.num.U32.to_le_bytes (UScalar.cast .U32 (alloc.vec.Vec.len public_bytes))).val =
          le32 (alloc.vec.Vec.deref public_bytes).val.length := by
        rw [ProverRefine2.word_bytes, hlen_u32, vec_deref_val']
      rw [h0, hle']
    rw [hkey6]; unfold st0 semInitState; rfl
  -- Rows 0..3: four empty records -> lam1, chi1, lam2, chi2 = scalar 2, 5, 8, 11
  let empty_sl := Array.to_slice (Std.Array.empty U8)
  have hempty_rec : ∀ (row : U8), row.val ≤ 3 →
      ∃ rv : alloc.vec.Vec U8, f5w24_format.encode_record_f5 row empty_sl = Result.ok (core.result.Result.Ok rv) ∧
        rv.val.length = 5 ∧ ProverRefine2.bytes rv.val = [0] ++ le32 0 := by
    intro row hrow
    have hsh : f5w24_format.row_shape_f5 row = Result.ok (some (0#u8, 0#usize)) := row_shape_empty_lo row hrow
    obtain ⟨rv, hok, hb⟩ := encode_record_f5_refines row 0#u8 0#usize empty_sl hsh rfl (by decide) (usize_max_ge_big 5 (by decide))
    refine ⟨rv, hok, ?_, ?_⟩
    · have hbl : (ProverRefine2.bytes rv.val).length = rv.val.length := by simp [ProverRefine2.bytes]
      rw [← hbl, hb]; simp [le32, empty_sl, Array.val_to_slice, Std.Array.empty, ProverRefine2.bytes]
    · rw [hb]; have hb0 : ProverRefine2.byte 0#u8 = 0 := rfl
      simp [hb0, empty_sl, Array.val_to_slice, Std.Array.empty, ProverRefine2.bytes]
  have hempty_step : ∀ (r : ℕ) (hr : r ≤ 3) (bs : Bytes),
      let step := semAbsorbSampleStep (block ∘ H) r ([0] ++ le32 0) (block (rawP ⟨3 * r, by omega⟩)) bs
      step.1 = block (rawP ⟨3 * r + 3, by omega⟩) ∧
      step.2.1 = bs ++ Wire.frame L i (1 + 3 * r) 34 ∧
      step.2.2 = scalar e₀ rawP (2 + 3 * r) := by
    intro r hr bs
    have hsh : Exchange.shape r = some ([0], 0) := by
      unfold Exchange.shape; rw [ite_eq_left (by omega)]
    have hb0 : Online.body req W L i r 0 = [] := by
      unfold Online.body
      rw [ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega)]
      unfold Online.words; rfl
    have hs := semAbsorbSampleStep_eq_log H a t actOf hv W i hlive' r (by omega) [0] 0 hsh bs
    dsimp only at hs; rw [← hL, hb0, List.append_nil] at hs; exact hs
  obtain ⟨r0v, hr0_ok, hr0_len, hr0_b⟩ := hempty_rec 0#u8 (by decide)
  obtain ⟨sem2, hsem2_ext, hsem2_v⟩ := vec_extend_u8 sem1 (alloc.vec.Vec.deref r0v)
    (by rw [vec_deref_val', hr0_len, hsem1_len]; decide)
  obtain ⟨q_lam1, hlam1_ok, clam1, alam1⟩ := commit_helpers_absorb_sample_refines inst hash (block ∘ H)
    hO.digest 0#u8 empty_sl st0 sem1 r0v hr0_ok sem2 hsem2_ext
  have hs0 := hempty_step 0 (by decide) (octets (root L i 0))
  unfold semAbsorbSampleStep at hs0
  have hst1_eq : (block ∘ H) (octets (value ((block ∘ H) (octets (value st0) ++ [0, (160 + (0#u8).val).toUInt8] ++ ProverRefine2.bytes r0v.val))) ++ [2]) = block (rawP 3) := by
    rw [hst0_log, hr0_b]; exact hs0.1
  have hlam1_val : absF q_lam1 = scalar e₀ rawP 2 := by
    rw [alam1, hst0_log, hr0_b]; exact hs0.2.2
  have hsem2_b : ProverRefine2.bytes sem2.val = octets (root L i 0) ++ Wire.frame L i 1 34 := by
    rw [hsem2_v, bytes_append, vec_deref_val', hsem1_b, hr0_b]; exact hs0.2.1
  obtain ⟨r1v, hr1_ok, hr1_len, hr1_b⟩ := hempty_rec 1#u8 (by decide)
  obtain ⟨sem3, hsem3_ext, hsem3_v⟩ := vec_extend_u8 sem2 (alloc.vec.Vec.deref r1v)
    (by rw [vec_deref_val', hr1_len, hsem2_v, List.length_append, vec_deref_val', hr0_len, hsem1_len]; decide)
  obtain ⟨q_chi1, hchi1_ok, cchi1, achi1⟩ := commit_helpers_absorb_sample_refines inst hash (block ∘ H)
    hO.digest 1#u8 empty_sl (block (rawP 3)) sem2 r1v hr1_ok sem3 hsem3_ext
  have hs1 := hempty_step 1 (by decide) (ProverRefine2.bytes sem2.val)
  unfold semAbsorbSampleStep at hs1
  have hst2_eq : (block ∘ H) (octets (value ((block ∘ H) (octets (value (block (rawP 3))) ++ [0, (160 + (1#u8).val).toUInt8] ++ ProverRefine2.bytes r1v.val))) ++ [2]) = block (rawP 6) := by
    rw [hr1_b]; exact hs1.1
  have hchi1_val : absF q_chi1 = scalar e₀ rawP 5 := by
    rw [achi1, hr1_b]; exact hs1.2.2
  have hsem3_b : ProverRefine2.bytes sem3.val = ProverRefine2.bytes sem2.val ++ Wire.frame L i 4 34 := by
    rw [hsem3_v, bytes_append, vec_deref_val', hr1_b]; exact hs1.2.1
  obtain ⟨r2v, hr2_ok, hr2_len, hr2_b⟩ := hempty_rec 2#u8 (by decide)
  obtain ⟨sem4, hsem4_ext, hsem4_v⟩ := vec_extend_u8 sem3 (alloc.vec.Vec.deref r2v)
    (by rw [vec_deref_val', hr2_len, hsem3_v, List.length_append, hsem2_v, List.length_append,
        vec_deref_val', vec_deref_val', hr1_len, hr0_len, hsem1_len]; decide)
  obtain ⟨q_lam2, hlam2_ok, clam2, alam2⟩ := commit_helpers_absorb_sample_refines inst hash (block ∘ H)
    hO.digest 2#u8 empty_sl (block (rawP 6)) sem3 r2v hr2_ok sem4 hsem4_ext
  have hs2 := hempty_step 2 (by decide) (ProverRefine2.bytes sem3.val)
  unfold semAbsorbSampleStep at hs2
  have hst3_eq : (block ∘ H) (octets (value ((block ∘ H) (octets (value (block (rawP 6))) ++ [0, (160 + (2#u8).val).toUInt8] ++ ProverRefine2.bytes r2v.val))) ++ [2]) = block (rawP 9) := by
    rw [hr2_b]; exact hs2.1
  have hlam2_val : absF q_lam2 = scalar e₀ rawP 8 := by
    rw [alam2, hr2_b]; exact hs2.2.2
  have hsem4_b : ProverRefine2.bytes sem4.val = ProverRefine2.bytes sem3.val ++ Wire.frame L i 7 34 := by
    rw [hsem4_v, bytes_append, vec_deref_val', hr2_b]; exact hs2.2.1
  obtain ⟨r3v, hr3_ok, hr3_len, hr3_b⟩ := hempty_rec 3#u8 (by decide)
  obtain ⟨sem5, hsem5_ext, hsem5_v⟩ := vec_extend_u8 sem4 (alloc.vec.Vec.deref r3v)
    (by rw [vec_deref_val', hr3_len, hsem4_v, List.length_append, hsem3_v, List.length_append,
        hsem2_v, List.length_append, vec_deref_val', vec_deref_val', vec_deref_val',
        hr2_len, hr1_len, hr0_len, hsem1_len]; decide)
  obtain ⟨q_chi2, hchi2_ok, cchi2, achi2⟩ := commit_helpers_absorb_sample_refines inst hash (block ∘ H)
    hO.digest 3#u8 empty_sl (block (rawP 9)) sem4 r3v hr3_ok sem5 hsem5_ext
  have hs3 := hempty_step 3 (by decide) (ProverRefine2.bytes sem4.val)
  unfold semAbsorbSampleStep at hs3
  have hst4_eq : (block ∘ H) (octets (value ((block ∘ H) (octets (value (block (rawP 9))) ++ [0, (160 + (3#u8).val).toUInt8] ++ ProverRefine2.bytes r3v.val))) ++ [2]) = block (rawP 12) := by
    rw [hr3_b]; exact hs3.1
  have hchi2_val : absF q_chi2 = scalar e₀ rawP 11 := by
    rw [achi2, hr3_b]; exact hs3.2.2
  have hsem5_b : ProverRefine2.bytes sem5.val = ProverRefine2.bytes sem4.val ++ Wire.frame L i 10 34 := by
    rw [hsem5_v, bytes_append, vec_deref_val', hr3_b]; exact hs3.2.1
  have hsem5_len : sem5.val.length = 52 := by
    rw [hsem5_v, List.length_append, hsem4_v, List.length_append, hsem3_v, List.length_append,
        hsem2_v, List.length_append, vec_deref_val', vec_deref_val', vec_deref_val', vec_deref_val',
        hr3_len, hr2_len, hr1_len, hr0_len, hsem1_len]
  -- wide4
  let wide0 := Array.repeat 17#usize Quintic.ZERO
  let wide1 := Aeneas.Std.Array.set wide0 13#usize q_lam1
  let wide2 := Aeneas.Std.Array.set wide1 14#usize q_chi1
  let wide3 := Aeneas.Std.Array.set wide2 15#usize q_lam2
  let wide4 := Aeneas.Std.Array.set wide3 16#usize q_chi2
  obtain ⟨hw4_val, hm13, hm14, hm15, hm16⟩ := wide4_get wide0
    (fun j _ => array_repeat_get Quintic.ZERO j _) q_lam1 q_chi1 q_lam2 q_chi2
  have hw4_13 : Array.index_usize wide4 13#usize = Result.ok q_lam1 := by
    rw [array_index_ok' wide4 13#usize (lt17 _ usize_lt17_13)]; exact congrArg Result.ok (hw4_val 13 (by decide))
  have hw4_14 : Array.index_usize wide4 14#usize = Result.ok q_chi1 := by
    rw [array_index_ok' wide4 14#usize (lt17 _ usize_lt17_14)]; exact congrArg Result.ok (hw4_val 14 (by decide))
  have hw4_15 : Array.index_usize wide4 15#usize = Result.ok q_lam2 := by
    rw [array_index_ok' wide4 15#usize (lt17 _ usize_lt17_15)]; exact congrArg Result.ok (hw4_val 15 (by decide))
  have hw4_16 : Array.index_usize wide4 16#usize = Result.ok q_chi2 := by
    rw [array_index_ok' wide4 16#usize (lt17 _ usize_lt17_16)]; exact congrArg Result.ok (hw4_val 16 (by decide))
  -- Copy helpers + padding + S2 coefficients -> exact `jointVec` on blocks 0 & 1!
  obtain ⟨h1_act, h2_act, h1_rows, h2_rows, eh1_act, eh1_pad, eh2_act, eh2_pad, hrust_act⟩ :=
    commit_helpers_padded_helpers_eq_rustActOf a.statement t (X (layout raw)) noised.state htr_ref
      pub.transition.live_snapshot.next_pair_index happ q_lam1 q_chi1 q_lam2 q_chi2 clam1 cchi1 clam2 cchi2
      h1_pad_rows h2_pad_rows hh1_p hh2_p hh1_z hh2_z
  obtain ⟨h1_ref, eh1_ref, sh1_ref⟩ :=
    build_copy_helper_f5w24_refines a.statement (Payment.base (realTrace t (X (layout raw)) 0))
      noised.state htr_ref pub.transition.live_snapshot.next_pair_index happ q_lam1 q_chi1 clam1 cchi1
  obtain ⟨h2_ref, eh2_ref, sh2_ref⟩ :=
    build_copy_helper_f5w24_refines a.statement (Payment.base (realTrace t (X (layout raw)) 0))
      noised.state htr_ref pub.transition.live_snapshot.next_pair_index happ q_lam2 q_chi2 clam2 cchi2
  have hh1_aeq : h1_act = h1_ref := hok_inj (eh1_act.symm.trans eh1_ref)
  have hh2_aeq : h2_act = h2_ref := hok_inj (eh2_act.symm.trans eh2_ref)
  obtain ⟨h1_r', eh1_r', hh1_rs⟩ := add_padding_refines h1_act h1_pad_rows
    (fun r hr => hh1_aeq ▸ (sh1_ref r hr).1) hh1_p
  obtain ⟨h2_r', eh2_r', hh2_rs⟩ := add_padding_refines h2_act h2_pad_rows
    (fun r hr => hh2_aeq ▸ (sh2_ref r hr).1) hh2_p
  have hh1_req : h1_rows = h1_r' := hok_inj (eh1_pad.symm.trans eh1_r')
  have hh2_req : h2_rows = h2_r' := hok_inj (eh2_pad.symm.trans eh2_r')
  have hh1_rc : ∀ j : Fin 1024, CanonF (h1_rows.val[j.val]'(lt1024 _ j.isLt)) :=
    fun j => hh1_req ▸ (hh1_rs j.val j.isLt).1
  have hh2_rc : ∀ j : Fin 1024, CanonF (h2_rows.val[j.val]'(lt1024 _ j.isLt)) :=
    fun j => hh2_req ▸ (hh2_rs j.val j.isLt).1
  have hh1_inact : ∀ r : Fin 1024, isActiveMask24 r.val = false →
      absF (h1_rows.val[r.val]'(lt1024 _ r.isLt)) =
        absF (h1_pad_rows.val[r.val]'(lt1024 _ r.isLt)) := by
    intro r hr
    have hadd := hh1_req ▸ (hh1_rs r.val r.isLt).2
    have hact0 : absF (h1_act.val[r.val]'(lt1024 _ r.isLt)) = 0 := by
      rw [hh1_aeq, (sh1_ref r.val r.isLt).2]
      exact rustHelperRow_inactive_zero _ _ _ r.val hr
    rw [hadd, hact0, zero_add]
  have hh2_inact : ∀ r : Fin 1024, isActiveMask24 r.val = false →
      absF (h2_rows.val[r.val]'(lt1024 _ r.isLt)) =
        absF (h2_pad_rows.val[r.val]'(lt1024 _ r.isLt)) := by
    intro r hr
    have hadd := hh2_req ▸ (hh2_rs r.val r.isLt).2
    have hact0 : absF (h2_act.val[r.val]'(lt1024 _ r.isLt)) = 0 := by
      rw [hh2_aeq, (sh2_ref r.val r.isLt).2]
      exact rustHelperRow_inactive_zero _ _ _ r.val hr
    rw [hadd, hact0, zero_add]
  obtain ⟨a1, ha1_ok, ha1_spec⟩ := variant_coefficients_s2_refines Quintic.Insts.CoreMarkerCopy h1_rows
  obtain ⟨a2, ha2_ok, ha2_spec⟩ := variant_coefficients_s2_refines Quintic.Insts.CoreMarkerCopy h2_rows
  have ha1_c : ∀ j : Fin 1024, CanonF (a1.val[j.val]'(lt1024 _ j.isLt)) := fun j => by
    rw [ha1_spec j]; exact hh1_rc (Payment.swapDigits j)
  have ha2_c : ∀ j : Fin 1024, CanonF (a2.val[j.val]'(lt1024 _ j.isLt)) := fun j => by
    rw [ha2_spec j]; exact hh2_rc (Payment.swapDigits j)
  have hcopy_ch : ((absF q_lam1, absF q_chi1), (absF q_lam2, absF q_chi2)) = copyCh e₀ rawP := by
    rw [hlam1_val, hchi1_val, hlam2_val, hchi2_val]; rfl
  have hrust_act' : ∀ k : Fin 426,
      if h : k.val < 213 then
        let r := Payment.Pin3.readRow (V2.Helper3.rustActiveRow ⟨k.val, h⟩)
        absF (h1_rows.val[r]'(lt1024 _ (Payment.number _).isLt)) = actOf (X (layout raw)) (copyCh e₀ rawP) k
      else
        let r := Payment.Pin3.readRow (V2.Helper3.rustActiveRow ⟨k.val - 213, by omega⟩)
        absF (h2_rows.val[r]'(lt1024 _ (Payment.number _).isLt)) = actOf (X (layout raw)) (copyCh e₀ rawP) k := by
    intro k
    have hk := hrust_act k
    rw [hcopy_ch] at hk
    exact hk
  have hj01 := jointVec_block01_eq_h12 H a.bytes s i ok (actOf (X (layout raw)) (copyCh e₀ rawP))
    h1_rows h2_rows a1 a2
    (fun r hr => (hh1_inact r hr).trans (hh1_exact r hr))
    (fun r hr => (hh2_inact r hr).trans (hh2_exact r hr))
    hrust_act' ha1_spec ha2_spec
  have hj0 : ∀ j : Fin 1024,
      jointVec e₀ (layout raw) (actOf (X (layout raw)) (copyCh e₀ rawP)) (atCol 0 j) =
        absF (a1.val[j.val]'(lt1024 _ j.isLt)) := hj01.1
  have hj1 : ∀ j : Fin 1024,
      jointVec e₀ (layout raw) (actOf (X (layout raw)) (copyCh e₀ rawP)) (atCol 1 j) =
        absF (a2.val[j.val]'(lt1024 _ j.isLt)) := hj01.2
  -- Commit C2 via `V2.Prover9.Checked.commit_c2_f5_refines` -> Tree 1 root = `block (root L i 1)`
  obtain ⟨c2_tree, hc2_ok, hc2_comm⟩ := V2.Prover9.Checked.commit_c2_f5_refines inst hash (block ∘ H)
    hO htr htrunc hrev hrev8 shared1024 hsh1024
    a1 a2 (fun j => limbs_of_canonF _ (ha1_c j)) (fun j => limbs_of_canonF _ (ha2_c j)) c2_salt
  let c2_root := fullMerkleLayer (block ∘ H) (c2LeafDigest (block ∘ H) c2_salt (c2Col10 a1 a2)) 21 0
  have hc2_root : f5w24_prover.PrunedArityTree.root c2_tree = Result.ok c2_root :=
    tree_root_refines (block ∘ H) _ c2_tree hc2_comm
  have hc2_root_log : c2_root = block (root L i 1) := by
    have hcols : ∀ (c : Fin 10) (j : Fin 1024),
        c2Col10 a1 a2 c j = (realArith e₀ a t actOf).second (W.expansion i) (replies L i) c j := by
      intro c j
      rw [hW_eq]
      exact congrFun (congrFun (c2Col10_eq_second H a s i t actOf rawP a1 a2 hj0 hj1) c) j
    exact c2_root_eq_log H a s i t actOf hv a1 a2 W hW_eq L hL hlive hcols
  -- Row 4: absorb c2_root -> wide[12] = scalar 14
  obtain ⟨r4v, hr4_ok, hr4_b⟩ := encode_record_f5_refines 4#u8 1#u8 32#usize (Array.to_slice c2_root)
    row_shape_4 (by rw [Array.val_to_slice, array32_len c2_root, usize_val_32]) (by decide) (usize_max_ge_big 37 (by decide))
  have hr4_len : r4v.val.length = 37 := by
    rw [← bytes_len, hr4_b]
    simp only [List.length_append, List.length_cons, List.length_nil, le32,
      Array.val_to_slice, bytes_len, array32_len c2_root]
  have hr4_exact : ProverRefine2.bytes r4v.val = [1] ++ le32 32 ++ Online.body req W L i 4 32 := by
    rw [hr4_b]
    have hbody4 : Online.body req W L i 4 32 = octets (root L i 1) := by
      unfold Online.body; rw [ite_eq_left rfl]
    rw [hbody4, Array.val_to_slice, show ProverRefine2.bytes c2_root.val = octets (value c2_root) from (octets_value c2_root).symm,
        hc2_root_log, roundtrip]
    rfl
  obtain ⟨sem6, hsem6_ext, hsem6_v⟩ := vec_extend_u8 sem5 (alloc.vec.Vec.deref r4v)
    (by rw [vec_deref_val', hr4_len, hsem5_len]; decide)
  obtain ⟨q_w12, hw12_ok, cw12, aw12⟩ := commit_helpers_absorb_sample_refines inst hash (block ∘ H)
    hO.digest 4#u8 (Array.to_slice c2_root) (block (rawP 12)) sem5 r4v hr4_ok sem6 hsem6_ext
  have hsh4 : Exchange.shape 4 = some ([1], 32) := by
    unfold Exchange.shape; rw [ite_eq_right (by decide), ite_eq_left rfl]
  have hs4 := semAbsorbSampleStep_eq_log H a t actOf hv W i hlive' 4 (by decide) [1] 32 hsh4
    (ProverRefine2.bytes sem5.val)
  dsimp only at hs4; rw [← hL] at hs4; unfold semAbsorbSampleStep at hs4
  have hst5_eq : (block ∘ H) (octets (value ((block ∘ H) (octets (value (block (rawP 12))) ++ [0, (160 + (4#u8).val).toUInt8] ++ ProverRefine2.bytes r4v.val))) ++ [2]) = block (rawP 15) := by
    rw [hr4_exact]; exact hs4.1
  have hw12_val : absF q_w12 = scalar e₀ rawP 14 := by
    rw [aw12, hr4_exact]; exact hs4.2.2
  have hsem6_b : ProverRefine2.bytes sem6.val = ProverRefine2.bytes sem5.val ++ Wire.frame L i 13 34 := by
    rw [hsem6_v, bytes_append, vec_deref_val', hr4_exact]; exact hs4.2.1
  have hsem6_len : sem6.val.length = 89 := by
    rw [hsem6_v, List.length_append, vec_deref_val', hr4_len, hsem5_len]
  obtain ⟨wide5, hup_w5, hw5_v⟩ := array_update_ok' wide4 12#usize q_w12 (lt17 _ usize_lt17_12)
  have hw5_get := fun j hj => array_update_get hw5_v usize_val_12 j hj
  have hw5_11 : ∀ j : Fin 17, 11 ≤ j.val → CanonF (wide5.val[j.val]'(lt17 _ j.isLt)) := fun j _ => by
    rw [hw5_get j.val j.isLt]
    by_cases h12 : j.val = 12
    · rw [ite_eq_left h12]; exact cw12
    · rw [ite_eq_right h12, hw4_val j.val j.isLt]
      by_cases h16 : j.val = 16
      · rw [ite_eq_left h16]; exact cchi2
      · rw [ite_eq_right h16]
        by_cases h15 : j.val = 15
        · rw [ite_eq_left h15]; exact clam2
        · rw [ite_eq_right h15]
          by_cases h14 : j.val = 14
          · rw [ite_eq_left h14]; exact cchi1
          · rw [ite_eq_right h14]
            by_cases h13 : j.val = 13
            · rw [ite_eq_left h13]; exact clam1
            · rw [ite_eq_right h13]; exact quintic_zero_canon
  -- Rows 5..15: `empty_rows` -> wide[0..10] = scalar (17+3m), scalar 47
  obtain ⟨sem7, wide6, hempty_ok, hsem7_len, hsem7_b', hw6_c, hw6_lo, hw6_hi⟩ :=
    empty_rows_exact_refines inst hash (block ∘ H) hO.digest (block (rawP 15)) sem6
      (by rw [hsem6_len]; decide) wide5 hw5_11
  have hempty_log := emptyRowsTrace_eq_log H a t actOf hv W i L hL hlive 11 le_rfl
  have hst6_eq : (emptyRowsTrace (block ∘ H) (block (rawP 15)) 11).1 = block (rawP 48) := hempty_log.1
  have hsem7_b : ProverRefine2.bytes sem7.val =
      ProverRefine2.bytes sem6.val ++ (List.range 11).flatMap (fun r => Wire.frame L i (1 + 3 * (5 + r)) 34) := by
    rw [hsem7_b', hempty_log.2.1]
  have hsem7_l : sem7.val.length = 144 := by rw [hsem7_len, hsem6_len]
  -- Row 16: `cube_sum_f d_coeffs` -> wide[11] = scalar 50
  obtain ⟨mask_sum, hms_ok, cms, ams⟩ := cube_sum_f_refines d_coeffs hd_c
  obtain ⟨ms_bytes, hmsb_ok, hmsb_b⟩ := f_to_le_bytes mask_sum
  obtain ⟨r16v, hr16_ok, hr16_b⟩ := encode_record_f5_refines 16#u8 2#u8 20#usize (Array.to_slice ms_bytes)
    row_shape_16 (by rw [Array.val_to_slice, array20_len ms_bytes, usize_val_20]) (by decide) (usize_max_ge_big 25 (by decide))
  have hr16_len : r16v.val.length = 25 := by
    rw [← bytes_len, hr16_b]
    simp only [List.length_append, List.length_cons, List.length_nil, le32,
      Array.val_to_slice, bytes_len, array20_len ms_bytes]
  have hr16_exact : ProverRefine2.bytes r16v.val = [2] ++ le32 20 ++ Online.body req W L i 16 20 := by
    rw [hr16_b, Array.val_to_slice, hmsb_b, quinticBytes_eq_encF _ cms, ams]
    have hcs := cubeSumF_eq_body16 H a s i t actOf hv ok d_rows d_coeffs hd_exact hd_coeff
    dsimp only at hcs; rw [← hW_eq, ← hL] at hcs
    rw [hcs]; rfl
  obtain ⟨sem8, hsem8_ext, hsem8_v⟩ := vec_extend_u8 sem7 (alloc.vec.Vec.deref r16v)
    (by rw [vec_deref_val', hr16_len, hsem7_l]; decide)
  obtain ⟨q_w11, hw11_ok, cw11, aw11⟩ := commit_helpers_absorb_sample_refines inst hash (block ∘ H)
    hO.digest 16#u8 (Array.to_slice ms_bytes) (block (rawP 48)) sem7 r16v hr16_ok sem8 hsem8_ext
  have hsh16 : Exchange.shape 16 = some ([2], 20) := by
    unfold Exchange.shape
    rw [ite_eq_right (by decide), ite_eq_right (by decide), ite_eq_left rfl]
  have hs16 := semAbsorbSampleStep_eq_log H a t actOf hv W i hlive' 16 (by decide) [2] 20 hsh16
    (ProverRefine2.bytes sem7.val)
  dsimp only at hs16; rw [← hL] at hs16; unfold semAbsorbSampleStep at hs16
  have hst7_eq : (block ∘ H) (octets (value ((block ∘ H) (octets (value (block (rawP 48))) ++ [0, (160 + (16#u8).val).toUInt8] ++ ProverRefine2.bytes r16v.val))) ++ [2]) = block (rawP 51) := by
    rw [hr16_exact]; exact hs16.1
  have hw11_val : absF q_w11 = scalar e₀ rawP 50 := by
    rw [aw11, hr16_exact]; exact hs16.2.2
  have hsem8_b : ProverRefine2.bytes sem8.val = ProverRefine2.bytes sem7.val ++ Wire.frame L i 49 34 := by
    rw [hsem8_v, bytes_append, vec_deref_val', hr16_exact]; exact hs16.2.1
  have hsem8_len : sem8.val.length = 169 := by
    rw [hsem8_v, List.length_append, vec_deref_val', hr16_len, hsem7_l]
  obtain ⟨wide7, hup_w7, hw7_v⟩ := array_update_ok' wide6 11#usize q_w11 (lt17 _ usize_lt17_11)
  have hw7_get := fun j hj => array_update_get hw7_v usize_val_11 j hj
  have hw7_c : ∀ j : Fin 17, CanonF (wide7.val[j.val]'(lt17 _ j.isLt)) := fun j => by
    rw [hw7_get j.val j.isLt]
    by_cases h11 : j.val = 11
    · rw [ite_eq_left h11]; exact cw11
    · rw [ite_eq_right h11]; exact hw6_c j
  let wf : Fin 17 → F := fun j => absF (wide7.val[j.val]'(lt17 _ j.isLt))
  have hwf_spec :
      (∀ m : Fin 10, wf ⟨m.val, Nat.lt_trans m.isLt (by decide)⟩ = scalar e₀ rawP (17 + 3 * m.val)) ∧
      wf 10 = scalar e₀ rawP 47 ∧
      wf 11 = scalar e₀ rawP 50 ∧
      wf 12 = scalar e₀ rawP 14 ∧
      wf 13 = scalar e₀ rawP 2 ∧
      wf 14 = scalar e₀ rawP 5 ∧
      wf 15 = scalar e₀ rawP 8 ∧
      wf 16 = scalar e₀ rawP 11 := by
    have hlt11 (j : Fin 17) (hj : j.val < 11) : wf j = scalar e₀ rawP (17 + 3 * j.val) := by
      have hg : wide7.val[j.val]'(lt17 _ j.isLt) = wide6.val[j.val]'(lt17 _ j.isLt) :=
        (hw7_get j.val j.isLt).trans (ite_eq_right (Nat.ne_of_lt hj))
      exact (congrArg absF hg).trans ((hw6_lo j hj).trans (hempty_log.2.2 ⟨j.val, hj⟩))
    have hge12 (j : Fin 17) (hj : 12 ≤ j.val) :
        wide7.val[j.val]'(lt17 _ j.isLt) = wide5.val[j.val]'(lt17 _ j.isLt) :=
      ((hw7_get j.val j.isLt).trans (ite_eq_right (Nat.ne_of_gt (Nat.lt_of_lt_of_le (by decide : 11 < 12) hj)))).trans
        (hw6_hi j (Nat.le_trans (by decide : 11 ≤ 12) hj))
    obtain ⟨h12, h13, h14, h15, h16⟩ := wide5_hi_eq hw4_val hw5_v hge12
    refine ⟨fun m => hlt11 ⟨m.val, Nat.lt_trans m.isLt (by decide)⟩ (Nat.lt_trans m.isLt (by decide)),
      hlt11 10 (by decide), ?_, ?_, ?_, ?_, ?_, ?_⟩
    · exact (congrArg absF ((hw7_get 11 (by decide)).trans (ite_eq_left rfl))).trans hw11_val
    · exact (congrArg absF h12).trans hw12_val
    · exact (congrArg absF h13).trans hlam1_val
    · exact (congrArg absF h14).trans hchi1_val
    · exact (congrArg absF h15).trans hlam2_val
    · exact (congrArg absF h16).trans hchi2_val
  -- Discharge `SumConditions` directly via `HonestSum6.sumConditions_of_model`!
  let cols : f5w24_prover.ColumnsRef := { base := base_rows, h1 := h1_rows, h2 := h2_rows, d := d_rows }
  have hcols_c : ColumnsRefCanon cols := ⟨hbase_r, hh1_rc, hh2_rc, hd_r⟩
  let df : Fin 1024 → F := fun j => absF (d_coeffs.val[j.val]'(lt1024 _ j.isLt))
  let act := actOf (X (layout raw)) (copyCh e₀ rawP)
  let fix := realFixed e₀ t (X (layout raw)) rawP act
  let u_bal := Concrete.corrected pts (PrivateDraws.take (Ydraw e₀ (layout raw)))
  have hsum_cond : SumConditions (V2.Prover7.terminal a.statement) ⟨cols, d_coeffs, wide7⟩ := by
    refine sumConditions_of_model ⟨cols, d_coeffs, wide7⟩ (V2.Prover7.terminal a.statement)
      a.statement (fullTrace pts fix u_bal) fix.z fix.theta fix.y fix.mu
      (fullTrace_rows_zero a t actOf hv e₀ pts (X (layout raw)) rawP u_bal)
      (fullTrace_sums_zero a t actOf hv e₀ pts (X (layout raw)) rawP u_bal)
      (fun q => d_coeffs_maskEval_eq_fullTrace H a.bytes s i ok d_rows d_coeffs hd_exact hd_coeff pts fix q)
      (fun q => ?_)
    have hcopy : V2.Prover7.copyCoins wf = fix.z := by
      show ((wf 13, wf 14), wf 15, wf 16) = ((scalar e₀ rawP 2, scalar e₀ rawP 5), scalar e₀ rawP 8, scalar e₀ rawP 11)
      rw [hwf_spec.2.2.2.2.1, hwf_spec.2.2.2.2.2.1, hwf_spec.2.2.2.2.2.2.1, hwf_spec.2.2.2.2.2.2.2]
    have heqpt : V2.Prover7.equalityPoint wf = fix.y := funext fun m => hwf_spec.1 m
    have hth : wf 12 = fix.theta := hwf_spec.2.2.2.1
    have hmu : wf 10 = fix.mu := hwf_spec.2.1
    change V2.Prover7.terminal a.statement (fun i c => mleEval (colsEval cols c) (V2.Prover7.shift q i)) q wf = _
    rw [V2.Prover7.openings, V2.Prover7.terminal_opened, hcopy, hth, heqpt, hmu]
    exact terminal_congr_lt29 a.statement (V2.Prover7.fromCols cols) (fullTrace pts fix u_bal)
      (fun c hc r => fromCols_eq_fullTrace_lt29 H a s i t actOf rawP pts cols a1 a2
        hbase_row ha1_spec ha2_spec hj0 hj1 c hc r) fix.z fix.theta fix.y fix.mu q
  obtain ⟨hsum0, hdeg27⟩ := hsum_cond
  have hinit_sc : absF mask_sum = ∑ a0 ∈ Finset.range 1024,
      sumcheckIntegrand cols df (V2.Prover7.terminal a.statement) wf
        (fun c : Fin 10 => if a0.testBit (9 - c.val) then 1 else 0) := by
    rw [ams, cubeSumF_eq_sum_maskEval' df]
    unfold sumcheckIntegrand
    rw [Finset.sum_add_distrib]
    have hmul0 : ∑ a0 ∈ Finset.range 1024,
        wf 11 * V2.Prover7.terminal a.statement (fun p l => mleEval (colsEval cols l)
          (let x0 : Fin 10 → F := fun c => if a0.testBit (9 - c.val) then 1 else 0
           if p.val = 0 then x0 else if p.val = 1 then succPointF x0 else xor12PointF x0))
          (fun c : Fin 10 => if a0.testBit (9 - c.val) then 1 else 0) wf = 0 := by
      rw [← Finset.mul_sum]; exact mul_eq_zero_of_right _ hsum0
    exact (add_zero _).symm.trans (congrArg _ hmul0.symm)
  -- Rows 17..26: `prove_sumcheck_f5`
  obtain ⟨alpha, final_val, sem9, hsc_ok, hα_c, hα_v, hfv_c, hfv_v, hsem9_b'⟩ :=
    prove_sumcheck_f5_refines inst hash (block ∘ H) hO.digest hclr (block (rawP 51)) sem8
      (by rw [hsem8_len]; decide) mask_sum cms cols hcols_c pub (V2.Prover7.terminal a.statement) hterm
      wide7 hw7_c d_coeffs hd_c hdeg27 hinit_sc
  have hsc_log := sumcheckTrace_eq_log H a s i t actOf hv W hW ok L hL cols a1 a2 d_rows d_coeffs wf
    hbase_row ha1_spec ha2_spec hd_exact hd_coeff hj0 hj1 hlive hwf_spec 10 le_rfl
  have hst8_eq : (sumcheckTrace (block ∘ H) cols df (V2.Prover7.terminal a.statement) wf (block (rawP 51)) 10 le_rfl).1 =
      block (rawP 81) := hsc_log.1
  have hα_pts : ∀ m : Fin 10, absF (alpha.val[m.val]'(lt10 _ m.isLt)) = pts.x m := by
    intro m; rw [hα_v m, hsc_log.2.2 m, points_x_eq_scalar rawP m]
  have hsem9_b : ProverRefine2.bytes sem9.val =
      ProverRefine2.bytes sem8.val ++ (List.range 10).flatMap (fun r => Wire.frame L i (1 + 3 * (17 + r)) 34) := by
    rw [hsem9_b', hsc_log.2.1]
  have hsem9_len : sem9.val.length = 5619 := by
    have hbl : (ProverRefine2.bytes sem9.val).length = sem9.val.length := by simp [ProverRefine2.bytes]
    have hbl8 : (ProverRefine2.bytes sem8.val).length = sem8.val.length := by simp [ProverRefine2.bytes]
    have htr_len := sumcheckTrace_bytes_length' (block ∘ H) cols df (V2.Prover7.terminal a.statement) wf (block (rawP 51)) 10 le_rfl
    have hlen_app : (ProverRefine2.bytes sem8.val ++
        (sumcheckTrace (block ∘ H) cols df (V2.Prover7.terminal a.statement) wf (block (rawP 51)) 10 le_rfl).2.1).length =
        (ProverRefine2.bytes sem8.val).length +
        (sumcheckTrace (block ∘ H) cols df (V2.Prover7.terminal a.statement) wf (block (rawP 51)) 10 le_rfl).2.1.length :=
      List.length_append
    rw [← hbl, hsem9_b', hlen_app, hbl8, hsem8_len, htr_len]
  -- `point_claims_f5` + `terminal_f5w24` + `mask_at` + equality discharge
  obtain ⟨claims, hcl_ok, hcl_c, hcl_v⟩ := point_claims_f5_refines cols hcols_c alpha hα_c
  obtain ⟨tval, htval_ok, ctval, atval⟩ := hterm claims alpha wide7 hcl_c hα_c hw7_c
  obtain ⟨q4, hq4_ok, cq4, aq4⟩ := mask_at_refines d_coeffs alpha hd_c hα_c
  have hgw11 := array_index_ok' wide7 11#usize (lt17 _ usize_lt17_11)
  obtain ⟨q6, hq6_ok, cq6, aq6⟩ := f_mul (wide7.val[11]'(lt17 _ (by decide))) tval (hw7_c ⟨11, by decide⟩) ctval
  obtain ⟨q7, hq7_ok, cq7, aq7⟩ := f_add q4 q6 cq4 cq6
  have hfv_eq_q7 : absF final_val = absF q7 := by
    have hα_eq : (fun m : Fin 10 => absF (alpha.val[m.val]'(lt10 _ m.isLt))) =
        (sumcheckTrace (block ∘ H) cols df (V2.Prover7.terminal a.statement) wf (block (rawP 51)) 10 le_rfl).2.2 :=
      funext hα_v
    have hcl_eq : (fun (p : Fin 3) (l : Fin 30) =>
        absF ((claims.val[p.val]'(lt3 _ p.isLt)).val[l.val]'(lt30 _ l.isLt))) =
        (fun (p : Fin 3) (l : Fin 30) => mleEval (colsEval cols l)
          (if p.val = 0 then (sumcheckTrace (block ∘ H) cols df (V2.Prover7.terminal a.statement) wf (block (rawP 51)) 10 le_rfl).2.2
           else if p.val = 1 then succPointF (sumcheckTrace (block ∘ H) cols df (V2.Prover7.terminal a.statement) wf (block (rawP 51)) 10 le_rfl).2.2
           else xor12PointF (sumcheckTrace (block ∘ H) cols df (V2.Prover7.terminal a.statement) wf (block (rawP 51)) 10 le_rfl).2.2)) := by
      funext p l; rw [hcl_v p l, hα_eq]
    rw [hfv_v, aq7, aq4, aq6, atval]
    unfold sumcheckIntegrand; rw [hα_eq, hcl_eq]; rfl
  have hne_fv : core.cmp.PartialEq.ne.trait_default Quintic.Insts.CoreCmpPartialEqQuintic final_val q7 = Result.ok false := by
    rw [quintic_ne_refines final_val q7 hfv_c cq7, hfv_eq_q7]; simp
  -- Row 27: `claim_payload` + `encode_record_f5 27` -> `claim_payload_eq_frame`
  obtain ⟨pay27, hpay27_ok, hpay27_len, hpay27_b⟩ :=
    claim_payload_refines base_coeffs a1 a2 d_coeffs hbase_c ha1_c ha2_c hd_c alpha hα_c claims hcl_c
  obtain ⟨r27_rec, hr27_ok, hr27_b⟩ := encode_record_f5_refines 27#u8 3#u8 2400#usize (alloc.vec.Vec.deref pay27)
    row_shape_27 (by simpa [alloc.vec.Vec.deref, Slice.from_val] using hpay27_len) (by decide) (usize_max_ge_big 2405 (by decide))
  have hr27_len : r27_rec.val.length = 2405 := by
    rw [← bytes_len, hr27_b]
    simp only [List.length_append, List.length_cons, List.length_nil, le32,
      vec_deref_val', bytes_len, hpay27_len]
  let coeffF : Fin 30 → Fin 1024 → F := fun l j =>
    if h27 : l.val < 27 then
      algebraMap M F (absM31 ((base_coeffs.val[l.val]'(lt27 _ h27)).val[j.val]'(lt1024 _ j.isLt)))
    else if l.val = 27 then absF (a1.val[j.val]'(lt1024 _ j.isLt))
    else if l.val = 28 then absF (a2.val[j.val]'(lt1024 _ j.isLt))
    else absF (d_coeffs.val[j.val]'(lt1024 _ j.isLt))
  have hcoeff_model : ∀ (c : IOP.Col) (j : Fin 1024),
      coeffF c j =
        if hc : c.val < 27 then algebraMap M F (coeffs (freeMap (X (layout raw)) + t) ⟨c.val, hc⟩ j)
        else jointVec e₀ (layout raw) act (atCol ⟨c.val - 27, sub27_lt3 c⟩ j) := by
    intro c j
    dsimp only [coeffF]
    by_cases hc : c.val < 27
    · rw [dite_eq_left hc, dite_eq_left hc, hbase_perm ⟨c.val, hc⟩ j, hbase_row ⟨c.val, hc⟩ (Payment.swapDigits j)]
      have hro : Payment.rowOrder (Payment.swapDigits j) = Payment.number.symm j := by
        apply Payment.number.injective; rw [Equiv.apply_symm_apply]; apply Fin.ext
        rw [Payment.rowNumber]; exact congrArg Fin.val (Payment.involution j)
      rw [hro]; rfl
    · rw [dite_eq_right hc, dite_eq_right hc]
      by_cases h27 : c.val = 27
      · rw [ite_eq_left h27, sub27_eq0 c h27]
        exact (hj0 j).symm
      · rw [ite_eq_right h27]
        by_cases h28 : c.val = 28
        · rw [ite_eq_left h28, sub27_eq1 c h28]
          exact (hj1 j).symm
        · rw [ite_eq_right h28, sub27_eq2 c hc h27 h28]
          exact (hj2 j).symm
  have hcols_model : ∀ (c : IOP.Col) (j : Fin 1024),
      colsEval cols c (Payment.swapDigits j) =
        if hc : c.val < 27 then algebraMap M F (coeffs (freeMap (X (layout raw)) + t) ⟨c.val, hc⟩ j)
        else jointVec e₀ (layout raw) act (atCol ⟨c.val - 27, sub27_lt3 c⟩ j) := by
    intro c j
    rw [← hcoeff_model c j]
    unfold colsEval; dsimp only [coeffF]
    by_cases hc : c.val < 27
    · rw [dite_eq_left hc, dite_eq_left hc, hbase_perm ⟨c.val, hc⟩ j]
    · rw [dite_eq_right hc, dite_eq_right hc]
      by_cases h27 : c.val = 27
      · rw [ite_eq_left h27, ite_eq_left h27, ha1_spec j]
      · rw [ite_eq_right h27, ite_eq_right h27]
        by_cases h28 : c.val = 28
        · rw [ite_eq_left h28, ite_eq_left h28, ha2_spec j]
        · rw [ite_eq_right h28, ite_eq_right h28, hd_coeff j]
  let cl : Fin 3 → Fin 30 → F := fun p l =>
    absF ((claims.val[p.val]'(lt3 _ p.isLt)).val[l.val]'(lt30 _ l.isLt))
  have hcl_model : ∀ (p : Fin 3) (l : Fin 30),
      cl p l = answerAt (Concrete.full pts (freeMap (X (layout raw)) + t))
        ((jointMatrix pts).mulVecLin (jointVec e₀ (layout raw) act)) p.val l := by
    intro p l
    dsimp only [cl]
    rw [hcl_v p l, show (fun m : Fin 10 => absF (alpha.val[m.val]'(lt10 _ m.isLt))) = pts.x from funext hα_pts]
    exact mleEval_eq_answerAt pts (freeMap (X (layout raw)) + t) (jointVec e₀ (layout raw) act) cols hcols_model p l
  have hpay27_enc : ProverRefine2.bytes pay27.val =
      (List.ofFn (fun p : Fin 3 => (List.ofFn (fun l : Fin 30 => encF (cl p l))).flatten)).flatten ++
      (List.ofFn (fun l : Fin 30 => encF (extraClaim coeffF pts.x l))).flatten := by
    rw [hpay27_b]
    refine congrArg₂ (· ++ ·) ?_ ?_
    · apply congrArg List.flatten; apply congrArg List.ofFn; funext p
      apply congrArg List.flatten; apply congrArg List.ofFn; funext l
      exact quinticBytes_eq_encF _ (hcl_c p l)
    · apply congrArg List.flatten; apply congrArg List.ofFn; funext l
      rw [show (fun m : Fin 10 => absF (alpha.val[m.val]'(lt10 _ m.isLt))) = pts.x from funext hα_pts]
      unfold encF; rfl
  have hr27_enc : ProverRefine2.bytes r27_rec.val = [3] ++ le32 2400 ++ ProverRefine2.bytes pay27.val := by
    rw [hr27_b, vec_deref_val']; rfl
  obtain ⟨_, hr27_frame, hd27_log⟩ := claim_payload_eq_frame H a s i t actOf hv W hW L hL hlive
    coeffF hcoeff_model cl hcl_model pay27 r27_rec hpay27_enc hr27_enc
  -- Step-by-step reduction of `commit_helpers` & `beforeOpening` up to `sample_ood_f_simul`
  have hbr_ok : ∀ {α : Type} (v : α),
      core.result.Result.Insts.CoreOpsTry.branch (core.result.Result.Ok (E := verifier.Error) v) =
        Result.ok (core.ops.control_flow.ControlFlow.Continue v) := fun _ => rfl
  have hlam1_ok' : f5w24_prover.commit_helpers.absorb_sample inst hash 0#u8 empty_sl st0 sem1 =
      Result.ok (core.result.Result.Ok q_lam1, block (rawP 3), sem2) := by rw [hlam1_ok, hst1_eq]
  have hchi1_ok' : f5w24_prover.commit_helpers.absorb_sample inst hash 1#u8 empty_sl (block (rawP 3)) sem2 =
      Result.ok (core.result.Result.Ok q_chi1, block (rawP 6), sem3) := by rw [hchi1_ok, hst2_eq]
  have hlam2_ok' : f5w24_prover.commit_helpers.absorb_sample inst hash 2#u8 empty_sl (block (rawP 6)) sem3 =
      Result.ok (core.result.Result.Ok q_lam2, block (rawP 9), sem4) := by rw [hlam2_ok, hst3_eq]
  have hchi2_ok' : f5w24_prover.commit_helpers.absorb_sample inst hash 3#u8 empty_sl (block (rawP 9)) sem4 =
      Result.ok (core.result.Result.Ok q_chi2, block (rawP 12), sem5) := by rw [hchi2_ok, hst4_eq]
  have hw12_ok' : f5w24_prover.commit_helpers.absorb_sample inst hash 4#u8 (Array.to_slice c2_root) (block (rawP 12)) sem5 =
      Result.ok (core.result.Result.Ok q_w12, block (rawP 15), sem6) := by rw [hw12_ok, hst5_eq]
  have hempty_ok' : f5w24_prover.commit_helpers.empty_rows inst hash (block (rawP 15)) sem6 wide5 =
      Result.ok (core.result.Result.Ok (), block (rawP 48), sem7, wide6) := by rw [hempty_ok, hst6_eq]
  have hw11_ok' : f5w24_prover.commit_helpers.absorb_sample inst hash 16#u8 (Array.to_slice ms_bytes) (block (rawP 48)) sem7 =
      Result.ok (core.result.Result.Ok q_w11, block (rawP 51), sem8) := by rw [hw11_ok, hst7_eq]
  have hsc_ok' : f5w24_prover.prove_sumcheck_f5 inst hash (block (rawP 51)) sem8 mask_sum cols pub wide7 d_coeffs =
      Result.ok (core.result.Result.Ok (alpha, final_val), block (rawP 81), sem9) := by rw [hsc_ok, hst8_eq]
  have hmap_ok : core.result.Result.map_err
      (f5w24_prover.commit_helpers.closure.Insts.CoreOpsFunctionFnOnceTupleTupleError inst)
      (core.result.Result.Ok (E := Unit) tval) () = Result.ok (core.result.Result.Ok tval) := rfl
  have hopen_eq :
      beforeOpening inst pub hash true shared1024 shared256
        c1_salt c2_salt folded_salt_seed c1_tree base_coeffs d_coeffs
        public_bytes noised base_rows d_rows h1_pad_rows h2_pad_rows =
      (do
        let o ← f5w24_verify.sample_ood_f_simul inst (block (rawP 81)) (alloc.vec.Vec.deref r27_rec) hash
        match o with
        | none => Result.ok (core.result.Result.Err verifier.Error.Rejected)
        | some x =>
          let (a4, state31) := x
          let z0 ← Array.index_usize a4 0#usize
          let z1 ← Array.index_usize a4 1#usize
          let z2 ← Array.index_usize a4 2#usize
          let sem10 ← alloc.vec.Vec.extend_from_slice core.clone.CloneU8 sem9 (alloc.vec.Vec.deref r27_rec)
          Result.ok (core.result.Result.Ok ⟨c2_tree, a1, a2, sem10, state31, alpha, z0, z1, z2⟩)) := by
    unfold beforeOpening
    refine bind_step hc1_root ?_
    refine bind_step semantic_bytes_eq ?_
    refine lift_step ?_
    refine bind_step hsem1_ext ?_
    refine lift_step ?_
    refine lift_step ?_
    refine lift_step ?_
    refine lift_step ?_
    refine lift_step ?_
    refine lift_step ?_
    refine bind_step hst0_dig ?_
    refine lift_step ?_
    refine bind_step hlam1_ok' ?_
    refine bind_step (hbr_ok q_lam1) ?_
    refine bind_step hm13 ?_
    refine lift_step ?_
    refine bind_step hchi1_ok' ?_
    refine bind_step (hbr_ok q_chi1) ?_
    refine bind_step hm14 ?_
    refine lift_step ?_
    refine bind_step hlam2_ok' ?_
    refine bind_step (hbr_ok q_lam2) ?_
    refine bind_step hm15 ?_
    refine lift_step ?_
    refine bind_step hchi2_ok' ?_
    refine bind_step (hbr_ok q_chi2) ?_
    refine bind_step hm16 ?_
    cases hpay : pub.payment <;> (
      rw [hpay] at hvar
      rw [hvar] at eh1_act eh2_act
      refine bind_step hw4_13 ?_
      refine bind_step hw4_14 ?_
      refine bind_step eh1_act ?_
      refine bind_step eh1_pad ?_
      refine bind_step (hdrop h1_pad_rows) ?_
      refine bind_step hw4_15 ?_
      refine bind_step hw4_16 ?_
      refine bind_step eh2_act ?_
      refine bind_step eh2_pad ?_
      refine bind_step (hdrop h2_pad_rows) ?_
      refine bind_step (hdrop noised) ?_
      refine bind_step ha1_ok ?_
      refine bind_step ha2_ok ?_
      refine bind_step hc2_ok ?_
      refine bind_step (hbr_ok c2_tree) ?_
      refine bind_step hc2_root ?_
      refine lift_step ?_
      refine bind_step hw12_ok' ?_
      refine bind_step (hbr_ok q_w12) ?_
      refine bind_step hup_w5 ?_
      refine bind_step hempty_ok' ?_
      refine bind_step (hbr_ok ()) ?_
      refine bind_step hms_ok ?_
      refine bind_step hmsb_ok ?_
      refine lift_step ?_
      refine bind_step hw11_ok' ?_
      refine bind_step (hbr_ok q_w11) ?_
      refine bind_step hup_w7 ?_
      refine bind_step hsc_ok' ?_
      refine bind_step (hbr_ok (alpha, final_val)) ?_
      refine bind_step hcl_ok ?_
      refine bind_step (hdrop cols) ?_
      refine bind_step htval_ok ?_
      refine bind_step hmap_ok ?_
      refine bind_step (hbr_ok tval) ?_
      refine bind_step hq4_ok ?_
      refine bind_step hgw11 ?_
      refine bind_step hq6_ok ?_
      refine bind_step hq7_ok ?_
      refine bind_step hne_fv ?_
      simp only [Bool.false_eq_true, ↓reduceIte]
      refine bind_step hpay27_ok ?_
      refine bind_step hr27_ok ?_
      refine bind_step (hbr_ok r27_rec) ?_
      rfl)
  -- Finish via `sample_ood_eq_model` + `sample_ood_f_simul_refines`
  obtain ⟨hood_none, hood_some⟩ := sample_ood_eq_model inst hash H hO.digest hopt a i t actOf hv W L hL hlive r27_rec hd27_log
  constructor
  · intro hnone
    have hs_none := hood_none.mpr hnone
    have hbo : beforeOpening inst pub hash true shared1024 shared256
        c1_salt c2_salt folded_salt_seed c1_tree base_coeffs d_coeffs
        public_bytes noised base_rows d_rows h1_pad_rows h2_pad_rows =
        Result.ok (core.result.Result.Err verifier.Error.Rejected) := by
      rw [hopen_eq, hs_none, bind_ok]
    exact ⟨hbo, by rw [commitHelpers_eq_bind_beforeOpening, hbo, bind_ok]⟩
  · intro hne
    have href := sample_ood_f_simul_refines inst hash (block ∘ H) hO.digest hopt (block (rawP 81))
      (alloc.vec.Vec.deref r27_rec)
    dsimp only at href
    have hex_some : ∃ z0 z1 z2 state31,
        f5w24_verify.sample_ood_f_simul inst (block (rawP 81)) (alloc.vec.Vec.deref r27_rec) hash =
          Result.ok (some (Array.make 3#usize [z0, z1, z2], state31)) := by
      rcases href with ⟨_, h⟩ | ⟨u0, a0, _, ⟨_, h⟩ | ⟨u1, a1_c, _, ⟨_, h⟩ | ⟨u2, a2_c, _, h⟩⟩⟩
      · exact absurd (hood_none.mp h) hne
      · exact absurd (hood_none.mp h) hne
      · exact absurd (hood_none.mp h) hne
      · by_cases hd : distinctCirclePts u0 u1 u2
        · rw [ite_eq_left hd] at h; exact ⟨u0, u1, u2, _, h⟩
        · rw [ite_eq_right hd] at h; exact absurd (hood_none.mp h) hne
    obtain ⟨z0, z1, z2, state31, hs_some⟩ := hex_some
    obtain ⟨_, hst131, hon0, hon1, hon2⟩ := hood_some z0 z1 z2 state31 hs_some
    obtain ⟨sem10, hsem10_ext, hsem10_v⟩ := vec_extend_u8 sem9 (alloc.vec.Vec.deref r27_rec)
      (by rw [vec_deref_val', hr27_len, hsem9_len]; decide)
    have hsem10_len : sem10.val.length = 8024 := by
      rw [hsem10_v, List.length_append, vec_deref_val', hr27_len, hsem9_len]
    have hsem10_b : ProverRefine2.bytes sem10.val = octets (root L i 0) ++ Wire.semantic L i := by
      rw [hsem10_v, bytes_append, vec_deref_val', hr27_frame, hsem9_b, hsem8_b, hsem7_b, hsem6_b,
          hsem5_b, hsem4_b, hsem3_b, hsem2_b, semantic_split]
      simp only [List.append_assoc]
    obtain ⟨hi0, hi1, hi2⟩ := array3_make_idx z0 z1 z2
    have hbo : beforeOpening inst pub hash true shared1024 shared256
        c1_salt c2_salt folded_salt_seed c1_tree base_coeffs d_coeffs
        public_bytes noised base_rows d_rows h1_pad_rows h2_pad_rows =
        Result.ok (core.result.Result.Ok ⟨c2_tree, a1, a2, sem10, state31, alpha, z0, z1, z2⟩) := by
      rw [hopen_eq, hs_some, bind_ok]; dsimp only
      refine bind_step hi0 ?_
      refine bind_step hi1 ?_
      refine bind_step hi2 ?_
      refine bind_step hsem10_ext ?_
      rfl
    exact ⟨⟨c2_tree, a1, a2, sem10, state31, alpha, z0, z1, z2⟩, hbo,
      by rw [commitHelpers_eq_bind_beforeOpening, hbo, bind_ok],
      hc2_comm, ha1_c, ha2_c, hj0, hj1, hsem10_len, hsem10_b, hst131, hα_c, hα_pts, hon0, hon1, hon2⟩

#print axioms emptyRowsTrace_eq_log
#print axioms commit_helpers_exact
end V2.Coupling.Fifteen.Arith
