import nkwallet.join.ArithStage2NK
import nkwallet.join.ArithOpeningRowsNK
import nkwallet.join.Ranks15NK
import nkwallet.arith.ArithGatesNK
import ArithPublish
import WireAssemblyRefine

/-!
# V2-PIN-8 Stage-3 Opening Gate and Attempt-to-Gate Refinement (`ArithOpeningNK`)

Ports `docs/v2-128/arith/ArithOpening.lean` onto concrete `AspisV2ProverPin8.prove_openingGate`
and `AspisV2ProverPin8.prove_f5w24_attemptGate` under `V2.Prover9.Joint inst hash (block ∘ H)`:
1. `prove_openingGate_exact_nk`: refines `AspisV2ProverPin8.prove_openingGate` to `Decision15NK`
   branch verdicts (`chooseSet = none → Err Transcript`, `chooseSet = some q → Ok g` with exact
   `joint g`, `columns g`, and `g.next ()` producing the exact 64,472-byte wire prefix before
   certificate and geometry hints).
2. `attempt_to_gate_exact_nk`: composes `ArithStage2NK.attempt_to_opening_exact_nk` with
   `prove_openingGate_exact_nk` for every live attempt `i : Fin 8`.
-/

noncomputable section
namespace V2.NKWallet.Join.ArithOpeningNK

open Aeneas Aeneas.Std AspisV2Prover V2.Sound V2.Sound.IOP V2.Sound.RO V2.Sound.RO.Exchange
open V2.ProverRefine2 V2.ProverRefine3 V2.ProverRefine4 V2.ProverRefine5
open V2.ZK3 V2.ZK3.Honest V2.ZK3.Hybrid.Lazy V2.ZK3.Concrete
open V2.ZK3.Campaign.Seeded V2.ZK3.Campaign.Seeded.Online
open V2.ZK3.Campaign.Seeded.Online.Wire V2.ZK3.Campaign.Seeded.Online.Wire.Joint
open V2.Coupling.Fifteen V2.Coupling.Fifteen.Arith V2.Coupling.R3.FieldOrder V2.MultiRho3
open Forest.Derivation.Extended.Schedule
open V2Model.NK.Rank
open V2.NKWallet.Arith V2.NKWallet.Arith.ProverLeaf
open V2.NKWallet.Mask.RealArithNK V2.NKWallet.Mask.CausalNK V2.NKWallet.Mask.HeaderTransport
open V2.NKWallet.Mask.RankUpper
open V2.Coupling.NK.R3.Stop12
open V2.NKWallet.Join.Normal12NK V2.NKWallet.Join.OnlineNK V2.NKWallet.Join.ReorderNK
open V2.NKWallet.Join.FieldOrderNK V2.NKWallet.Join.Helper3NK
open V2.NKWallet.Join.RealArithInstanceNK V2.NKWallet.Join.ArithLogNK
open V2.NKWallet.Join.ArithCommitLogNK V2.NKWallet.Join.ArithCommitOodNK
open V2.NKWallet.Join.ArithStage2NK V2.NKWallet.Join.ArithOpeningLogNK V2.NKWallet.Join.ArithOpeningRowsNK
open aspis_core.field aspis_core.field.quintic aspis_core.field.decic
open f5w24_prover f5w24_format f5w24_verify
open aspis_statement.pool_v1.f5w24_types aspis_statement.pool_v1.f5w24_trace
open scoped Classical V2.Sound.Concrete

set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 4000000

local notation "e₀" => V2.Cost2.v2EquivF_comp

private theorem lt27 (a : Array (Array M31 1024#usize) 27#usize) {k : ℕ} (hk : k < 27) : k < a.val.length := by
  rw [a.property]; exact hk
private theorem lt1024 {α : Type} (a : Array α 1024#usize) {k : ℕ} (hk : k < 1024) : k < a.val.length := by
  rw [a.property]; exact hk
private theorem lt10 {α : Type} (a : Array α 10#usize) {k : ℕ} (hk : k < 10) : k < a.val.length := by
  rw [a.property]; exact hk

/-! ### 0. Transparent helpers before marking `realArithNK` irreducible -/

private theorem c1Col32_eq_realFirst_nk
    (a : Online.Input) (t : IOP.Witness M) (actOf : ActiveFnNK)
    (d : Observer.Expansion)
    (L : Online.Log) (i : Fin 8)
    (base_coeffs : Array (Array M31 1024#usize) 27#usize)
    (d_coeffs : Array Quintic 1024#usize)
    (hbase : ∀ (c : Fin 27) (j : Fin 1024),
      absM31 ((base_coeffs.val[c.val]'(lt27 _ c.isLt)).val[j.val]'(lt1024 _ j.isLt)) =
        coeffs (V2.NKWallet.Mask.RealArithNK.freeMapNK (X d) + t) c j)
    (hd : ∀ j : Fin 1024,
      jointVecNK e₀ d (actOf (X d) (copyCh e₀ (replies L i))) (atCol 2 j) =
        absF (d_coeffs.val[j.val]'(lt1024 _ j.isLt))) :
    ∀ c j, c1Col32 base_coeffs d_coeffs c j = (realArithNK e₀ a t actOf).first d c j := by
  intro c j
  unfold c1Col32 realArithNK
  dsimp only
  by_cases hc : c.val < 27
  · rw [dite_eq_left hc, dite_eq_left hc]
    exact hbase ⟨c.val, hc⟩ j
  · rw [dite_eq_right hc, dite_eq_right hc]
    have hface : coeffs (face (jointVecNK e₀ d 0) 2 ⟨c.val - 27, by omega⟩) 0 j =
        coeffs (face (jointVecNK e₀ d (actOf (X d) (copyCh e₀ (replies L i)))) 2 ⟨c.val - 27, by omega⟩) 0 j := by
      rw [faceBlock2IndepNK e₀ d (actOf (X d) (copyCh e₀ (replies L i)))]
    rw [hface]
    unfold coeffs face
    simp only [Equiv.apply_symm_apply]
    rw [hd j]
    change absM31 ((d_coeffs.val[j.val]'(lt1024 _ j.isLt)).val[c.val - 27]'(by
      rw [(d_coeffs.val[j.val]'(lt1024 _ j.isLt)).property]; change c.val - 27 < 5; omega)) =
      Payload.quinticBasis (absF (d_coeffs.val[j.val]'(lt1024 _ j.isLt))) ⟨c.val - 27, by omega⟩
    exact (quinticBasis_absF _ ⟨c.val - 27, by omega⟩).symm

private theorem c2Col10_eq_realSecond_nk
    (a : Online.Input) (t : IOP.Witness M) (actOf : ActiveFnNK)
    (d : Observer.Expansion) (rawP : V2.ZK3.Campaign.Seeded.Online.Prefix)
    (a1 a2 : Array Quintic 1024#usize)
    (ha1 : ∀ j : Fin 1024,
      jointVecNK e₀ d (actOf (X d) (copyCh e₀ rawP)) (atCol 0 j) =
        absF (a1.val[j.val]'(lt1024 _ j.isLt)))
    (ha2 : ∀ j : Fin 1024,
      jointVecNK e₀ d (actOf (X d) (copyCh e₀ rawP)) (atCol 1 j) =
        absF (a2.val[j.val]'(lt1024 _ j.isLt))) :
    ∀ c j, c2Col10 a1 a2 c j = (realArithNK e₀ a t actOf).second d rawP c j := by
  intro c j
  unfold c2Col10 realArithNK coeffs face
  dsimp only
  simp only [Equiv.apply_symm_apply]
  by_cases hc5 : c.val < 5
  · rw [dite_eq_left hc5]
    have hdiv : (⟨c.val / 5, by omega⟩ : Fin 3) = 0 := Fin.ext (by dsimp; omega)
    have hmod : (⟨c.val % 5, by omega⟩ : Fin 5) = ⟨c.val, hc5⟩ := Fin.ext (by dsimp; omega)
    rw [hdiv, hmod, ha1 j]
    exact (quinticBasis_absF _ ⟨c.val, hc5⟩).symm
  · rw [dite_eq_right hc5]
    have hdiv : (⟨c.val / 5, by omega⟩ : Fin 3) = 1 := Fin.ext (by dsimp; omega)
    have hmod : (⟨c.val % 5, by omega⟩ : Fin 5) = ⟨c.val - 5, by omega⟩ := Fin.ext (by dsimp; omega)
    rw [hdiv, hmod, ha2 j]
    exact (quinticBasis_absF _ ⟨c.val - 5, by omega⟩).symm

private theorem pointsNK_eq_toPoints5 (z : Trial.Pool) :
    pointsNK e₀ z = toPoints5 (Wire.points e₀ z) := by
  unfold pointsNK pts5of3 toPoints5; rfl

private theorem pts3of5_pointsNK (z : Trial.Pool) :
    pts3of5 (pointsNK e₀ z) = Wire.points e₀ z := by
  unfold pointsNK pts3of5 pts5of3; rfl

private theorem toPoints5_permutePointsNK (p : Points) (σ : Equiv.Perm (Fin 21)) :
    toPoints5 (permutePointsNK p σ) = permutePoints5 (toPoints5 p) σ := rfl

private theorem zk5_power_eq (n : ℕ) :
    V2.ZK5.Honest.Trial.Domain.power n = V2.ZK3.Honest.Trial.Domain.power n := by
  induction n with
  | zero => rw [V2.ZK5.Honest.Trial.Domain.power.eq_1, V2.ZK3.Honest.Trial.Domain.power.eq_1]
  | succ n ih =>
    rw [V2.ZK5.Honest.Trial.Domain.power.eq_2, V2.ZK3.Honest.Trial.Domain.power.eq_2, ih]
    rfl

private theorem zk5_rev_eq (k n : ℕ) :
    V2.ZK5.Honest.Trial.Domain.rev k n = V2.ZK3.Honest.Trial.Domain.rev k n := by
  induction k generalizing n with
  | zero => rw [V2.ZK5.Honest.Trial.Domain.rev.eq_1, V2.ZK3.Honest.Trial.Domain.rev.eq_1]
  | succ k ih =>
    rw [V2.ZK5.Honest.Trial.Domain.rev.eq_2, V2.ZK3.Honest.Trial.Domain.rev.eq_2, ih]

private theorem zk5_node_eq :
    V2.ZK5.Honest.Trial.Domain.node = Trial.Domain.node := by
  funext i
  unfold V2.ZK5.Honest.Trial.Domain.node Trial.Domain.node
    V2.ZK5.Honest.Trial.Domain.factored Trial.Domain.factored
  rw [zk5_rev_eq, zk5_rev_eq, zk5_power_eq, zk5_power_eq]
  rfl

private theorem zk5_pointsOf_eq_toPoints5 (z : Trial.Pool) :
    V2.ZK5.Honest.Trial.pointsOf e₀ V2.ZK5.Honest.Trial.Domain.node (V2.ZK5.Honest.Trial.remaining z) =
      toPoints5 (Trial.pointsOf e₀ Trial.Domain.node (Trial.remaining z)) := by
  rw [zk5_node_eq]
  unfold V2.ZK5.Honest.Trial.pointsOf Trial.pointsOf toPoints5
  rfl

private theorem guard_adjust_eq_arith (p : Points) (r : ℕ) :
    V2.NKWallet.Mask.GuardSZ.ColumnsNK.adjust (toPoints5 p) r = V2.NKWallet.Arith.adjustNK p r := by
  funext obs
  unfold V2.NKWallet.Mask.GuardSZ.ColumnsNK.adjust V2.NKWallet.Mask.GuardSZ.ColumnsNK.raw V2.NKWallet.Arith.adjustNK
  by_cases h : inactiveBoolNK r = true
  · simp only [h, ite_true, Pi.sub_apply]; rfl
  · simp only [h, ite_false, Pi.sub_apply]; rfl

private theorem guard_passes_iff_arith (p : Points) :
    V2.NKWallet.Mask.GuardSZ.ColumnsNK.passes (toPoints5 p) ↔
      ∀ col : Fin 27, freeColTraceRankNK p col = fullBalancedTraceRankNK p := by
  unfold V2.NKWallet.Mask.GuardSZ.ColumnsNK.passes
  have hsp : V2.NKWallet.Mask.GuardSZ.ColumnsNK.span (toPoints5 p) = spanNK p := by
    unfold V2.NKWallet.Mask.GuardSZ.ColumnsNK.span spanNK
    congr 1; ext v; simp only [Set.mem_setOf_eq, guard_adjust_eq_arith]; rfl
  refine forall_congr' fun col => ?_
  have hall : V2.NKWallet.Mask.GuardSZ.ColumnsNK.allowed (toPoints5 p) col = allowedNK p col := by
    unfold V2.NKWallet.Mask.GuardSZ.ColumnsNK.allowed allowedNK
    congr 1; ext v; simp only [Set.mem_setOf_eq, guard_adjust_eq_arith]; rfl
  rw [freeColTraceRankNK_eq_allowedNK p col, fullBalancedTraceRankNK_eq_spanNK p, hsp, hall]

private theorem guard_rank12NK_iff_arith (z : Trial.Pool) :
    V2.NKWallet.Mask.GuardSZ.rank12NK e₀ V2.ZK5.Honest.Trial.Domain.node z ↔
      V2.NKWallet.Arith.rank12NK e₀ Trial.Domain.node z := by
  have hiff := rank12NK_iff_freeColTraceRankNK e₀ z
  dsimp only at hiff
  rw [hiff]
  unfold V2.NKWallet.Mask.GuardSZ.rank12NK
  dsimp only
  rw [zk5_pointsOf_eq_toPoints5 z]
  exact guard_passes_iff_arith _

private theorem zk5_basis_iff_zk3 (z : Trial.Pool) :
    V2.ZK5.StrictRank.basis e₀ z ↔ V2.ZK3.StrictRank.basis e₀ z := Iff.rfl

private theorem privacy_fourNK_iff_arith_blocks (B : BlocksNK F) :
    V2Model.NK.Privacy.fourNK B ↔ V2.NKWallet.Arith.fourNK B := Iff.rfl

private theorem privacy_fourNK_iff_arith (z : Trial.Pool) :
    V2Model.NK.Privacy.fourNK (blocksNK (V2.ZK5.Honest.Trial.pointsOf e₀ V2.ZK5.Honest.Trial.Domain.node (V2.ZK5.Honest.Trial.remaining z))) ↔
      V2.NKWallet.Arith.fourNK (blocksNK (toPoints5 (Trial.pointsOf e₀ Trial.Domain.node (Trial.remaining z)))) := by
  rw [zk5_pointsOf_eq_toPoints5 z]
  exact privacy_fourNK_iff_arith_blocks _

private theorem roundPolyCoeff_eq_roundPolyG_nk (m : ℕ) {q₁ q₂ w₁ w₂ : ℕ → G}
    (hq : ∀ j < 4 * m, q₁ j = q₂ j) (hw : ∀ j < 4 * m, w₁ j = w₂ j) (k : Fin 7) :
    roundPolyCoeff q₁ w₁ m k = roundPolyG m q₂ w₂ k.val := by
  unfold roundPolyCoeff roundPolyG
  rw [one_div]
  refine congrArg _ (Finset.sum_congr rfl fun d hd => ?_)
  have hd' := Finset.mem_range.mp hd
  refine Finset.sum_congr rfl fun s _ => Finset.sum_congr rfl fun t _ => ?_
  have hperm : permVal t.val = (4 - t.val) % 4 := by fin_cases t <;> rfl
  rw [hperm]
  split_ifs
  · rw [hq (4 * d + s.val) (by omega), hw (4 * d + t.val) (by omega)]
  · rfl

private theorem foldGVal_congr_nk {q₁ q₂ : ℕ → G} (α : G) (b : Bool) (i : ℕ)
    (hq : ∀ s < 4, q₁ (4 * i + s) = q₂ (4 * i + s)) :
    foldGVal q₁ α b i = foldGVal q₂ α b i := by
  unfold foldGVal
  have h0 : q₁ (4 * i) = q₂ (4 * i) := by simpa using hq 0 (by decide)
  have h1 := hq 1 (by decide)
  have h2 := hq 2 (by decide)
  have h3 := hq 3 (by decide)
  rw [h0, h1, h2, h3]

private theorem siblings_length_bound_347_nk (u : Exchange.Strict.Run.Locations) (a : Exchange.Strict.Run.Layers)
    (hu : ∀ j, u j ≤ 2097151) :
    (Exchange.Strict.Run.siblings u a).length ≤ 32 * 347 := by
  have h1 := (V2.ZK3.Campaign.Seeded.Online.Wire.levels u a hu 19).trans
    (Nat.mul_le_mul_left _ (Nat.add_le_add_left (Nat.mul_le_mul_left _
      (V2.ZK3.Campaign.Seeded.Online.Wire.countActive u hu 21)) _))
  have h2 : V2.ZK3.Campaign.Seeded.Online.Wire.allowance 2097151 19 +
      2 * V2.ZK3.Campaign.Seeded.Online.Wire.cap 2097151 21 = 347 := by decide
  rw [h2] at h1; exact h1

private theorem siblings_length_bound_307_nk (u : Exchange.Strict.Run.Locations) (a : Exchange.Strict.Run.Layers)
    (hu : ∀ j, u j ≤ 524287) :
    (Exchange.Strict.Run.siblings u a).length ≤ 32 * 307 := by
  have h1 := (V2.ZK3.Campaign.Seeded.Online.Wire.levels u a hu 19).trans
    (Nat.mul_le_mul_left _ (Nat.add_le_add_left (Nat.mul_le_mul_left _
      (V2.ZK3.Campaign.Seeded.Online.Wire.countActive u hu 21)) _))
  have h2 : V2.ZK3.Campaign.Seeded.Online.Wire.allowance 524287 19 +
      2 * V2.ZK3.Campaign.Seeded.Online.Wire.cap 524287 21 = 307 := by decide
  rw [h2] at h1; exact h1

private theorem list_eq_fullMerkleRow_nk (O : Bytes → Block) (leaves : ℕ → Block) (base : ℕ)
    (l : List Block) (hlen : l.length = 256)
    (hget : ∀ u (hu : u < 256), l[u]'(by omega) = leaves (base + u)) :
    l = fullMerkleRow O leaves 0 base 256 := by
  apply List.ext_getElem
  · rw [hlen, fullMerkleRow_length]
  · intro u hu1 _
    rw [fullMerkleRow_getElem O leaves 0 base 256 u (by rw [hlen] at hu1; exact hu1)]
    have hz : fullMerkleLayer O leaves 0 (base + u) = leaves (base + u) := by
      unfold fullMerkleLayer; rfl
    rw [hz]
    exact hget u (by rw [hlen] at hu1; exact hu1)

private theorem limbs_of_canonF_nk (q : Quintic) (hq : CanonF q) (k : Fin 5) :
    CanonM31 (q.val[k.val]'(by rw [q.property]; exact k.isLt)) := by
  unfold CanonF ProverRefine2.limb at hq
  fin_cases k
  · simpa [List.getElem?_eq_getElem (by rw [q.property]; decide : 0 < q.val.length)] using hq.1
  · simpa [List.getElem?_eq_getElem (by rw [q.property]; decide : 1 < q.val.length)] using hq.2.1
  · simpa [List.getElem?_eq_getElem (by rw [q.property]; decide : 2 < q.val.length)] using hq.2.2.1
  · simpa [List.getElem?_eq_getElem (by rw [q.property]; decide : 3 < q.val.length)] using hq.2.2.2.1
  · simpa [List.getElem?_eq_getElem (by rw [q.property]; decide : 4 < q.val.length)] using hq.2.2.2.2

attribute [local irreducible] realArithNK logOfNK jointVecNK jointMatrixNK
  V2.ZK5.Concrete.full Wire.answerAt V2.NKWallet.Mask.RealArithNK.freeMapNK V2.NKWallet.Arith.freeMapNK
  V2.ZK5.Concrete.column V2.ZK3.Concrete.column blocksNK unrestrictedNK
  Trial.pointsOf pointsNK Wire.points nextNK permSeed fullMerkleLayer challenges
  octets dualWeight_NK combinedWeightFNK W_NK scanList queryOutputs

/-! ### 1. Exact refinement of `AspisV2ProverPin8.prove_openingGate` -/

theorem prove_openingGate_exact_nk {H_t : Type}
    (inst : aspis_core.digest.Digest32 H_t) (hash : H_t)
    (H : MultiRho3.Hash) (hO : V2.Prover9.Joint inst hash (V2.Coupling.block ∘ H))
    (htr : TryReserveExactSpec) (htrunc : VecTruncateSpec) (hclr : VecClearSpec)
    (hrc : RangeContainsUsizeSpec) (hdrop : CoreMemDropSpec)
    (hsort : SliceSortUnstableU32Spec) (hdedup : VecDedupU32Spec)
    (hrev : U32ReverseBitsExactSpec) (hrev8 : U8ReverseBitsExactSpec)
    (pub : PairForestTerminalStatement24)
    (a : Online.Input) (s : Digest) (i : Fin 8)
    (t : IOP.Witness M) (ht : normalNK t) (actOf : ActiveFnNK) (hv : ValidPaymentRowsNK a.statement t actOf)
    (W : Coins) (hW : W = permSeed layoutNK e₀ a.bytes (H (List.ofFn a.bytes.bytes)) H s)
    (L : Online.Log) (hL : L = logOfNK e₀ (pin8Oracle H) ⟨a.bytes, realArithNK e₀ a t actOf⟩ W)
    (hlive : live12 e₀ W L i)
    (hcirc : circles e₀ (challenges (replies L i)).1.1 ≠ none)
    (lo hi : SharedLoPoints) (hlo : SharedLoPointsInv 1024 lo) (hhi : SharedLoPointsInv 256 hi)
    (c1_tree c2_tree : PrunedArityTree)
    (base_coeffs : Array (Array M31 1024#usize) 27#usize)
    (d_coeffs a1 a2 : Array Quintic 1024#usize)
    (hc1_comm : TreeCommitted (V2.Coupling.block ∘ H)
      (c1LeafDigest (V2.Coupling.block ∘ H) (rowBlk H a.bytes s i 7) (c1Col32 base_coeffs d_coeffs)) c1_tree)
    (hc2_comm : TreeCommitted (V2.Coupling.block ∘ H)
      (c2LeafDigest (V2.Coupling.block ∘ H) (rowBlk H a.bytes s i 8) (c2Col10 a1 a2)) c2_tree)
    (hbase_c : ∀ (c : Fin 27) (j : Fin 1024), CanonM31 ((base_coeffs.val[c.val]'(lt27 _ c.isLt)).val[j.val]'(lt1024 _ j.isLt)))
    (hd_c : ∀ j : Fin 1024, CanonF (d_coeffs.val[j.val]'(lt1024 _ j.isLt)))
    (ha1_c : ∀ j : Fin 1024, CanonF (a1.val[j.val]'(lt1024 _ j.isLt)))
    (ha2_c : ∀ j : Fin 1024, CanonF (a2.val[j.val]'(lt1024 _ j.isLt)))
    (hbase_v : ∀ (c : Fin 27) (j : Fin 1024),
      absM31 ((base_coeffs.val[c.val]'(lt27 _ c.isLt)).val[j.val]'(lt1024 _ j.isLt)) =
        coeffs (V2.NKWallet.Mask.RealArithNK.freeMapNK (X (W.expansion i)) + t) c j)
    (ha1_v : ∀ j : Fin 1024,
      jointVecNK e₀ (W.expansion i) (actOf (X (W.expansion i)) (copyCh e₀ (replies L i))) (atCol 0 j) =
        absF (a1.val[j.val]'(lt1024 _ j.isLt)))
    (ha2_v : ∀ j : Fin 1024,
      jointVecNK e₀ (W.expansion i) (actOf (X (W.expansion i)) (copyCh e₀ (replies L i))) (atCol 1 j) =
        absF (a2.val[j.val]'(lt1024 _ j.isLt)))
    (hd_v : ∀ j : Fin 1024,
      jointVecNK e₀ (W.expansion i) (actOf (X (W.expansion i)) (copyCh e₀ (replies L i))) (atCol 2 j) =
        absF (d_coeffs.val[j.val]'(lt1024 _ j.isLt)))
    (sem_bytes : alloc.vec.Vec U8) (hsem_len : sem_bytes.val.length = 8024)
    (hsem_b : ProverRefine2.bytes sem_bytes.val = octets (root L i 0) ++ Wire.semantic L i)
    (alpha : Array Quintic 10#usize)
    (hα_c : ∀ m : Fin 10, CanonF (alpha.val[m.val]'(lt10 _ m.isLt)))
    (hα_pts : ∀ m : Fin 10, absF (alpha.val[m.val]'(lt10 _ m.isLt)) = (pointsNK e₀ (challenges (replies L i))).x m)
    (z0 z1 z2 : QuinticCirclePoint)
    (hon0 : OnCircleF ((pointsNK e₀ (challenges (replies L i))).t 0) z0)
    (hon1 : OnCircleF ((pointsNK e₀ (challenges (replies L i))).t 1) z1)
    (hon2 : OnCircleF ((pointsNK e₀ (challenges (replies L i))).t 2) z2) :
    let rawP := replies L i
    let z := challenges rawP
    let pt5 := V2.ZK5.Honest.Trial.pointsOf e₀ V2.ZK5.Honest.Trial.Domain.node (V2.ZK5.Honest.Trial.remaining z)
    let run := AspisV2ProverPin8.prove_openingGate inst pub hash true lo hi
      (rowBlk H a.bytes s i 7) (rowBlk H a.bytes s i 8) (rowBlk H a.bytes s i 9)
      c1_tree base_coeffs d_coeffs c2_tree a1 a2 sem_bytes (V2.Coupling.block (rawP 131)) alpha z0 z1 z2
    (chooseSet z.1.2 = none → run = Result.ok (.Err verifier.Error.Transcript)) ∧
    (∀ q_samp, chooseSet z.1.2 = some q_samp →
      ∃ g : AspisV2ProverPin8.Gate15,
        run = Result.ok (.Ok g) ∧
        V2.Coupling.NK.Fifteen.joint g =
          Result.ok (decide (V2.ZK5.StrictRank.basis e₀ z ∧ V2Model.NK.Privacy.fourNK (blocksNK pt5))) ∧
        (V2.NKWallet.Mask.GuardSZ.rank12NK e₀ V2.ZK5.Honest.Trial.Domain.node z →
          ∃ v, V2.Coupling.NK.Fifteen.columns g = Result.ok (.Ok v)) ∧
        (¬ V2.NKWallet.Mask.GuardSZ.rank12NK e₀ V2.ZK5.Honest.Trial.Domain.node z →
          V2.Coupling.NK.Fifteen.columns g = Result.ok (.Err verifier.Error.Rejected)) ∧
        ∃ (b x y z_mp : alloc.vec.Vec U8) (r : Array Usize 4#usize),
          g.next () = Result.ok (.Ok (b, x, y, z_mp, r)) ∧
          b.val.length = 32440 ∧
          V2.Coupling.NK.Fifteen.fit x y z_mp ∧
          V2.Coupling.NK.Fifteen.frame b x y z_mp =
            Wire.headerBytes ++ octets (root L i 0) ++ Wire.semantic L i ++ Wire.folding L i ++
            (List.ofFn (Wire.opening L i)).flatten ++
            Wire.pad L i 0 347 ++ Wire.pad L i 1 347 ++ Wire.pad L i 2 307) := by
  intro rawP z pt5 run
  let O := V2.Coupling.block ∘ H
  let pts := Wire.points e₀ z
  let pts5 := pointsNK e₀ z
  have hpts5_to : pts5 = toPoints5 pts := pointsNK_eq_toPoints5 z
  have hpts3_eq : pts3of5 pts5 = pts := pts3of5_pointsNK z
  have hpts5_x : pts5.x = pts.x := by rw [hpts5_to]; rfl
  have hpts5_t : pts5.t = pts.t := by rw [hpts5_to]; rfl
  have hpts5_kap : pts5.kappa = pts.kappa := by rw [hpts5_to]; rfl
  have hpts5_a : pts5.alpha = pts.alpha := by rw [hpts5_to]; rfl
  have hpts5_b : pts5.beta = pts.beta := by rw [hpts5_to]; rfl
  let d_exp := W.expansion i
  let v_joint := jointVecNK e₀ d_exp (actOf (X d_exp) (copyCh e₀ rawP))
  let w_base := V2.NKWallet.Mask.RealArithNK.freeMapNK (X d_exp) + t
  let b_full := V2.ZK5.Concrete.full pts5 w_base
  let y1 := (jointMatrixNK pts5).mulVecLin v_joint
  let z_arr := Array.make 3#usize [z0, z1, z2]
  let alphaf : Fin 10 → F := fun m => absF (alpha.val[m.val]'(lt10 _ m.isLt))
  let zsf : Fin 3 → F × F := fun k => (absF (z_arr.val[k.val]'(by rw [z_arr.property]; exact k.isLt)).x,
    absF (z_arr.val[k.val]'(by rw [z_arr.property]; exact k.isLt)).y)
  have hbr_ok : ∀ {α : Type} (v : α),
      core.result.Result.Insts.CoreOpsTry.branch (core.result.Result.Ok (E := verifier.Error) v) =
        Result.ok (core.ops.control_flow.ControlFlow.Continue v) := fun _ => rfl
  have hbr_err : ∀ {α : Type} (e : verifier.Error),
      core.result.Result.Insts.CoreOpsTry.branch (core.result.Result.Err (T := α) e) =
        Result.ok (core.ops.control_flow.ControlFlow.Break (core.result.Result.Err e)) := fun _ => rfl
  have hfrom_res : ∀ {α : Type} (e : verifier.Error),
      core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual α
        (core.convert.FromSame verifier.Error) (core.result.Result.Err e) =
      Result.ok (core.result.Result.Err e) := fun e => by
    simp [core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
          core.convert.FromSame.from]
  have halphaf_eq5 : alphaf = pts5.x := funext hα_pts
  have halphaf_eq : alphaf = pts.x := halphaf_eq5.trans hpts5_x
  have hzsf_param5 : ∀ k : Fin 3, zsf k = ((1 - pts5.t k ^ 2) / (1 + pts5.t k ^ 2), 2 * pts5.t k / (1 + pts5.t k ^ 2)) := fun k => by
    fin_cases k
    · exact Prod.ext (by rw [add_comm]; exact hon0.2.2.1) (by rw [two_mul, add_comm]; exact hon0.2.2.2)
    · exact Prod.ext (by rw [add_comm]; exact hon1.2.2.1) (by rw [two_mul, add_comm]; exact hon1.2.2.2)
    · exact Prod.ext (by rw [add_comm]; exact hon2.2.2.1) (by rw [two_mul, add_comm]; exact hon2.2.2.2)
  have hzsf_param : ∀ k : Fin 3, zsf k = ((1 - pts.t k ^ 2) / (1 + pts.t k ^ 2), 2 * pts.t k / (1 + pts.t k ^ 2)) := fun k => by
    rw [← hpts5_t]; exact hzsf_param5 k
  have hz_arr_c : ∀ k : Fin 3,
      CanonF (z_arr.val[k.val]'(by rw [z_arr.property]; exact k.isLt)).x ∧
      CanonF (z_arr.val[k.val]'(by rw [z_arr.property]; exact k.isLt)).y := fun k => by
    fin_cases k
    · exact ⟨hon0.1, hon0.2.1⟩
    · exact ⟨hon1.1, hon1.2.1⟩
    · exact ⟨hon2.1, hon2.2.1⟩
  -- Step 1: OOD evaluations at z0, z1, z2 + encode 1800 bytes
  obtain ⟨ep0, hep0_ok, hep0_c, hep0_v⟩ := eval_at_ood_refines base_coeffs a1 a2 d_coeffs hbase_c ha1_c ha2_c hd_c z0 hon0.1 hon0.2.1
  obtain ⟨ep1, hep1_ok, hep1_c, hep1_v⟩ := eval_at_ood_refines base_coeffs a1 a2 d_coeffs hbase_c ha1_c ha2_c hd_c z1 hon1.1 hon1.2.1
  obtain ⟨ep2, hep2_ok, hep2_c, hep2_v⟩ := eval_at_ood_refines base_coeffs a1 a2 d_coeffs hbase_c ha1_c ha2_c hd_c z2 hon2.1 hon2.2.1
  have hep_ans :
      (∀ l : Fin 30, absF (ep0.val[l.val]'(by rw [ep0.property]; exact l.isLt)) = Wire.answerAt b_full y1 4 l) ∧
      (∀ l : Fin 30, absF (ep1.val[l.val]'(by rw [ep1.property]; exact l.isLt)) = Wire.answerAt b_full y1 5 l) ∧
      (∀ l : Fin 30, absF (ep2.val[l.val]'(by rw [ep2.property]; exact l.isLt)) = Wire.answerAt b_full y1 6 l) := by
    refine ⟨fun l => ?_, fun l => ?_, fun l => ?_⟩
    · exact (hep0_v l).trans (ood_eval_eq_answerAt_nk pts5 w_base v_joint base_coeffs a1 a2 d_coeffs hbase_v ha1_v ha2_v hd_v zsf hzsf_param5 0 l)
    · exact (hep1_v l).trans (ood_eval_eq_answerAt_nk pts5 w_base v_joint base_coeffs a1 a2 d_coeffs hbase_v ha1_v ha2_v hd_v zsf hzsf_param5 1 l)
    · exact (hep2_v l).trans (ood_eval_eq_answerAt_nk pts5 w_base v_joint base_coeffs a1 a2 d_coeffs hbase_v ha1_v ha2_v hd_v zsf hzsf_param5 2 l)
  obtain ⟨v0, hv0_ok, hv0_b⟩ := encode_f_slice_refines (Array.to_slice ep0) (by rw [Array.val_to_slice, ep0.property]; decide)
  obtain ⟨v1, hv1_ok, hv1_b⟩ := encode_f_slice_refines (Array.to_slice ep1) (by rw [Array.val_to_slice, ep1.property]; decide)
  obtain ⟨v2, hv2_ok, hv2_b⟩ := encode_f_slice_refines (Array.to_slice ep2) (by rw [Array.val_to_slice, ep2.property]; decide)
  have hv_len_of : ∀ (ep : Array Quintic 30#usize) (v : alloc.vec.Vec U8),
      ProverRefine2.bytes v.val = ((Array.to_slice ep).val.map quinticBytes).flatten → v.val.length = 600 := fun ep v hv => by
    have h1 := congrArg List.length hv
    simp only [ProverRefine2.bytes, List.length_map, Array.val_to_slice] at h1
    rw [h1, List.length_flatten]
    have h20 : ∀ q ∈ ep.val, (quinticBytes q).length = 20 := fun q _ => by unfold quinticBytes; simp [le32]
    have hm : (ep.val.map quinticBytes).map List.length = List.replicate 30 20 := by
      apply List.ext_getElem (by simp [ep.property])
      intro k hk1 _; simp only [List.getElem_map, List.getElem_replicate]; exact h20 _ (List.getElem_mem _)
    rw [hm, List.sum_replicate]; simp
  have hv0_l := hv_len_of ep0 v0 hv0_b
  have hv1_l := hv_len_of ep1 v1 hv1_b
  have hv2_l := hv_len_of ep2 v2 hv2_b
  let ob0 := alloc.vec.Vec.with_capacity U8 (UScalar.ofNatCore 1800 (usize_lt_pow_big _ (by decide)))
  have hob0_l : ob0.val.length = 0 := by simp [ob0, alloc.vec.Vec.with_capacity, alloc.vec.Vec.new]
  obtain ⟨ob1, hob1_ext, hob1_v⟩ := vec_extend_u8 ob0 (alloc.vec.Vec.deref v0) (by rw [V2.ProverRefine4.vec_deref_val_w, hv0_l, hob0_l]; decide)
  obtain ⟨ob2, hob2_ext, hob2_v⟩ := vec_extend_u8 ob1 (alloc.vec.Vec.deref v1) (by rw [V2.ProverRefine4.vec_deref_val_w, hv1_l, hob1_v, List.length_append, V2.ProverRefine4.vec_deref_val_w, hv0_l, hob0_l]; decide)
  obtain ⟨ob3, hob3_ext, hob3_v⟩ := vec_extend_u8 ob2 (alloc.vec.Vec.deref v2) (by rw [V2.ProverRefine4.vec_deref_val_w, hv2_l, hob2_v, List.length_append, hob1_v, List.length_append, V2.ProverRefine4.vec_deref_val_w, V2.ProverRefine4.vec_deref_val_w, hv0_l, hv1_l, hob0_l]; decide)
  have hob3_l : ob3.val.length = 1800 := by
    rw [hob3_v, List.length_append, hob2_v, List.length_append, hob1_v, List.length_append,
        V2.ProverRefine4.vec_deref_val_w, V2.ProverRefine4.vec_deref_val_w, V2.ProverRefine4.vec_deref_val_w, hv0_l, hv1_l, hv2_l, hob0_l]
  have hob3_bytes : ProverRefine2.bytes (alloc.vec.Vec.deref ob3).val =
      Online.body ⟨a.bytes, realArithNK e₀ a t actOf⟩ W L i 30 1800 := by
    rw [V2.ProverRefine4.vec_deref_val_w, hob3_v, bytes_append, hob2_v, bytes_append, hob1_v, bytes_append,
        V2.ProverRefine4.vec_deref_val_w, V2.ProverRefine4.vec_deref_val_w, V2.ProverRefine4.vec_deref_val_w]
    have hob0_b : ProverRefine2.bytes ob0.val = [] := by simp [ob0, alloc.vec.Vec.with_capacity, alloc.vec.Vec.new, ProverRefine2.bytes]
    rw [hob0_b, List.nil_append, hv0_b, hv1_b, hv2_b, Array.val_to_slice, Array.val_to_slice, Array.val_to_slice]
    exact ood_bytes_eq_body30_nk H a t actOf W L i ep0 ep1 ep2 hep0_c hep1_c hep2_c hep_ans
  -- Step 2: TranscriptF5.new + sample_affine_g (row 30) + combine + PointWeightsF5W24.new
  obtain ⟨t0, ht0, ht0_def⟩ : ∃ t0 : TranscriptF5 H_t,
      TranscriptF5.new inst hash (V2.Coupling.block (rawP 131)) transport.Variant.S2 = Result.ok t0 ∧
      t0 = { state := O (transcriptP3Domain ++ [2] ++ octets (value (V2.Coupling.block (rawP 131)))), hash } :=
    ⟨_, transcript_new_refines inst hash O hO.digest (V2.Coupling.block (rawP 131)), rfl⟩
  have hr30 := row30_eq_log_nk H a t actOf hv W i L hL hlive hcirc (alloc.vec.Vec.deref ob3)
    (by rw [V2.ProverRefine4.vec_deref_val_w]; exact hob3_l) hob3_bytes
  have ht0_st : t0.state = V2.Coupling.block (rawP 132) := by rw [ht0_def]; exact (hr30 (Array.repeat 30#usize Decic.ZERO)).1
  have ht0_hash : t0.hash = hash := by rw [ht0_def]
  obtain ⟨gp, hgp_ok_raw, hgp_inv_raw⟩ := transcript_sample_affine_g_refines inst O t0 (by rw [ht0_hash]; exact hO.digest) 30#u8
    (alloc.vec.Vec.deref ob3) (by rw [V2.ProverRefine4.vec_deref_val_w, hob3_l]; decide)
  obtain ⟨t1, hgp_ok, ht1_def⟩ : ∃ t1 : TranscriptF5 H_t,
      TranscriptF5.sample_affine_g inst t0 30#u8 (alloc.vec.Vec.deref ob3) = Result.ok (gp, t1) ∧
      t1 = { t0 with state := O (octets (value (O (transcriptAbsorbKey t0.state 30#u8 (alloc.vec.Vec.deref ob3)))) ++ [2]) } :=
    ⟨_, hgp_ok_raw, rfl⟩
  have hgp_inv : AffineBatchInv O (O (transcriptAbsorbKey (O (transcriptP3Domain ++ [2] ++ octets (value (V2.Coupling.block (rawP 131))))) 30#u8 (alloc.vec.Vec.deref ob3))) gp 30 := by
    simpa only [ht0_def] using hgp_inv_raw
  have hr30_gp := hr30 gp
  have ht1_st : t1.state = V2.Coupling.block (rawP 192) := by
    rw [ht1_def]; dsimp only; rw [ht0_def]; exact hr30_gp.2.2.2.1
  have ht1_hash : t1.hash = hash := by rw [ht1_def]; exact ht0_hash
  have h133_frame : ProverRefine2.bytes ob3.val = Wire.frame L i 133 38 := by
    simpa only [V2.ProverRefine4.vec_deref_val_w] using hr30_gp.2.2.1
  obtain ⟨hgp_mix, hgp_ptg, hgp27_lo, hgp27_hi, hgp28_lo, hgp28_hi⟩ := hr30_gp.2.2.2.2 hgp_inv
  have hgp_c : ∀ k : Fin 30, CanonG (gp.val[k.val]'(by rw [gp.property]; exact k.isLt)) := fun k => by
    obtain ⟨w, hw_eq, hw_c, _⟩ := hgp_inv k.val k.isLt
    rw [List.getElem?_eq_getElem (by rw [gp.property]; exact k.isLt)] at hw_eq
    exact Option.some.inj hw_eq ▸ hw_c
  have hgp0 : absG (gp.val[0]'(by rw [gp.property]; decide)) = 1 := by
    simpa [mixers] using hgp_mix 0
  obtain ⟨q, hq_ok, hq_l, hq_c, hq_v⟩ := combine_refines base_coeffs a1 a2 d_coeffs hbase_c ha1_c ha2_c hd_c gp hgp_c hgp0
  let batch := batchRest (pts3of5 pts5) v_joint + batchBase (mixers e₀ rawP) w_base
  have hq_batch : ∀ j : Fin 1024, absG (q.val[j.val]'(by rw [hq_l]; exact j.isLt)) = batch j := fun j => by
    rw [hq_v j]
    have hcb := combine_eq_batch pts w_base v_joint (mixers e₀ rawP) base_coeffs a1 a2 d_coeffs gp
      hbase_v ha1_v ha2_v hd_v (fun k => by
        by_cases hk : k.val < 27
        · rw [dite_eq_left hk]; exact hgp_mix ⟨k.val, hk⟩
        · rw [dite_eq_right hk]
          have hidx : 27 + (k.val - 27) = k.val := by omega
          simpa only [hidx] using hgp_ptg ⟨k.val - 27, by omega⟩) j
    simpa only [batch, hpts3_eq] using hcb
  obtain ⟨pw, hpw_ok, hpw_inv⟩ := point_weights_new_refines htr alpha hα_c z_arr hz_arr_c
  -- Step 3: inactive_sum_g (PIN-8) + row 31 -> kappa + materialize (PIN-8) + round_poly_gf (c0) + row 32 -> alpha0
  obtain ⟨inact, hinact_ok, hinact_c, hinact_v⟩ := inactive_sum_g_nk_refines alphaf zsf pw hpw_inv (alloc.vec.Vec.deref q)
    (by rw [V2.ProverRefine4.vec_deref_val_w]; exact hq_l) (fun j => by simpa only [V2.ProverRefine4.vec_deref_val_w] using hq_c j)
  have hinact_zero : absG inact = 0 := by
    rw [hinact_v]
    have hq_v' : ∀ j : Fin 1024, absG ((alloc.vec.Vec.deref q).val[j.val]'(by rw [V2.ProverRefine4.vec_deref_val_w, hq_l]; exact j.isLt)) = batch j :=
      fun j => by simpa only [V2.ProverRefine4.vec_deref_val_w] using hq_batch j
    have hsum_eq : (∑ j : Fin 1024, if inactiveBoolNK j.val then
        absG ((alloc.vec.Vec.deref q).val[j.val]'(by rw [V2.ProverRefine4.vec_deref_val_w, hq_l]; exact j.isLt)) else 0) =
        ∑ j : Fin 1024, if inactiveBoolNK j.val then batch j else 0 :=
      Finset.sum_congr rfl fun j _ => by rw [hq_v' j]
    rw [hsum_eq]
    exact inactive_sum_batchNK_eq_zero pts5 t ht d_exp (actOf (X d_exp) (copyCh e₀ rawP)) (mixers e₀ rawP)
  obtain ⟨inact_b, hinact_b_ok, hinact_b_bytes⟩ := g_to_le_bytes inact
  have hinact_b_zero : ProverRefine2.bytes (Array.to_slice inact_b).val = List.replicate 40 0 := by
    rw [Array.val_to_slice, hinact_b_bytes, decicBytes_zero inact hinact_c hinact_zero]
  obtain ⟨kappa, hkap_ok_raw, hkap_c, hkap_a⟩ := transcript_scalar_f_refines inst O t1 (by rw [ht1_hash]; exact hO.digest) 31#u8
    (Array.to_slice inact_b) (by rw [Array.val_to_slice, inact_b.property]; decide)
  obtain ⟨t2, hkap_ok, ht2_def⟩ : ∃ t2 : TranscriptF5 H_t,
      TranscriptF5.scalar_f inst t1 31#u8 (Array.to_slice inact_b) false = Result.ok (kappa, t2) ∧
      t2 = { t1 with state := O (octets (value (O (transcriptAbsorbKey t1.state 31#u8 (Array.to_slice inact_b)))) ++ [2]) } :=
    ⟨_, hkap_ok_raw, rfl⟩
  have hr31 := row31_eq_log_nk H a t actOf hv W i L hL hlive hcirc (Array.to_slice inact_b)
    (by rw [Array.val_to_slice, inact_b.property]; rfl) hinact_b_zero
  have h193_frame : ProverRefine2.bytes inact_b.val = Wire.frame L i 193 38 := by
    simpa only [Array.val_to_slice] using hr31.2.1
  have hkap_eq : absF kappa = pts.kappa := by
    rw [hkap_a, ht1_st]; exact hr31.2.2.1
  have hkap_eq5 : absF kappa = pts5.kappa := hkap_eq.trans hpts5_kap.symm
  have ht2_st : t2.state = V2.Coupling.block (rawP 195) := by
    rw [ht2_def]; dsimp only; rw [ht1_st]; exact hr31.2.2.2
  have ht2_hash : t2.hash = hash := by rw [ht2_def]; exact ht1_hash
  obtain ⟨weights, hwt_ok, hwt_l, hwt_c, hwt_v⟩ := point_weights_materialize_nk_refines alphaf zsf pw hpw_inv kappa hkap_c
  have hwt_dual : ∀ j : Fin 1024,
      algebraMap F G (absF (weights.val[j.val]'(by rw [hwt_l]; exact j.isLt))) = dualWeight_NK pts5 j.val := fun j => by
    rw [hwt_v j, halphaf_eq5, hkap_eq5]
    exact combinedWeightFNK_eq_dualWeightNK pts5 zsf hzsf_param5 j.val j.isLt
  obtain ⟨c0, hc0_ok, hc0_c, hc0_v⟩ := round_poly_gf_refines (alloc.vec.Vec.deref q) (alloc.vec.Vec.deref weights)
    256 le_rfl (by rw [V2.ProverRefine4.vec_deref_val_w]; exact hq_l) (by rw [V2.ProverRefine4.vec_deref_val_w]; exact hwt_l)
    (fun j hj => by simpa only [V2.ProverRefine4.vec_deref_val_w] using hq_c ⟨j, by rw [V2.ProverRefine4.vec_deref_val_w, hq_l] at hj; exact hj⟩)
    (fun j hj => by simpa only [V2.ProverRefine4.vec_deref_val_w] using hwt_c j (by rw [V2.ProverRefine4.vec_deref_val_w] at hj; exact hj))
  let c0_6 := Array.make 6#usize [
    c0.val[0]'(by rw [c0.property]; decide), c0.val[1]'(by rw [c0.property]; decide),
    c0.val[2]'(by rw [c0.property]; decide), c0.val[3]'(by rw [c0.property]; decide),
    c0.val[5]'(by rw [c0.property]; decide), c0.val[6]'(by rw [c0.property]; decide)]
  have hc0_6_c : ∀ k : Fin 6, CanonG (c0_6.val[k.val]'(by rw [c0_6.property]; exact k.isLt)) := fun k => by
    fin_cases k
    · exact hc0_c ⟨0, by decide⟩
    · exact hc0_c ⟨1, by decide⟩
    · exact hc0_c ⟨2, by decide⟩
    · exact hc0_c ⟨3, by decide⟩
    · exact hc0_c ⟨5, by decide⟩
    · exact hc0_c ⟨6, by decide⟩
  have hc0_6_v : ∀ k : Fin 6, absG (c0_6.val[k.val]'(by rw [c0_6.property]; exact k.isLt)) =
      V2.ZK5.Concrete.Dependence.read (V2.ZK5.Concrete.Dependence.C (Wire.degree k.val)) ((unrestrictedNK pts5).mulVecLin batch) := fun k => by
    have hdeg : ∀ m : Fin 7, absG (c0.val[m.val]'(by rw [c0.property]; exact m.isLt)) =
        V2.ZK5.Concrete.Dependence.read (V2.ZK5.Concrete.Dependence.C m.val) ((unrestrictedNK pts5).mulVecLin batch) := fun m => by
      rw [hc0_v m]
      have harg_eq := roundPolyCoeff_eq_roundPolyG_nk 256
        (q₁ := fun j => if h : j < (alloc.vec.Vec.deref q).val.length then absG ((alloc.vec.Vec.deref q).val[j]'h) else 0)
        (q₂ := fun j => if h : j < 1024 then batch ⟨j, h⟩ else 0)
        (w₁ := fun j => if h : j < (alloc.vec.Vec.deref weights).val.length then algebraMap F G (absF ((alloc.vec.Vec.deref weights).val[j]'h)) else 0)
        (w₂ := dualWeight_NK pts5)
        (fun j hj => by
          rw [dite_eq_left (by rw [V2.ProverRefine4.vec_deref_val_w, hq_l]; omega), dite_eq_left (by omega : j < 1024)]
          simpa only [V2.ProverRefine4.vec_deref_val_w] using hq_batch ⟨j, by omega⟩)
        (fun j hj => by
          rw [dite_eq_left (by rw [V2.ProverRefine4.vec_deref_val_w, hwt_l]; omega)]
          simpa only [V2.ProverRefine4.vec_deref_val_w] using hwt_dual ⟨j, by omega⟩) m
      rw [harg_eq]
      exact roundPolyG_eq_read_C_nk pts5 batch m.val m.isLt
    fin_cases k
    · exact hdeg 0
    · exact hdeg 1
    · exact hdeg 2
    · exact hdeg 3
    · exact hdeg 5
    · exact hdeg 6
  have hvg_len : ∀ {n : ℕ} (vals : Slice Decic) (v : alloc.vec.Vec U8),
      vals.val.length = n → ProverRefine2.bytes v.val = (vals.val.map decicBytes).flatten →
      v.val.length = 40 * n := fun {n} vals v hvn hv => by
    have h1 := congrArg List.length hv
    simp only [ProverRefine2.bytes, List.length_map] at h1
    rw [h1, List.length_flatten]
    have hm : (vals.val.map decicBytes).map List.length = List.replicate n 40 := by
      apply List.ext_getElem (by simp [hvn])
      intro k hk1 _; simp only [List.getElem_map, List.getElem_replicate]; exact decicBytes_len _
    rw [hm, List.sum_replicate]; simp; omega
  obtain ⟨c0_b, hc0_b_ok, hc0_b_bytes⟩ := encode_g_slice_refines (Array.to_slice c0_6) (by rw [Array.val_to_slice, c0_6.property]; decide)
  have hc0_b_len : c0_b.val.length = 240 := hvg_len (n := 6) (Array.to_slice c0_6) c0_b (by rw [Array.val_to_slice, c0_6.property]; rfl) hc0_b_bytes
  obtain ⟨alpha0, ha0_ok_raw, ha0_c, ha0_a⟩ := transcript_scalar_g_refines inst O t2 (by rw [ht2_hash]; exact hO.digest) 32#u8
    (alloc.vec.Vec.deref c0_b) (by rw [V2.ProverRefine4.vec_deref_val_w, hc0_b_len]; decide)
  obtain ⟨t3, ha0_ok, ht3_def⟩ : ∃ t3 : TranscriptF5 H_t,
      TranscriptF5.scalar_g inst t2 32#u8 (alloc.vec.Vec.deref c0_b) false = Result.ok (alpha0, t3) ∧
      t3 = { t2 with state := O (octets (value (O (transcriptAbsorbKey t2.state 32#u8 (alloc.vec.Vec.deref c0_b)))) ++ [2]) } :=
    ⟨_, ha0_ok_raw, rfl⟩
  have hr32 := row32_eq_log_nk H a t actOf hv W i L hL hlive hcirc c0_6 hc0_6_c hc0_6_v
    (alloc.vec.Vec.deref c0_b) (by rw [V2.ProverRefine4.vec_deref_val_w]; exact hc0_b_len)
    (by rw [V2.ProverRefine4.vec_deref_val_w, hc0_b_bytes, Array.val_to_slice])
  have h196_frame : ProverRefine2.bytes c0_b.val = Wire.frame L i 196 38 := by
    simpa only [V2.ProverRefine4.vec_deref_val_w] using hr32.2.1
  have ha0_eq : absG alpha0 = pts.alpha := by
    rw [ha0_a, ht2_st]; exact hr32.2.2.1
  have ha0_eq5 : absG alpha0 = pts5.alpha := ha0_eq.trans hpts5_a.symm
  have ht3_st : t3.state = V2.Coupling.block (rawP 199) := by
    rw [ht3_def]; dsimp only; rw [ht2_st]; exact hr32.2.2.2
  have ht3_hash : t3.hash = hash := by rw [ht3_def]; exact ht2_hash
  -- Step 4: fold_g -> q1, fold_f_to_g_dual -> w1, commit_folded_g -> folded_tree/root, round_poly_gg -> c1, row 33 -> alpha1
  obtain ⟨q1, hq1_ok, hq1_l, hq1_c, hq1_v⟩ := fold_g_refines (alloc.vec.Vec.deref q) 256 (by decide)
    (by rw [V2.ProverRefine4.vec_deref_val_w]; exact hq_l)
    (fun j hj => by simpa only [V2.ProverRefine4.vec_deref_val_w] using hq_c ⟨j, by rw [V2.ProverRefine4.vec_deref_val_w, hq_l] at hj; exact hj⟩)
    alpha0 ha0_c false
  have hq1_red : ∀ j : Fin 256, absG (q1.val[j.val]'(by rw [hq1_l]; exact j.isLt)) = reduced (pts3of5 pts5) batch j := fun j => by
    rw [hq1_v j.val j.isLt, ha0_eq, hpts3_eq]
    have harg := foldGVal_congr_nk
      (q₁ := fun k => if h : k < (alloc.vec.Vec.deref q).val.length then absG ((alloc.vec.Vec.deref q).val[k]'h) else 0)
      (q₂ := fun k => if h : k < 1024 then batch ⟨k, h⟩ else 0) pts.alpha false j.val
      (fun s hs => by
        rw [dite_eq_left (by rw [V2.ProverRefine4.vec_deref_val_w, hq_l]; omega), dite_eq_left (by omega : 4 * j.val + s < 1024)]
        simpa only [V2.ProverRefine4.vec_deref_val_w] using hq_batch ⟨4 * j.val + s, by omega⟩)
    rw [harg]; exact foldGVal_eq_reduced pts batch j
  obtain ⟨w1, hw1_ok, hw1_l, hw1_c, hw1_v⟩ := fold_f_to_g_dual_refines (alloc.vec.Vec.deref weights)
    256 le_rfl (by rw [V2.ProverRefine4.vec_deref_val_w]; exact hwt_l)
    (fun j hj => by simpa only [V2.ProverRefine4.vec_deref_val_w] using hwt_c j (by rw [V2.ProverRefine4.vec_deref_val_w] at hj; exact hj))
    alpha0 ha0_c
  have hw1_dual : ∀ j : Fin 256, absG (w1.val[j.val]'(by rw [hw1_l]; exact j.isLt)) = dual_NK pts5 j.val := fun j => by
    rw [hw1_v j.val j.isLt, ha0_eq5]
    have harg := foldGVal_congr_nk
      (q₁ := fun k => if h : k < (alloc.vec.Vec.deref weights).val.length then algebraMap F G (absF ((alloc.vec.Vec.deref weights).val[k]'h)) else 0)
      (q₂ := dualWeight_NK pts5) pts5.alpha true j.val
      (fun s hs => by
        rw [dite_eq_left (by rw [V2.ProverRefine4.vec_deref_val_w, hwt_l]; omega)]
        simpa only [V2.ProverRefine4.vec_deref_val_w] using hwt_dual ⟨4 * j.val + s, by omega⟩)
    rw [harg]; exact foldGVal_dualWeightNK_eq_dualNK pts5 j.val
  obtain ⟨folded_tree, hft_ok, hft_comm⟩ :=
    V2.Prover9.Checked.commit_folded_g_refines inst hash O hO htr htrunc hrev hrev8 lo hlo
      (alloc.vec.Vec.deref q1) (by rw [V2.ProverRefine4.vec_deref_val_w]; exact hq1_l)
      (fun j => by simpa only [V2.ProverRefine4.vec_deref_val_w] using hq1_c j.val j.isLt) (rowBlk H a.bytes s i 9)
  obtain ⟨folded_root, hfr_ok, hfr_eq⟩ : ∃ r : Block,
      folded_tree.root = Result.ok r ∧
      r = fullMerkleLayer O (foldedLeafDigest O (rowBlk H a.bytes s i 9)
        (foldedCol10 (alloc.vec.Vec.deref q1) (by rw [V2.ProverRefine4.vec_deref_val_w]; exact hq1_l))) 21 0 :=
    ⟨_, tree_root_refines O _ folded_tree hft_comm, rfl⟩
  obtain ⟨c1, hc1_ok, hc1_c, hc1_v⟩ := round_poly_gg_refines (alloc.vec.Vec.deref q1) (alloc.vec.Vec.deref w1)
    64 (by decide) (by rw [V2.ProverRefine4.vec_deref_val_w]; exact hq1_l) (by rw [V2.ProverRefine4.vec_deref_val_w]; exact hw1_l)
    (fun j hj => by simpa only [V2.ProverRefine4.vec_deref_val_w] using hq1_c j (by rw [V2.ProverRefine4.vec_deref_val_w, hq1_l] at hj; exact hj))
    (fun j hj => by simpa only [V2.ProverRefine4.vec_deref_val_w] using hw1_c j (by rw [V2.ProverRefine4.vec_deref_val_w, hw1_l] at hj; exact hj))
  let c1_6 := Array.make 6#usize [
    c1.val[0]'(by rw [c1.property]; decide), c1.val[1]'(by rw [c1.property]; decide),
    c1.val[2]'(by rw [c1.property]; decide), c1.val[3]'(by rw [c1.property]; decide),
    c1.val[5]'(by rw [c1.property]; decide), c1.val[6]'(by rw [c1.property]; decide)]
  have hc1_6_c : ∀ k : Fin 6, CanonG (c1_6.val[k.val]'(by rw [c1_6.property]; exact k.isLt)) := fun k => by
    fin_cases k
    · exact hc1_c ⟨0, by decide⟩
    · exact hc1_c ⟨1, by decide⟩
    · exact hc1_c ⟨2, by decide⟩
    · exact hc1_c ⟨3, by decide⟩
    · exact hc1_c ⟨5, by decide⟩
    · exact hc1_c ⟨6, by decide⟩
  have hc1_6_v : ∀ k : Fin 6, absG (c1_6.val[k.val]'(by rw [c1_6.property]; exact k.isLt)) =
      V2.ZK5.Concrete.Dependence.read (V2.ZK5.Concrete.Dependence.E (Wire.degree k.val)) ((unrestrictedNK pts5).mulVecLin batch) := fun k => by
    have hdeg : ∀ m : Fin 7, absG (c1.val[m.val]'(by rw [c1.property]; exact m.isLt)) =
        V2.ZK5.Concrete.Dependence.read (V2.ZK5.Concrete.Dependence.E m.val) ((unrestrictedNK pts5).mulVecLin batch) := fun m => by
      rw [hc1_v m]
      have harg_eq := roundPolyCoeff_eq_roundPolyG_nk 64
        (q₁ := fun j => if h : j < (alloc.vec.Vec.deref q1).val.length then absG ((alloc.vec.Vec.deref q1).val[j]'h) else 0)
        (q₂ := fun j => if h : j < 256 then reduced (pts3of5 pts5) batch ⟨j, h⟩ else 0)
        (w₁ := fun j => if h : j < (alloc.vec.Vec.deref w1).val.length then absG ((alloc.vec.Vec.deref w1).val[j]'h) else 0)
        (w₂ := dual_NK pts5)
        (fun j hj => by
          rw [dite_eq_left (by rw [V2.ProverRefine4.vec_deref_val_w, hq1_l]; omega), dite_eq_left (by omega : j < 256)]
          simpa only [V2.ProverRefine4.vec_deref_val_w] using hq1_red ⟨j, by omega⟩)
        (fun j hj => by
          rw [dite_eq_left (by rw [V2.ProverRefine4.vec_deref_val_w, hw1_l]; omega)]
          simpa only [V2.ProverRefine4.vec_deref_val_w] using hw1_dual ⟨j, by omega⟩) m
      rw [harg_eq]
      exact roundPolyG_eq_read_E_nk pts5 batch m.val m.isLt
    fin_cases k
    · exact hdeg 0
    · exact hdeg 1
    · exact hdeg 2
    · exact hdeg 3
    · exact hdeg 5
    · exact hdeg 6
  obtain ⟨c1_b, hc1_b_ok, hc1_b_bytes⟩ := encode_g_slice_refines (Array.to_slice c1_6) (by rw [Array.val_to_slice, c1_6.property]; decide)
  have hc1_b_len : c1_b.val.length = 240 := hvg_len (n := 6) (Array.to_slice c1_6) c1_b (by rw [Array.val_to_slice, c1_6.property]; rfl) hc1_b_bytes
  let p33_0 := alloc.vec.Vec.with_capacity U8 (Usize.wrapping_add 32#usize (alloc.vec.Vec.len c1_b))
  have hp33_0_l : p33_0.val.length = 0 := by simp [p33_0, alloc.vec.Vec.with_capacity, alloc.vec.Vec.new]
  obtain ⟨p33_1, hp33_1_ext, hp33_1_v⟩ := vec_extend_u8 p33_0 (Array.to_slice folded_root) (by rw [Array.val_to_slice, folded_root.property, hp33_0_l]; decide)
  obtain ⟨p33_2, hp33_2_ext, hp33_2_v⟩ := vec_extend_u8 p33_1 (alloc.vec.Vec.deref c1_b) (by rw [V2.ProverRefine4.vec_deref_val_w, hc1_b_len, hp33_1_v, List.length_append, Array.val_to_slice, folded_root.property, hp33_0_l]; decide)
  have hp33_l : p33_2.val.length = 272 := by
    rw [hp33_2_v, List.length_append, hp33_1_v, List.length_append, V2.ProverRefine4.vec_deref_val_w, Array.val_to_slice, folded_root.property, hc1_b_len, hp33_0_l]; rfl
  have hp33_bytes : ProverRefine2.bytes (alloc.vec.Vec.deref p33_2).val =
      octets (value (fullMerkleLayer O (foldedLeafDigest O (rowBlk H a.bytes s i 9)
        (foldedCol10 (alloc.vec.Vec.deref q1) (by rw [V2.ProverRefine4.vec_deref_val_w]; exact hq1_l))) 21 0)) ++
      (c1_6.val.map decicBytes).flatten := by
    rw [V2.ProverRefine4.vec_deref_val_w, hp33_2_v, bytes_append, hp33_1_v, bytes_append, V2.ProverRefine4.vec_deref_val_w, Array.val_to_slice]
    have hp0b : ProverRefine2.bytes p33_0.val = [] := by simp [p33_0, alloc.vec.Vec.with_capacity, alloc.vec.Vec.new, ProverRefine2.bytes]
    rw [hp0b, List.nil_append, ← octets_value, ← hfr_eq, hc1_b_bytes, Array.val_to_slice]
  obtain ⟨alpha1, ha1_ok_raw, ha1_c_g, ha1_a⟩ := transcript_scalar_g_refines inst O t3 (by rw [ht3_hash]; exact hO.digest) 33#u8
    (alloc.vec.Vec.deref p33_2) (by rw [V2.ProverRefine4.vec_deref_val_w, hp33_l]; decide)
  obtain ⟨t4, ha1_ok, ht4_def⟩ : ∃ t4 : TranscriptF5 H_t,
      TranscriptF5.scalar_g inst t3 33#u8 (alloc.vec.Vec.deref p33_2) false = Result.ok (alpha1, t4) ∧
      t4 = { t3 with state := O (octets (value (O (transcriptAbsorbKey t3.state 33#u8 (alloc.vec.Vec.deref p33_2)))) ++ [2]) } :=
    ⟨_, ha1_ok_raw, rfl⟩
  have hr33 := folded_tree_and_row33_eq_log_nk H a t actOf hv s i W hW L hL hlive hcirc
    (alloc.vec.Vec.deref q1) (by rw [V2.ProverRefine4.vec_deref_val_w]; exact hq1_l)
    (fun j => by simpa only [V2.ProverRefine4.vec_deref_val_w] using hq1_red j)
    c1_6 hc1_6_c hc1_6_v
    (alloc.vec.Vec.deref p33_2) (by rw [V2.ProverRefine4.vec_deref_val_w]; exact hp33_l) hp33_bytes
  have h200_frame : octets (value folded_root) ++ ProverRefine2.bytes c1_b.val = Wire.frame L i 200 38 := by
    have hfr_b : ProverRefine2.bytes (alloc.vec.Vec.deref p33_2).val =
        octets (value folded_root) ++ ProverRefine2.bytes c1_b.val := by
      rw [hp33_bytes, ← hfr_eq, hc1_b_bytes, Array.val_to_slice]
    rw [← hfr_b]; exact hr33.2.2.2.2.1
  have ha1_eq : absG alpha1 = pts.beta := by
    rw [ha1_a, ht3_st]; exact hr33.2.2.2.2.2.1
  have ha1_eq5 : absG alpha1 = pts5.beta := ha1_eq.trans hpts5_b.symm
  have ht4_st : t4.state = V2.Coupling.block (rawP 203) := by
    rw [ht4_def]; dsimp only; rw [ht3_st]; exact hr33.2.2.2.2.2.2
  have ht4_hash : t4.hash = hash := by rw [ht4_def]; exact ht3_hash
  -- Step 5: final_message = fold_g q1 alpha1 false + encode (2560 B) + queries (row 34)
  obtain ⟨fm, hfm_ok, hfm_l, hfm_c, hfm_v⟩ := fold_g_refines (alloc.vec.Vec.deref q1) 64 (by decide)
    (by rw [V2.ProverRefine4.vec_deref_val_w]; exact hq1_l)
    (fun j hj => by simpa only [V2.ProverRefine4.vec_deref_val_w] using hq1_c j (by rw [V2.ProverRefine4.vec_deref_val_w, hq1_l] at hj; exact hj))
    alpha1 ha1_c_g false
  have hfm_model : ∀ j : Fin 64, absG (fm.val[j.val]'(by rw [hfm_l]; exact j.isLt)) =
      Wire.foldedMessage ((unrestrictedNK pts5).mulVecLin batch) j.val := fun j => by
    rw [hfm_v j.val j.isLt, ha1_eq5]
    have harg := foldGVal_congr_nk
      (q₁ := fun k => if h : k < (alloc.vec.Vec.deref q1).val.length then absG ((alloc.vec.Vec.deref q1).val[k]'h) else 0)
      (q₂ := fun k => if h : k < 256 then reduced (pts3of5 pts5) batch ⟨k, h⟩ else 0) pts5.beta false j.val
      (fun s hs => by
        rw [dite_eq_left (by rw [V2.ProverRefine4.vec_deref_val_w, hq1_l]; omega), dite_eq_left (by omega : 4 * j.val + s < 256)]
        simpa only [V2.ProverRefine4.vec_deref_val_w] using hq1_red ⟨4 * j.val + s, by omega⟩)
    rw [harg]; exact foldGVal_reduced_eq_foldedMessage_nk pts5 batch j
  obtain ⟨fm_b, hfm_b_ok, hfm_b_bytes⟩ := encode_g_slice_refines (alloc.vec.Vec.deref fm)
    (by rw [V2.ProverRefine4.vec_deref_val_w, hfm_l]; decide)
  have hfm_b_len : fm_b.val.length = 2560 := hvg_len (n := 64) (alloc.vec.Vec.deref fm) fm_b (by rw [V2.ProverRefine4.vec_deref_val_w, hfm_l]) hfm_b_bytes
  obtain ⟨u_q, v_q, last_blk, hq_scan_ok_raw, hq_good, _, _, hq_scan8⟩ :=
    transcript_queries_refines inst O t4 (by rw [ht4_hash]; exact hO.digest) 34#u8 (alloc.vec.Vec.deref fm_b)
      (by rw [V2.ProverRefine4.vec_deref_val_w, hfm_b_len]; decide)
  obtain ⟨t5, hq_scan_ok, ht5_def⟩ : ∃ t5 : TranscriptF5 H_t,
      TranscriptF5.queries inst t4 34#u8 (alloc.vec.Vec.deref fm_b) = Result.ok (queryResult u_q v_q, t5) ∧
      t5 = { t4 with state := queryAfterBlocks O (last_blk.val + 1) (O (transcriptAbsorbKey t4.state 34#u8 (alloc.vec.Vec.deref fm_b))) } :=
    ⟨_, hq_scan_ok_raw, rfl⟩
  have ht5_hash : t5.hash = hash := by rw [ht5_def]; exact ht4_hash
  let d_q := O (transcriptAbsorbKey t4.state 34#u8 (alloc.vec.Vec.deref fm_b))
  have hr34 := row34_and_scan_eq_log_nk H a t actOf hv W i L hL hlive hcirc fm hfm_l
    (fun j => hfm_c j.val j.isLt) hfm_model
    (alloc.vec.Vec.deref fm_b) (by rw [V2.ProverRefine4.vec_deref_val_w]; exact hfm_b_len)
    (by rw [V2.ProverRefine4.vec_deref_val_w, hfm_b_bytes, V2.ProverRefine4.vec_deref_val_w])
  have h204_frame : ProverRefine2.bytes fm_b.val = Wire.frame L i 204 38 := by
    simpa only [V2.ProverRefine4.vec_deref_val_w] using hr34.2.1
  have hd_q_eq : d_q = V2.Coupling.block (rawP 204) := by
    change O (transcriptAbsorbKey t4.state 34#u8 (alloc.vec.Vec.deref fm_b)) = _
    rw [ht4_st]; exact hr34.1
  have hseen_len : (seenQueries u_q v_q).length = v_q.val := by
    rw [seenQueries, List.length_take, u_q.property, UScalar.ofNatCore_val_eq, Nat.min_eq_left hq_good.1]
  have hscan_eq : scanList 64 (queryOutputs O 8 d_q) [] =
      scanList 64 (queryOutputs O 8 (O (transcriptAbsorbKey (V2.Coupling.block (rawP 203)) 34#u8 (alloc.vec.Vec.deref fm_b)))) [] := by
    have hd_eq : d_q = O (transcriptAbsorbKey (V2.Coupling.block (rawP 203)) 34#u8 (alloc.vec.Vec.deref fm_b)) :=
      hd_q_eq.trans hr34.1.symm
    rw [hd_eq]
  -- Reduce AspisV2ProverPin8.prove_openingGate up to `match cf2`
  have hcanonQ : ∀ {q : Quintic}, CanonF q → Pin9ProverHelpers.CanonQ q := fun hq i hi => by
    unfold CanonF CanonM31 V2.ProverRefine2.limb at hq
    match i, hi with
    | 0, _ => exact hq.1
    | 1, _ => exact hq.2.1
    | 2, _ => exact hq.2.2.1
    | 3, _ => exact hq.2.2.2.1
    | 4, _ => exact hq.2.2.2.2
  have hbase_lt : ∀ col ∈ base_coeffs.val, ∀ m ∈ col.val, m.val < 2147483648 := by
    intro col hcol m hm
    obtain ⟨c, hc, rfl⟩ := List.getElem_of_mem hcol
    obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hm
    have hcm := hbase_c ⟨c, by rw [base_coeffs.property] at hc; exact hc⟩
      ⟨j, by rw [(base_coeffs.val[c]'hc).property] at hj; exact hj⟩
    unfold CanonM31 at hcm; exact Nat.lt_trans hcm (by decide)
  have hgp_cd : ∀ d ∈ gp.val, Pin9ProverHelpers.CanonD d := by
    intro d hd_m
    obtain ⟨k, hk, rfl⟩ := List.getElem_of_mem hd_m
    have hg := hgp_c ⟨k, by rw [gp.property] at hk; exact hk⟩
    exact ⟨hcanonQ hg.1, hcanonQ hg.2⟩
  have ha1_cq : ∀ q ∈ a1.val, Pin9ProverHelpers.CanonQ q := by
    intro q hqm; obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hqm
    exact hcanonQ (ha1_c ⟨j, by rw [a1.property] at hj; exact hj⟩)
  have ha2_cq : ∀ q ∈ a2.val, Pin9ProverHelpers.CanonQ q := by
    intro q hqm; obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hqm
    exact hcanonQ (ha2_c ⟨j, by rw [a2.property] at hj; exact hj⟩)
  have hd_cq : ∀ q ∈ d_coeffs.val, Pin9ProverHelpers.CanonQ q := by
    intro q hqm; obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hqm
    exact hcanonQ (hd_c ⟨j, by rw [d_coeffs.property] at hj; exact hj⟩)
  have hq1_cd : ∀ d ∈ (alloc.vec.Vec.deref q1).val, Pin9ProverHelpers.CanonD d := by
    intro d hdm; rw [V2.ProverRefine4.vec_deref_val_w] at hdm
    obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hdm
    have hg := hq1_c j (by rw [← hq1_l]; exact hj)
    exact ⟨hcanonQ hg.1, hcanonQ hg.2⟩
  have hap_pin9_eq : ∀ pref10 val2,
      AspisV2ProverPin8.f5w24_prover.append_openings inst hash pref10 val2 base_coeffs a1 a2 d_coeffs
        (alloc.vec.Vec.deref q1) (rowBlk H a.bytes s i 7) (rowBlk H a.bytes s i 8) (rowBlk H a.bytes s i 9) =
      f5w24_prover.append_openings inst hash pref10 val2 base_coeffs a1 a2 d_coeffs
        (alloc.vec.Vec.deref q1) (rowBlk H a.bytes s i 7) (rowBlk H a.bytes s i 8) (rowBlk H a.bytes s i 9) :=
    fun pref10 val2 => Pin9ProverHelpers.append_openings_eq_of_canon inst hash pref10 val2 base_coeffs a1 a2 d_coeffs
      (alloc.vec.Vec.deref q1) (rowBlk H a.bytes s i 7) (rowBlk H a.bytes s i 8) (rowBlk H a.bytes s i 9)
      ha1_cq ha2_cq hd_cq hq1_cd
  have hgate_to_cf2 : run =
      (do
        let cf2 ← core.result.Result.Insts.CoreOpsTry.branch (queryResult u_q v_q)
        match cf2 with
        | core.ops.control_flow.ControlFlow.Continue val2 =>
          let s25 ← lift (Array.to_slice (Std.Array.empty U8))
          let _ ← TranscriptF5.scalar_f inst t5 35#u8 s25 false
          let s26 := alloc.vec.Vec.deref weights
          let d12 ← Array.index_usize gp 27#usize
          let d13 ← Array.index_usize gp 28#usize
          let d14 ← Array.index_usize gp 29#usize
          let s27 ← lift (Array.to_slice val2)
          let ranks ← AspisV2ProverPin8.f5w24_rank.ranks_joint_g pw s26
            (Array.make 3#usize [d12, d13, d14]) (Array.make 2#usize [alpha0, alpha1]) s27
          Result.ok (core.result.Result.Ok (AspisV2ProverPin8.Gate15.mk ranks d12 d13 pw val2 (fun _ => do
            let i3 ← OFF_CERTIFICATE
            let pref := alloc.vec.Vec.with_capacity U8 i3
            let s29 ← lift (Array.to_slice MAGIC)
            let pref1 ← alloc.vec.Vec.extend_from_slice core.clone.CloneU8 pref s29
            let i4 ← transport.Variant.tag transport.Variant.S2
            let pref2 ← alloc.vec.Vec.push pref1 i4
            let a_pad := Array.repeat 7#usize 0#u8
            let s30 ← lift (Array.to_slice a_pad)
            let pref3 ← alloc.vec.Vec.extend_from_slice core.clone.CloneU8 pref2 s30
            let s31 := alloc.vec.Vec.deref sem_bytes
            let pref4 ← alloc.vec.Vec.extend_from_slice core.clone.CloneU8 pref3 s31
            let s32 := alloc.vec.Vec.deref ob3
            let pref5 ← alloc.vec.Vec.extend_from_slice core.clone.CloneU8 pref4 s32
            let s33 ← lift (Array.to_slice inact_b)
            let pref6 ← alloc.vec.Vec.extend_from_slice core.clone.CloneU8 pref5 s33
            let s34 := alloc.vec.Vec.deref c0_b
            let pref7 ← alloc.vec.Vec.extend_from_slice core.clone.CloneU8 pref6 s34
            let s35 ← lift (Array.to_slice folded_root)
            let pref8 ← alloc.vec.Vec.extend_from_slice core.clone.CloneU8 pref7 s35
            let s36 := alloc.vec.Vec.deref c1_b
            let pref9 ← alloc.vec.Vec.extend_from_slice core.clone.CloneU8 pref8 s36
            let s37 := alloc.vec.Vec.deref fm_b
            let pref10 ← alloc.vec.Vec.extend_from_slice core.clone.CloneU8 pref9 s37
            let s38 := alloc.vec.Vec.deref q1
            let (r4, pref11) ← f5w24_prover.append_openings inst hash pref10 val2 base_coeffs a1 a2 d_coeffs s38
              (rowBlk H a.bytes s i 7) (rowBlk H a.bytes s i 8) (rowBlk H a.bytes s i 9)
            let cf4 ← core.result.Result.Insts.CoreOpsTry.branch r4
            match cf4 with
            | core.ops.control_flow.ControlFlow.Continue _ =>
              AspisV2ProverPin8.append_paths15 inst pub hash true lo hi
                (rowBlk H a.bytes s i 7) (rowBlk H a.bytes s i 8) (rowBlk H a.bytes s i 9)
                c1_tree base_coeffs d_coeffs c2_tree a1 a2 folded_tree q1 val2 ranks pref11
            | core.ops.control_flow.ControlFlow.Break res =>
              core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual
                AspisV2ProverPin8.PathData15 (core.convert.FromSame verifier.Error) res)))
        | core.ops.control_flow.ControlFlow.Break res =>
          core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual
            AspisV2ProverPin8.Gate15 (core.convert.FromSame verifier.Error) res) := by
    unfold run AspisV2ProverPin8.prove_openingGate
    rw [Pin9ProverHelpers.eval_at_ood_eq_of_base_canon base_coeffs a1 a2 d_coeffs z0 hbase_lt, hep0_ok, bind_ok,
        Pin9ProverHelpers.eval_at_ood_eq_of_base_canon base_coeffs a1 a2 d_coeffs z1 hbase_lt, hep1_ok, bind_ok,
        Pin9ProverHelpers.eval_at_ood_eq_of_base_canon base_coeffs a1 a2 d_coeffs z2 hbase_lt, hep2_ok, bind_ok,
        eq_f5w24_format_OOD_ENDPOINTS_BYTES, fmt_ood_endpoints_bytes, bind_ok,
        bind_lift, eq_f5w24_prover_encode_f_slice, hv0_ok, bind_ok]
    dsimp only [ob0] at hob1_ext
    simp only [hob1_ext, bind_ok, bind_lift, hv1_ok, hob2_ext, hv2_ok, hob3_ext]
    rw [eq_f5w24_verify_TranscriptF5_new, ht0, bind_ok,
        eq_f5w24_verify_TranscriptF5_sample_affine_g, hgp_ok, prod_bind_ok,
        Pin9ProverHelpers.combine_eq_of_canon base_coeffs a1 a2 d_coeffs gp hbase_lt hgp_cd, hq_ok, bind_ok]
    dsimp only [z_arr] at hpw_ok
    rw [eq_f5w24_weights_PointWeightsF5W24_new, hpw_ok, bind_ok, hbr_ok, bind_ok]; dsimp only
    rw [hinact_ok, bind_ok, eq_aspis_core_field_decic_Decic_to_le_bytes, hinact_b_ok, bind_ok]
    rw [eq_f5w24_verify_TranscriptF5_scalar_f, hkap_ok, prod_bind_ok, hwt_ok, bind_ok,
        eq_f5w24_prover_round_poly_gf, hc0_ok, bind_ok]
    have hci0 := arr_idx_w c0 0#usize (by rw [c0.property]; decide)
    have hci1 := arr_idx_w c0 1#usize (by rw [c0.property]; decide)
    have hci2 := arr_idx_w c0 2#usize (by rw [c0.property]; decide)
    have hci3 := arr_idx_w c0 3#usize (by rw [c0.property]; decide)
    have hci5 := arr_idx_w c0 5#usize (by rw [c0.property]; decide)
    have hci6 := arr_idx_w c0 6#usize (by rw [c0.property]; decide)
    simp only [UScalar.ofNatCore_val_eq] at hci0 hci1 hci2 hci3 hci5 hci6
    rw [hci0, bind_ok, hci1, bind_ok, hci2, bind_ok, hci3, bind_ok, hci5, bind_ok, hci6, bind_ok]
    dsimp only [c0_6] at hc0_b_ok
    rw [eq_f5w24_prover_encode_g_slice, hc0_b_ok, bind_ok,
        eq_f5w24_verify_TranscriptF5_scalar_g, ha0_ok, prod_bind_ok]
    rw [eq_f5w24_rank_fold_g, hq1_ok, bind_ok, eq_f5w24_rank_fold_f_to_g_dual, hw1_ok, bind_ok,
        eq_f5w24_prover_commit_folded_g, hft_ok, bind_ok, hbr_ok, bind_ok]; dsimp only
    rw [eq_f5w24_prover_PrunedArityTree_root, hfr_ok, bind_ok, hdrop, bind_ok,
        eq_f5w24_prover_round_poly_gg, hc1_ok, bind_ok, hdrop, bind_ok]
    have hcj0 := arr_idx_w c1 0#usize (by rw [c1.property]; decide)
    have hcj1 := arr_idx_w c1 1#usize (by rw [c1.property]; decide)
    have hcj2 := arr_idx_w c1 2#usize (by rw [c1.property]; decide)
    have hcj3 := arr_idx_w c1 3#usize (by rw [c1.property]; decide)
    have hcj5 := arr_idx_w c1 5#usize (by rw [c1.property]; decide)
    have hcj6 := arr_idx_w c1 6#usize (by rw [c1.property]; decide)
    simp only [UScalar.ofNatCore_val_eq] at hcj0 hcj1 hcj2 hcj3 hcj5 hcj6
    rw [hcj0, bind_ok, hcj1, bind_ok, hcj2, bind_ok, hcj3, bind_ok, hcj5, bind_ok, hcj6, bind_ok]
    dsimp only [c1_6] at hc1_b_ok; rw [hc1_b_ok, bind_ok]
    dsimp only [p33_0] at hp33_1_ext
    rw [hp33_1_ext, bind_ok, hp33_2_ext, bind_ok, ha1_ok, prod_bind_ok]
    rw [hfm_ok, bind_ok, hfm_b_ok, bind_ok, eq_f5w24_verify_TranscriptF5_queries, hq_scan_ok, prod_bind_ok]
    simp only [eq_f5w24_format_OFF_CERTIFICATE, eq_f5w24_format_MAGIC,
      eq_transport_Variant_tag, hap_pin9_eq]
    rfl
  constructor
  · -- Branch 1: chooseSet = none -> v_q < 21 -> Err Transcript
    intro hnone
    have hv_lt : v_q.val < 21 := by
      rw [← hseen_len, hq_scan8, hscan_eq]
      exact hr34.2.2.1.mpr hnone
    have hqr : queryResult u_q v_q = core.result.Result.Err verifier.Error.Transcript := by
      unfold queryResult
      rw [ite_eq_right (by intro h; have := congrArg UScalar.val h; change v_q.val = 21 at this; omega)]
    rw [hgate_to_cf2, hqr, hbr_err, bind_ok]; dsimp only; rw [hfrom_res]
  · -- Branch 2: chooseSet = some q_samp -> v_q = 21 -> Ok g
    intro q_samp hq_samp
    obtain ⟨hslen, hscan_idx⟩ := hr34.2.2.2 q_samp hq_samp
    have hv_eq : v_q.val = 21 := by
      rw [← hseen_len, hq_scan8, hscan_eq]; exact hslen
    have hqr : queryResult u_q v_q = core.result.Result.Ok u_q := by
      unfold queryResult; rw [ite_eq_left (UScalar.val_eq_imp v_q 21#usize hv_eq)]
    have huq_val : ∀ j : Fin 21,
        (u_q.val[j.val]'(by rw [u_q.property]; exact j.isLt)).val = (Exchange.line (Wire.indices L i j)).val := fun j => by
      have h1 : u_q.val[j.val]'(by rw [u_q.property]; exact j.isLt) =
          (seenQueries u_q v_q)[j.val]'(by rw [hseen_len, hv_eq]; exact j.isLt) := by
        simp [seenQueries]
      have hlist : seenQueries u_q v_q =
          scanList 64 (queryOutputs O 8 (O (transcriptAbsorbKey (V2.Coupling.block (rawP 203)) 34#u8 (alloc.vec.Vec.deref fm_b)))) [] :=
        hq_scan8.trans hscan_eq
      have h2 : (seenQueries u_q v_q)[j.val]'(by rw [hseen_len, hv_eq]; exact j.isLt) =
          (scanList 64 (queryOutputs O 8 (O (transcriptAbsorbKey (V2.Coupling.block (rawP 203)) 34#u8 (alloc.vec.Vec.deref fm_b)))) [])[j.val]'(by rw [hslen]; exact j.isLt) := by
        simp only [hlist]
      rw [h1, h2]
      exact hscan_idx j
    have huq_lt : ∀ j : Fin 21, (u_q.val[j.val]'(by rw [u_q.property]; exact j.isLt)).val < V2.Sound.N := fun j => by
      rw [huq_val j]; exact (Exchange.line _).isLt
    obtain ⟨σ, hσ⟩ := publish_queryNodes i L q_samp hq_samp e₀
    have hpts_eq : pts = Trial.pointsOf e₀ Trial.Domain.node (Trial.remaining z) := by
      unfold pts Wire.points; rfl
    have hnode_eq : ∀ j : Fin 21,
        2 * (Trial.Domain.factored (u_q.val[j.val]'(by rw [u_q.property]; exact j.isLt)).val).1 ^ 2 - 1 =
          pts.node (σ j) := fun j => by
      rw [huq_val j, hpts_eq]
      have hpub := (hσ j).2
      rw [publish_sameIndices i L q_samp] at hpub
      exact hpub
    -- Row 35 (discarded by prove_openingGate)
    obtain ⟨rho, hrho_ok, _, _⟩ := transcript_scalar_f_refines inst O t5 (by rw [ht5_hash]; exact hO.digest) 35#u8
      (Array.to_slice (Std.Array.empty U8)) (by simp [Array.val_to_slice, Std.Array.empty])
    -- Build permuted Points `p_rust = permutePointsNK pts σ` and run PIN-8 ranks_joint_g
    let p_rust : Points := permutePointsNK pts σ
    have hp_x : p_rust.x = alphaf := halphaf_eq.symm
    have hp_t : p_rust.t = pts.t := rfl
    have hp_kap : p_rust.kappa = absF kappa := hkap_eq.symm
    have hp_a : p_rust.alpha = absG alpha0 := ha0_eq.symm
    have hp_b : p_rust.beta = absG alpha1 := ha1_eq.symm
    let g_ext := Array.make 3#usize [
      gp.val[27]'(by rw [gp.property]; decide), gp.val[28]'(by rw [gp.property]; decide),
      gp.val[29]'(by rw [gp.property]; decide)]
    let a_pair := Array.make 2#usize [alpha0, alpha1]
    have hwt_dual_pr : ∀ j : Fin 1024,
        algebraMap F G (absF ((alloc.vec.Vec.deref weights).val[j.val]'(by rw [V2.ProverRefine4.vec_deref_val_w, hwt_l]; exact j.isLt))) =
          dualWeight_NK (toPoints5 p_rust) j.val := fun j => by
      have h1 : algebraMap F G (combinedWeightFNK (toPoints5 p_rust).x zsf (toPoints5 p_rust).kappa j.val) =
          dualWeight_NK (toPoints5 p_rust) j.val :=
        combinedWeightFNK_eq_dualWeightNK (toPoints5 p_rust) zsf (fun k => by change zsf k = _; exact hzsf_param k) j.val j.isLt
      have h2 : algebraMap F G (combinedWeightFNK pts5.x zsf pts5.kappa j.val) = dualWeight_NK pts5 j.val :=
        combinedWeightFNK_eq_dualWeightNK pts5 zsf hzsf_param5 j.val j.isLt
      have h3 : combinedWeightFNK (toPoints5 p_rust).x zsf (toPoints5 p_rust).kappa j.val =
          combinedWeightFNK pts5.x zsf pts5.kappa j.val := by
        change combinedWeightFNK p_rust.x zsf p_rust.kappa j.val = _
        rw [hp_x, halphaf_eq5, hp_kap, hkap_eq5]
      rw [← h1, h3, h2]
      have hwj : (alloc.vec.Vec.deref weights).val[j.val]'(by rw [V2.ProverRefine4.vec_deref_val_w, hwt_l]; exact j.isLt) =
          weights.val[j.val]'(by rw [hwt_l]; exact j.isLt) :=
        Option.some.inj (by rw [← List.getElem?_eq_getElem, ← List.getElem?_eq_getElem, V2.ProverRefine4.vec_deref_val_w])
      rw [hwj]
      exact hwt_dual j
    obtain ⟨ranks, hrk_ok, hr0, hr1, hr2, hr3⟩ :=
      ranks_joint_g_nk_refines hclr hrc hrev p_rust pw zsf (by rw [hp_x]; exact hpw_inv) hzsf_param
        (alloc.vec.Vec.deref weights) (by rw [V2.ProverRefine4.vec_deref_val_w]; exact hwt_l)
        (fun j hj => by simpa only [V2.ProverRefine4.vec_deref_val_w] using hwt_c j (by rw [V2.ProverRefine4.vec_deref_val_w] at hj; exact hj))
        hwt_dual_pr g_ext
        (fun k => by fin_cases k; exact hgp_c ⟨27, by decide⟩; exact hgp_c ⟨28, by decide⟩; exact hgp_c ⟨29, by decide⟩)
        (fun k => by fin_cases k; exact hgp_ptg 0; exact hgp_ptg 1; exact hgp_ptg 2)
        a_pair (fun k => by fin_cases k; exact ha0_c; exact ha1_c_g) ha0_eq ha1_eq
        (Array.to_slice u_q) (by rw [Array.val_to_slice, u_q.property]; rfl)
        (fun qi => by
          have hqeq : (Array.to_slice u_q).val[qi.val]'(by rw [Array.val_to_slice, u_q.property]; exact qi.isLt) =
              u_q.val[qi.val]'(by rw [u_q.property]; exact qi.isLt) :=
            Option.some.inj (by rw [← List.getElem?_eq_getElem, ← List.getElem?_eq_getElem, Array.val_to_slice])
          rw [hqeq]; exact huq_lt qi)
        (fun qi => by
          have hqeq : (Array.to_slice u_q).val[qi.val]'(by rw [Array.val_to_slice, u_q.property]; exact qi.isLt) =
              u_q.val[qi.val]'(by rw [u_q.property]; exact qi.isLt) :=
            Option.some.inj (by rw [← List.getElem?_eq_getElem, ← List.getElem?_eq_getElem, Array.val_to_slice])
          rw [hqeq]; exact hnode_eq qi)
    have hpr_ranks := permutePoints_blocks_ranks_nk (toPoints5 pts) σ
    have htp_eq : toPoints5 p_rust = permutePoints5 (toPoints5 pts) σ := toPoints5_permutePointsNK pts σ
    rw [htp_eq] at hr0 hr1 hr2 hr3
    have hr0' : (ranks.val[0]'(by rw [ranks.property]; decide)).val =
        Module.finrank F (V2.NKWallet.Arith.spareDNK (blocksNK (toPoints5 pts))) := hr0.trans hpr_ranks.1
    have hr1' : (ranks.val[1]'(by rw [ranks.property]; decide)).val =
        Module.finrank F (V2.NKWallet.Arith.allDNK (blocksNK (toPoints5 pts))) := hr1.trans hpr_ranks.2.1
    have hr2' : (ranks.val[2]'(by rw [ranks.property]; decide)).val =
        Module.finrank F (LinearMap.range (blocksNK (toPoints5 pts)).random) := hr2.trans hpr_ranks.2.2.1
    have hr3' : (ranks.val[3]'(by rw [ranks.property]; decide)).val =
        Module.finrank F (LinearMap.range (blocksNK (toPoints5 pts)).whole) := hr3.trans hpr_ranks.2.2.2
    -- Construct the returned AspisV2ProverPin8.Gate15 `g`
    let g : AspisV2ProverPin8.Gate15 := AspisV2ProverPin8.Gate15.mk ranks
      (gp.val[27]'(by rw [gp.property]; decide))
      (gp.val[28]'(by rw [gp.property]; decide))
      pw u_q (fun _ => do
        let i3 ← OFF_CERTIFICATE
        let pref := alloc.vec.Vec.with_capacity U8 i3
        let s29 ← lift (Array.to_slice MAGIC)
        let pref1 ← alloc.vec.Vec.extend_from_slice core.clone.CloneU8 pref s29
        let i4 ← transport.Variant.tag transport.Variant.S2
        let pref2 ← alloc.vec.Vec.push pref1 i4
        let a_pad := Array.repeat 7#usize 0#u8
        let s30 ← lift (Array.to_slice a_pad)
        let pref3 ← alloc.vec.Vec.extend_from_slice core.clone.CloneU8 pref2 s30
        let s31 := alloc.vec.Vec.deref sem_bytes
        let pref4 ← alloc.vec.Vec.extend_from_slice core.clone.CloneU8 pref3 s31
        let s32 := alloc.vec.Vec.deref ob3
        let pref5 ← alloc.vec.Vec.extend_from_slice core.clone.CloneU8 pref4 s32
        let s33 ← lift (Array.to_slice inact_b)
        let pref6 ← alloc.vec.Vec.extend_from_slice core.clone.CloneU8 pref5 s33
        let s34 := alloc.vec.Vec.deref c0_b
        let pref7 ← alloc.vec.Vec.extend_from_slice core.clone.CloneU8 pref6 s34
        let s35 ← lift (Array.to_slice folded_root)
        let pref8 ← alloc.vec.Vec.extend_from_slice core.clone.CloneU8 pref7 s35
        let s36 := alloc.vec.Vec.deref c1_b
        let pref9 ← alloc.vec.Vec.extend_from_slice core.clone.CloneU8 pref8 s36
        let s37 := alloc.vec.Vec.deref fm_b
        let pref10 ← alloc.vec.Vec.extend_from_slice core.clone.CloneU8 pref9 s37
        let s38 := alloc.vec.Vec.deref q1
        let (r4, pref11) ← f5w24_prover.append_openings inst hash pref10 u_q base_coeffs a1 a2 d_coeffs s38
          (rowBlk H a.bytes s i 7) (rowBlk H a.bytes s i 8) (rowBlk H a.bytes s i 9)
        let cf4 ← core.result.Result.Insts.CoreOpsTry.branch r4
        match cf4 with
        | core.ops.control_flow.ControlFlow.Continue _ =>
          AspisV2ProverPin8.append_paths15 inst pub hash true lo hi
            (rowBlk H a.bytes s i 7) (rowBlk H a.bytes s i 8) (rowBlk H a.bytes s i 9)
            c1_tree base_coeffs d_coeffs c2_tree a1 a2 folded_tree q1 u_q ranks pref11
        | core.ops.control_flow.ControlFlow.Break res =>
          core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual
            AspisV2ProverPin8.PathData15 (core.convert.FromSame verifier.Error) res)
    have hrun_g : run = Result.ok (.Ok g) := by
      have hgp27 := arr_idx_w gp 27#usize (by rw [gp.property]; decide)
      have hgp28 := arr_idx_w gp 28#usize (by rw [gp.property]; decide)
      have hgp29 := arr_idx_w gp 29#usize (by rw [gp.property]; decide)
      simp only [UScalar.ofNatCore_val_eq] at hgp27 hgp28 hgp29
      rw [hgate_to_cf2, hqr, hbr_ok, bind_ok]; dsimp only
      rw [bind_lift, hrho_ok, bind_ok, hgp27, bind_ok, hgp28, bind_ok, hgp29, bind_ok, bind_lift]
      dsimp only [g_ext, a_pair] at hrk_ok
      rw [hrk_ok, bind_ok]
    have hjoint_g : V2.Coupling.NK.Fifteen.joint g =
        Result.ok (decide (V2.ZK5.StrictRank.basis e₀ z ∧ V2Model.NK.Privacy.fourNK (blocksNK pt5))) := by
      unfold V2.Coupling.NK.Fifteen.joint
      have hhr := hiding_rank_iff_joint_nk e₀ z ranks
        (by rw [← hpts_eq]; exact hr0') (by rw [← hpts_eq]; exact hr1')
        (by rw [← hpts_eq]; exact hr2') (by rw [← hpts_eq]; exact hr3')
        (gp.val[27]'(by rw [gp.property]; decide)) (gp.val[28]'(by rw [gp.property]; decide))
        (hgp_c ⟨27, by decide⟩) (hgp_c ⟨28, by decide⟩) hgp27_lo hgp27_hi hgp28_lo hgp28_hi
      rw [hhr]
      congr 1
      exact decide_eq_decide.mpr (and_congr (zk5_basis_iff_zk3 z).symm (privacy_fourNK_iff_arith z).symm)
    have hcols_g := trace_guard_iff_rank12_nk hrev e₀ z σ zsf
      (by intro k; dsimp only; rw [← hpts_eq]; exact hzsf_param k) pw
      (by rw [← hpts_eq, ← halphaf_eq]; exact hpw_inv)
      (Array.to_slice u_q) (by rw [Array.val_to_slice, u_q.property]; rfl)
      (fun qi => by simpa [Array.val_to_slice, V2.Sound.N] using huq_lt qi)
      (fun qi => by rw [← hpts_eq]; simpa [Array.val_to_slice] using hnode_eq qi)
    -- Evaluate `g.next ()` to obtain the exact 32,440 B prefix `pref11` and 3 Merkle multiproofs `mp0, mp1, mp2`
    let pref0 := alloc.vec.Vec.with_capacity U8 (UScalar.ofNatCore 64472 (usize_lt_pow_big _ (by decide)))
    obtain ⟨pref1, hp1_e, hp1_v⟩ := vec_extend_u8 pref0 (Array.to_slice MAGIC) (by simp [pref0, alloc.vec.Vec.with_capacity, alloc.vec.Vec.new, Array.val_to_slice, MAGIC])
    obtain ⟨pref2, hp2_p, hp2_v⟩ := vec_push_ok' pref1 2#u8 (by rw [hp1_v]; simp [pref0, alloc.vec.Vec.with_capacity, alloc.vec.Vec.new, Array.val_to_slice, MAGIC])
    obtain ⟨pref3, hp3_e, hp3_v⟩ := vec_extend_u8 pref2 (Array.to_slice (Array.repeat 7#usize 0#u8)) (by rw [hp2_v, hp1_v]; simp [pref0, alloc.vec.Vec.with_capacity, alloc.vec.Vec.new, Array.val_to_slice, MAGIC])
    have hp3_l : pref3.val.length = 16 := by rw [hp3_v, hp2_v, hp1_v]; simp [pref0, alloc.vec.Vec.with_capacity, alloc.vec.Vec.new, Array.val_to_slice, MAGIC]
    obtain ⟨pref4, hp4_e, hp4_v⟩ := vec_extend_u8 pref3 (alloc.vec.Vec.deref sem_bytes) (by rw [V2.ProverRefine4.vec_deref_val_w, hsem_len, hp3_l]; decide)
    have hp4_l : pref4.val.length = 8040 := by rw [hp4_v, List.length_append, V2.ProverRefine4.vec_deref_val_w, hsem_len, hp3_l]
    obtain ⟨pref5, hp5_e, hp5_v⟩ := vec_extend_u8 pref4 (alloc.vec.Vec.deref ob3) (by rw [V2.ProverRefine4.vec_deref_val_w, hob3_l, hp4_l]; decide)
    have hp5_l : pref5.val.length = 9840 := by rw [hp5_v, List.length_append, V2.ProverRefine4.vec_deref_val_w, hob3_l, hp4_l]
    obtain ⟨pref6, hp6_e, hp6_v⟩ := vec_extend_u8 pref5 (Array.to_slice inact_b) (by rw [Array.val_to_slice, inact_b.property, hp5_l]; decide)
    have hp6_l : pref6.val.length = 9880 := by rw [hp6_v, List.length_append, Array.val_to_slice, inact_b.property, hp5_l]; rfl
    obtain ⟨pref7, hp7_e, hp7_v⟩ := vec_extend_u8 pref6 (alloc.vec.Vec.deref c0_b) (by rw [V2.ProverRefine4.vec_deref_val_w, hc0_b_len, hp6_l]; decide)
    have hp7_l : pref7.val.length = 10120 := by rw [hp7_v, List.length_append, V2.ProverRefine4.vec_deref_val_w, hc0_b_len, hp6_l]
    obtain ⟨pref8, hp8_e, hp8_v⟩ := vec_extend_u8 pref7 (Array.to_slice folded_root) (by rw [Array.val_to_slice, folded_root.property, hp7_l]; decide)
    have hp8_l : pref8.val.length = 10152 := by rw [hp8_v, List.length_append, Array.val_to_slice, folded_root.property, hp7_l]; rfl
    obtain ⟨pref9, hp9_e, hp9_v⟩ := vec_extend_u8 pref8 (alloc.vec.Vec.deref c1_b) (by rw [V2.ProverRefine4.vec_deref_val_w, hc1_b_len, hp8_l]; decide)
    have hp9_l : pref9.val.length = 10392 := by rw [hp9_v, List.length_append, V2.ProverRefine4.vec_deref_val_w, hc1_b_len, hp8_l]
    obtain ⟨pref10, hp10_e, hp10_v⟩ := vec_extend_u8 pref9 (alloc.vec.Vec.deref fm_b) (by rw [V2.ProverRefine4.vec_deref_val_w, hfm_b_len, hp9_l]; decide)
    have hp10_l : pref10.val.length = 12952 := by rw [hp10_v, List.length_append, V2.ProverRefine4.vec_deref_val_w, hfm_b_len, hp9_l]
    obtain ⟨pref11, hap_op_ok, hp11_l, hp11_b⟩ :=
      append_openings_refines inst hash O hO.digest hrev pref10 (by omega) u_q huq_lt
        base_coeffs a1 a2 d_coeffs hbase_c ha1_c ha2_c hd_c (alloc.vec.Vec.deref q1)
        (by rw [V2.ProverRefine4.vec_deref_val_w]; exact hq1_l)
        (fun j => by simpa only [V2.ProverRefine4.vec_deref_val_w] using hq1_c j.val j.isLt)
        (rowBlk H a.bytes s i 7) (rowBlk H a.bytes s i 8) (rowBlk H a.bytes s i 9)
    have hp11_len : pref11.val.length = 32440 := by omega
    -- Run append_paths15: distinct_sorted × 2 + multiproof_recomputed × 3
    obtain ⟨c_idx, hc_idx_ok, hc_ne, hc_le, hc_pw, hc_lt, hc_mem⟩ :=
      distinct_sorted_refines hsort hdedup u_q false huq_lt
    obtain ⟨f_idx, hf_idx_ok, hf_ne, hf_le, hf_pw, hf_lt, hf_mem⟩ :=
      distinct_sorted_refines hsort hdedup u_q true huq_lt
    let u_c : Exchange.Strict.Run.Locations := fun j => (Exchange.line (Wire.indices L i j)).val
    let u_f : Exchange.Strict.Run.Locations := fun j => (Wire.indices L i j).1.val
    have huf_eq : ∀ j : Fin 21, (u_q.val[j.val]'(by rw [u_q.property]; exact j.isLt)).val / 4 = u_f j := fun j => by
      rw [huq_val j]; unfold u_f
      rw [show (Exchange.line (Wire.indices L i j)).val = 4 * (Wire.indices L i j).1.val + (Wire.indices L i j).2.val from by
        simp [Exchange.line, finProdFinEquiv, Nat.mul_comm, Nat.add_comm]]
      have := (Wire.indices L i j).2.isLt; omega
    have hc_mem_uc : ∀ v : ℕ, v ∈ c_idx.val.map (·.val) ↔ ∃ j : Fin 21, u_c j = v := fun v => by
      rw [hc_mem v]; simp only [Bool.false_eq_true, ↓reduceIte]
      constructor
      · rintro ⟨j, h⟩; exact ⟨j, (huq_val j).symm.trans h.symm⟩
      · rintro ⟨j, h⟩; exact ⟨j, h.symm.trans (huq_val j).symm⟩
    have hf_mem_uf : ∀ v : ℕ, v ∈ f_idx.val.map (·.val) ↔ ∃ j : Fin 21, u_f j = v := fun v => by
      rw [hf_mem v]; simp only [↓reduceIte]
      constructor
      · rintro ⟨j, h⟩; exact ⟨j, (huf_eq j).symm.trans h.symm⟩
      · rintro ⟨j, h⟩; exact ⟨j, h.symm.trans (huf_eq j).symm⟩
    obtain ⟨mp0, hmp0_ok, hmp0_b⟩ :=
      V2.Prover9.Checked.multiproof_recomputed_refines inst hash
        (f5w24_prover.append_paths.closure.Insts.CoreOpsFunctionFnTupleU32ResultVecArrayU832Error inst)
        O hO hdedup htrunc (c1LeafDigest O (rowBlk H a.bytes s i 7) (c1Col32 base_coeffs d_coeffs)) c1_tree hc1_comm
        (alloc.vec.Vec.deref c_idx) true (hash, true, hi, base_coeffs, d_coeffs, rowBlk H a.bytes s i 7)
        (by simpa [V2.ProverRefine4.vec_deref_val_w] using hc_ne) (by simpa [V2.ProverRefine4.vec_deref_val_w] using hc_le)
        (by simpa [V2.ProverRefine4.vec_deref_val_w] using hc_pw)
        (fun x hx => by simpa using hc_lt x (by simpa [V2.ProverRefine4.vec_deref_val_w] using hx))
        (fun sid hsid => by
          obtain ⟨sl, hsl_ok, hlen, hsl_v⟩ := subtree_c1_leaves_refines inst hash O hO.fast htr hrev hrev8
            hi hhi base_coeffs d_coeffs hbase_c (fun j => limbs_of_canonF_nk _ (hd_c j)) (rowBlk H a.bytes s i 7) sid hsid
          exact ⟨sl, hsl_ok, list_eq_fullMerkleRow_nk O _ (256 * sid.val) sl.val hlen hsl_v⟩)
    obtain ⟨mp1, hmp1_ok, hmp1_b⟩ :=
      V2.Prover9.Checked.multiproof_recomputed_refines inst hash
        (f5w24_prover.append_paths.closure_1.Insts.CoreOpsFunctionFnTupleU32ResultVecArrayU832Error inst)
        O hO hdedup htrunc (c2LeafDigest O (rowBlk H a.bytes s i 8) (c2Col10 a1 a2)) c2_tree hc2_comm
        (alloc.vec.Vec.deref c_idx) true (hash, true, hi, a1, a2, rowBlk H a.bytes s i 8)
        (by simpa [V2.ProverRefine4.vec_deref_val_w] using hc_ne) (by simpa [V2.ProverRefine4.vec_deref_val_w] using hc_le)
        (by simpa [V2.ProverRefine4.vec_deref_val_w] using hc_pw)
        (fun x hx => by simpa using hc_lt x (by simpa [V2.ProverRefine4.vec_deref_val_w] using hx))
        (fun sid hsid => by
          obtain ⟨sl, hsl_ok, hlen, hsl_v⟩ := subtree_c2_leaves_refines inst hash O hO.fast htr hrev hrev8
            hi hhi a1 a2 (fun j => limbs_of_canonF_nk _ (ha1_c j)) (fun j => limbs_of_canonF_nk _ (ha2_c j)) (rowBlk H a.bytes s i 8) sid hsid
          exact ⟨sl, hsl_ok, list_eq_fullMerkleRow_nk O _ (256 * sid.val) sl.val hlen hsl_v⟩)
    obtain ⟨mp2, hmp2_ok, hmp2_b⟩ :=
      V2.Prover9.Checked.multiproof_recomputed_refines inst hash
        (f5w24_prover.append_paths.closure_2.Insts.CoreOpsFunctionFnTupleU32ResultVecArrayU832Error inst)
        O hO hdedup htrunc (foldedLeafDigest O (rowBlk H a.bytes s i 9) (foldedCol10 (alloc.vec.Vec.deref q1) (by simpa [V2.ProverRefine4.vec_deref_val_w] using hq1_l))) folded_tree hft_comm
        (alloc.vec.Vec.deref f_idx) true (hash, true, lo, q1, rowBlk H a.bytes s i 9)
        (by simpa [V2.ProverRefine4.vec_deref_val_w] using hf_ne) (by simpa [V2.ProverRefine4.vec_deref_val_w] using hf_le)
        (by simpa [V2.ProverRefine4.vec_deref_val_w] using hf_pw)
        (fun x hx => by have := hf_lt x (by simpa [V2.ProverRefine4.vec_deref_val_w] using hx); simp at this; omega)
        (fun sid hsid => by
          obtain ⟨sl, hsl_ok, hlen, hsl_v⟩ := subtree_folded_leaves_g_refines inst hash O hO.fast htr hrev hrev8
            lo hlo (alloc.vec.Vec.deref q1) (by simpa [V2.ProverRefine4.vec_deref_val_w] using hq1_l)
            (fun j => by simpa only [V2.ProverRefine4.vec_deref_val_w] using hq1_c j.val j.isLt) (rowBlk H a.bytes s i 9) sid hsid
          exact ⟨sl, hsl_ok, list_eq_fullMerkleRow_nk O _ (256 * sid.val) sl.val hlen hsl_v⟩)
    -- Match openings and multiproof bytes to `Wire.opening` and `Wire.missing`
    have hc1_cols : ∀ c j, c1Col32 base_coeffs d_coeffs c j = (realArithNK e₀ a t actOf).first d_exp c j :=
      c1Col32_eq_realFirst_nk a t actOf d_exp L i base_coeffs d_coeffs hbase_v hd_v
    have hc2_cols : ∀ c j, c2Col10 a1 a2 c j = (realArithNK e₀ a t actOf).second d_exp rawP c j :=
      c2Col10_eq_realSecond_nk a t actOf d_exp rawP a1 a2 ha1_v ha2_v
    obtain ⟨hop_eq, hsib0_eq, hsib1_eq, hsib2_eq⟩ := openingBytes_and_missing_eq_wire_nk H a s i t actOf hv W hW L hL hlive hcirc
      base_coeffs a1 a2 d_coeffs (alloc.vec.Vec.deref q1) (by rw [V2.ProverRefine4.vec_deref_val_w]; exact hq1_l)
      hc1_cols hc2_cols (fun j => by simpa only [V2.ProverRefine4.vec_deref_val_w] using hq1_red j)
    have hmp0_wire : ProverRefine2.bytes mp0.val = Wire.missing L i 0 := by
      rw [hmp0_b, V2.ProverRefine4.vec_deref_val_w, merkleSiblingsOfList_eq_siblings u_c (c_idx.val.map (·.val)) _ hc_mem_uc, hsib0_eq]
    have hmp1_wire : ProverRefine2.bytes mp1.val = Wire.missing L i 1 := by
      rw [hmp1_b, V2.ProverRefine4.vec_deref_val_w, merkleSiblingsOfList_eq_siblings u_c (c_idx.val.map (·.val)) _ hc_mem_uc, hsib1_eq]
    have hmp2_wire : ProverRefine2.bytes mp2.val = Wire.missing L i 2 := by
      rw [hmp2_b, V2.ProverRefine4.vec_deref_val_w, merkleSiblingsOfList_eq_siblings u_f (f_idx.val.map (·.val)) _ hf_mem_uf, hsib2_eq]
    have hfit : V2.Coupling.NK.Fifteen.fit mp0 mp1 mp2 := by
      have hbl : ∀ (v : alloc.vec.Vec U8), (ProverRefine2.bytes v.val).length = v.val.length := fun _ => by simp [ProverRefine2.bytes]
      refine ⟨?_, ?_, ?_⟩
      · rw [← hbl, hmp0_wire, ← hsib0_eq]
        exact siblings_length_bound_347_nk u_c _ (fun j => by have := (Exchange.line (Wire.indices L i j)).isLt; change (Exchange.line (Wire.indices L i j)).val ≤ 2097151; omega)
      · rw [← hbl, hmp1_wire, ← hsib1_eq]
        exact siblings_length_bound_347_nk u_c _ (fun j => by have := (Exchange.line (Wire.indices L i j)).isLt; change (Exchange.line (Wire.indices L i j)).val ≤ 2097151; omega)
      · rw [← hbl, hmp2_wire, ← hsib2_eq]
        exact siblings_length_bound_307_nk u_f _ (fun j => by have := (Wire.indices L i j).1.isLt; change (Wire.indices L i j).1.val ≤ 524287; omega)
    have hnext_ok : g.next () = Result.ok (.Ok (pref11, mp0, mp1, mp2, ranks)) := by
      dsimp only [g]
      rw [fmt_off_certificate, bind_ok, bind_lift]
      dsimp only [pref0] at hp1_e
      rw [hp1_e, bind_ok, show transport.Variant.tag transport.Variant.S2 = Result.ok 2#u8 from rfl, bind_ok,
          hp2_p, bind_ok, bind_lift, hp3_e, bind_ok, hp4_e, bind_ok, hp5_e, bind_ok, bind_lift,
          hp6_e, bind_ok, hp7_e, bind_ok, bind_lift, hp8_e, bind_ok, hp9_e, bind_ok, hp10_e, bind_ok,
          hap_op_ok, prod_bind_ok, hbr_ok, bind_ok]
      dsimp only
      unfold AspisV2ProverPin8.append_paths15
      rw [eq_f5w24_prover_distinct_sorted, hc_idx_ok, bind_ok, hf_idx_ok, bind_ok]
      dsimp only
      rw [eq_f5w24_prover_PrunedArityTree_multiproof_recomputed,
          eq_f5w24_prover_append_paths_closure_Insts_CoreOpsFunctionFnTupleU32ResultVecArrayU832Error,
          hmp0_ok, bind_ok]
      dsimp only
      rw [hdrop, bind_ok]
      rw [eq_f5w24_prover_PrunedArityTree_multiproof_recomputed,
          eq_f5w24_prover_append_paths_closure_1_Insts_CoreOpsFunctionFnTupleU32ResultVecArrayU832Error,
          hmp1_ok, bind_ok]
      dsimp only
      rw [hdrop, bind_ok]
      rw [eq_f5w24_prover_PrunedArityTree_multiproof_recomputed,
          eq_f5w24_prover_append_paths_closure_2_Insts_CoreOpsFunctionFnTupleU32ResultVecArrayU832Error,
          hmp2_ok, bind_ok]
      dsimp only
      rw [hdrop, bind_ok]
    have hframe_eq : V2.Coupling.NK.Fifteen.frame pref11 mp0 mp1 mp2 =
        Wire.headerBytes ++ octets (root L i 0) ++ Wire.semantic L i ++ Wire.folding L i ++
        (List.ofFn (Wire.opening L i)).flatten ++
        Wire.pad L i 0 347 ++ Wire.pad L i 1 347 ++ Wire.pad L i 2 307 := by
      have hbl : ∀ (v : alloc.vec.Vec U8), (ProverRefine2.bytes v.val).length = v.val.length := fun _ => by simp [ProverRefine2.bytes]
      have hp0_b : ProverRefine2.bytes pref0.val = [] := by simp [pref0, alloc.vec.Vec.with_capacity, alloc.vec.Vec.new, ProverRefine2.bytes]
      have hpref3_b : ProverRefine2.bytes pref3.val = Wire.headerBytes := by
        rw [hp3_v, bytes_append, hp2_v, bytes_append, hp1_v, bytes_append, hp0_b, List.nil_append,
            Array.val_to_slice, Array.val_to_slice]
        exact magic_s2_header_eq_wire_headerBytes
      have hfold_b : ProverRefine2.bytes ob3.val ++ ProverRefine2.bytes inact_b.val ++
          ProverRefine2.bytes c0_b.val ++ octets (value folded_root) ++ ProverRefine2.bytes c1_b.val ++
          ProverRefine2.bytes fm_b.val = Wire.folding L i := by
        have h200' : octets (value folded_root) ++ ProverRefine2.bytes c1_b.val = Wire.frame L i 200 38 := h200_frame
        exact folding_bytes_eq_wire L i _ _ _ _ _ _ h133_frame h193_frame h196_frame h200' h204_frame
      have hop_list : (List.ofFn (fun j : Fin 21 =>
          openingBytes O base_coeffs a1 a2 d_coeffs
            (fun k => absG ((alloc.vec.Vec.deref q1).val[k.val]'(by rw [V2.ProverRefine4.vec_deref_val_w, hq1_l]; exact k.isLt)))
            (rowBlk H a.bytes s i 7) (rowBlk H a.bytes s i 8) (rowBlk H a.bytes s i 9)
            (u_q.val[j.val]'(by rw [u_q.property]; exact j.isLt)).val (huq_lt j))).flatten =
          (List.ofFn (Wire.opening L i)).flatten := by
        apply congrArg List.flatten; apply congrArg List.ofFn; funext j
        have hu_eq : (u_q.val[j.val]'(by rw [u_q.property]; exact j.isLt)).val = (Exchange.line (Wire.indices L i j)).val := huq_val j
        have hres := hop_eq j
        simpa only [hu_eq] using hres
      have hpref11_b : ProverRefine2.bytes pref11.val =
          Wire.headerBytes ++ octets (root L i 0) ++ Wire.semantic L i ++ Wire.folding L i ++
          (List.ofFn (Wire.opening L i)).flatten := by
        rw [hp11_b, hp10_v, bytes_append, hp9_v, bytes_append, hp8_v, bytes_append,
            hp7_v, bytes_append, hp6_v, bytes_append, hp5_v, bytes_append, hp4_v, bytes_append,
            V2.ProverRefine4.vec_deref_val_w, V2.ProverRefine4.vec_deref_val_w, V2.ProverRefine4.vec_deref_val_w, V2.ProverRefine4.vec_deref_val_w, V2.ProverRefine4.vec_deref_val_w,
            Array.val_to_slice, Array.val_to_slice, ← octets_value, hpref3_b, hsem_b, hop_list]
        simp only [← List.append_assoc] at hfold_b ⊢
        rw [← hfold_b]
        simp only [List.append_assoc]
      have hpad0 : V2.Coupling.NK.Fifteen.padded mp0 347 = Wire.pad L i 0 347 := by
        unfold V2.Coupling.NK.Fifteen.padded Wire.pad; rw [← hbl mp0, hmp0_wire]
      have hpad1 : V2.Coupling.NK.Fifteen.padded mp1 347 = Wire.pad L i 1 347 := by
        unfold V2.Coupling.NK.Fifteen.padded Wire.pad; rw [← hbl mp1, hmp1_wire]
      have hpad2 : V2.Coupling.NK.Fifteen.padded mp2 307 = Wire.pad L i 2 307 := by
        unfold V2.Coupling.NK.Fifteen.padded Wire.pad; rw [← hbl mp2, hmp2_wire]
      unfold V2.Coupling.NK.Fifteen.frame
      rw [hpref11_b, hpad0, hpad1, hpad2]
    exact ⟨g, hrun_g, hjoint_g,
      fun hr => hcols_g.1 ((guard_rank12NK_iff_arith z).mp hr),
      fun hr => hcols_g.2 (mt (guard_rank12NK_iff_arith z).mpr hr),
      pref11, mp0, mp1, mp2, ranks, hnext_ok, hp11_len, hfit, hframe_eq⟩

/-! ### 2. Concrete End-to-End Stage 1 + Stage 2 + Stage 3 Gate Reduction (`attempt_to_gate_exact_nk`) -/

theorem attempt_to_gate_exact_nk {H_t : Type}
    (inst : aspis_core.digest.Digest32 H_t) (hash : H_t)
    (H : MultiRho3.Hash) (hO : V2.Prover9.Joint inst hash (V2.Coupling.block ∘ H))
    (hless : ArrayLtU64Spec) (hrc : RangeContainsUsizeSpec)
    (hfresh : FreshBTreeSetInsertSpec) (hwrap : ZeroizingSpec)
    (hbox : BoxArray27InitSpec) (hopt : OptionTrySpec)
    (htr : TryReserveExactSpec) (htrunc : VecTruncateSpec)
    (hclr : VecClearSpec) (hsort : SliceSortUnstableU32Spec) (hdedup : VecDedupU32Spec)
    (hrev : U32ReverseBitsExactSpec) (hrev8 : U8ReverseBitsExactSpec)
    (hdrop : CoreMemDropSpec) (hgeom : LegacyGeometry)
    (pub : PairForestTerminalStatement24) (pub_bytes : alloc.vec.Vec U8)
    (a : Online.Input) (s : Digest) (i : Fin 8)
    (hpub : pub.encode_public_bytes = Result.ok (.Ok pub_bytes))
    (hpub_bytes : ProverRefine2.bytes (alloc.vec.Vec.deref pub_bytes).val = List.ofFn a.bytes.bytes)
    (fp : a.bytes.fingerprints = pinnedFingerprints)
    (hvar : match pub.payment with
      | .PrivateTransfer _ => rustVariantOf a.statement = aspis_statement.pool_v1.f5w24_copy.Variant24.PrivateTransfer
      | .Withdrawal _ => rustVariantOf a.statement = aspis_statement.pool_v1.f5w24_copy.Variant24.Withdrawal)
    (happ : a.statement.appendIndex = pub.transition.live_snapshot.next_pair_index.val)
    (hterm : TerminalF5W24SpecNK pub (ArithCommitLogNK.terminalNK a.statement))
    (tr : Trace24) (hwf : Trace24WF tr)
    (ht : normalNK (Wire.Attempted.coeffWitness (logicalRows (cleanRowsNK (rawRows tr)))))
    (hv : ValidPaymentRowsNK a.statement (Wire.Attempted.coeffWitness (logicalRows (cleanRowsNK (rawRows tr))))
      (Helper3NK.rustActOfNK a.statement (Wire.Attempted.coeffWitness (logicalRows (cleanRowsNK (rawRows tr))))))
    (lo hi : SharedLoPoints) (hlo : SharedLoPointsInv 1024 lo) (hhi : SharedLoPointsInv 256 hi)
    (hlive12 :
      let t := Wire.Attempted.coeffWitness (logicalRows (cleanRowsNK (rawRows tr)))
      let req : Online.Request := ⟨a.bytes, realArithNK e₀ a t (Helper3NK.rustActOfNK a.statement t)⟩
      let W := permSeed layoutNK e₀ a.bytes (H (List.ofFn a.bytes.bytes)) H s
      let L := logOfNK e₀ (pin8Oracle H) req W
      live12 e₀ W L i) :
    let t := Wire.Attempted.coeffWitness (logicalRows (cleanRowsNK (rawRows tr)))
    let actOf := Helper3NK.rustActOfNK a.statement t
    let req : Online.Request := ⟨a.bytes, realArithNK e₀ a t actOf⟩
    let W := permSeed layoutNK e₀ a.bytes (H (List.ofFn a.bytes.bytes)) H s
    let L := logOfNK e₀ (pin8Oracle H) req W
    let z := challenges (replies L i)
    let d := V2.ZK5.Honest.Trial.model e₀ V2.ZK5.Honest.Trial.Domain.node
    let pt5 := V2.ZK5.Honest.Trial.pointsOf e₀ V2.ZK5.Honest.Trial.Domain.node (V2.ZK5.Honest.Trial.remaining z)
    let seed := V2.Coupling.block (MultiRho3.attemptSeed H s i)
    let cp := AspisV2ProverPin8.prove_f5w24_attemptGate inst pub tr lo hi hash seed
    ((d z).circle = none → cp = Result.ok (.Err verifier.Error.Rejected)) ∧
    ((d z).circle ≠ none → (d z).scan = none → cp = Result.ok (.Err verifier.Error.Transcript)) ∧
    ((d z).circle ≠ none → (d z).scan ≠ none →
      ∀ q_samp, chooseSet z.1.2 = some q_samp →
      ∃ g : AspisV2ProverPin8.Gate15,
        cp = Result.ok (.Ok g) ∧
        V2.Coupling.NK.Fifteen.joint g =
          Result.ok (decide (V2.ZK5.StrictRank.basis e₀ z ∧ V2Model.NK.Privacy.fourNK (blocksNK pt5))) ∧
        (V2.NKWallet.Mask.GuardSZ.rank12NK e₀ V2.ZK5.Honest.Trial.Domain.node z →
          ∃ v, V2.Coupling.NK.Fifteen.columns g = Result.ok (.Ok v)) ∧
        (¬ V2.NKWallet.Mask.GuardSZ.rank12NK e₀ V2.ZK5.Honest.Trial.Domain.node z →
          V2.Coupling.NK.Fifteen.columns g = Result.ok (.Err verifier.Error.Rejected)) ∧
        ∃ (b x y z_mp : alloc.vec.Vec U8) (r : Array Usize 4#usize),
          g.next () = Result.ok (.Ok (b, x, y, z_mp, r)) ∧
          b.val.length = 32440 ∧
          V2.Coupling.NK.Fifteen.fit x y z_mp ∧
          V2.Coupling.NK.Fifteen.frame b x y z_mp =
            Wire.headerBytes ++ octets (root L i 0) ++ Wire.semantic L i ++ Wire.folding L i ++
            (List.ofFn (Wire.opening L i)).flatten ++
            Wire.pad L i 0 347 ++ Wire.pad L i 1 347 ++ Wire.pad L i 2 307) := by
  intro t actOf req W L z d pt5 seed cp
  have hW_exp : W.expansion i = layoutNK (fun k => expansionWord H a.bytes (H (List.ofFn a.bytes.bytes)) s (i, k)) := by
    unfold W permSeed; rfl
  have hs2 := attempt_to_opening_exact_nk inst hash H hO
    hless hrc hfresh hwrap hbox hopt htr htrunc hclr hrev hrev8 hdrop hgeom
    pub pub_bytes a s i hpub hpub_bytes fp hvar happ hterm tr hwf hv lo hi hlo hlive12
  have hcirc_iff : (d z).circle = (Trial.model e₀ Trial.Domain.node z).circle := by
    dsimp only [d]; rw [zk5_node_eq]; rfl
  refine ⟨fun hnone => (hs2.1 (hcirc_iff ▸ hnone)).1, ?_, ?_⟩
  · intro hcirc hscan
    have hcirc3 : (Trial.model e₀ Trial.Domain.node z).circle ≠ none := hcirc_iff ▸ hcirc
    have hcirc' : circles e₀ (challenges (replies L i)).1.1 ≠ none := hcirc3
    obtain ⟨u, o, hcp, _, hs1, hs2_s, hs3, hc1_c, hc2_c, hbc, hdc, ha1c, ha2c, hbm, hj0, hj1, hj2,
      hseml, hsemb, hst, hαc, hαp, hon0, hon1, hon2⟩ := hs2.2 hcirc3
    have hpg := prove_openingGate_exact_nk inst hash H hO
      htr htrunc hclr hrc hdrop hsort hdedup hrev hrev8
      pub a s i t ht actOf hv W rfl L rfl hlive12 hcirc' lo hi hlo hhi
      u.c1 o.c2 u.coeffs u.dc o.a1 o.a2
      (by rw [← hs1]; exact hc1_c) (by rw [← hs2_s]; exact hc2_c)
      hbc hdc ha1c ha2c (by rw [hW_exp]; exact hbm) (by rw [hW_exp]; exact hj0)
      (by rw [hW_exp]; exact hj1) (by rw [hW_exp]; exact hj2)
      o.sem hseml hsemb o.alpha hαc hαp o.z0 o.z1 o.z2 hon0 hon1 hon2
    have hrun_eq : cp = AspisV2ProverPin8.prove_openingGate inst pub hash true lo hi
        (rowBlk H a.bytes s i 7) (rowBlk H a.bytes s i 8) (rowBlk H a.bytes s i 9)
        u.c1 u.coeffs u.dc o.c2 o.a1 o.a2 o.sem (V2.Coupling.block (replies L i 131)) o.alpha o.z0 o.z1 o.z2 := by
      rw [show cp = _ from hcp, hs1, hs2_s, hs3, hst]
    rw [hrun_eq]
    exact hpg.1 hscan
  · intro hcirc _ q_samp hq_samp
    have hcirc3 : (Trial.model e₀ Trial.Domain.node z).circle ≠ none := hcirc_iff ▸ hcirc
    have hcirc' : circles e₀ (challenges (replies L i)).1.1 ≠ none := hcirc3
    obtain ⟨u, o, hcp, _, hs1, hs2_s, hs3, hc1_c, hc2_c, hbc, hdc, ha1c, ha2c, hbm, hj0, hj1, hj2,
      hseml, hsemb, hst, hαc, hαp, hon0, hon1, hon2⟩ := hs2.2 hcirc3
    have hpg := prove_openingGate_exact_nk inst hash H hO
      htr htrunc hclr hrc hdrop hsort hdedup hrev hrev8
      pub a s i t ht actOf hv W rfl L rfl hlive12 hcirc' lo hi hlo hhi
      u.c1 o.c2 u.coeffs u.dc o.a1 o.a2
      (by rw [← hs1]; exact hc1_c) (by rw [← hs2_s]; exact hc2_c)
      hbc hdc ha1c ha2c (by rw [hW_exp]; exact hbm) (by rw [hW_exp]; exact hj0)
      (by rw [hW_exp]; exact hj1) (by rw [hW_exp]; exact hj2)
      o.sem hseml hsemb o.alpha hαc hαp o.z0 o.z1 o.z2 hon0 hon1 hon2
    have hrun_eq : cp = AspisV2ProverPin8.prove_openingGate inst pub hash true lo hi
        (rowBlk H a.bytes s i 7) (rowBlk H a.bytes s i 8) (rowBlk H a.bytes s i 9)
        u.c1 u.coeffs u.dc o.c2 o.a1 o.a2 o.sem (V2.Coupling.block (replies L i 131)) o.alpha o.z0 o.z1 o.z2 := by
      rw [show cp = _ from hcp, hs1, hs2_s, hs3, hst]
    rw [hrun_eq]
    exact hpg.2 q_samp hq_samp

#print axioms prove_openingGate_exact_nk
#print axioms attempt_to_gate_exact_nk
end V2.NKWallet.Join.ArithOpeningNK
