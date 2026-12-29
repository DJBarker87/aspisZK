import nkwallet.arith.HidingRankProverNK
import nkwallet.arith.RankGuardsProverNK
import Decision15

/-!
# V2-PIN-8 Rank-Guard Equivalences (`ArithGatesNK`)

Ports `docs/v2-128/arith/ArithGates.lean` to `AspisV2ProverPin8` (`4c82b27d`) and
the `809`-inactive-row NKSPLIT masking partition (`V2Model.NK.Rank.{inactiveBoolNK,
blocksNK}`, `V2.NKWallet.Arith.{freeMapNK, fourNK, freeColTraceRankNK,
fullBalancedTraceRankNK}`).

Proves:
- `rank12NK_iff_freeColTraceRankNK`: exact equivalence between `rank12NK` and the
  27-column balanced trace-rank check of `AspisV2ProverPin8.f5w24_rank.trace_guard_w24`.
- `permutePoints_ranks_nk`: query-order invariance of `fullBalancedTraceRankNK` and
  `freeColTraceRankNK` across every permutation `σ : Equiv.Perm (Fin 21)`.
- `trace_guard_iff_rank12_nk`: exact `Ok`/`Err Rejected` verdict of
  `AspisV2ProverPin8.f5w24_rank.trace_guard_w24` against `rank12NK`.
- `hiding_rank_iff_joint_nk`: exact `Bool` verdict of
  `AspisV2ProverPin8.f5w24_rank.hiding_rank_f5` against `StrictRank.basis ∧ fourNK`.
-/

noncomputable section
namespace V2.NKWallet.Arith

open Aeneas Aeneas.Std V2.Sound V2.Sound.RO V2.Sound.RO.Exchange
open V2.ProverRefine2 V2.ProverRefine4 V2.ZK3 V2.ZK3.Concrete V2.ZK3.Honest
open V2.ZK3.StrictRank V2.Coupling.Fifteen V2Model.NK.Rank
open scoped Classical V2.Sound.Concrete

set_option autoImplicit false
set_option maxRecDepth 4096
set_option maxHeartbeats 1200000

attribute [local irreducible] Concrete.column Concrete.blocks Concrete.full Concrete.freeMap
  StrictRank.four V2.NKWallet.Arith.freeMapNK V2.NKWallet.Arith.fourNK

/-- Balanced trace-observation vector at coefficient-order row `r` under `inactiveBoolNK`. -/
def adjustNK (p : Points) (r : ℕ) : Fin 119 → M :=
  fun obs =>
    baseEntry p obs.val r - if inactiveBoolNK r then baseEntry p obs.val 1023 else 0

/-- Full balanced span over all 1,023 non-last rows under `inactiveBoolNK`. -/
def spanNK (p : Points) : Submodule M (Fin 119 → M) :=
  Submodule.span M { v | ∃ r < 1023, v = adjustNK p (Concrete.row r) }

/-- Per-column balanced span over all free rows of column `c` under `inactiveBoolNK`. -/
def allowedNK (p : Points) (c : Fin 27) : Submodule M (Fin 119 → M) :=
  Submodule.span M { v | ∃ r < 1023,
    27 - Concrete.width (r / 16) (r % 16) ≤ c.val ∧ v = adjustNK p (Concrete.row r) }

/-- All 27 columns match the full balanced trace span under `inactiveBoolNK`. -/
def passesNK (p : Points) : Prop :=
  ∀ c : Fin 27, Module.finrank M (allowedNK p c) = Module.finrank M (spanNK p)

/-- NK analogue of `StrictRank.rank12`: either full trace-rank equality under `freeMapNK`
or balanced 27-column span equality `passesNK`. -/
def rank12NK (e : Fin orderF ≃ F) (node : Line₁ → M) (z : Trial.Pool) : Prop :=
  let p := Trial.pointsOf e node (Trial.remaining z)
  Module.finrank M (LinearMap.range ((Concrete.full p).comp freeMapNK)) =
      Module.finrank M (LinearMap.range (Concrete.full p)) ∨
    passesNK p

theorem fullBalancedTraceRankNK_eq_spanNK (p : Points) :
    fullBalancedTraceRankNK p = Module.finrank M (spanNK p) := by
  unfold fullBalancedTraceRankNK spanNK adjustNK
  rfl

theorem freeColTraceRankNK_eq_allowedNK (p : Points) (c : Fin 27) :
    freeColTraceRankNK p c = Module.finrank M (allowedNK p c) := by
  unfold freeColTraceRankNK allowedNK adjustNK
  rfl

/-- Exact equivalence between `rank12NK` and the 27-column guard condition of
`RankGuardsProverNK.trace_guard_w24_nk_refines`. -/
theorem rank12NK_iff_freeColTraceRankNK (e : Fin orderF ≃ F) (z : Trial.Pool) :
    let p := Trial.pointsOf e Trial.Domain.node (Trial.remaining z)
    rank12NK e Trial.Domain.node z ↔
      ∀ col : Fin 27, freeColTraceRankNK p col = fullBalancedTraceRankNK p := by
  intro p
  unfold rank12NK; dsimp only
  have hiff : passesNK p ↔ ∀ col : Fin 27, freeColTraceRankNK p col = fullBalancedTraceRankNK p := by
    unfold passesNK
    refine forall_congr' fun col => ?_
    rw [freeColTraceRankNK_eq_allowedNK, fullBalancedTraceRankNK_eq_spanNK]
  rw [hiff]
  constructor
  · rintro (h | h)
    · exact ((trace_guard_iff_strict_trace_nk p).mp h).1
    · exact h
  · exact Or.inr

/-- Permuting the 21 query points induces a linear automorphism of `Fin 119 → M`
that preserves `adjustNK`, `freeColTraceRankNK`, and `fullBalancedTraceRankNK`. -/
def permutePointsNK (p : Points) (σ : Equiv.Perm (Fin 21)) : Points :=
  { p with node := fun i => p.node (σ i) }

private def changeRowsNK (σ : Equiv.Perm (Fin 21)) (i : Fin 119) : Fin 119 :=
  if i.val < 35 then i else
    ⟨35 + 4 * (σ ⟨(i.val - 35) / 4, by omega⟩).val + (i.val - 35) % 4, by omega⟩

private theorem cancelRowsNK (σ : Equiv.Perm (Fin 21)) (i : Fin 119) :
    changeRowsNK σ.symm (changeRowsNK σ i) = i := by
  by_cases small : i.val < 35
  · simp only [changeRowsNK, small, ite_true]
  let k : Fin 21 := ⟨(i.val - 35) / 4, by omega⟩
  let j := changeRowsNK σ i
  have val : j.val = 35 + 4 * (σ k).val + (i.val - 35) % 4 := by
    simp only [j, changeRowsNK, small, ite_false, k]
  have eq : (⟨(j.val - 35) / 4, by omega⟩ : Fin 21) = σ k := Fin.ext (by dsimp; omega)
  change changeRowsNK σ.symm j = _
  rw [changeRowsNK, ite_eq_right (show ¬ j.val < 35 by omega)]
  apply Fin.ext
  dsimp only
  rw [eq, Equiv.symm_apply_apply]
  change 35 + 4 * ((i.val - 35) / 4) + (j.val - 35) % 4 = i.val
  omega

private def reorderObsNK (σ : Equiv.Perm (Fin 21)) : (Fin 119 → M) ≃ₗ[M] (Fin 119 → M) where
  toFun x := x ∘ changeRowsNK σ
  invFun x := x ∘ changeRowsNK σ.symm
  left_inv x := by funext j; exact congrArg x (cancelRowsNK σ.symm j)
  right_inv x := by funext j; exact congrArg x (cancelRowsNK σ j)
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

private theorem reorderObsNK_raw (p : Points) (σ : Equiv.Perm (Fin 21)) (r : ℕ) :
    reorderObsNK σ (fun obs : Fin 119 => baseEntry p obs.val r) =
      fun obs : Fin 119 => baseEntry (permutePointsNK p σ) obs.val r := by
  funext i
  change baseEntry p (changeRowsNK σ i).val r = baseEntry (permutePointsNK p σ) i.val r
  by_cases small : i.val < 35
  · rw [changeRowsNK, ite_eq_left small, baseEntry, ite_eq_left small, baseEntry, ite_eq_left small]
    rfl
  let k : Fin 21 := ⟨(i.val - 35) / 4, by omega⟩
  let j := changeRowsNK σ i
  have val : j.val = 35 + 4 * (σ k).val + (i.val - 35) % 4 := by
    simp only [j, changeRowsNK, small, ite_false, k]
  have k1 : (⟨((i.val - 35) / 4) % 21, by omega⟩ : Fin 21) = k := Fin.ext (by simp only [k]; omega)
  have k2 : (⟨((j.val - 35) / 4) % 21, by omega⟩ : Fin 21) = σ k := Fin.ext (by dsimp; omega)
  change baseEntry p j.val r = baseEntry (permutePointsNK p σ) i.val r
  rw [baseEntry, ite_eq_right (show ¬ j.val < 35 by omega), baseEntry, ite_eq_right small]
  rw [Concrete.leaf, Concrete.leaf, k1, k2, show (j.val - 35) % 4 = (i.val - 35) % 4 by omega]
  rfl

private theorem reorderObsNK_adjust (p : Points) (σ : Equiv.Perm (Fin 21)) (j : ℕ) :
    reorderObsNK σ (adjustNK p j) = adjustNK (permutePointsNK p σ) j := by
  unfold adjustNK
  by_cases hin : inactiveBoolNK j = true
  · have h1 : (fun obs : Fin 119 => baseEntry p obs.val j - if inactiveBoolNK j = true then baseEntry p obs.val 1023 else 0) =
        (fun obs : Fin 119 => baseEntry p obs.val j) - (fun obs : Fin 119 => baseEntry p obs.val 1023) := by
      funext obs; simp [hin]
    have h2 : (fun obs : Fin 119 => baseEntry (permutePointsNK p σ) obs.val j - if inactiveBoolNK j = true then baseEntry (permutePointsNK p σ) obs.val 1023 else 0) =
        (fun obs : Fin 119 => baseEntry (permutePointsNK p σ) obs.val j) - (fun obs : Fin 119 => baseEntry (permutePointsNK p σ) obs.val 1023) := by
      funext obs; simp [hin]
    rw [h1, h2, map_sub, reorderObsNK_raw, reorderObsNK_raw]
  · have h1 : (fun obs : Fin 119 => baseEntry p obs.val j - if inactiveBoolNK j = true then baseEntry p obs.val 1023 else 0) =
        (fun obs : Fin 119 => baseEntry p obs.val j) := by
      funext obs; simp [hin]
    have h2 : (fun obs : Fin 119 => baseEntry (permutePointsNK p σ) obs.val j - if inactiveBoolNK j = true then baseEntry (permutePointsNK p σ) obs.val 1023 else 0) =
        (fun obs : Fin 119 => baseEntry (permutePointsNK p σ) obs.val j) := by
      funext obs; simp [hin]
    rw [h1, h2, reorderObsNK_raw]

theorem permutePoints_ranks_nk (p : Points) (σ : Equiv.Perm (Fin 21)) :
    fullBalancedTraceRankNK (permutePointsNK p σ) = fullBalancedTraceRankNK p ∧
    ∀ col : Fin 27, freeColTraceRankNK (permutePointsNK p σ) col = freeColTraceRankNK p col := by
  rw [fullBalancedTraceRankNK_eq_spanNK, fullBalancedTraceRankNK_eq_spanNK]
  have hspan : spanNK (permutePointsNK p σ) = (spanNK p).map (reorderObsNK σ).toLinearMap := by
    unfold spanNK
    rw [Submodule.map_span]
    congr 1; ext v; simp only [Set.mem_image, Set.mem_ofPred_eq]
    constructor
    · rintro ⟨r, hr, rfl⟩; exact ⟨adjustNK p (Concrete.row r), ⟨r, hr, rfl⟩, reorderObsNK_adjust p σ _⟩
    · rintro ⟨_, ⟨r, hr, rfl⟩, rfl⟩; exact ⟨r, hr, reorderObsNK_adjust p σ _⟩
  constructor
  · rw [hspan]; exact LinearEquiv.finrank_eq ((reorderObsNK σ).submoduleMap _).symm
  · intro col
    rw [freeColTraceRankNK_eq_allowedNK, freeColTraceRankNK_eq_allowedNK]
    have hall : allowedNK (permutePointsNK p σ) col =
        (allowedNK p col).map (reorderObsNK σ).toLinearMap := by
      unfold allowedNK
      rw [Submodule.map_span]
      congr 1; ext v; simp only [Set.mem_image, Set.mem_ofPred_eq]
      constructor
      · rintro ⟨r, hr, hc, rfl⟩
        exact ⟨adjustNK p (Concrete.row r), ⟨r, hr, hc, rfl⟩, reorderObsNK_adjust p σ _⟩
      · rintro ⟨_, ⟨r, hr, hc, rfl⟩, rfl⟩
        exact ⟨r, hr, hc, reorderObsNK_adjust p σ _⟩
    rw [hall]; exact LinearEquiv.finrank_eq ((reorderObsNK σ).submoduleMap _).symm

/-- Exact verdict of `AspisV2ProverPin8.f5w24_rank.trace_guard_w24` against `rank12NK`
for any query permutation `σ : Equiv.Perm (Fin 21)` (covering scan order vs sorted order). -/
theorem trace_guard_iff_rank12_nk (hrev : U32ReverseBitsExactSpec)
    (e : Fin orderF ≃ F) (z : Trial.Pool)
    (σ : Equiv.Perm (Fin 21))
    (zs : Fin 3 → F × F)
    (hzs : ∀ k : Fin 3, let p := Trial.pointsOf e Trial.Domain.node (Trial.remaining z)
      zs k = ((1 - p.t k ^ 2) / (1 + p.t k ^ 2), 2 * p.t k / (1 + p.t k ^ 2)))
    (w : AspisV2Prover.f5w24_weights.PointWeightsF5W24)
    (hw : PointWeightsInv (Trial.pointsOf e Trial.Domain.node (Trial.remaining z)).x zs w)
    (queries : Slice U32) (hqlen : queries.val.length = 21)
    (hqlt : ∀ qi : Fin 21, (queries.val[qi.val]'(by omega)).val < 2097152)
    (hqnode : ∀ qi : Fin 21,
      2 * (Trial.Domain.factored (queries.val[qi.val]'(by omega)).val).1 ^ 2 - 1 =
        (Trial.pointsOf e Trial.Domain.node (Trial.remaining z)).node (σ qi)) :
    (rank12NK e Trial.Domain.node z →
      ∃ v, AspisV2ProverPin8.f5w24_rank.trace_guard_w24 w queries 3#usize = Result.ok (.Ok v)) ∧
    (¬ rank12NK e Trial.Domain.node z →
      AspisV2ProverPin8.f5w24_rank.trace_guard_w24 w queries 3#usize =
        Result.ok (.Err AspisV2Prover.verifier.Error.Rejected)) := by
  let p := Trial.pointsOf e Trial.Domain.node (Trial.remaining z)
  let p' := permutePointsNK p σ
  have hpr := permutePoints_ranks_nk p σ
  have htg := trace_guard_w24_nk_refines hrev p' zs hzs w hw queries hqlen hqlt hqnode
  have hr12 := rank12NK_iff_freeColTraceRankNK e z
  constructor
  · intro hok
    have hcols : ∀ col : Fin 27, freeColTraceRankNK p' col = fullBalancedTraceRankNK p' := by
      intro col; rw [hpr.2 col, hpr.1]; exact hr12.mp hok col
    rcases htg with ⟨_, cr, full, hrun, _, _⟩ | ⟨⟨col, hlt⟩, _⟩
    · exact ⟨(cr, full), hrun⟩
    · exact absurd (hcols col) (Nat.ne_of_lt hlt)
  · intro hbad
    have hnot : ¬ (∀ col : Fin 27, freeColTraceRankNK p' col = fullBalancedTraceRankNK p') := by
      intro hall
      apply hbad
      exact hr12.mpr fun col => by rw [← hpr.2 col, ← hpr.1]; exact hall col
    rcases htg with ⟨hall, _⟩ | ⟨_, hrej⟩
    · exact absurd hall hnot
    · exact hrej

/-- Exact verdict of `AspisV2ProverPin8.f5w24_rank.hiding_rank_f5` against
`StrictRank.basis e z ∧ fourNK (blocksNK (toPoints5 p))`. -/
theorem hiding_rank_iff_joint_nk (e : Fin orderF ≃ F) (z : Trial.Pool)
    (r : Array Usize 4#usize)
    (hr0 : (r.val[0]'(by rw [r.property]; decide)).val =
      Module.finrank F (spareDNK (blocksNK (toPoints5 (Trial.pointsOf e Trial.Domain.node (Trial.remaining z))))))
    (hr1 : (r.val[1]'(by rw [r.property]; decide)).val =
      Module.finrank F (allDNK (blocksNK (toPoints5 (Trial.pointsOf e Trial.Domain.node (Trial.remaining z))))))
    (hr2 : (r.val[2]'(by rw [r.property]; decide)).val =
      Module.finrank F (LinearMap.range (blocksNK (toPoints5 (Trial.pointsOf e Trial.Domain.node (Trial.remaining z)))).random))
    (hr3 : (r.val[3]'(by rw [r.property]; decide)).val =
      Module.finrank F (LinearMap.range (blocksNK (toPoints5 (Trial.pointsOf e Trial.Domain.node (Trial.remaining z)))).whole))
    (a b : AspisV2Prover.aspis_core.field.decic.Decic) (ha : CanonG a) (hb : CanonG b)
    (ha_lo : absF a.lo = V2.ZK3.Honest.value e 15 z.2)
    (ha_hi : absF a.hi = V2.ZK3.Honest.value e 16 z.2)
    (hb_lo : absF b.lo = V2.ZK3.Honest.value e 17 z.2)
    (hb_hi : absF b.hi = V2.ZK3.Honest.value e 18 z.2) :
    AspisV2ProverPin8.f5w24_rank.hiding_rank_f5 r a b =
      Result.ok (decide (StrictRank.basis e z ∧
        fourNK (blocksNK (toPoints5 (Trial.pointsOf e Trial.Domain.node (Trial.remaining z)))))) := by
  let p := Trial.pointsOf e Trial.Domain.node (Trial.remaining z)
  have hr := hiding_rank_f5_nk_refines p r hr0 hr1 hr2 hr3 a b ha hb
  rw [ha_lo, ha_hi, hb_lo, hb_hi] at hr
  rw [hr]
  congr 1
  exact decide_eq_decide.mpr (and_congr (StrictRank.determinantTest e z).symm Iff.rfl)

#print axioms rank12NK_iff_freeColTraceRankNK
#print axioms permutePoints_ranks_nk
#print axioms trace_guard_iff_rank12_nk
#print axioms hiding_rank_iff_joint_nk

end V2.NKWallet.Arith
