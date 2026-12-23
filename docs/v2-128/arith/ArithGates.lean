import Decision15
import HidingRankRefine
import RankGuardsRefine
noncomputable section
namespace V2.Coupling.Fifteen.Arith
open Aeneas Aeneas.Std AspisV2Prover V2.Sound V2.Sound.RO V2.Sound.RO.Exchange
open V2.ProverRefine2 V2.ProverRefine4 V2.ZK3 V2.ZK3.Concrete V2.ZK3.Honest
open V2.ZK3.StrictRank V2.Coupling.Fifteen
open scoped Classical V2.Sound.Concrete
set_option autoImplicit false
set_option maxRecDepth 4096
set_option maxHeartbeats 1200000
attribute [local irreducible] Concrete.column Concrete.blocks Concrete.full Concrete.freeMap StrictRank.four

private theorem adjust_eq_sub (p : Points) (r : ℕ) :
    Columns.adjust p r = fun obs : Fin 119 =>
      baseEntry p obs.val r - if inactive r then baseEntry p obs.val 1023 else 0 := by
  funext obs
  unfold Columns.adjust Columns.raw
  split <;> rfl

theorem fullBalancedTraceRank_eq_span (p : Points) :
    fullBalancedTraceRank p = Module.finrank M (Columns.span p) := by
  unfold fullBalancedTraceRank Columns.span
  apply congrArg (fun s : Set Columns.Obs => Module.finrank M (Submodule.span M s))
  ext v; simp only [Set.mem_ofPred_eq]
  exact exists_congr fun r => by rw [adjust_eq_sub]

theorem freeColTraceRank_eq_allowed (p : Points) (c : Fin 27) :
    freeColTraceRank p c = Module.finrank M (Columns.allowed p c) := by
  unfold freeColTraceRank Columns.allowed
  apply congrArg (fun s : Set Columns.Obs => Module.finrank M (Submodule.span M s))
  ext v; simp only [Set.mem_ofPred_eq]
  exact exists_congr fun r => by rw [adjust_eq_sub]

/-- Exact equivalence between `StrictRank.rank12` (in `Decision15` / `Guard12`) and
the 27-column guard condition of `RankGuardsRefine.trace_guard_w24_refines`. -/
theorem rank12_iff_freeColTraceRank (e : Fin orderF ≃ F) (z : Trial.Pool) :
    let p := Trial.pointsOf e Trial.Domain.node (Trial.remaining z)
    StrictRank.rank12 e Trial.Domain.node z ↔
      ∀ col : Fin 27, freeColTraceRank p col = fullBalancedTraceRank p := by
  intro p
  unfold StrictRank.rank12
  have h1 : (Trial.model e Trial.Domain.node z).pub.trace =
      (V2.ZK3.Concrete.full p).comp V2.ZK3.Concrete.freeMap := rfl
  have h2 : (Trial.model e Trial.Domain.node z).full = V2.ZK3.Concrete.full p := rfl
  rw [h1, h2]
  have hiff : Columns.passes p ↔ ∀ col : Fin 27, freeColTraceRank p col = fullBalancedTraceRank p := by
    unfold Columns.passes
    refine forall_congr' fun col => ?_
    rw [freeColTraceRank_eq_allowed, fullBalancedTraceRank_eq_span]
  rw [hiff]
  constructor
  · rintro (h | h)
    · exact ((trace_guard_iff_strict_trace p).mp h).1
    · exact h
  · exact Or.inr

/-- Permuting the 21 query points induces a linear automorphism of `Fin 119 → M`
that preserves `Columns.raw`, `Columns.adjust`, `freeColTraceRank`, and
`fullBalancedTraceRank`. -/
def permutePoints (p : Points) (σ : Equiv.Perm (Fin 21)) : Points :=
  { p with node := fun i => p.node (σ i) }

private def changeRows (σ : Equiv.Perm (Fin 21)) (i : Fin 119) : Fin 119 :=
  if i.val < 35 then i else
    ⟨35 + 4 * (σ ⟨(i.val - 35) / 4, by omega⟩).val + (i.val - 35) % 4, by omega⟩

private theorem cancelRows (σ : Equiv.Perm (Fin 21)) (i : Fin 119) :
    changeRows σ.symm (changeRows σ i) = i := by
  by_cases small : i.val < 35
  · simp only [changeRows, small, ite_true]
  let k : Fin 21 := ⟨(i.val - 35) / 4, by omega⟩
  let j := changeRows σ i
  have val : j.val = 35 + 4 * (σ k).val + (i.val - 35) % 4 := by
    simp only [j, changeRows, small, ite_false, k]
  have eq : (⟨(j.val - 35) / 4, by omega⟩ : Fin 21) = σ k := Fin.ext (by dsimp; omega)
  change changeRows σ.symm j = _
  rw [changeRows, ite_eq_right (show ¬ j.val < 35 by omega)]
  apply Fin.ext
  dsimp only
  rw [eq, Equiv.symm_apply_apply]
  change 35 + 4 * ((i.val - 35) / 4) + (j.val - 35) % 4 = i.val
  omega

private def reorderObs (σ : Equiv.Perm (Fin 21)) : (Fin 119 → M) ≃ₗ[M] (Fin 119 → M) where
  toFun x := x ∘ changeRows σ
  invFun x := x ∘ changeRows σ.symm
  left_inv x := by funext j; exact congrArg x (cancelRows σ.symm j)
  right_inv x := by funext j; exact congrArg x (cancelRows σ j)
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

private theorem reorderObs_raw (p : Points) (σ : Equiv.Perm (Fin 21)) (r : ℕ) :
    reorderObs σ (Columns.raw p r) = Columns.raw (permutePoints p σ) r := by
  funext i
  change baseEntry p (changeRows σ i).val r = baseEntry (permutePoints p σ) i.val r
  by_cases small : i.val < 35
  · rw [changeRows, ite_eq_left small, baseEntry, ite_eq_left small, baseEntry, ite_eq_left small]
    rfl
  let k : Fin 21 := ⟨(i.val - 35) / 4, by omega⟩
  let j := changeRows σ i
  have val : j.val = 35 + 4 * (σ k).val + (i.val - 35) % 4 := by
    simp only [j, changeRows, small, ite_false, k]
  have k1 : (⟨((i.val - 35) / 4) % 21, by omega⟩ : Fin 21) = k := Fin.ext (by simp only [k]; omega)
  have k2 : (⟨((j.val - 35) / 4) % 21, by omega⟩ : Fin 21) = σ k := Fin.ext (by dsimp; omega)
  change baseEntry p j.val r = baseEntry (permutePoints p σ) i.val r
  rw [baseEntry, ite_eq_right (show ¬ j.val < 35 by omega), baseEntry, ite_eq_right small]
  rw [Concrete.leaf, Concrete.leaf, k1, k2, show (j.val - 35) % 4 = (i.val - 35) % 4 by omega]
  rfl

private theorem reorderObs_adjust (p : Points) (σ : Equiv.Perm (Fin 21)) (j : ℕ) :
    reorderObs σ (Columns.adjust p j) = Columns.adjust (permutePoints p σ) j := by
  unfold Columns.adjust
  rw [map_sub, reorderObs_raw]
  split <;> simp [reorderObs_raw]

theorem permutePoints_ranks (p : Points) (σ : Equiv.Perm (Fin 21)) :
    fullBalancedTraceRank (permutePoints p σ) = fullBalancedTraceRank p ∧
    ∀ col : Fin 27, freeColTraceRank (permutePoints p σ) col = freeColTraceRank p col := by
  rw [fullBalancedTraceRank_eq_span, fullBalancedTraceRank_eq_span]
  have hspan : Columns.span (permutePoints p σ) = (Columns.span p).map (reorderObs σ).toLinearMap := by
    unfold Columns.span
    rw [Submodule.map_span]
    congr 1; ext v; simp only [Set.mem_image, Set.mem_ofPred_eq]
    constructor
    · rintro ⟨r, hr, rfl⟩; exact ⟨Columns.adjust p (Concrete.row r), ⟨r, hr, rfl⟩, reorderObs_adjust p σ _⟩
    · rintro ⟨_, ⟨r, hr, rfl⟩, rfl⟩; exact ⟨r, hr, reorderObs_adjust p σ _⟩
  constructor
  · rw [hspan]; exact LinearEquiv.finrank_eq ((reorderObs σ).submoduleMap _).symm
  · intro col
    rw [freeColTraceRank_eq_allowed, freeColTraceRank_eq_allowed]
    have hall : Columns.allowed (permutePoints p σ) col =
        (Columns.allowed p col).map (reorderObs σ).toLinearMap := by
      unfold Columns.allowed
      rw [Submodule.map_span]
      congr 1; ext v; simp only [Set.mem_image, Set.mem_ofPred_eq]
      constructor
      · rintro ⟨r, hr, hc, rfl⟩
        exact ⟨Columns.adjust p (Concrete.row r), ⟨r, hr, hc, rfl⟩, reorderObs_adjust p σ _⟩
      · rintro ⟨_, ⟨r, hr, hc, rfl⟩, rfl⟩
        exact ⟨r, hr, hc, reorderObs_adjust p σ _⟩
    rw [hall]; exact LinearEquiv.finrank_eq ((reorderObs σ).submoduleMap _).symm

/-- Exact verdict of `f5w24_rank.trace_guard_w24` against `StrictRank.rank12`
for any query permutation `σ : Equiv.Perm (Fin 21)` (covering scan order vs sorted order). -/
theorem trace_guard_iff_rank12 (hrev : U32ReverseBitsExactSpec)
    (e : Fin orderF ≃ F) (z : Trial.Pool)
    (σ : Equiv.Perm (Fin 21))
    (zs : Fin 3 → F × F)
    (hzs : ∀ k : Fin 3, let p := Trial.pointsOf e Trial.Domain.node (Trial.remaining z)
      zs k = ((1 - p.t k ^ 2) / (1 + p.t k ^ 2), 2 * p.t k / (1 + p.t k ^ 2)))
    (w : f5w24_weights.PointWeightsF5W24)
    (hw : PointWeightsInv (Trial.pointsOf e Trial.Domain.node (Trial.remaining z)).x zs w)
    (queries : Slice U32) (hqlen : queries.val.length = 21)
    (hqlt : ∀ qi : Fin 21, (queries.val[qi.val]'(by omega)).val < 2097152)
    (hqnode : ∀ qi : Fin 21,
      2 * (Trial.Domain.factored (queries.val[qi.val]'(by omega)).val).1 ^ 2 - 1 =
        (Trial.pointsOf e Trial.Domain.node (Trial.remaining z)).node (σ qi)) :
    (StrictRank.rank12 e Trial.Domain.node z →
      ∃ v, f5w24_rank.trace_guard_w24 w queries 3#usize = Result.ok (.Ok v)) ∧
    (¬ StrictRank.rank12 e Trial.Domain.node z →
      f5w24_rank.trace_guard_w24 w queries 3#usize = Result.ok (.Err verifier.Error.Rejected)) := by
  let p := Trial.pointsOf e Trial.Domain.node (Trial.remaining z)
  let p' := permutePoints p σ
  have hpr := permutePoints_ranks p σ
  have htg := trace_guard_w24_refines hrev p' zs hzs w hw queries hqlen hqlt hqnode
  have hr12 := rank12_iff_freeColTraceRank e z
  constructor
  · intro hok
    have hcols : ∀ col : Fin 27, freeColTraceRank p' col = fullBalancedTraceRank p' := by
      intro col; rw [hpr.2 col, hpr.1]; exact hr12.mp hok col
    rcases htg with ⟨_, cr, full, hrun, _, _⟩ | ⟨⟨col, hlt⟩, _⟩
    · exact ⟨(cr, full), hrun⟩
    · exact absurd (hcols col) (Nat.ne_of_lt hlt)
  · intro hbad
    have hnot : ¬ (∀ col : Fin 27, freeColTraceRank p' col = fullBalancedTraceRank p') := by
      intro hall
      apply hbad
      exact hr12.mpr fun col => by rw [← hpr.2 col, ← hpr.1]; exact hall col
    rcases htg with ⟨hall, _⟩ | ⟨_, hrej⟩
    · exact absurd hall hnot
    · exact hrej

/-- Exact verdict of `f5w24_rank.hiding_rank_f5` against
`StrictRank.basis e z ∧ StrictRank.four (Trial.model e Trial.Domain.node z).joint`. -/
theorem hiding_rank_iff_joint (e : Fin orderF ≃ F) (z : Trial.Pool)
    (r : Array Usize 4#usize)
    (hr0 : (r.val[0]'(by rw [r.property]; decide)).val =
      Module.finrank F (StrictRank.spareD (blocks (Trial.pointsOf e Trial.Domain.node (Trial.remaining z)))))
    (hr1 : (r.val[1]'(by rw [r.property]; decide)).val =
      Module.finrank F (StrictRank.allD (blocks (Trial.pointsOf e Trial.Domain.node (Trial.remaining z)))))
    (hr2 : (r.val[2]'(by rw [r.property]; decide)).val =
      Module.finrank F (LinearMap.range (blocks (Trial.pointsOf e Trial.Domain.node (Trial.remaining z))).random))
    (hr3 : (r.val[3]'(by rw [r.property]; decide)).val =
      Module.finrank F (LinearMap.range (blocks (Trial.pointsOf e Trial.Domain.node (Trial.remaining z))).whole))
    (a b : aspis_core.field.decic.Decic) (ha : CanonG a) (hb : CanonG b)
    (ha_lo : absF a.lo = V2.ZK3.Honest.value e 15 z.2)
    (ha_hi : absF a.hi = V2.ZK3.Honest.value e 16 z.2)
    (hb_lo : absF b.lo = V2.ZK3.Honest.value e 17 z.2)
    (hb_hi : absF b.hi = V2.ZK3.Honest.value e 18 z.2) :
    f5w24_rank.hiding_rank_f5 r a b =
      Result.ok (decide (StrictRank.basis e z ∧ StrictRank.four (Trial.model e Trial.Domain.node z).joint)) := by
  let p := Trial.pointsOf e Trial.Domain.node (Trial.remaining z)
  have hmod : (Trial.model e Trial.Domain.node z).joint = blocks p := rfl
  have hr := hiding_rank_f5_refines p r hr0 hr1 hr2 hr3 a b ha hb
  rw [ha_lo, ha_hi, hb_lo, hb_hi] at hr
  rw [hr, hmod]
  congr 1
  exact decide_eq_decide.mpr (and_congr (StrictRank.determinantTest e z).symm Iff.rfl)

/-- Factor any successful `trial` emission directly into `Decision15.fields`
whenever the gate `g` passes both `joint` and `columns`. -/
theorem fields_of_trial
    (H : V2.MultiRho3.Hash) (p : aspis_statement.pool_v1.f5w24_types.PairForestTerminalStatement24)
    (tr : aspis_statement.pool_v1.f5w24_trace.Trace24)
    (s : Digest) (lo hi : f5w24_prover.SharedLoPoints) (i : Fin 8)
    (g : Gate15) (hg : checkpoint H p tr s lo hi i = .ok (.Ok g))
    (hjoint : joint g = .ok true)
    (v : Array Usize 27#usize × Usize) (hcols : columns g = .ok (.Ok v))
    (out : alloc.vec.Vec U8) (r : Array Usize 4#usize) (w : Bytes)
    (htrial : trial H p tr s lo hi i = .ok (.Ok (out, r)))
    (hbytes : ProverRefine2.bytes out.val = w) :
    fields H p g w := by
  have hconst := (emission H p tr s lo hi i r w).mp ⟨out, htrial, hbytes⟩
  obtain ⟨b, x, y, z, paddedBuf, cert, hints, hnodes, hb, hfit, hmat, hc, hh, hw⟩ := hconst
  have hnext_eq : nodes H p tr s lo hi i = g.next () :=
    ((rankStep H p tr s lo hi i hg).2 hjoint).2 v hcols
  rw [hnext_eq] at hnodes
  exact ⟨b, x, y, z, r, paddedBuf, cert, hints, hnodes, hb, hfit, hmat, hc, hh, hw⟩

#print axioms rank12_iff_freeColTraceRank
#print axioms permutePoints_ranks
#print axioms trace_guard_iff_rank12
#print axioms hiding_rank_iff_joint
#print axioms fields_of_trial
end V2.Coupling.Fifteen.Arith
