import Joint9
import Last9

noncomputable section
namespace V2.Coupling.R3.Lower7
open Aeneas Aeneas.Std AspisV2Prover Sound Sound.RO Sound.RO.Exchange
open ProverRefine2 ProverRefine3 ProverRefine4 f5w24_verify
open ZK3 ZK3.Concrete ZK3.Honest
open AspisV2Prover.aspis_core.field AspisV2Prover.aspis_core.field.quintic
open AspisV2Prover.aspis_core.field.decic
open scoped Classical V2.Sound.Concrete
set_option autoImplicit false
set_option maxRecDepth 4096
set_option maxHeartbeats 520000
attribute [local irreducible] Concrete.blocks Trial.pointsOf Concrete.freeMap Concrete.full
  f5w24_rank.ranks_joint_g f5w24_rank.trace_guard_w24 f5w24_rank.hiding_rank_f5

variable (e : Fin orderF ≃ F) (z : Trial.Pool)
local notation "p₀" => (Trial.pointsOf e Trial.Domain.node (Trial.remaining z))

theorem serial (q : Picked Line₁) (hq : chooseSet z.1.2 = some q)
    (u : QueryKeys) (hu : u.val = List.ofFn (fun j => lineIndex (Trial.Lines.sequence z j.rev))) :
    let qs := Array.to_slice u
    ∃ σ : Equiv.Perm (Fin 21), ∃ len : qs.val.length = 21,
      (∀ j : Fin 21, (qs.val[j.val]'(by omega)).val < 2097152) ∧
      (∀ j : Fin 21, 2 * (Trial.Domain.factored (qs.val[j.val]'(by omega)).val).1 ^ 2 - 1 =
        (permute p₀ σ).node j) := by
  intro qs
  obtain ⟨π,hπ⟩ := Trial.Lines.reorder e z q hq
  let rev : Equiv.Perm (Fin 21) := ⟨Fin.rev,Fin.rev,Fin.rev_rev,Fin.rev_rev⟩
  have data : qs.val = List.ofFn (fun j => lineIndex (Trial.Lines.sequence z j.rev)) :=
    (Array.val_to_slice _).trans hu
  have len : qs.val.length = 21 := by rw [data,List.length_ofFn]
  have idx (j : Fin 21) : (qs.val[j.val]'(by omega)).val =
      (Exchange.line (Trial.Lines.sequence z j.rev)).val := by
    simp only [data,List.getElem_ofFn,Fin.eta]; rfl
  refine ⟨rev.trans π,len,fun j => ?_,fun j => ?_⟩
  · rw [idx]; exact (Exchange.line _).isLt
  · rw [idx]; exact hπ j.rev

theorem afterScan (circle : circles e z.1.1 ≠ none) (scan : chooseSet z.1.2 ≠ none) :
    StrictRank.check e Trial.Domain.node z = .inr (some z) ↔
      (StrictRank.basis e z ∧ StrictRank.four (blocks p₀)) ∧ strict p₀ := by
  unfold StrictRank.check
  dsimp only [Trial.model,Concrete.attempt]
  rw [ite_eq_right circle,ite_eq_right scan]
  by_cases h : StrictRank.basis e z ∧ StrictRank.four (blocks p₀)
  · rw [ite_eq_left h,and_iff_right h]
    split
    · exact iff_of_true rfl (by assumption)
    · exact iff_of_false (by simp) (by assumption)
  · rw [ite_eq_right h]; simp only [h,false_and,reduceCtorEq]

theorem decision (hclr : VecClearSpec) (hrc : RangeContainsUsizeSpec) (hrev : U32ReverseBitsExactSpec) (p : Points)
    (w : f5w24_weights.PointWeightsF5W24) (zs : Fin 3 → F × F)
    (hw : PointWeightsInv p.x zs w)
    (hzs : ∀ q : Fin 3,
      let t := p.t q
      zs q = ((1 - t ^ 2) / (1 + t ^ 2), 2 * t / (1 + t ^ 2)))
    (relation_weights : Slice Quintic) (hrw_len : relation_weights.val.length = 1024)
    (hrw_c : ∀ j (hj : j < relation_weights.val.length), CanonF (relation_weights.val[j]'hj))
    (hrw_v : ∀ j : Fin 1024,
      algebraMap F G (absF (relation_weights.val[j.val]'(by omega))) = dualWeight p j.val)
    (g_ext : Array Decic 3#usize)
    (hg_c : ∀ k : Fin 3, CanonG (g_ext.val[k.val]'(by rw [g_ext.property]; exact k.isLt)))
    (hg_v : ∀ k : Fin 3, absG (g_ext.val[k.val]'(by rw [g_ext.property]; exact k.isLt)) = p.g k)
    (alpha : Array Decic 2#usize)
    (ha_c : ∀ k : Fin 2, CanonG (alpha.val[k.val]'(by rw [alpha.property]; exact k.isLt)))
    (ha0 : absG (alpha.val[0]'(by rw [alpha.property]; decide)) = p.alpha)
    (ha1 : absG (alpha.val[1]'(by rw [alpha.property]; decide)) = p.beta)
    (queries : Slice U32) (hqlen : queries.val.length = 21)
    (hq_lt : ∀ qi : Fin 21, (queries.val[qi.val]'(by omega)).val < 2097152)
    (hq_node : ∀ qi : Fin 21,
      2 * (V2.ZK3.Honest.Trial.Domain.factored (queries.val[qi.val]'(by omega)).val).1 ^ 2 - 1 = p.node qi)
    (a b : Decic) (ha : CanonG a) (hb : CanonG b)
    (a0 : absF a.lo = Honest.value e 15 z.2) (a1 : absF a.hi = Honest.value e 16 z.2)
    (b0 : absF b.lo = Honest.value e 17 z.2) (b1 : absF b.hi = Honest.value e 18 z.2)
    (circle : circles e z.1.1 ≠ none) (scan : chooseSet z.1.2 ≠ none)
    (σ : Equiv.Perm (Fin 21)) (matchPoints : p = permute p₀ σ) :
    let accept := ∃ r y,
      f5w24_rank.ranks_joint_g w relation_weights g_ext alpha queries = .ok r ∧
      f5w24_rank.hiding_rank_f5 r a b = .ok true ∧
      f5w24_rank.trace_guard_w24 w queries 3#usize = .ok (.Ok y)
    StrictRank.check e Trial.Domain.node z = .inr (some z) ↔ accept ∧ ¬indicator p₀ := by
  intro accept
  obtain ⟨r,run,r0,r1,r2,r3⟩ := ranks_joint_g_refines hclr hrc hrev p w zs hw hzs
    relation_weights hrw_len hrw_c hrw_v g_ext hg_c hg_v alpha ha_c ha0 ha1 queries hqlen hq_lt hq_node
  have guard := hiding_rank_f5_refines p r r0 r1 r2 r3 a b ha hb
  have joint : StrictRank.four (blocks p) ↔ StrictRank.four (blocks p₀) := by
    rw [matchPoints,jointInvariant]
  have flag : indicator p ↔ indicator p₀ := by rw [matchPoints,indicatorOrder]
  have undo : permute p σ.symm = p₀ := by rw [matchPoints]; simp [permute,Function.comp_def]
  have ok : f5w24_rank.hiding_rank_f5 r a b = .ok true ↔
      StrictRank.basis e z ∧ StrictRank.four (blocks p₀) := by
    rw [guard,Result.ok.injEq,decide_eq_true_eq,a0,a1,b0,b1,joint,StrictRank.determinantTest]
  have dec := traceDecision p hrev zs hzs w hw queries hqlen hq_lt hq_node σ.symm
  rw [afterScan e z circle scan]
  dsimp only at dec
  rw [undo,flag] at dec
  unfold accept
  simp only [run,Result.ok.injEq]
  rcases dec with ⟨rej,no⟩ | ⟨y,yes,iff⟩
  · simp [rej,no]
  · simp [yes,iff,ok]

#print axioms serial
#print axioms afterScan
#print axioms decision
end V2.Coupling.R3.Lower7
