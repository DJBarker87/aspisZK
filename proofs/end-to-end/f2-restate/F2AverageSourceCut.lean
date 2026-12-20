import F2AverageSourceCall

set_option autoImplicit false
set_option maxRecDepth 8192
noncomputable section
namespace AspisE2E.F2Average.Source
open Aeneas Aeneas.Std ProverAspis PTOP.R2L
open aspis_statement.pool_v1.pair_forest_trace
open aspis_statement.pool_v1.pair_tree_profile
open aspis_statement.pool_v1.payment_relation
open AspisRefine AspisRefine.G37 AspisRefine.PublicWitnessW14
open AspisR1 SpendRelation
open F2Night F2Morning Live Provider
open ManySpend.Multi (CompiledPayment)
open AspisV8R15.ExactTowerBase (M31Exact)
open F2CountExt
open WitnessHardnessN1 (Key)
open R0P (poseidonPermutation nullifierHash)
attribute [local irreducible] R0P.poseidonPermutation buildTypedDelivery finishForestSnapshot

open Native (Receipt controller)

theorem cut (s : Setup) (avail : Nat → Fin 16 → Bool) (m : Nat)
    (hist : List Receipt) (raw : List RawFillCell)
    (pre : List Entry) (e : Entry) (post : List Entry)
    (he : (walk s.ctrl (proposal avail s) m hist raw).1 = pre ++ e :: post) :
    let prior := runEntropyCampaign 2 (controller s.ctrl) pre.length hist raw
    let h := prior.1.reverse ++ hist
    pre.length < m ∧ prior.1 = pre.map Entry.result ∧
      s.ctrl h = some e.action ∧ proposal avail s h = e.proposal ∧
      e.result = (runEntropyCursor 2 e.action.program prior.2).1 := by
  induction m generalizing hist raw pre with
  | zero => simp [walk] at he
  | succ m ih =>
    cases hc : s.ctrl hist with
    | none => simp [walk,hc] at he
    | some a =>
      cases pre with
      | nil =>
        simp only [walk,hc,List.nil_append,List.cons.injEq] at he
        obtain ⟨rfl,_⟩ := he
        simp [runEntropyCampaign,hc]
      | cons b bs =>
        simp only [walk,hc,List.cons_append,List.cons.injEq] at he
        obtain ⟨rfl,hs⟩ := he
        obtain ⟨hl,hr,ha,hp,hout⟩ := ih _ _ bs hs
        simp only [List.length_cons,runEntropyCampaign,controller,hc,Option.map_some,
          List.reverse_cons,List.append_assoc,List.singleton_append,List.map_cons]
        exact ⟨Nat.succ_lt_succ hl,congrArg (_ :: ·) hr,ha,hp,hout⟩

theorem position (H : List U8 → DeliveryDigest) (es : List Entry)
    (j : Nat) (hj : j < (issued H es).length) :
    ∃ pre e post, es = pre ++ e :: post ∧ (issued H pre).length = j ∧
      e.payment H = some (issued H es)[j].1 ∧ e.result = (issued H es)[j].2 := by
  induction es generalizing j with
  | nil => simp [issued] at hj
  | cons e es ih =>
    cases hp : e.payment H with
    | none =>
      simp only [issued,List.filterMap_cons,hp,Option.map_none] at hj ⊢
      obtain ⟨pre,f,post,he,hl,hf,hr⟩ := ih j hj
      exact ⟨e :: pre,f,post,congrArg (e :: ·) he,
        by simpa only [issued,List.filterMap_cons,hp,Option.map_none] using hl,hf,hr⟩
    | some c =>
      simp only [issued,List.filterMap_cons,hp,Option.map_some,List.length_cons] at hj ⊢
      cases j with
      | zero => exact ⟨[],e,es,rfl,rfl,hp,rfl⟩
      | succ j =>
        obtain ⟨pre,f,post,he,hl,hf,hr⟩ := ih j (Nat.lt_of_succ_lt_succ hj)
        exact ⟨e :: pre,f,post,congrArg (e :: ·) he,
          by simpa only [issued,List.filterMap_cons,hp,Option.map_some,List.length_cons] using congrArg Nat.succ hl,
          hf,hr⟩

#print axioms cut
#print axioms position
end AspisE2E.F2Average.Source
