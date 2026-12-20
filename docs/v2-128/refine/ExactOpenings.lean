import ExactReports
namespace V2.Refine
open Aeneas Aeneas.Std AspisV2 V2.Sound V2.Sound.RO.Exchange
open AspisV2.aspis_r1_cost_probe aspis_core.field.quintic aspis_core.field.decic
open f5w24_one_tx f5w24_verify f5w24_format
open V2.Sound.RO V2.Sound.RO.Exchange.Strict V2.Sound.RO.Exchange.Strict.Sequential
noncomputable section
open V2.Sound.RO.Exchange.Strict.Run

theorem exact_openings {H : Bytes → Block} (h : SHA H) (s : SolanaDigest)
    (b : Slice U8) (len : 64472 ≤ b.val.length) (p : PreparedF5W24) (r : Block)
    (lines : Fin 21 → Line₁) (queries : ∀ j, (at21 p.queries j).val = (line (lines j)).val)
    (run : merged_merkle_f5 sha b p r s = Result.ok (.Ok ())) (prior : List Bytes) :
    let actual := callsOf (Observed.merged_merkle_f5 b p r s) H
    ∃ (perm : Rows), ∃ slots folded xs ys ks ts,
      Report H true slots xs (rootAt p 0) (rootAt p 1) ks (.Ok ()) ∧
      Report H false folded ys r r ts (.Ok ()) ∧
      actual = merkleCalls (leafA true b ∘ perm) (leafB b ∘ perm) (leafA false b ∘ perm) ks ts ∧
      OpeningMerges (history H (prior ++ actual)) b p r lines perm := by
  obtain ⟨x,y,perm,ex,ey,eq⟩ := opening_permutation p.queries
  obtain ⟨ok,ok'⟩ := merge_success s b p r x y ex ey run
  let i := lines ∘ perm
  have full := record_buffer H h s b (by omega) (rootAt p 0) (rootAt p 1) x perm true
    (fun j => (eq j).1.2) ⟨(Observed.back_merged_tree_pair_f5 _ _ _ _ _).trans ok,rfl⟩
  have fold := record_buffer H h s b (by omega) r r y perm false (fun j => (eq j).2.2)
    ⟨(Observed.back_merged_tree_f5 _ _ _ _ _).trans ok',rfl⟩
  obtain ⟨slots,xs,ks,first,rep,ox,bx,p0,p1,a,c⟩ :=
    exact_bound_pair H h s b len _ _ x perm (fun j => (line (i j)).val)
      (fun j => (eq j).1.1.trans (queries _)) (fun j => (line (i j)).isLt) full
  obtain ⟨folded,ys,ts,last,rep',oy,by',p2,f⟩ :=
    exact_bound_single H h s b len r y perm (fun j => (i j).1.val)
      (fun j => by apply (eq j).2.1.trans; rw [queries,folded_index]; rfl)
      (fun j => by have lt := (i j).1.isLt; change (i j).1.val < 524288 at lt; omega) fold
  have log : callsOf (Observed.merged_merkle_f5 b p r s) H =
      merkleCalls (leafA true b ∘ perm) (leafB b ∘ perm) (leafA false b ∘ perm) ks ts := by
    simp only [treePlan,Bool.false_eq_true,↓reduceIte] at first last
    rw [tree_suffix _ h _ _ _ _ _ _ ex ey run,first,last,(leaf_lists b perm).1,
      (leaf_lists b perm).2,merkleCalls,List.append_assoc _ _ ts]
  refine ⟨perm,slots,folded,xs,ys,ks,ts,rep,rep',log,?_⟩
  rw [log]
  rw [history,List.reverse_append,List.map_append]
  exact three_trees rep rep' ox bx oy by' (bytes b.val) (by simpa [bytes] using len)
    perm i p0 p1 p2 _ [] a c f

#print axioms exact_openings
end
end V2.Refine
