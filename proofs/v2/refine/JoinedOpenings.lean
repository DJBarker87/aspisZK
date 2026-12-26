import TreeRequests
namespace V2.Refine
open Aeneas Aeneas.Std AspisV2 V2.Sound V2.Sound.RO.Exchange
open AspisV2.aspis_r1_cost_probe aspis_core.field.quintic aspis_core.field.decic
open f5w24_one_tx f5w24_verify f5w24_format
open V2.Sound.RO V2.Sound.RO.Exchange.Strict V2.Sound.RO.Exchange.Strict.Sequential
noncomputable section

open V2.Sound.RO.Exchange.Strict.Run

theorem tracked_openings {H : Bytes → Block} (h : SHA H) (s : SolanaDigest)
    (b : Slice U8) (len : 64472 ≤ b.val.length) (p : PreparedF5W24) (r : Block)
    (lines : Fin 21 → Line₁) (queries : ∀ j, (at21 p.queries j).val = (line (lines j)).val)
    (run : merged_merkle_f5 sha b p r s = Result.ok (.Ok ())) (prior : List Bytes) :
    let actual := callsOf (Observed.merged_merkle_f5 b p r s) H
    ∃ (perm : Rows), ∃ slots folded xs ys ks ts pair single,
      Report H true slots xs (rootAt p 0) (rootAt p 1) ks (.Ok ()) ∧
      Report H false folded ys r r ts (.Ok ()) ∧
      PairCalls H s b (rootAt p 0) (rootAt p 1) pair ∧ SingleCalls H s b r single ∧
      actual = merkleCalls (leafA true b ∘ perm) (leafB b ∘ perm) (leafA false b ∘ perm) pair single ∧
      OpeningMerges (history H (prior ++ merkleCalls (leafA true b ∘ perm)
        (leafB b ∘ perm) (leafA false b ∘ perm) ks ts)) b p r lines perm := by
  obtain ⟨x,y,perm,ex,ey,eq⟩ := opening_permutation p.queries
  obtain ⟨pair,single,pr,sr,log⟩ := tree_requests h s b (by omega) p r x y perm ex ey
    (fun j => ⟨(eq j).1.2,(eq j).2.2⟩) run
  obtain ⟨ok,ok'⟩ := merge_success s b p r x y ex ey run
  let i := lines ∘ perm
  have full := buffer_ready H h s b (by omega) (rootAt p 0) (rootAt p 1) x perm true
    (fun j => (eq j).1.2) ok
  have fold := buffer_ready H h s b (by omega) r r y perm false (fun j => (eq j).2.2) ok'
  obtain ⟨slots,xs,ks,rep,ox,bx,p0,p1,a,c⟩ :=
    bound_pair H h s b len _ _ x perm (fun j => (line (i j)).val)
      (fun j => (eq j).1.1.trans (queries _)) (fun j => (line (i j)).isLt) full
  obtain ⟨folded,ys,ts,rep',oy,by',p2,f⟩ :=
    bound_single H h s b len r y perm (fun j => (i j).1.val)
      (fun j => by apply (eq j).2.1.trans; rw [queries,folded_index]; rfl)
      (fun j => by have lt := (i j).1.isLt; change (i j).1.val < 524288 at lt; omega) fold
  refine ⟨perm,slots,folded,xs,ys,ks,ts,pair,single,rep,rep',pr,sr,log,?_⟩
  rw [history,List.reverse_append,List.map_append]
  exact three_trees rep rep' ox bx oy by' (bytes b.val) (by simpa [bytes] using len)
    perm i p0 p1 p2 _ [] a c f

#print axioms tracked_openings
end
end V2.Refine
