import ParentSuffix
namespace V2.Refine
open Aeneas Aeneas.Std AspisV2 V2.Sound V2.Sound.RO.Exchange
open AspisV2.aspis_r1_cost_probe aspis_core.field.quintic aspis_core.field.decic
open f5w24_one_tx f5w24_verify f5w24_format
open V2.Sound.RO V2.Sound.RO.Exchange.Strict V2.Sound.RO.Exchange.Strict.Sequential
noncomputable section

theorem leaf_lists (b : Slice U8) (perm : Rows) :
    leafRequests true b perm 21 = interleaved (leafA true b ∘ perm) (leafB b ∘ perm) ∧
    leafRequests false b perm 21 = List.ofFn (leafA false b ∘ perm) := by
  have full : (List.finRange 21).take 21 = List.finRange 21 := List.take_of_length_le (by simp)
  have aux (xs : List (Fin 21)) :
      (xs.flatMap fun j => [leafA false b (perm j)]) = xs.map (leafA false b ∘ perm) := by
    induction xs with
    | nil => rfl
    | cons i l ih => simp [ih,Function.comp_def]
  unfold leafRequests
  rw [full]
  refine ⟨rfl,?_⟩
  simp only [Bool.false_eq_true,↓reduceIte,aux,List.ofFn_eq_map]

def TreeRequests (H : Bytes → Block) (s : SolanaDigest) (b : Slice U8)
    (p : PreparedF5W24) (r : Block) (perm : Rows) (ks : List Bytes) :=
  ∃ first last, PairCalls H s b (rootAt p 0) (rootAt p 1) first ∧ SingleCalls H s b r last ∧
    ks = merkleCalls (leafA true b ∘ perm) (leafB b ∘ perm) (leafA false b ∘ perm) first last

theorem tree_requests {H : Bytes → Block} (h : SHA H) (s : SolanaDigest)
    (b : Slice U8) (len : 32440 ≤ b.val.length) (p : PreparedF5W24) (r : Block)
    (x y : RowKeys) (perm : Rows) (ex : merged_keys_f5 p.queries = Result.ok x)
    (ey : merged_merkle_f5_loop (openRange 0#usize) x = Result.ok y)
    (rows : ∀ j, (rowNumber (at21 x j)).val = (perm j).val ∧
      (rowNumber (at21 y j)).val = (perm j).val)
    (run : merged_merkle_f5 sha b p r s = Result.ok (.Ok ())) :
    TreeRequests H s b p r perm (callsOf (Observed.merged_merkle_f5 b p r s) H) := by
  obtain ⟨pair,single⟩ := merge_success s b p r _ _ ex ey run
  obtain ⟨_,_,_,_,first,e₁,a⟩ := leaf_prefix_run h s b len (rootAt p 0) (rootAt p 1) x perm true
    (fun j => (rows j).1) _ ⟨(Observed.back_merged_tree_pair_f5 _ _ _ _ _).trans pair,rfl⟩ 21 le_rfl
  obtain ⟨_,_,_,_,last,e₂,c⟩ := leaf_prefix_run h s b len r r y perm false
    (fun j => (rows j).2) _ ⟨(Observed.back_merged_tree_f5 _ _ _ _ _).trans single,rfl⟩ 21 le_rfl
  refine ⟨first,last,pair_suffix h a,single_suffix h c,?_⟩
  simp only [treePlan,Bool.false_eq_true,↓reduceIte] at e₁ e₂
  rw [tree_suffix _ h _ _ _ _ _ _ ex ey run,e₁,e₂,(leaf_lists b perm).1,(leaf_lists b perm).2,
    merkleCalls,List.append_assoc _ _ last]

#print axioms leaf_lists
#print axioms tree_requests
end
end V2.Refine
