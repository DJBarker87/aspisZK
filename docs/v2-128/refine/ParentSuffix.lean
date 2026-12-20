import LeafPrefixRun
namespace V2.Refine
open Aeneas Aeneas.Std AspisV2 V2.Sound V2.Sound.RO.Exchange
open AspisV2.aspis_r1_cost_probe aspis_core.field.quintic aspis_core.field.decic
open f5w24_one_tx f5w24_verify f5w24_format
open V2.Sound.RO V2.Sound.RO.Exchange.Strict V2.Sound.RO.Exchange.Strict.Sequential
noncomputable section

def PairCalls (H : Bytes → Block) (s : SolanaDigest) (b : Slice U8) (r t : Block) (ks : List Bytes) :=
  ∃ ix u v n a c j w z,
    sectionAt b 32440#usize 43544#usize = Result.ok a ∧
    sectionAt b 43544#usize 54648#usize = Result.ok c ∧
    Returns H (Observed.verify_parents_pair_prefixed_f5 s r t ix u v n a c) (.Ok (),j,w,z) ks

def SingleCalls (H : Bytes → Block) (s : SolanaDigest) (b : Slice U8) (r : Block) (ks : List Bytes) :=
  ∃ ix u n a j w,
    sectionAt b 54648#usize 64472#usize = Result.ok a ∧
    Returns H (Observed.verify_parents_prefixed_f5 s r ix u n a) (.Ok (),j,w) ks

theorem pair_suffix {H : Bytes → Block} (h : SHA H) {s b r t x ix buf tmp n ks}
    (run : Returns H (leafWalk true s b r t (keyIter x 21) ix buf tmp n) (.Ok ()) ks) :
    PairCalls H s b r t ks := by
  obtain ⟨x0,y,z,_⟩ := slot_addresses
  simp only [leafWalk,↓reduceIte,Observed.merged_tree_pair_f5_loop] at run
  obtain ⟨v,pre,body,tail⟩ := returns_unroll h _ _ _ _ run
  simp only [Observed.merged_tree_pair_f5_loop_body,keys_done,returns_ok,x0,y,z] at body
  obtain ⟨a,ea,body⟩ := (returns_local h).mp body
  simp only [returns_ok] at body
  obtain ⟨c,ec,body⟩ := (returns_local h).mp body
  obtain ⟨⟨result,j,w,u⟩,post,er,body,eq⟩ := (returns_bind h).mp body
  obtain ⟨rfl,rfl⟩ := returns_pure.mp body
  simp only at tail
  obtain ⟨rfl,rfl⟩ := tail
  rw [eq,List.append_nil]
  exact ⟨_,_,_,_,a,c,j,w,u,ea,ec,er,rfl⟩

theorem single_suffix {H : Bytes → Block} (h : SHA H) {s b r x ix buf tmp n ks}
    (run : Returns H (leafWalk false s b r r (keyIter x 21) ix buf tmp n) (.Ok ()) ks) :
    SingleCalls H s b r ks := by
  obtain ⟨_,_,z,w⟩ := slot_addresses
  have next : Usize.wrapping_add 2#usize 1#usize = 3#usize := by
    apply UScalar.val_eq_imp
    rw [Usize.wrapping_add_val_eq,UScalar.ofNatCore_val_eq,UScalar.ofNatCore_val_eq,
      Nat.mod_eq_of_lt (show 2+1 < _ from UScalar.hSize 3#usize)]
    rfl
  simp only [leafWalk,Bool.false_eq_true,↓reduceIte,Observed.merged_tree_f5_loop] at run
  obtain ⟨v,pre,body,tail⟩ := returns_unroll h _ _ _ _ run
  simp only [Observed.merged_tree_f5_loop_body,keys_done,returns_ok,Aeneas.Std.lift,next,z,w] at body
  obtain ⟨a,ea,body⟩ := (returns_local h).mp body
  obtain ⟨⟨result,j,u⟩,post,er,body,eq⟩ := (returns_bind h).mp body
  obtain ⟨rfl,rfl⟩ := returns_pure.mp body
  simp only at tail
  obtain ⟨rfl,rfl⟩ := tail
  rw [eq,List.append_nil]
  exact ⟨_,_,_,a,j,u,ea,er,rfl⟩

#print axioms pair_suffix
#print axioms single_suffix
end
end V2.Refine
