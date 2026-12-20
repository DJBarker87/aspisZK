import ParentLevels
namespace V2.Refine
open Aeneas Aeneas.Std AspisV2 V2.Sound V2.Sound.RO.Exchange
open AspisV2.aspis_r1_cost_probe aspis_core.field.quintic aspis_core.field.decic
open f5w24_one_tx f5w24_verify f5w24_format
open V2.Sound.RO V2.Sound.RO.Exchange.Strict V2.Sound.RO.Exchange.Strict.Sequential
noncomputable section

theorem trace_traversal {H : Bytes → Block} (h : SHA H) {d : Bool} (s : SolanaDigest)
    {nodes : Slots} {xs : List Cell} {depth offset : ℕ} {ks : List Bytes} {r : Answer}
    (tr : Traverse H d nodes depth xs offset ks r) (safe : Safe nodes)
    {n : Usize} (hn : n.val ≤ 21) {src dst : Bank} {ix : Keys} {buf : PrefixedNode}
    {k lev : Usize} (span : Span d ix src n 0#usize xs) (ht : tag buf)
    (tags : Tagged d src) (scratch : Tagged d dst) (ek : k.val = offset)
    (len : lev.val + depth = 21) {ys : List Cell} {l : ℕ} (done : r = some (ys,l)) :
    LevelsRun H d s n k src dst nodes ix buf lev ks := by
  induction tr generalizing n src dst ix buf k lev with
  | endTree =>
    have stop : ¬ lev < TREE_LEVELS := by
      rw [TREE_LEVELS]
      exact Nat.not_lt.mpr (show 21 ≤ lev.val by omega)
    have odd : ¬ evenLevel lev := by rw [level_parity,show lev.val = 21 by omega]; decide
    cases d <;> simp only [LevelsRun,odd,Bool.false_eq_true,↓reduceIte]
    · refine ⟨(ix,dst.1,n,src.1,k,lev),returns_done h _ _ ?_⟩
      simp only [Observed.verify_parents_prefixed_f5_loop_body,stop,↓reduceIte,returns_pure,and_self]
    · refine ⟨(ix,dst.1,dst.2,n,src.1,src.2,k,lev),returns_done h _ _ ?_⟩
      simp only [Observed.verify_parents_pair_prefixed_f5_loop_body,stop,↓reduceIte,returns_pure,and_self]
  | short => contradiction
  | @next depth xs off ks zs u ts result sweep rest ih =>
    have live : lev < TREE_LEVELS := by
      rw [TREE_LEVELS]
      exact (show lev.val < 21 by omega)
    obtain ⟨ix',k',v,out,m,run,eu,_,hm,tv,to',sp⟩ :=
      trace_level h s sweep safe hn span le_rfl ht scratch ek rfl
    apply levels_next h live run
    exact ih hm sp tv to' tags eu (by rw [inc,next_val _ _ live]; omega) done

#print axioms trace_traversal
end
end V2.Refine
