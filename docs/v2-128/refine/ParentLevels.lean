import ParentLevel
namespace V2.Refine
open Aeneas Aeneas.Std AspisV2 V2.Sound V2.Sound.RO.Exchange
open AspisV2.aspis_r1_cost_probe aspis_core.field.quintic aspis_core.field.decic
open f5w24_one_tx f5w24_verify f5w24_format
open V2.Sound.RO V2.Sound.RO.Exchange.Strict V2.Sound.RO.Exchange.Strict.Sequential
noncomputable section

def LevelsRun (H : Bytes → Block) (d : Bool) (s : SolanaDigest) (n k : Usize)
    (src dst : Bank) (nodes : Slots) (ix : Keys) (buf : PrefixedNode) (lev : Usize)
    (ks : List Bytes) :=
  let a := if evenLevel lev then src else dst
  let b := if evenLevel lev then dst else src
  if d then
    ∃ z, Returns H (Observed.verify_parents_pair_prefixed_f5_loop s ix a.1 a.2 n
      nodes.1 nodes.2 b.1 b.2 buf k (Slice.len nodes.1) lev) z ks
  else
    ∃ z, Returns H (Observed.verify_parents_prefixed_f5_loop s ix a.1 n
      nodes.1 b.1 buf k (Slice.len nodes.1) lev) z ks

theorem returns_map_end {H : Bytes → Block} (h : SHA H) {α β : Type} {p : Plan α}
    {a ks} (run : Returns H p a ks) {f : α → Plan β} {b} (finish : Returns H (f a) b []) :
    Returns H (p >>= f) b ks := by
  simpa only [List.append_nil] using returns_seq (f := f) h run finish

theorem levels_next {H : Bytes → Block} (h : SHA H) {d : Bool} {s : SolanaDigest}
    {n k : Usize} {src dst : Bank} {nodes : Slots} {ix : Keys} {buf : PrefixedNode}
    {lev : Usize} (live : lev < TREE_LEVELS)
    {ix' u v out m ks ts}
    (level : LevelRun H d s n k src dst nodes ix buf 0#usize 0#usize ix' u v out m ks)
    (tail : LevelsRun H d s m u out src nodes ix' v (inc lev) ts) :
    LevelsRun H d s n k src dst nodes ix buf lev (ks ++ ts) := by
  have flip : evenLevel (inc lev) ↔ ¬ evenLevel lev := by
    rw [level_parity,level_parity,inc,next_val _ _ live]
    omega
  cases d <;> by_cases even : evenLevel lev <;>
    simp only [LevelsRun,LevelRun,flip,even,not_true_eq_false,not_false_eq_true,
      Bool.false_eq_true,↓reduceIte] at level tail ⊢
  all_goals
    obtain ⟨z,rest⟩ := tail
    refine ⟨z,?_⟩
    refine returns_cont h _ _ ?_ rest
    simp only [Observed.verify_parents_prefixed_f5_loop_body,
      Observed.verify_parents_pair_prefixed_f5_loop_body,live,↓reduceIte,
      Aeneas.Std.lift,plan_lift_ok,plan_return,← show evenLevel lev =
        ((lev &&& 1#usize) = 0#usize) from rfl,even,Observed.parent_level,
      Observed.parent_pair_level,plan_assoc]
    apply returns_map_end h level
    simp only [↓reduceIte,plan_return,returns_pure,inc,and_self]

#print axioms returns_map_end
#print axioms levels_next
end
end V2.Refine
