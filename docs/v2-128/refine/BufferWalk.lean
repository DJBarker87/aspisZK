import BufferSpan
namespace V2.Refine
open Aeneas Aeneas.Std AspisV2 V2.Sound
open AspisV2.aspis_core.field.quintic AspisV2.aspis_core.field.decic
noncomputable section
open AspisV2.aspis_r1_cost_probe.f5w24_one_tx AspisV2.aspis_r1_cost_probe.f5w24_format
open V2.Sound.RO V2.Sound.RO.Exchange V2.Sound.RO.Exchange.Strict.Sequential

def walk (d : Bool) (s : SolanaDigest) (b : Slice U8) (r t : Block) (it : KeyIter)
    (ix : Keys) (buf : Bank) (tmp : Block) (n : Usize) :=
  if d then merged_tree_pair_f5_loop sha it b r t s ix buf.1 buf.2 tmp n
  else merged_tree_f5_loop sha it b r 2#usize s ix buf.1 tmp n

def leafA (d : Bool) (b : Slice U8) (j : Fin 21) :=
  let data := openingsAt (bytes b.val) j
  if d then data.1 else data.2.2

def leafB (b : Slice U8) (j : Fin 21) := (openingsAt (bytes b.val) j).2.1

theorem walk_new (H : Bytes → Block) (h : SHA H) (d : Bool) (s : SolanaDigest)
    (b : Slice U8) (len : 32440 ≤ b.val.length) (r t : Block) (it next : KeyIter) (k : U64)
    (ev : core.slice.iter.IteratorSliceIter.next it = Result.ok (some k,next))
    (j : Fin 21) (hj : (rowNumber k).val = j.val) (ix : Keys) (buf : Bank) (tmp : Block)
    (n : Usize) (hi : n.val < 21) (fresh : 0 < n.val → get21 ix (predIx n) ≠ rowIndex k) :
    walk d s b r t it ix buf tmp n =
      walk d s b r t next (put ix n (rowIndex k))
        (storeNode d buf n (H (leafA d b j)) (H (leafB b j))) tmp (inc n) := by
  cases d
  · have step := single_fresh H h b len r tmp s it next k ev j hj ix buf.1 n hi fresh
    simp only [walk,Bool.false_eq_true,↓reduceIte,merged_tree_f5_loop]
    rw [loop]
    simp only [step,bind_ok]
    rfl
  · have step := pair_fresh H h b len r t tmp s it next k ev j hj ix buf.1 buf.2 n hi fresh
    simp only [walk,↓reduceIte,merged_tree_pair_f5_loop]
    rw [loop]
    simp only [step,bind_ok]
    rfl

def matchesLeaf (d : Bool) (H : Bytes → Block) (b : Slice U8) (j : Fin 21) (x : Cell) :=
  x.a = value (H (leafA d b j)) ∧ (d → x.b = value (H (leafB b j)))

theorem walk_same (H : Bytes → Block) (h : SHA H) (d : Bool) (s : SolanaDigest)
    (b : Slice U8) (len : 32440 ≤ b.val.length) (r t : Block) (it next : KeyIter) (k : U64)
    (ev : core.slice.iter.IteratorSliceIter.next it = Result.ok (some k,next))
    (j : Fin 21) (hj : (rowNumber k).val = j.val) (ix : Keys) (buf : Bank) (tmp : Block)
    (n : Usize) (pos : 0 < n.val) (hi : n.val ≤ 21) (same : get21 ix (predIx n) = rowIndex k)
    (x : Cell) (cell : Holds d buf (predIx n) x)
    (run : walk d s b r t it ix buf tmp n = Result.ok (.Ok ())) :
    matchesLeaf d H b j x ∧ ∃ v, walk d s b r t next ix buf v n = Result.ok (.Ok ()) := by
  cases d
  · have step := single_duplicate H h b len r tmp s it next k ev j hj ix buf.1 n pos hi same x.a cell.1
    simp only [walk,Bool.false_eq_true,↓reduceIte,merged_tree_f5_loop] at run ⊢
    rw [loop] at run
    dsimp only at step
    split at step
    · rename_i ok
      simp only [step,bind_ok] at run
      exact ⟨⟨ok,by simp⟩,_,run⟩
    · simp [step] at run
  · have step := pair_duplicate H h b len r t tmp s it next k ev j hj ix buf.1 buf.2 n pos hi same
      x.a cell.1 x.b (cell.2 rfl)
    simp only [walk,↓reduceIte,merged_tree_pair_f5_loop] at run ⊢
    rw [loop] at run
    dsimp only at step
    split at step
    · rename_i ok
      simp only [step,bind_ok] at run
      exact ⟨⟨ok.1,fun _ => ok.2⟩,_,run⟩
    · simp [step] at run

#print axioms walk_new
#print axioms walk_same
end
end V2.Refine
