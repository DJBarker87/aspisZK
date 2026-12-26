import Words
namespace V2.Refine
open Aeneas Aeneas.Std AspisV2 V2.Sound
noncomputable section
open V2.Sound.RO V2.Sound.RO.Exchange V2.Sound.RO.Exchange.Strict.Sequential
open AspisV2.aspis_r1_cost_probe.f5w24_one_tx AspisV2.aspis_r1_cost_probe.f5w24_verify
open AspisV2.aspis_r1_cost_probe.f5w24_format

def queryCalls (H : Bytes → Block) : ℕ → Block → List Bytes
  | 0,_ => []
  | n+1,d => suffix d 1 :: suffix d 2 :: queryCalls H n (H (suffix d 2))

def outputs (H : Bytes → Block) : ℕ → Block → List U32
  | 0,_ => []
  | n+1,d => words (H (suffix d 1)) 0#usize 8 ++ outputs H n (H (suffix d 2))

def afterBlocks (H : Bytes → Block) : ℕ → Block → Block
  | 0,d => d
  | n+1,d => afterBlocks H n (H (suffix d 2))

theorem block_body (H : Bytes → Block) (h : SHA H) (s : SolanaDigest)
    (a : Keys) (n draws iter : Usize) (buf : Array U8 33#usize) (old d : Block)
    (hi : iter.val < 8) (u : Keys) (v w : Usize) (stop : Bool)
    (run : TranscriptF5.queries_loop0_loop0 a n draws (H (suffix d 1)) 0#usize =
      Result.ok (u,v,w,stop)) :
    ∃ buf', TranscriptF5.queries_loop0.body sha s a n draws buf old d iter =
      Result.ok (if stop then .done (u,v,H (suffix d 2))
        else .cont (u,v,w,buf',H (suffix d 1),H (suffix d 2),inc iter)) := by
  obtain ⟨slot,back,ea,ca,ra⟩ := prefix_copy buf (by simp) d
  let x := back (Array.to_slice d)
  obtain ⟨y,ey,ry⟩ := set_byte x 32#usize 1#u8 (by simp)
  obtain ⟨z,ez,rz⟩ := set_byte y 32#usize 2#u8 (by simp)
  have ht : (buf.val.drop 32).length = 1 := by simp
  have one (l : List U8) (hl : l.length = 1) : ∃ k, l = [k] := by
    match l with
    | [] => simp at hl
    | [b] => exact ⟨b,rfl⟩
    | _::_::_ => simp at hl
  obtain ⟨k,hk⟩ := one _ ht
  have hx : x.val = d.val ++ [k] := by unfold x; rw [ra,hk]
  have hy : bytes y.val = suffix d 1 := by
    rw [ry,hx]
    exact advance_bytes d k 1#u8
  have hz : bytes z.val = suffix d 2 := by
    rw [rz,ry,List.set_set,hx]
    exact advance_bytes d k 2#u8
  have call (parts : Slice (Slice U8)) (o : Block) :
      SolanaDigest.Insts.Aspis_coreDigestDigest32.digest_into s parts o =
        Result.ok (H (keyBytes parts)) := h parts
  unfold x at *
  refine ⟨z,?_⟩
  simp only [TranscriptF5.queries_loop0.body,show iter < 8#usize from hi,↓reduceIte,ea,ca,
    ey,ez,Aeneas.Std.uncurry,bind_ok,bind_lift,call,key_one,Array.val_to_slice,hy,hz,run,inc]
  cases stop <;> rfl

theorem blocks_loop (H : Bytes → Block) (h : SHA H) (s : SolanaDigest)
    (a : Keys) (n draws iter : Usize) (buf : Array U8 33#usize) (old d : Block)
    (k : ℕ) (hi : iter.val+k = 8) (hd : draws.val+8*k = 64) (ok : Good a n) :
    ∃ u v p, TranscriptF5.queries_loop0 sha s a n draws buf old d iter =
      Result.ok (u,v,afterBlocks H p d) ∧ Good u v ∧ p ≤ k ∧ (0 < k → 0 < p) ∧
      (p < k → v.val = 21) ∧
      readWords (8*k) (outputs H p d) (seen a n).toFinset = some (seen u v).toFinset := by
  induction k generalizing a n draws iter buf old d with
  | zero =>
    have e : iter = 8#usize := UScalar.val_eq_imp _ _ (by simpa using hi)
    subst iter
    refine ⟨a,n,0,?_,ok,le_rfl,by simp,by simp,?_⟩
    · unfold TranscriptF5.queries_loop0
      rw [loop]
      simp only [exhausted,bind_ok,afterBlocks]
    · simp [readWords,Partial.scan]
  | succ k ih =>
    have live : iter.val < 8 := by omega
    obtain ⟨u,v,w,stop,run,g,post,scan⟩ :=
      words_loop (H (suffix d 1)) a n draws 0#usize 8 ok (by omega) (by simp)
    obtain ⟨buf',step⟩ := block_body H h s a n draws iter buf old d live u v w stop run
    unfold TranscriptF5.queries_loop0
    rw [loop]
    cases stop with
    | true =>
      have eq : v.val = 21 := post
      refine ⟨u,v,1,?_,g,by omega,by omega,fun _ => eq,?_⟩
      · simp only [step,↓reduceIte,bind_ok,afterBlocks]
      rw [show 8*(k+1) = 8+8*k by omega,outputs,outputs,scan,read_full _ _ _ ((count_seen g).trans eq)]
    | false =>
      have eq : w.val = draws.val+8 := post
      have next : (inc iter).val = iter.val+1 := next_val iter 8#usize live
      obtain ⟨a',n',p,e,g',le,_,full,res⟩ := ih u v w (inc iter) buf' (H (suffix d 1))
        (H (suffix d 2)) (by omega) (by omega) g
      refine ⟨a',n',p+1,?_,g',by omega,by omega,fun lt => full (by omega),?_⟩
      · simp only [step,Bool.false_eq_true,↓reduceIte,bind_ok,afterBlocks]
        exact e
      rw [show 8*(k+1) = 8+8*k by omega,outputs,scan,res]

#print axioms block_body
#print axioms blocks_loop
end
end V2.Refine
