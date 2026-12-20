import Level
namespace V2.Refine
open Aeneas Aeneas.Std AspisV2 V2.Sound
noncomputable section
open V2.Sound.RO V2.Sound.RO.Exchange V2.Sound.RO.Exchange.Strict.Sequential
open AspisV2.aspis_r1_cost_probe.f5w24_one_tx AspisV2.aspis_r1_cost_probe.f5w24_verify
open AspisV2.aspis_r1_cost_probe.f5w24_format

def evenLevel (lev : Usize) := (lev &&& 1#usize) = 0#usize

instance (lev : Usize) : Decidable (evenLevel lev) := by unfold evenLevel; infer_instance

theorem level_parity (lev : Usize) : evenLevel lev ↔ lev.val % 2 = 0 := by
  have e : (lev &&& 1#usize).val = lev.val % 2 := by
    rw [UScalar.val_and]
    exact Nat.and_two_pow_sub_one_eq_mod lev.val 1
  rw [← e]
  exact ⟨fun h => congrArg UScalar.val h,fun h => UScalar.val_eq_imp _ _ h⟩

def stages (d : Bool) (s : SolanaDigest) (n k : Usize)
    (src dst : Bank) (nodes : Slots) (ix : Keys) (buf : PrefixedNode) (lev : Usize) :
    Result (Keys × Bank × Usize × Bank × Usize × Usize) := do
  let a := if evenLevel lev then src else dst
  let b := if evenLevel lev then dst else src
  if d then
    let (j,p,q,m,r,t,l,z) ← verify_parents_pair_prefixed_f5_loop sha s ix a.1 a.2 n
      nodes.1 nodes.2 b.1 b.2 buf k (Slice.len nodes.1) lev
    Result.ok (j,(p,q),m,(r,t),l,z)
  else
    let (j,p,m,r,l,z) ← verify_parents_prefixed_f5_loop sha s ix a.1 n
      nodes.1 b.1 buf k (Slice.len nodes.1) lev
    Result.ok (j,(p,a.2),m,(r,b.2),l,z)

theorem stages_end (d : Bool) (s : SolanaDigest) (n k : Usize)
    (src dst : Bank) (nodes : Slots) (ix : Keys) (buf : PrefixedNode) (lev : Usize)
    (endLev : lev.val = 21) :
    stages d s n k src dst nodes ix buf lev = Result.ok (ix,dst,n,src,k,lev) := by
  have odd : ¬ evenLevel lev := by rw [level_parity,endLev]; decide
  have stop : ¬ lev < TREE_LEVELS := by rw [TREE_LEVELS]; exact Nat.not_lt.mpr (show 21 ≤ lev.val by omega)
  cases d <;> simp only [stages,odd,Bool.false_eq_true,↓reduceIte,
    verify_parents_prefixed_f5_loop,verify_parents_pair_prefixed_f5_loop] <;>
    rw [loop] <;> simp only [verify_parents_prefixed_f5_loop.body,
      verify_parents_pair_prefixed_f5_loop.body,stop,↓reduceIte,bind_ok] <;> rfl

set_option maxHeartbeats 600000 in
theorem stages_step (d : Bool) (s : SolanaDigest) (n k : Usize)
    (src dst : Bank) (nodes : Slots) (ix : Keys) (buf : PrefixedNode) (lev : Usize)
    (lt : lev.val < 21) (ix' : Keys) (l : Usize) (v : PrefixedNode) (out : Bank) (j m : Usize)
    (run : drive d s n k src dst nodes ix buf 0#usize 0#usize = Result.ok (ix',l,v,out,j,m)) :
    stages d s n k src dst nodes ix buf lev =
      if j = n then stages d s m l out src nodes ix' v (inc lev)
      else Result.ok (ix',if evenLevel lev then src else out,n,
        if evenLevel lev then out else src,k,lev) := by
  have live : lev < TREE_LEVELS := by rw [TREE_LEVELS]; exact lt
  have flip : evenLevel (inc lev) ↔ ¬ evenLevel lev := by
    rw [level_parity,level_parity,inc,next_val _ _ live]
    omega
  cases d
  · simp only [drive,Bool.false_eq_true,↓reduceIte] at run
    cases h : parent_level_loop sha s ix n k buf (Slice.len nodes.1) src.1 dst.1 nodes.1
      0#usize 0#usize with
    | ret t =>
      rcases t with ⟨i,u,z,w,p,q⟩
      rw [h,bind_ok] at run
      simp at run
      obtain ⟨rfl,rfl,rfl,rfl,rfl,rfl⟩ := run
      by_cases even : evenLevel lev <;> by_cases eq : p = n <;>
        simp only [stages,flip,even,eq,not_true_eq_false,not_false_eq_true,Bool.false_eq_true,
          ↓reduceIte,verify_parents_prefixed_f5_loop] <;>
        rw [loop] <;>
        simp only [verify_parents_prefixed_f5_loop.body,live,↓reduceIte,bind_lift,← show
          evenLevel lev = ((lev &&& 1#usize) = 0#usize) from rfl,even,parent_level,h,bind_ok,
          Aeneas.Std.uncurry,eq,inc]
    | _ => simp [h] at run
  · simp only [drive,↓reduceIte] at run
    cases h : parent_pair_level_loop sha s ix n k buf (Slice.len nodes.1) src.1 dst.1 nodes.1
      src.2 dst.2 nodes.2 0#usize 0#usize with
    | ret t =>
      rcases t with ⟨i,u,z,w,r,p,q⟩
      rw [h,bind_ok] at run
      simp at run
      obtain ⟨rfl,rfl,rfl,rfl,rfl,rfl⟩ := run
      by_cases even : evenLevel lev <;> by_cases eq : p = n <;>
        simp only [stages,flip,even,eq,not_true_eq_false,not_false_eq_true,
          ↓reduceIte,verify_parents_pair_prefixed_f5_loop] <;>
        rw [loop] <;>
        simp only [verify_parents_pair_prefixed_f5_loop.body,live,↓reduceIte,bind_lift,← show
          evenLevel lev = ((lev &&& 1#usize) = 0#usize) from rfl,even,parent_pair_level,h,bind_ok,
          Aeneas.Std.uncurry,eq,inc]
    | _ => simp [h] at run

#print axioms level_parity
#print axioms stages_end
#print axioms stages_step
end
end V2.Refine
