import Boundary
namespace V2.Refine
open Aeneas Aeneas.Std AspisV2 V2.Sound
noncomputable section
open V2.Sound.RO V2.Sound.RO.Exchange V2.Sound.RO.Exchange.Strict.Sequential
open AspisV2.aspis_r1_cost_probe.f5w24_one_tx AspisV2.aspis_r1_cost_probe.f5w24_verify
open AspisV2.aspis_r1_cost_probe.f5w24_format

def Good (a : Keys) (n : Usize) :=
  n.val ≤ 21 ∧ (seen a n).Nodup ∧ ∀ c ∈ seen a n, c.val < 2^21

theorem count_seen {a : Keys} {n : Usize} (h : Good a n) :
    (seen a n).toFinset.card = n.val := by
  rw [List.toFinset_card_of_nodup h.2.1,seen,List.length_take,a.property,
    UScalar.ofNatCore_val_eq,Nat.min_eq_left h.1]

def words (b : Block) : Usize → ℕ → List U32
  | _,0 => []
  | i,k+1 => queryWord b i :: words b (inc i) k

def readWords (m : ℕ) (xs : List U32) (s : Finset U32) :=
  Partial.scan m (fun j => xs[j.val]?) s

theorem read_full (m : ℕ) (xs : List U32) (s : Finset U32) (full : s.card = 21) :
    readWords m xs s = some s := by
  cases m <;> simp [readWords,Partial.scan,full]

theorem read_next (m : ℕ) (c : U32) (xs : List U32) (s : Finset U32) (lt : s.card < 21) :
    readWords (m+1) (c::xs) s = readWords m xs (insert c s) := by
  rw [readWords,Partial.scan,ite_eq_right lt.ne,readWords]
  simp
  congr 1
  ext y
  simp

def pushWord (xs : List U32) (c : U32) := if c ∈ xs then xs else xs ++ [c]

theorem push_set (xs : List U32) (c : U32) :
    (pushWord xs c).toFinset = insert c xs.toFinset := by
  ext x
  by_cases h : c ∈ xs <;> simp [pushWord,h]

theorem good_step (b : Block) (a : Keys) (n draws i : Usize)
    (ok : Good a n) (hn : n.val < 21) (hd : draws.val < 64) (hi : i.val < 8) :
    ∃ a' n', TranscriptF5.queries_loop0_loop0.body b a n draws i =
      Result.ok (.cont (a',n',inc draws,inc i)) ∧ Good a' n' ∧
      seen a' n' = pushWord (seen a n) (queryWord b i) := by
  obtain ⟨a',n',e,bound,r⟩ := query_step_bound b a n draws i hn hd hi
  refine ⟨_,_,e,⟨bound,?_⟩,r⟩
  rw [r]
  split
  · exact ok.2
  · rename_i h
    refine ⟨by simp [List.nodup_append,ok.2.1]; exact fun u hu e => h ((UScalar.val_eq_imp _ _ e) ▸ hu),fun c hc => ?_⟩
    simp only [List.mem_append,List.mem_singleton] at hc
    rcases hc with hx|rfl
    · exact ok.2.2 c hx
    rw [query_val]
    exact Nat.mod_lt _ (by decide)

theorem words_loop (b : Block) (a : Keys) (n draws i : Usize) (k : ℕ)
    (ok : Good a n) (hd : draws.val+k ≤ 64) (hi : i.val+k = 8) :
    ∃ u v w stop, TranscriptF5.queries_loop0_loop0 a n draws b i = Result.ok (u,v,w,stop) ∧
      Good u v ∧ (if stop then v.val = 21 else w.val = draws.val+k) ∧
      ∀ (m : ℕ) tail, readWords (k+m) (words b i k ++ tail) (seen a n).toFinset =
        readWords m tail (seen u v).toFinset := by
  induction k generalizing a n draws i with
  | zero =>
    have e : i = 8#usize := UScalar.val_eq_imp _ _ (by simpa using hi)
    subst i
    refine ⟨a,n,draws,false,?_,ok,rfl,by simp [words]⟩
    unfold TranscriptF5.queries_loop0_loop0
    rw [loop]
    simp only [word_boundary,bind_ok]
  | succ k ih =>
    have lt : i.val < 8 := by omega
    by_cases full : n.val = 21
    · have e : n = 21#usize := UScalar.val_eq_imp _ _ full
      subst n
      refine ⟨a,21#usize,draws,true,?_,ok,rfl,fun m tail => ?_⟩
      · unfold TranscriptF5.queries_loop0_loop0
        rw [loop]
        simp only [full_before_word b a draws i lt,bind_ok]
      rw [read_full _ _ _ (count_seen ok),read_full _ _ _ (count_seen ok)]
    have hn := lt_of_le_of_ne ok.1 full
    have dl : draws.val < 64 := by omega
    obtain ⟨a',n',e,o,r⟩ := good_step b a n draws i ok hn dl lt
    have dd : (inc draws).val = draws.val+1 := next_val draws 64#usize dl
    have ii : (inc i).val = i.val+1 := next_val i 8#usize lt
    obtain ⟨u,v,w,stop,run,g,post,rest⟩ := ih a' n' (inc draws) (inc i) o (by omega) (by omega)
    refine ⟨u,v,w,stop,?_,g,?_,fun m tail => ?_⟩
    · unfold TranscriptF5.queries_loop0_loop0 at run ⊢
      rw [loop]
      simp only [e,bind_ok]
      exact run
    · rwa [dd,show draws.val+1+k = draws.val+(k+1) by omega] at post
    rw [words,List.cons_append,show k+1+m = k+m+1 by omega,read_next _ _ _ _ (by rw [count_seen ok]; exact hn)]
    have t := rest m tail
    rw [r,push_set] at t
    exact t

#print axioms count_seen
#print axioms read_full
#print axioms read_next
#print axioms push_set
#print axioms good_step
#print axioms words_loop
end
end V2.Refine
