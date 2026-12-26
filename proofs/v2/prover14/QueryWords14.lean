import TranscriptAndOodRefine

namespace V2.Prover14.Opening
open Aeneas Aeneas.Std AspisV2Prover V2.Sound V2.Sound.RO
open V2.Sound.RO.Exchange hiding bytes
open V2.ProverRefine2 V2.ProverRefine3 V2.ProverRefine4
open f5w24_format f5w24_verify
open scoped Classical V2.Sound.Concrete
noncomputable section
set_option maxRecDepth 4096
set_option maxHeartbeats 1200000

open Lean in
run_cmd do
  for n in [`affineInc, `queries_word_step] do
    let decl := mkPrivateNameCore `src.TranscriptAndOodRefine (`V2.ProverRefine4 ++ n)
    unless (← getEnv).contains decl do throwError "missing {decl}"
    modifyEnv fun env => Lean.addAlias env (`V2.Prover14.Opening ++ n) decl

theorem seen_len {a : QueryKeys} {n : Usize} (ok : QueriesGood a n) :
    (seenQueries a n).length = n.val := by
  rw [seenQueries,List.length_take,a.property,UScalar.ofNatCore_val_eq,Nat.min_eq_left ok.1]

theorem take_words (b : Block) (a : QueryKeys) (n i m : Usize) (k : ℕ)
    (ok : QueriesGood a n) (count : n.val + k = m.val)
    (endAt : (i.val+k = 8 ∧ m.val < 21) ∨ (i.val+k < 8 ∧ m.val = 21))
    (nd : (seenQueries a n ++ queryWords b i k).Nodup) :
    ∃ u, TranscriptF5.queries_loop0_loop0 a n n b i =
      Result.ok (u,m,m,decide (m.val = 21)) ∧
      QueriesGood u m ∧ seenQueries u m = seenQueries a n ++ queryWords b i k := by
  induction k generalizing a n i with
  | zero =>
    have h : n = m := UScalar.val_eq_imp _ _ count
    subst n
    refine ⟨a,?_,ok,by rw [queryWords,List.append_nil]⟩
    unfold TranscriptF5.queries_loop0_loop0
    rw [loop]
    rcases endAt with ⟨e,l⟩|⟨l,e⟩
    · have eq : i = 8#usize := UScalar.val_eq_imp _ _ e
      subst i
      simp only [TranscriptF5.queries_loop0_loop0.body,lt_self_iff_false,↓reduceIte,bind_ok,
        decide_eq_false (ne_of_lt l)]
    · have eq : m = 21#usize := UScalar.val_eq_imp _ _ e
      subst m
      simp only [TranscriptF5.queries_loop0_loop0.body,QUERIES,
        show i < 8#usize from l,↓reduceIte,bind_ok]
      rfl
  | succ k ih =>
    have hn : n.val < 21 := by omega
    have hi : i.val < 8 := by omega
    obtain ⟨a',n',step,ok',seen⟩ := queries_word_step b a n n i ok hn (by omega) hi
    rw [queryWords] at nd ⊢
    have fresh : queryWord b i ∉ seenQueries a n := by
      intro h
      exact (List.disjoint_of_nodup_append nd) h (by simp)
    rw [if_neg fresh] at seen
    have inc : (affineInc n).val = n.val+1 := next_val n 21#usize hn
    have next : (affineInc i).val = i.val+1 := next_val i 8#usize hi
    have inc' : n'.val = n.val+1 := by
      rw [← seen_len ok',seen,List.length_append,seen_len ok,List.length_singleton]
    rw [UScalar.val_eq_imp n' (affineInc n) (inc'.trans inc.symm)] at step ok' seen
    obtain ⟨u,run,good,vals⟩ := ih a' (affineInc n) (affineInc i) ok' (by omega) (by omega)
      (by rw [seen,List.append_assoc,List.singleton_append]; exact nd)
    refine ⟨u,?_,good,?_⟩
    · unfold TranscriptF5.queries_loop0_loop0 at run ⊢
      rw [loop]
      dsimp only
      rw [step,bind_ok]
      exact run
    rw [vals,seen,List.append_assoc,List.singleton_append]

#print axioms take_words
end
end V2.Prover14.Opening
