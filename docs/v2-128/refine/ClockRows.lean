import AdvanceClock
namespace V2.Refine
open V2.Sound V2.Sound.RO V2.Sound.RO.Exchange
open V2.Sound.RO.Exchange.Strict V2.Sound.RO.Exchange.Strict.Sequential
open V2.Sound.RO.Exchange.Strict.Run
noncomputable section
open scoped Classical

variable {Q : ℕ} {e : Fin orderF ≃ F} {t : Trace} {l : List (Fin Q)}

variable {ks : List Bytes} {j : Script ks.reverse.length} {seen : List Coord}
    {c : ℕ} {d : Digest} {log : List (Fin ks.reverse.length)} {H : Bytes → Block}


def scheduled : ℕ → List ℕ → Bool
  | _,[] => true
  | n,r::rs => decide (r ≤ 55 ∧ stageOf r ≠ (.copy,5) ∧ stageOf r ≠ (.copy,6) ∧
      stageOf r ≠ (.copy,0) ∧ n < mark (stageOf r)) && scheduled (mark (stageOf r)) rs

def budget (rs : List ℕ) := (rs.map fun r => 1 + extra r).sum

theorem clock_order : scheduled 1 rows = true := by decide
theorem clock_budget : budget rows = 90 := by decide

theorem clock_coverage (i : Test) (k : ℕ) (lt : k < arity i) :
    (i,k) ∈ (.copy,0) :: rows.map stageOf := by
  suffices ∀ u : Fin (arity i), (i,u.val) ∈ (.copy,0) :: rows.map stageOf from
    this ⟨k,lt⟩
  cases i <;> decide

theorem clock_rows {x claims : Bytes} {s : Stops} {z : Digest} {rs : List ℕ}
    (old : Progress e (history H ks) j seen c d log)
    (good : ∀ p ∈ seen, Visible p) (order : scheduled c rs = true)
    (run : rs.foldlM (step (history H ks) j x claims s) d = some z) :
    ∃ l, (∀ p ∈ seen ++ rs.map stageOf, Located (history H ks) l j p) ∧
      (∃ m, Steps e (history H ks) m l) ∧ l.length ≤ log.length + budget rs := by
  induction rs generalizing seen c d log with
  | nil =>
    exact ⟨log,by simpa using fun p hp => (old.known p hp).2,⟨c,old.steps⟩,by simp [budget]⟩
  | cons r rs ih =>
    rw [scheduled,Bool.and_eq_true,decide_eq_true_eq] at order
    obtain ⟨⟨hr,a,b,prev,later⟩,order⟩ := order
    simp only [List.foldlM_cons,Option.bind_eq_bind,Option.bind_eq_some_iff] at run
    obtain ⟨next,one,rest⟩ := run
    simp only [Sequential.step,Option.bind_eq_bind,Option.bind_eq_some_iff] at one
    obtain ⟨f,fr,u,gu,v,hv,hs⟩ := one
    have read : input (history H ks) (j (stageOf r).1 (stageOf r).2).pos = octets d ++ f := by
      by_contra ne
      simp [guard,ne] at gu
    obtain ⟨free,root,parsed⟩ := parse_frame hr fr d
    obtain ⟨l,steps,head,known,len⟩ := old.push later prev read hv free parsed
    have good' : ∀ p ∈ stageOf r :: seen, Visible p := by
      intro p hp
      rcases List.mem_cons.mp hp with rfl|hp
      · exact ⟨a,b⟩
      exact good p hp
    obtain ⟨l',advanced,sz⟩ := clock_squeeze (e := e) (j := j)
      ⟨steps,head,known⟩ good' hs
    obtain ⟨out,loc,time,bound⟩ := ih advanced good' order rest
    refine ⟨out,?_,time,?_⟩
    · intro p hp
      apply loc
      simp only [List.map_cons,List.mem_append,List.mem_cons] at hp ⊢
      tauto
    · simp only [budget,List.map_cons,List.sum_cons] at bound ⊢
      omega

#print axioms clock_order
#print axioms clock_budget
#print axioms clock_coverage
#print axioms clock_rows
end
end V2.Refine
