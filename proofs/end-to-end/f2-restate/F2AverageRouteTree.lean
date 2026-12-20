import F2AverageRouteCover

/-! Enumerate the adaptive cover symbolically. The list is for
counting only and is never evaluated as part of the reduction. -/
set_option autoImplicit false
noncomputable section
namespace AspisE2E.F2Average.Routing
open Classical F2Fac F2Reduction F2WitnessIdeal

theorem cover_exists {J : Type} (f : Forecast) (p : Tree J) (P : Family) (m d : Nat) :
    ∃ l, l.length ≤ leaves m d ∧ Covers f p P m d l := by
  induction p generalizing P m d with
  | done =>
    exact ⟨[[]],leaves_pos m d,fun _ _ _ _ => List.mem_singleton.mpr rfl⟩
  | kdf x k ih => exact ih (realKDF x) P m d
  | pub q k ih =>
    by_cases h : ∀ b, possible P q b
    · cases m with
      | zero =>
        refine ⟨[],Nat.zero_le _,?_⟩
        intro t _ hm _
        rw [effort,ite_eq_left (h _)] at hm
        exact (Nat.not_succ_le_zero _ hm).elim
      | succ m =>
        obtain ⟨l,hl,hc⟩ := ih (reply q (f P q)) (keep P q (f P q)) m d
        let yes := prepend q (f P q) l
        have hy : yes.length ≤ leaves m d := by simpa [yes,prepend] using hl
        have good (t : Table) (ht : P t) (he : hit t q = f P q)
            (hm : (effort f t (.pub q k) P).1 ≤ m+1)
            (hd : (effort f t (.pub q k) P).2 ≤ d) :
            replies (answer t) (.pub q k) ∈ yes := by
          rw [effort,he,ite_eq_left (h _),ite_eq_left rfl] at hm hd
          exact prepend_mem f P q k _ _ _ _ hc t ht he (Nat.le_of_succ_le_succ hm) hd
        cases d with
        | zero =>
          refine ⟨yes,by simpa only [leaves_zero] using hy,?_⟩
          intro t ht hm hd
          by_cases he : hit t q = f P q
          · exact good t ht he hm hd
          rw [effort,ite_eq_left (h _),ite_eq_right he] at hd
          exact (Nat.not_succ_le_zero _ hd).elim
        | succ d =>
          obtain ⟨r,hr,hc'⟩ := ih (reply q (!f P q)) (keep P q (!f P q)) m d
          refine ⟨yes ++ prepend q (!f P q) r,?_,?_⟩
          · rw [List.length_append,prepend,List.length_map,leaves]
            exact Nat.add_le_add hy hr
          intro t ht hm hd
          by_cases he : hit t q = f P q
          · exact List.mem_append.mpr (Or.inl (good t ht he hm hd))
          have hn : hit t q = (!f P q) := by
            cases e : f P q <;> rw [e] at he <;> simpa using he
          rw [effort,ite_eq_left (h _),ite_eq_right he,hn] at hm hd
          exact List.mem_append.mpr (Or.inr (prepend_mem f P q k _ _ _ _ hc' t ht hn
            (Nat.le_of_succ_le_succ hm) (Nat.le_of_succ_le_succ hd)))
    · obtain ⟨b,hb⟩ := not_forall.mp h
      obtain ⟨l,hl,hc⟩ := ih (reply q (!b)) (keep P q (!b)) m d
      exact ⟨prepend q (!b) l,by simpa [prepend] using hl,
        forced f P q k _ _ _ _ hc (by simpa using hb)⟩

#print axioms cover_exists
end AspisE2E.F2Average.Routing
