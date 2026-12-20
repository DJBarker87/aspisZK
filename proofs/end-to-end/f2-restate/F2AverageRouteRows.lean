import F2AverageRouteCharge

/-! Across schedules of varying lengths at most M, one successful
informative test fixes a whole row, including all last-row aliases. -/
set_option autoImplicit false
noncomputable section
namespace AspisE2E.F2Average.Routing
open Classical F2Fac F2Reduction F2WitnessIdeal
open ManySpend.Multi (CompiledPayment)
open ManySpend.RrFix (fixedEntry)

def reject : Forecast := fun _ _ => false
def bounded (M : Nat) (P : Family) :=
  ∀ t, P t → ∀ n, t n = t (min n (M-1))

theorem routed_bounded (M : Nat) (cs : List CompiledPayment) (hn : 0 < cs.length)
    (h : cs.length ≤ M) (n : Nat) :
    routed cs hn n = routed cs hn (min n (M-1)) := by
  have he : fixedEntry cs.length hn n = fixedEntry cs.length hn (min n (M-1)) := by
    apply Fin.ext
    simp only [fixedEntry]
    omega
  unfold routed
  exact congrArg (fun i : Fin cs.length => serial cs[i]) he

def live (M : Nat) (P : Family) := (Finset.range M).filter fun n =>
  ∃ s t, P s ∧ P t ∧ s n ≠ t n

theorem live_subset (M : Nat) (P : Family) (q : Query) (b : Bool) :
    live M (keep P q b) ⊆ live M P := by
  intro n h
  obtain ⟨hn,s,t,hs,ht,he⟩ := Finset.mem_filter.mp h
  exact Finset.mem_filter.mpr ⟨hn,s,t,hs.1,ht.1,he⟩

theorem live_drop (M : Nat) (hM : 0 < M) (P : Family) (hp : bounded M P)
    (q : Query) (t : Table) (ht : P t) (h : hit t q = true) (ho : possible P q false) :
    (live M (keep P q true)).card < (live M P).card := by
  obtain ⟨s,hs,he⟩ := ho
  apply Finset.card_lt_card
  refine ⟨live_subset _ _ _ _,fun sub => ?_⟩
  have hh : q.2.publicInput = t q.2.note := of_decide_eq_true h
  have hm : min q.2.note (M-1) ∈ live M P := by
    refine Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega),s,t,hs,ht,?_⟩
    rw [← hp s hs,← hp t ht,← hh]
    intro hx
    exact Bool.noConfusion ((show hit s q = true from decide_eq_true hx.symm).symm.trans he)
  obtain ⟨_,a,b,ha,hb,hab⟩ := Finset.mem_filter.mp (sub hm)
  apply hab
  rw [← hp a ha.1,← hp b hb.1,← of_decide_eq_true ha.2,← of_decide_eq_true hb.2]

theorem errors_live {J : Type} (M : Nat) (hM : 0 < M) (t : Table) (p : Tree J)
    (P : Family) (hp : bounded M P) (ht : P t) :
    (effort reject t p P).2 ≤ (live M P).card := by
  induction p generalizing P with
  | done => exact Nat.zero_le _
  | kdf x k ih => exact ih _ _ hp ht
  | pub q k ih =>
    have h := ih (reply q (hit t q)) (keep P q (hit t q))
      (fun s hs => hp s hs.1) ⟨ht,rfl⟩
    have h' := h.trans (Finset.card_le_card (live_subset _ _ _ _))
    rw [effort]
    split
    · rename_i ho
      cases he : hit t q with
      | false => rw [he] at h'; exact h'
      | true =>
        rw [he] at h ho
        exact Nat.lt_of_le_of_lt h (live_drop M hM P hp q t ht he ho)
    · exact h'

#print axioms routed_bounded
#print axioms live_subset
#print axioms live_drop
#print axioms errors_live
end AspisE2E.F2Average.Routing
