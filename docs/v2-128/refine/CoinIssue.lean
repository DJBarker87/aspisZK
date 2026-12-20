import P10.Sequential

namespace V2.Refine.OnlineProof
open V2.Sound V2.Sound.RO V2.Sound.RO.Exchange
open V2.Sound.RO.Exchange.Strict V2.Sound.RO.Exchange.Strict.Sequential
open V2.Sound.RO.Exchange.Strict.Run
open scoped Classical V2.Sound.Concrete
noncomputable section
set_option autoImplicit false
variable {Q : ℕ} {e : Fin orderF ≃ F} {t : Trace} {l : List (Fin Q)}

def Fresh (t : Trace) (a : Fin Q) (x : Bytes) (y : Digest) :=
  entry t a = some (x,y) ∧ (beforeRead t a).lookup x = none

/-- Distinct inputs requesting the same reservation would compete for its first use. -/
def Uncontested (e : Fin orderF ≃ F) (t : Trace) (Q : ℕ) :=
  ∀ (a b : Fin Q) (r : Reservoir e Q), route e t a = some r → route e t b = some r →
    input t a = input t b

theorem earlier_mem {a b : Fin Q} {x : Bytes}
    (sz : t.length = Q) (lt : b < a) (same : input t b = x) :
    (beforeRead t a).lookup x ≠ none := by
  have diff : Q-(b.val+1) = Q-a.val+(a.val-(b.val+1)) := by omega
  unfold input entry at same
  rw [diff,← List.drop_drop] at same
  change (((beforeRead t a).drop _).head?.getD ([],0)).1 = x at same
  intro empty
  cases hv : ((beforeRead t a).drop (a.val-(b.val+1))).head? with
  | none =>
    have size := List.head?_eq_none_iff.mp hv
    have bound := congrArg List.length size
    simp only [beforeRead,List.length_drop,List.length_nil] at bound
    omega
  | some v =>
    rw [hv] at same
    have mem := List.mem_of_mem_drop (List.mem_of_mem_head? hv)
    exact (bne_iff_ne.mp (List.lookup_eq_none_iff.mp empty v mem)) same.symm

theorem issue_probe {a pos : Fin Q} {i : Test} {k : Fin (v2 e i).count}
    {j : Fin (width i)} {x : Bytes} {y : Digest}
    (ok : issue e t x a (pos,⟨i,k,j⟩) y) :
    probe e t pos i k j = some y := by
  have unique {b : Fin Q} {z w} (h : issue e t z b (pos,⟨i,k,j⟩) w) : w = y := by
    have used {n : Fin Q} (hn : assignment e t n = some (pos,⟨i,k,j⟩)) :
        route e t n = some (pos,⟨i,k,j⟩) ∧ ∀ m, m < n → route e t m ≠ route e t n := by
      unfold assignment at hn
      split at hn
      · contradiction
      next no => exact ⟨hn,fun m lt eq => no ⟨m,lt,eq⟩⟩
    obtain ⟨ra,ua⟩ := used ok.2.2
    obtain ⟨rb,ub⟩ := used h.2.2
    rcases lt_trichotomy a b with lt|rfl|gt
    · exact False.elim (ub a lt (ra.trans rb.symm))
    · exact (Prod.mk.inj (Option.some.inj (h.1.symm.trans ok.1))).2
    exact False.elim (ua b gt (rb.trans ra.symm))
  have hit (z : Bytes) (ex : ∃ w b, issue e t z b (pos,⟨i,k,j⟩) w) :
      squeeze e t z (pos,⟨i,k,j⟩) = some y := by
    rw [squeeze,dite_eq_left ex,unique ex.choose_spec.choose_spec]
  unfold probe
  split
  next h =>
    obtain ⟨w,hw⟩ := h.choose_spec
    apply hit
    exact by_contra (fun no => by rw [(unmatched _ _ _ _).mpr no] at hw; contradiction)
  next h => exact False.elim (h ⟨x,y,hit x ⟨y,a,ok⟩⟩)

theorem routed_probe {a pos : Fin Q} {i : Test} {k : Fin (v2 e i).count}
    {j : Fin (width i)} {x : Bytes} {y : Digest} {r n : ℕ}
    (sz : t.length = Q) (uniq : Uncontested e t Q) (fresh : Fresh t a x y) (lt : pos < a)
    (loc : locate (beforeRead t a) (digest x 0) 0 8 = some (pos.val,r,n))
    (addr : slot e r (x.drop 32) n = some ⟨i,k,j⟩) :
    probe e t pos i k j = some y := by
  have dest : route e t a = some (pos,⟨i,k,j⟩) := by
    simp only [route,fresh.1,loc,addr,Option.bind_eq_bind,Option.bind_some,
      dite_eq_left (show pos.val < a.val from lt)]
  apply issue_probe (x := x) (a := a)
  refine ⟨fresh.1,fresh.2,?_⟩
  unfold assignment
  split
  next conflict =>
    obtain ⟨b,earlier,eq⟩ := conflict
    have same := uniq b a _ (eq.trans dest) dest
    rw [show input t a = x by rw [input,fresh.1]; rfl] at same
    exact False.elim (earlier_mem sz earlier same fresh.2)
  exact dest

#print axioms earlier_mem
#print axioms issue_probe
#print axioms routed_probe
end
end V2.Refine.OnlineProof
