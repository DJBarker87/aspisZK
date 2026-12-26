import StopSlots

namespace V2.Refine.OnlineProof
open V2.Sound V2.Sound.RO V2.Sound.RO.Exchange
open V2.Sound.RO.Exchange.Strict V2.Sound.RO.Exchange.Strict.Sequential
open V2.Sound.RO.Exchange.Strict.Run
open scoped Classical V2.Sound.Concrete
noncomputable section
set_option autoImplicit false
variable {Q : ℕ} {e : Fin orderF ≃ F} {t : Trace} {l : List (Fin Q)}

def truncated (t : Trace) (d : Digest) (last : Fin 8) (j : Fin 8) :=
  if j ≤ last then scanWord t d j else none

/-- These tests concern the issued words, without any reference to reservations. -/
structure StopsValid (e : Fin orderF ≃ F) (t : Trace) (b : Script Q) (s : Stops) : Prop where
  retry : ∀ k j, j ≤ s.outside k → ∃ v, retryWord t (absorbed t b 27) k j = some v ∧
    (RO.reduce e v ∈ Record.excluded ↔ j < s.outside k)
  lines : ∃ q : Sample, Partial.scan 64 (Partial.unpack
    (truncated t (absorbed t b 34) s.scan)) ∅ = some q.val

theorem retry_result {n : ℕ} (v : Fin n → Option Digest) (last : Fin n)
    (test : ∀ j ≤ last, ∃ y, v j = some y ∧ (RO.reduce e y ∈ Record.excluded ↔ j < last)) :
    ∃ y, v last = some y ∧ ∃ h : RO.reduce e y ∉ Record.excluded,
      Partial.outside Record.excluded (RO.reduce e) n v = some ⟨RO.reduce e y,h⟩ := by
  induction n with
  | zero => exact Fin.elim0 last
  | succ n ih =>
    obtain ⟨u,hu,good⟩ := test 0 (Fin.zero_le _)
    rw [Partial.outside,hu,Option.bind_eq_bind,Option.bind_some]
    cases last using Fin.cases with
    | zero =>
      have miss := mt good.mp (lt_irrefl _)
      exact ⟨u,hu,miss,dite_eq_right miss⟩
    | succ i =>
      rw [dite_eq_left (good.mpr (Fin.succ_pos i))]
      exact ih (Fin.tail v) i (fun j le => by
        simpa only [Fin.tail,Fin.succ_lt_succ_iff] using test j.succ (Fin.succ_le_succ_iff.mpr le))

theorem extend_scan {J : Type} {n : ℕ} {a b : Fin n → Option J} {u w : Finset J}
    (ext : ∀ i y, a i = some y → b i = some y)
    (ok : Partial.scan n a u = some w) : Partial.scan n b u = some w := by
  induction n generalizing u with
  | zero => exact ok
  | succ n ih =>
    rw [Partial.scan] at ok ⊢
    by_cases h : u.card = 21
    · simpa only [h,↓reduceIte] using ok
    rw [ite_eq_right h] at ok ⊢
    cases hx : a 0 with
    | none => simp [hx] at ok
    | some v =>
      rw [hx] at ok
      rw [ext 0 v hx]
      exact ih (fun i => ext i.succ) ok

variable {x c pub : Bytes} {s : Stops} {z : Digest} {log : Recorded t e l}
variable (ord : OrderedStates t Q) (uniq : Uncontested e t Q)
  (ok : parseProof t (script log) x c s pub = some z)

include ord uniq ok

theorem query_read {q : Sample}
    (hit : Partial.scan 64 (Partial.unpack (truncated t (absorbed t (script log) 34) s.scan))
        ∅ = some q.val) :
    readStream e t (script log .queries 0).pos .queries (fun _ => q) := by
  apply extend_scan _ hit
  intro i y h
  unfold Partial.unpack at h ⊢
  generalize (finProdFinEquiv (m := 8) (n := 8)).symm i = a at h ⊢
  dsimp only at h ⊢
  unfold truncated at h
  split at h
  next le => rw [scan_slots ord uniq ok a.1 le]; exact h
  contradiction

theorem retry_read (valid : StopsValid e t (script log) s) :
    ∃ v, readStream e t (script log .ood 0).pos .ood v := by
  have hit (k : Fin 3) : ∃ y, Partial.outside Record.excluded (RO.reduce e) 16
      (probe e t (script log .ood 0).pos .ood k) = some y := by
    obtain ⟨u,_,h,eq⟩ := retry_result (e := e) (probe e t (script log .ood 0).pos .ood k)
      (s.outside k) (by
        intro j le
        rw [retry_slots ord uniq ok k j le]
        exact valid.retry k j le)
    exact ⟨_,eq⟩
  exact ⟨fun k => (hit k).choose,fun k => (hit k).choose_spec⟩

#print axioms retry_result
#print axioms extend_scan
#print axioms query_read
#print axioms retry_read
end
end V2.Refine.OnlineProof
