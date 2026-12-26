import OrdinarySlots
import ReadStops

namespace V2.Refine.OnlineProof
open V2.Sound V2.Sound.RO V2.Sound.RO.Exchange
open V2.Sound.RO.Exchange.Strict V2.Sound.RO.Exchange.Strict.Sequential
open V2.Sound.RO.Exchange.Strict.Run
open scoped Classical V2.Sound.Concrete
noncomputable section
set_option autoImplicit false
variable {Q : ℕ} {e : Fin orderF ≃ F} {t : Trace} {l : List (Fin Q)}

theorem collected_all {n : ℕ} (f : Fin n → Option Digest) (ev : ∀ i, (f i).isSome) :
    (Online.collect e f).isSome := by
  rw [Online.collect,dite_eq_left ev]; rfl

theorem issued_all (D : IOP.Geometry M F G)
    (packing : Packing (v2 e) (IOP.Game D Record.excluded))
    (log : Recorded t e l) (i : Test) (ex : ∃ v, readStream e t (script log i 0).pos i v) :
    (Online.issued e D packing t log i).isSome := by
  rw [Online.issued,dite_eq_left ex]; rfl

theorem field_vector {n : ℕ} (v : Fin n → Option Digest) (h : ∀ i, (v i).isSome) :
    ∃ w : Fin n → F, ∀ i, ∃ y, v i = some y ∧ RO.reduce e y = w i :=
  ⟨fun i => RO.reduce e ((v i).get (h i)),fun i => ⟨_,(Option.some_get (h i)).symm,rfl⟩⟩

variable {x c pub : Bytes} {s : Stops} {z : Digest} {log : Recorded t e l}
variable (ord : OrderedStates t Q) (uniq : Uncontested e t Q)
  (ok : parseProof t (script log) x c s pub = some z)

include ord uniq ok

theorem grouped_read (valid : StopsValid e t (script log) s) (i : Test)
    (a : i ≠ .masked) (b : i ≠ .finalRounds) :
    ∃ v, readStream e t (script log i 0).pos i v := by
  cases i
  case ood => exact retry_read ord uniq ok valid
  case queries =>
    obtain ⟨q,hq⟩ := valid.lines
    exact ⟨_,query_read ord uniq ok hq⟩
  case masked => exact False.elim (a rfl)
  case finalRounds => exact False.elim (b rfl)
  case copy =>
    exact field_vector (e := e) (fun k => probe e t (script log .copy 0).pos .copy k (0 : Fin 1))
      (fun k => all_field_slots ord uniq ok .copy (by decide) (by decide) k (0 : Fin 1))
  case theta =>
    exact field_vector (e := e) (fun k => probe e t (script log .theta 0).pos .theta k (0 : Fin 1))
      (fun k => all_field_slots ord uniq ok .theta (by decide) (by decide) k (0 : Fin 1))
  case equality =>
    exact field_vector (e := e) (fun k => probe e t (script log .equality 0).pos .equality k (0 : Fin 1))
      (fun k => all_field_slots ord uniq ok .equality (by decide) (by decide) k (0 : Fin 1))
  case mu =>
    exact field_vector (e := e) (fun k => probe e t (script log .mu 0).pos .mu k (0 : Fin 1))
      (fun k => all_field_slots ord uniq ok .mu (by decide) (by decide) k (0 : Fin 1))
  case eta =>
    exact field_vector (e := e) (fun k => probe e t (script log .eta 0).pos .eta k (0 : Fin 1))
      (fun k => all_field_slots ord uniq ok .eta (by decide) (by decide) k (0 : Fin 1))
  case affineBatch =>
    exact field_vector (e := e) (fun k => probe e t (script log .affineBatch 0).pos .affineBatch k (0 : Fin 1))
      (fun k => all_field_slots ord uniq ok .affineBatch (by decide) (by decide) k (0 : Fin 1))
  case kappa =>
    exact field_vector (e := e) (fun k => probe e t (script log .kappa 0).pos .kappa k (0 : Fin 1))
      (fun k => all_field_slots ord uniq ok .kappa (by decide) (by decide) k (0 : Fin 1))
  case fold₀ =>
    exact field_vector (e := e) (fun k => probe e t (script log .fold₀ 0).pos .fold₀ k (0 : Fin 1))
      (fun k => all_field_slots ord uniq ok .fold₀ (by decide) (by decide) k (0 : Fin 1))
  case fold₁ =>
    exact field_vector (e := e) (fun k => probe e t (script log .fold₁ 0).pos .fold₁ k (0 : Fin 1))
      (fun k => all_field_slots ord uniq ok .fold₁ (by decide) (by decide) k (0 : Fin 1))
  case residual =>
    exact field_vector (e := e) (fun k => probe e t (script log .residual 0).pos .residual k (0 : Fin 1))
      (fun k => all_field_slots ord uniq ok .residual (by decide) (by decide) k (0 : Fin 1))
  case finalBatch =>
    exact field_vector (e := e) (fun k => probe e t (script log .finalBatch 0).pos .finalBatch k (0 : Fin 1))
      (fun k => all_field_slots ord uniq ok .finalBatch (by decide) (by decide) k (0 : Fin 1))

theorem reservations_read (valid : StopsValid e t (script log) s) (D : IOP.Geometry M F G)
    (packing : Packing (v2 e) (IOP.Game D Record.excluded)) (i : Test) :
    (Online.readCoins e D packing t log i).isSome := by
  by_cases a : i = .masked
  · subst i
    exact collected_all (e := e) (fun j : Fin 10 =>
      probe e t (script log .masked j.val).pos .masked j (0 : Fin 1))
      (fun k => all_field_slots ord uniq ok .masked (by decide) (by decide) k (0 : Fin 1))
  by_cases b : i = .finalRounds
  · subst i
    exact collected_all (e := e) (fun j : Fin 6 =>
      probe e t (script log .finalRounds j.val).pos .finalRounds j (0 : Fin 1))
      (fun k => all_field_slots ord uniq ok .finalRounds (by decide) (by decide) k (0 : Fin 1))
  have eq : Online.readCoins e D packing t log i = Online.issued e D packing t log i := by
    cases i <;> first | rfl | contradiction
  rw [eq]
  exact issued_all D packing log i (grouped_read ord uniq ok valid i a b)

#print axioms collected_all
#print axioms issued_all
#print axioms field_vector
#print axioms grouped_read
#print axioms reservations_read
end
end V2.Refine.OnlineProof
