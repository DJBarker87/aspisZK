import Frames10

namespace V2.Prover10.Frames
open Aeneas Aeneas.Std AspisV2Prover V2.Sound V2.Sound.RO V2.Sound.RO.Exchange
open V2.Prover9 V2.ProverRefine2 V2.ProverRefine3 V2.ProverRefine4 V2.Prover8.Witness
open V2.ZK3.Honest.Trial V2.ZK3.StrictRank aspis_core.field.decic
open scoped Classical V2.Sound.Concrete
noncomputable section
set_option maxRecDepth 4096
set_option maxHeartbeats 700000
attribute [local irreducible] fm atLine cert certSumcheckTrace msg fold part

variable {a : Record} {O : Oracle} (reads : Reads a O) (f u : Series)
include reads

theorem previous (k : ℕ) (hk : k < 6) (good : ∀ j < k, chunk a f u j = part j) :
    certSumcheckTrace O f u (a.state 1) k hk.le =
      (a.state (k+1),written k,folded a f k,folded a u k) := by
  induction k with
  | zero => rw [certSumcheckTrace_zero,written,folded,folded]
  | succ k ih =>
    rw [step,ih (by omega) (fun i hi => good i (by omega))]
    have keyEq : absorb (a.state (k+1)) (50+k) (part k) = key a (k+1) := by
      rw [key,ite_eq_right (by omega),Nat.add_sub_cancel,show 49+(k+1) = 50+k by omega]
    have m := good k (by omega)
    unfold chunk at m
    obtain ⟨h1,h2,h3⟩ := reads (k+1) hk
    simp only [m,keyEq,h1,h2,h3,written,folded,draw]

omit reads in
private theorem separate {x y v w : Bytes} (hv : v.length = 80) (hw : w.length = 80)
    (e : x ++ v = y ++ w) : x = y ∧ v = w := by
  have l := congrArg List.length e
  rw [List.length_append,List.length_append,hv,hw] at l
  have len : x.length = y.length := by omega
  have ex := congrArg (List.take x.length) e
  simp only [List.take_left] at ex
  rw [len,List.take_left] at ex
  subst x
  exact ⟨rfl,List.append_cancel_left e⟩

theorem exact_frames (k : ℕ) (hk : k ≤ 6) :
    (certSumcheckTrace O f u (a.state 1) k hk).2.1 = written k ↔
      ∀ j < k, chunk a f u j = part j := by
  induction k with
  | zero => simp [certSumcheckTrace_zero,written]
  | succ k ih =>
    rw [step,written]
    dsimp only
    constructor
    · intro eq
      obtain ⟨prev,last⟩ := separate (msg_len ..) (size k) eq
      have earlier := (ih (by omega)).mp prev
      rw [previous reads f u k hk earlier] at last
      intro j hj
      by_cases e : j = k
      · subst j; exact last
      · exact earlier j (by omega)
    · intro h
      rw [previous reads f u k hk (fun j hj => h j (by omega))]
      exact congrArg (written k ++ ·) (h k (by omega))

omit reads in
theorem complete : written 6 = cert := by
  simp only [written,part,cert,List.flatten_cons,
    List.flatten_nil,List.append_assoc,List.append_nil,List.nil_append]

def vector : Series := fun j => if hj : j < 64 then absG (fm ⟨j,hj⟩) else 0
def weights (r : ReplayIn) (lam : F) : Series := fun j =>
  (∑ k : Fin 8, dualRawWeightG (xs r) (zs r) k.val j (pair r 0) (pair r 1) *
      algebraMap F G (absF r.kappa ^ k.val)) +
  algebraMap F G lam * (∑ i : Fin 21, algebraMap F G (absF r.rho ^ i.val) *
      algebraMap M G (V2.ZK3.Concrete.line (replayNode (Exchange.line (atLine i)).val) j 6))

omit reads in
theorem six_iff {t : Tape} (h : Reads a t.O) (r : ReplayIn) (rel query : Decic)
    (hs : r.state = a.state 0) (hc : decicBytes rel ++ decicBytes query = a.claims) :
    @rounds t r rel query = cert ↔ Checks a vector (weights r (draw a 0)) := by
  obtain ⟨h1,h2,h3⟩ := h 0 (by decide)
  change t.O (absorb (a.state 0) 49 a.claims) = a.digest 0 at h1
  unfold absorb at h1
  unfold child at h2 h3
  unfold rounds
  rw [hs,hc]
  dsimp only
  rw [h1,h2,h3,← complete]
  exact exact_frames h vector (weights r (draw a 0)) 6 le_rfl

#print axioms previous
#print axioms exact_frames
#print axioms complete
#print axioms six_iff
end
end V2.Prover10.Frames
