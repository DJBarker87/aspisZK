import Priv.P5.RawRows
import P4.Exact

open scoped Classical V2.Sound.Concrete
noncomputable section
namespace V2.ZK.Hybrid.Lazy.PrivateDraws
open PMF

variable {f U : ℕ} [NeZero f] [NeZero U] {K W : Type} [Fintype K] [Nonempty K]

def limited (e : Fin f ≃ K) (U : ℕ) [NeZero U] : ℕ → PMF (Option K)
  | 0 => PMF.pure none
  | n+1 => (sample e U).bind fun x => if x.isSome then PMF.pure x else limited e U n

theorem law (e : Fin f ≃ K) (k : Option K → PMF Bool) (n : ℕ) :
    yes ((limited e U n).bind k) =
      (1-rejected U f^n)*yes ((uniformOfFintype K).bind fun y => k (some y)) +
      rejected U f^n * yes (k none) := by
  induction n with
  | zero => simp [limited]
  | succ n ih =>
    rw [limited,bind_bind,once]
    simp only [Option.isSome_some,if_true,pure_bind,Option.isSome_none,Bool.false_eq_true,
      if_false,ih,pow_succ]
    ring

theorem close (e : Fin f ≃ K) (n : ℕ) :
    Close (limited e U n) ((uniformOfFintype K).map some) (rejected U f^n) := by
  intro k
  rw [law,bind_map]
  let b := (uniformOfFintype K).bind (fun y => k (some y))
  change |(1-rejected U f^n)*yes b + rejected U f^n*yes (k none) - yes b| ≤ _
  rw [show ∀ a b r : ℝ, (1-r)*a + r*b-a = r*(b-a) from fun a b r => by ring,
    abs_mul,abs_of_nonneg (by unfold rejected; positivity : 0 ≤ rejected U f^n)]
  have h := Close.one (k none) b PMF.pure
  rw [bind_pure,bind_pure] at h
  exact mul_le_of_le_one_right (by unfold rejected; positivity) h

theorem collectLaw (p : PMF (Option K)) {d : ℝ}
    (h : Close p ((uniformOfFintype K).map some) d)
    (k : List (Option K) → PMF W) (n : ℕ) (xs : List (Option K)) :
    Close (rows p k n xs) (rows ((uniformOfFintype K).map some) k n xs) (n*d) := by
  induction n generalizing xs with
  | zero => simpa [rows] using Close.same (k xs)
  | succ n ih =>
    rw [rows,rows]
    have r := mixture ((uniformOfFintype K).map some)
      (fun x => rows p k n (x::xs))
      (fun x => rows ((uniformOfFintype K).map some) k n (x::xs))
      (fun _ => n*d) (fun x => ih _)
    apply ((post h _).trans r).mono
    rw [avg,← Finset.sum_mul,mass,one_mul,Nat.cast_succ,add_mul,one_mul,add_comm]

def vector (p : PMF (Option K)) (n : ℕ) (fail : PMF W) (k : V K n → PMF W) :=
  rows p (fun xs => if h : ∃ y : V K n, xs = List.ofFn (some ∘ y) then k h.choose
    else fail) n []

theorem vectorLaw [Field K] (p : PMF (Option K)) {d : ℝ}
    (h : Close p ((uniformOfFintype K).map some) d)
    (n : ℕ) (fail : PMF W) (k : V K n → PMF W) :
    Close (vector p n fail k) ((uniformOfFintype (V K n)).bind k) (n*d) := by
  unfold vector
  refine Eq.mp (congrArg (fun z => Close _ z (n*d)) ?_) (collectLaw p h _ n [])
  rw [rows_pi]
  apply congrArg (PMF.bind _)
  funext y
  rw [List.append_nil]
  split
  · rename_i he
    apply congrArg k
    exact funext fun i => Option.some.inj (congrFun (List.ofFn_injective he.choose_spec.symm) i)
  · rename_i he
    exact (he ⟨y,rfl⟩).elim

local notation "M" => V2.Sound.M
local notation "p₀" => V2.Sound.p
local instance : NeZero p₀ := ⟨V2.Sound.prime_p.ne_zero⟩

def baseEquiv : Fin p₀ ≃ M := (ZMod.finEquiv p₀)

theorem baseLaw (n : ℕ) (fail : PMF W) (k : V M n → PMF W) :
    Close (vector (limited baseEquiv (2^31) 16) n fail k)
      ((uniformOfFintype (V M n)).bind k) (n / 2^496) := by
  have eq : rejected (2^31) p₀ ^ 16 = 1 / 2^496 := by
    rw [rejected,show 2^31 % p₀ = 1 by decide,Nat.cast_one,Nat.cast_pow,Nat.cast_ofNat,
      div_pow,one_pow,← pow_mul]
  rw [← mul_one_div,← eq]
  exact vectorLaw _ (close _ 16) _ _ _

#print axioms law
#print axioms close
#print axioms collectLaw
#print axioms vectorLaw
#print axioms baseLaw
end V2.ZK.Hybrid.Lazy.PrivateDraws
