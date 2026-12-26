import Priv.P6.Attempts

noncomputable section
namespace V2.ZK.Hybrid.Lazy.PrivateDraws
open PMF
open scoped Classical V2.Sound.Concrete
local notation "M" => V2.Sound.M
variable {F W A R T : Type} [Field F] [Fintype F] {f : ℕ} [NeZero f]
  (e : Fin f ≃ F) (U : ℕ) [NeZero U] (pub : T → Public M F)
  (proj : ∀ i, Projection (pub i)) (priv : ∀ i, Private (pub i)) (encode : List R → T → Decode M F W)
  (error : List R → Bool → PMF W) (failure : List R → PMF W)
  (p : PMF A) (g : A → R ⊕ Option T)

def emit (rs : List R) (i : T) (x : V M 8250) (y : V F 3072) :=
  let P := pub i
  let D := priv i
  let z := coins (proj i) y
  encode rs i (P.trace x + D.offset)
    (P.O.openings P.B z + D.batch x,D.linear x z + D.constant x)

def raw : ℕ → List R → PMF W
  | 0,rs => error rs false
  | n+1,rs => stage e U (failure rs) fun x y => p.bind fun a =>
    match g a with
    | .inl r => raw n (rs ++ [r])
    | .inr none => error rs true
    | .inr (some i) => emit pub proj priv encode rs i x y

theorem lawStop [Fintype A] (n : ℕ) (rs : List R) :
    Close (raw e U pub proj priv encode error failure p g n rs)
      (retry p g (actual pub priv encode error) n rs) (n * charge U f) := by
  have pos : 0 ≤ charge U f := by unfold charge; positivity
  induction n generalizing rs with
  | zero =>
    rw [Nat.cast_zero,zero_mul]
    exact Close.same _
  | succ n ih =>
    rw [raw,retry,Nat.cast_succ,add_mul,one_mul,add_comm]
    apply (stageLaw _ _ _ _).trans
    simp only [bind_comm (uniformOfFintype (V F 3072)) p,
      bind_comm (uniformOfFintype (V M 8250)) p]
    apply constant
    intro a
    cases g a with
    | inl r =>
      simp only [bind_const]
      exact ih _
    | inr t =>
      cases t with
      | none =>
        simp only [bind_const]
        exact (Close.same _).mono (by positivity)
      | some i =>
        simp only [actual,terminal,realTape,← coinsLaw (proj i),bind_map,Function.comp_def]
        exact (Close.same _).mono (by positivity)

#print axioms lawStop
end V2.ZK.Hybrid.Lazy.PrivateDraws
