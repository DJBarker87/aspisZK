import AspisRR151Bounds
import AspisRR149Fixture
import AspisRR150Reuse

set_option autoImplicit false
noncomputable section
namespace AspisRR.Round151
open AspisV8R19.MemoizedProgramLaw AspisV8R19.OracleResampling
open AspisV8PairedCommitment Round147 Round148 Round150.StableSelection
attribute [local instance] Classical.propDecidable
attribute [local irreducible] mean
section Generic
variable {I A O R Z C K V : Type} [DecidableEq I]

/-- All of round148's premises instantiate the new certificate at P=1,
with a constant selection and its identical stable extension. -/
theorem constant_selection_certificate
    [Fintype I] [Fintype A] [Nonempty A] [DecidableEq A]
    [Fintype C] [DecidableEq C] [Fintype K] [Nonempty K] [DecidableEq K]
    [Fintype V] [Nonempty V]
    (S : I → Prop) (default : A) (n B W : Nat)
    (pre : Program I A R) (p : (C → K) → Round146.Code I A O)
    (post : Option O → R → Program I A Z) (det : Option O → I → Option A)
    (bounded : ∀ c, Round146.Bounded n (p c))
    (valid : ∀ c, Round146.Valid (p c) (fun _ => False))
    (coverage : ∀ c H, Coverage S det (p c) H)
    (e : (V × (Fin B → A)) ≃ ((C → K) × ((I → A) × (Fin n → A))))
    (H : V → I → A)
    (baseline : ∀ x v, (e (x,v)).2.1 = H x)
    (coins : Set C) (slots : Set Nat)
    (split : ∀ x v w, Round141.SameRest coins slots
      (e (x,v)).1 (e (x,w)).1
      (Round141.extend default (e (x,v)).2.2) (Round141.extend default (e (x,w)).2.2))
    (ao : ∀ x, AddressOnlyOffAlias coins slots S (H x) p)
    (windows : I → List A)
    (mapCarrier : ∀ x (v : (Fin B → A)) i,
      Round139.Hidden S det
        (run S (H x) (Round141.extend default (e (x,v)).2.2) (p (e (x,v)).1)).2
        (Round139.freshCache S
          (run S (H x) (Round141.extend default (e (x,v)).2.2) (p (e (x,v)).1)).1) i →
      ∃ k, v k ∈ windows i)
    (budget : ∀ x (v : (Fin B → A)),
      ((eval (Round139.programmed det
        (run S (H x) (Round141.extend default (e (x,v)).2.2) (p (e (x,v)).1)).2 (H x))
        (post (run S (H x) (Round141.extend default (e (x,v)).2.2) (p (e (x,v)).1)).2
          (eval (H x) pre).2)).1.flatMap (fun r => windows r.1)).length ≤ W)
    (range : W < Fintype.card A) :
    PathCertificate S default n 1 pre p post det e H (fun _ _ => ())
      (fun _ _ => Finset.univ) (fun _ _ _ => Finset.univ)
      (fun _ _ => coins) (fun _ _ => slots) (fun _ => windows) (fun _ => W) := by
  refine ⟨bounded,valid,coverage,baseline,?_,?_,?_,?_,?_,?_,?_,?_⟩
  · intro x; exact (Finset.card_le_univ _).trans (by decide)
  · intro x l u j hj a; rfl
  · intros; rfl
  · intro x u v _; exact split x u v
  · exact within_addressOnly (fun _ _ => coins) (fun _ _ => slots)
      (fun x u => (e (x,u)).1) (fun x u => Round141.extend default (e (x,u)).2.2)
      (fun _ _ => ()) S H p (Round150.offAlias_within coins slots _ _ S H p ao)
  · intro x u i hi
    obtain ⟨j,hj⟩ := mapCarrier x u i hi
    exact ⟨j,Finset.mem_univ _,hj⟩
  · intro x u j; exact budget x u
  · intro j; exact range

/-- Round148 numerical bound, derived through the new integration. -/
theorem constant_selection_bound
    [Fintype I] [Fintype A] [Nonempty A] [DecidableEq A]
    [Fintype C] [DecidableEq C] [Fintype K] [Nonempty K] [DecidableEq K]
    [Fintype V] [Nonempty V]
    (S : I → Prop) (default : A) (n B W : Nat)
    (pre : Program I A R) (p : (C → K) → Round146.Code I A O)
    (post : Option O → R → Program I A Z) (det : Option O → I → Option A)
    (bounded : ∀ c, Round146.Bounded n (p c))
    (valid : ∀ c, Round146.Valid (p c) (fun _ => False))
    (coverage : ∀ c H, Coverage S det (p c) H)
    (e : (V × (Fin B → A)) ≃ ((C → K) × ((I → A) × (Fin n → A))))
    (H : V → I → A)
    (baseline : ∀ x v, (e (x,v)).2.1 = H x)
    (coins : Set C) (slots : Set Nat)
    (split : ∀ x v w, Round141.SameRest coins slots
      (e (x,v)).1 (e (x,w)).1
      (Round141.extend default (e (x,v)).2.2) (Round141.extend default (e (x,w)).2.2))
    (ao : ∀ x, AddressOnlyOffAlias coins slots S (H x) p)
    (windows : I → List A)
    (mapCarrier : ∀ x (v : (Fin B → A)) i,
      Round139.Hidden S det
        (run S (H x) (Round141.extend default (e (x,v)).2.2) (p (e (x,v)).1)).2
        (Round139.freshCache S
          (run S (H x) (Round141.extend default (e (x,v)).2.2) (p (e (x,v)).1)).1) i →
      ∃ k, v k ∈ windows i)
    (budget : ∀ x (v : (Fin B → A)),
      ((eval (Round139.programmed det
        (run S (H x) (Round141.extend default (e (x,v)).2.2) (p (e (x,v)).1)).2 (H x))
        (post (run S (H x) (Round141.extend default (e (x,v)).2.2) (p (e (x,v)).1)).2
          (eval (H x) pre).2)).1.flatMap (fun r => windows r.1)).length ≤ W)
    (range : W < Fintype.card A) :
    mean (fun c : C → K => mean (fun h : I → A =>
      Round146.score (HiddenEvent S det) (Round146.actual h pre (p c) post))) ≤
      (W:ℚ)*B/(Fintype.card A-(W:ℚ)) +
      Round149.mass (fun q : Round149.Space I A C K n =>
        Round146.Bad S q.2.1 (Round141.extend default q.2.2) pre (p q.1)) := by
  have cert := constant_selection_certificate S default n B W pre p post det bounded valid coverage
    e H baseline coins slots split ao windows mapCarrier budget range
  have b := Round151.actual_hidden_bound S default n 1 pre p post det e H (fun _ _ => ())
    (fun _ _ => Finset.univ) (fun _ _ _ => Finset.univ) (fun _ _ => coins) (fun _ _ => slots)
    (fun _ => windows) (fun _ => W) cert ((W:ℚ)*B/(Fintype.card A-(W:ℚ)))
    (div_nonneg (by positivity) (sub_nonneg.mpr (by exact_mod_cast range.le))) (by
      intro x u
      simp only [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul]
      apply le_of_eq
      ring)
  simpa only [Nat.cast_one,one_mul] using b

end Generic

namespace Original
open Round147.Original Round148.Original
local instance unitEquality : DecidableEq Unit := fun a b => Classical.propDecidable (a = b)

/-- The literal round147 ORIGINAL, with the complete old conjunction,
now an instance of the integrated theorem at constant selection and P=1. -/
theorem integrated : mean (fun c : Unit → A => mean (fun h : I → A =>
    Round146.score (HiddenEvent shared det) (Round146.actual h pre (honest c) post))) ≤ 45/56 := by
  have b := constant_selection_bound shared (0:A) 9 3 1 pre honest post det
    (fun c => bounded (c ())) (fun c => valid (c ())) (fun c h => coverage h (c ()))
    packing (fun x : Rest => x.1) (by intros; rfl) coins slots
    (fun x u v => rest_product x.2 u v) (fun x => address_only_off_alias x.1) windows
    (fun x u => window_map x.1 x.2 u) (fun x u => budget x.1 (u 0) (tape x.2 u)) (by norm_num)
  have ub := Round149.Original.union_bound
  norm_num at b
  exact (b.trans (add_le_add (le_refl _) ub)).trans (by norm_num)

theorem evaluated :
    mean (fun c : Unit → A => mean (fun h : I → A =>
      Round146.score (HiddenEvent shared det) (Round146.actual h pre (honest c) post))) = 1/8 ∧
    (1*(1*3/(8-1)):ℚ) = 3/7 ∧ ((1+2)/8:ℚ) = 3/8 ∧ ((0+0)/8:ℚ) = 0 ∧
    (3/7+3/8:ℚ) = 45/56 ∧ (1/8:ℚ) ≤ 45/56 :=
  ⟨actual_mass,by norm_num,by norm_num,by norm_num,by norm_num,by norm_num⟩
end Original

#print axioms constant_selection_certificate
#print axioms constant_selection_bound
#print axioms Original.integrated
#print axioms Original.evaluated
end AspisRR.Round151
