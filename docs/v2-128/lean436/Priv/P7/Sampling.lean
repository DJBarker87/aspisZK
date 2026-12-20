import P7.Points
import Priv.P7.Balance
import Priv.P8.SeedSchedule
import P5.Basis

noncomputable section
namespace V2.ZK.Hybrid.Lazy
open PMF Honest V2.Sound.IOP V2.Sound.RO LinearMap Module
open scoped Classical V2.Sound.Concrete
local notation "M" => V2.Sound.M
local notation "F" => V2.Sound.F
local notation "m₀" => V2.Sound.Record.excluded
local instance : NeZero orderF := ⟨Fintype.card_ne_zero⟩

def trialProjection (e : Fin orderF ≃ F) (node : Sound.Line₁ → M) (i : Trial.Pool) :
    PrivateDraws.Projection ((Trial.model e node i).pub) where
  project := Concrete.corrected (Trial.pointsOf e node (Trial.remaining i))
  fixes y := by
    apply Subtype.ext
    let p := Trial.pointsOf e node (Trial.remaining i)
    change y.val - Concrete.adjust (Concrete.balance ((Concrete.blocks p).random y.val)) = y.val
    rw [show Concrete.balance ((Concrete.blocks p).random y.val) = 0 from y.property,
      map_zero,sub_zero]

variable {A E Z : Type} [Fintype A] (draw : A → Honest.Tape M F m₀)
  (proj : ∀ i, PrivateDraws.Projection (publicData draw i))
  (air : Relation M F) (c : Computation draw air) (p : PMF A)
  (other : A → E) (eta : A → F) (fail : A → Prop)
  (encode : List Reason → A → Decode M F Z) (error : List Reason → Bool → PMF Z)
  (e : Fin orderF ≃ F) (failure : List Reason → PMF Z)
  (v : ValidTrace air)

def digests := experiment (PrivateDraws.seeded e (publicData draw) proj (data draw air c v)
  encode error failure p (guard draw))

def samplingCost := tail radix + 8*3072*rejected radix orderF^2

theorem stopped
    (basis : avg p (fun i => if fail i then 1 else 0) ≤ 2 * atom radix orderF)
    (fresh : ∀ g : E → F, avg p (fun i => if g (other i) = eta i then 1 else 0) ≤ atom radix orderF)
    (L : V M 8250 → E → Module.End F (V F 270))
    (dirs : ∀ x i, (draw i).ready → ¬fail i →
      Directions draw air c v i x (eta i) (L x (other i))) :
    Close (digests draw proj air c p encode error e failure v)
      (retry p (guard draw) (simulated (publicData draw) encode error) 8 [])
      (samplingCost + 8 * (272 * atom radix orderF)) := by
  let pub := publicData draw
  let priv : ∀ a, Private (pub a) := data draw air c v
  let lossAt := publicationLoss pub priv (guard draw)
  have rare : avg p lossAt ≤ 272 * atom radix orderF := by
    refine publication_bound p other eta fail _ _ _ basis fresh
      (fun x r => pencil (L x r)) (fun x r => (pencil_spec _).1) ?_
    intro x i j hit good bad
    obtain ⟨ready,rfl⟩ := (publishes draw i j).mp hit
    obtain ⟨hb,hz,D,fixed,matrix⟩ := dirs x i ready good
    have spec := (pencil_spec (L x (other i))).2
    refine ⟨spec.1,Classical.byContradiction fun nz => bad ⟨hb,hz,D,fixed,?_⟩⟩
    change finrank F (range ((c.linear v i x).comp D)) = 270
    rw [matrix]
    exact spec.2 _ nz
  have nn (a) : 0 ≤ lossAt a := by
    unfold lossAt publicationLoss
    split
    · exact loss_nonneg _ _
    · exact le_rfl
  have pass : ∀ rs a t, guard draw a = .inr t →
      Close (actual pub priv encode error rs (some t))
        (simulated pub encode error rs (some t)) (lossAt a) := by
    intro rs a t hit
    unfold lossAt publicationLoss
    rw [hit]
    cases t with
    | none => exact Close.same _
    | some i =>
      obtain ⟨⟨_,_,rank,ok⟩,rfl⟩ := (publishes draw a i).mp hit
      refine tape_bound (pub a) (priv a) (encode rs a) ?_ ok
      have sub : range (draw a).pub.trace ≤ range (draw a).full :=
        fun _ ⟨x,hx⟩ => ⟨(draw a).free x,hx⟩
      change (draw a).full v.val ∈ range (draw a).pub.trace
      rw [Submodule.eq_of_le_of_finrank_eq sub rank]
      exact ⟨_,rfl⟩
  have middle := retry_bound p (guard draw) (actual pub priv encode error)
    (simulated pub encode error) lossAt nn (by unfold atom; positivity) rare
    (fun _ => Close.same _) pass 8 []
  simp only [Nat.cast_ofNat,mul_zero,zero_add] at middle
  rw [digests]
  change Close (experiment (PrivateDraws.seeded e pub proj priv encode error failure p (guard draw))) _ _
  rw [PrivateDraws.seededLaw]
  exact (PrivateDraws.independentBlocks e pub proj priv encode error failure p (guard draw)).trans middle

#print axioms trialProjection
#print axioms stopped
end V2.ZK.Hybrid.Lazy
