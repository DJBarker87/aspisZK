import Priv.P11.Payment
import Priv.P7.Sampling

noncomputable section
namespace V2.ZK.StrictRank
open PMF Hybrid Hybrid.Lazy Honest LinearMap Sound.IOP Sound.RO
open scoped Classical V2.Sound.Concrete
local notation "M" => V2.Sound.M
local notation "F" => V2.Sound.F
local notation "G" => V2.Sound.G
local instance : NeZero orderF := ⟨Fintype.card_ne_zero⟩
set_option autoImplicit false
set_option maxRecDepth 2048
set_option synthInstance.maxSize 4096
variable {Z : Type} (s : Payment.Statement) (e : Fin orderF ≃ F) (node : Sound.Line₁ → M)
  (D : Geometry M F G) (f : Trial.Family s D) (v : ValidTrace (Payment.relation s D))
  (enc : List Reason → Trial.Pool → Decode M F Z) (err : List Reason → Bool → PMF Z)
  (bad : List Reason → PMF Z)
local notation "d" => Trial.model e node
local notation "pub" => publicData d
local notation "priv" => data d (Payment.relation s D) (Trial.payment s e node D f) v
local notation "μ" => uniformOfFintype Trial.Pool
local notation "g" => check e node

attribute [local irreducible] Trial.model check

theorem stopped :
    Close (PrivateDraws.hashed e pub (trialProjection e node) priv enc err bad μ g 8 [])
      (retry μ g (simulated pub enc err) 8 []) samplingCost := by
  let a := actual pub priv enc err
  let b := simulated pub enc err
  have pass : ∀ rs i t, g i = .inr t → Close (a rs (some t)) (b rs (some t)) 0 := by
    intro rs i t hit
    cases t with
    | none => exact Close.same _
    | some j =>
      have z := zeroLoss s e node D f v i
      unfold publicationLoss at z
      rw [hit] at z
      obtain ⟨⟨_,_,rank,ok⟩,_,_,rfl⟩ := (publishes e node i j).mp hit
      have sub : range (d i).pub.trace ≤ range (d i).full :=
        fun _ ⟨x,hx⟩ => ⟨(d i).free x,hx⟩
      have tr : (priv i).offset ∈ range (pub i).trace := by
        change (d i).full v.val ∈ range (d i).pub.trace
        rw [Submodule.eq_of_le_of_finrank_eq sub rank]
        exact ⟨_,rfl⟩
      exact (tape_bound (pub i) (priv i) (enc rs i) tr ok).mono (le_of_eq z)
  have middle := retry_bound μ g a b (fun _ => 0) (fun _ => le_rfl)
    (e := 0) le_rfl (by simp [avg]) (fun _ => Close.same _) pass 8 []
  simp only [mul_zero,add_zero] at middle
  have cmp := PrivateDraws.independentBlocks e pub (trialProjection e node) priv enc err bad μ g
  simpa only [b,samplingCost,add_zero] using cmp.trans middle

#print axioms stopped
end V2.ZK.StrictRank
