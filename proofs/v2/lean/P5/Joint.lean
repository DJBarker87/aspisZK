import P7.Pencil
import P5.Basis
import P5.Directions

open scoped Classical V2.Sound.Concrete
noncomputable section
namespace V2.ZK.Hybrid.Lazy
open PMF Honest V2.Sound.IOP V2.Sound.RO LinearMap

local notation "M" => V2.Sound.M
local notation "F" => V2.Sound.F
local notation "G" => V2.Sound.G
local instance : NeZero orderF := ⟨Fintype.card_ne_zero⟩

variable {t : ℕ} (e : Fin orderF ≃ F) (k : Fin t) (j : Fin 4 ↪ Fin t)
variable (setup : ({i : Fin t // i ≠ k} → Digest) → Honest.Tape M F V2.Sound.Record.excluded)
set_option autoImplicit false
variable (air : V2.Sound.IOP.Relation M F)
variable (c : Honest.Computation (setup ∘ Honest.other k) air)

/-- The opening map and the coefficient of eta are indexed by the
remaining words. All assertions on offsets are restricted to passing
trials with independent helper columns. -/
structure Perturbation where
  two : (2 : F) ≠ 0
  terminal : ({i : Fin t // i ≠ k} → Digest) → V F 600 →ₗ[F] F
  vanish : ∀ r, (setup r).ready → range (setup r).joint.spare ≤ ker (terminal r)
  unit : ∀ r, (setup r).ready →
    ∃ z : V F 280, positive z = 0 ∧ terminal r ((setup r).joint.selected z) = 1
  slope : ValidTrace air → V M 8250 → ∀ r : ({i : Fin t // i ≠ k} → Digest),
    (setup r).joint.balanced (setup r).balance →ₗ[F] V F 270
  offset : ∀ v x i, (setup (other k i)).ready → ¬(Helpers.singular (uniformOfFintype (Draws t)) (pairDraws e j)) i →
    c.batch v i x ∈ range (setup (other k i)).joint.whole ∧ (setup (other k i)).balance (c.batch v i x) = 0
  affine : ∀ v x i, (setup (other k i)).ready → ¬(Helpers.singular (uniformOfFintype (Draws t)) (pairDraws e j)) i →
    c.linear v i x = maskPart (setup (other k i)).joint (setup (other k i)).balance +
      value e k i • slope v x (other k i)

theorem simultaneous (d : Perturbation e k j setup air c) :
    ∃ L : ValidTrace air → V M 8250 → ({i : Fin t // i ≠ k} → Digest) → Module.End F (V F 270),
    ∀ v x i, (setup (other k i)).ready → ¬(Helpers.singular (uniformOfFintype (Draws t)) (pairDraws e j)) i →
      Directions (setup ∘ Honest.other k) air c v i x (value e k i) (L v x (other k i)) := by
  have right (r : ({i : Fin t // i ≠ k} → Digest)) (h : (setup r).ready) :=
    variation _ (setup r).balance (d.terminal r) d.two h.2.2.2 (d.vanish r h) (d.unit r h)
  refine ⟨fun v x r => if h : (setup r).ready then
    (d.slope v x r).comp (right r h).choose else 0,?_⟩
  intro v x i h ok
  have h' : (setup (other k i)).ready := h
  obtain ⟨rep,bal⟩ := d.offset v x i h ok
  obtain ⟨clear,one⟩ := (right (other k i) h').choose_spec
  refine ⟨rep,bal,(right (other k i) h').choose,clear,?_⟩
  rw [d.affine v x i h ok]
  apply LinearMap.ext
  intro y
  have unitEq := LinearMap.congr_fun one y
  simp only [LinearMap.comp_apply,LinearMap.id_apply] at unitEq
  simp only [LinearMap.comp_apply,LinearMap.add_apply,LinearMap.smul_apply,LinearMap.id_apply,
    dif_pos h',add_comm]
  exact congrArg (· + value e k i • d.slope v x (other k i) ((right (other k i) h').choose y)) unitEq

variable {m n a q Q : ℕ} {B K S Z View E : Type} [Fintype B] [Nonempty B]
  (h : History K radix a)
  (encode : List Reason → (Draws t) → Decode M F Z) (error : List Reason → Bool → PMF Z)

theorem joint (cert : Certificate (uniformOfFintype (Draws t)) (setup ∘ Honest.other k) E G)
    (pert : Perturbation e k j setup air c)
    (hq : Q ≤ 2^96) (hn : n ≤ m) (hm : m ≤ internal) (budget : a + q ≤ Q+1)
    (s : Z → Session K S View radix n q)
    (prover : ValidTrace air → Circuit K S View B Z radix n m q)
    (shared : ∀ v, (prover v).publicView = s)
    (d : ∀ v b, Wiring (prover v) b) (failure : PMF Z)
    (blocks : ∀ v, Close ((uniformOfFintype B).map (prover v).observe)
      (rows (twice e radix) (supply (publicData (setup ∘ Honest.other k)) (data (setup ∘ Honest.other k) air c v)
        encode error (uniformOfFintype (Draws t)) (guard (setup ∘ Honest.other k)) failure) reserve []) (tail radix))
    (v : ValidTrace air) (test : View → PMF Bool) :
    9387089/10000000 < chance (uniformOfFintype (Draws t)) (fun i => guard (setup ∘ Honest.other k) i = .inr (some i)) ∧
    yes (retry (uniformOfFintype (Draws t)) (guard (setup ∘ Honest.other k)) (fun _ t => PMF.pure t.isNone) 8 []) < 1992/10^13 ∧
    |yes ((experiment (execute h (prover v))).bind test) -
      yes ((simulator h (setup ∘ Honest.other k) (uniformOfFintype (Draws t)) encode error s).bind test)| < (2 : ℝ) ^ (-130.9998 : ℝ) := by
  obtain ⟨pub,live,exhaust⟩ := publication (uniformOfFintype (Draws t)) (setup ∘ Honest.other k) cert
  obtain ⟨L,dirs⟩ := simultaneous e k j setup air c pert
  have hf := congrArg (fun z : ℚ => (z : ℝ)) f_size
  dsimp only [V2.Sound.base] at hf
  push_cast at hf
  exact ⟨pub,exhaust,privacy h (setup ∘ Honest.other k) air c (uniformOfFintype (Draws t)) (other k) (value e k)
    (Helpers.singular (uniformOfFintype (Draws t)) (pairDraws e j)) encode error
    (by unfold radix; rw [Nat.cast_pow,Nat.cast_ofNat]) hf hq hn hm budget e live
    (basis e j) (fresh e k) L dirs s prover shared d failure blocks v test⟩

#print axioms simultaneous
#print axioms joint
end V2.ZK.Hybrid.Lazy

namespace V2.ZK.Hybrid.Lazy
open PMF Honest Honest.Trial V2.Sound.IOP V2.Sound.RO LinearMap
open scoped Classical V2.Sound.Concrete
local notation "M" => V2.Sound.M
local notation "F" => V2.Sound.F
local notation "G" => V2.Sound.G
local instance : NeZero orderF := ⟨Fintype.card_ne_zero⟩

variable {m n a q Q : ℕ} {B K S Z View E : Type} [Fintype B] [Nonempty B]
  (h : History K radix a)
  (e : Fin orderF ≃ F) (node : V2.Sound.Line₁ → M)
attribute [local irreducible] Concrete.blocks pointsOf Trial.remaining
local notation "d" => Trial.model e node
local notation "μ" => uniformOfFintype Trial.Pool

/- The privacy comparison also covers histories ending in an early scan error.
The four chains are needed only for the publication inequalities. -/
set_option maxRecDepth 2048 in
theorem jointV2
    (lines : Screen μ M E 21 128520 (1/(2097152-20)))
    (trace : Screen μ M E 65 15870 ((Rate.density : ℝ)/(V2.Sound.base : ℝ)))
    (helper : Screen μ F E 18 47770 (V2.Sound.accepted : ℝ))
    (mask : Screen μ F E 18 70386 (V2.Sound.accepted : ℝ))
    (hl : Honest.Chain lines) (ht : Honest.Chain trace)
    (hh : Honest.Chain helper) (hm : Honest.Chain mask)
    (minors : ∀ i, (d i).circle ≠ none → (d i).scan ≠ none →
      ¬Honest.Chain.fails lines i → ¬Honest.Chain.fails trace i →
      ¬Honest.Chain.fails helper i → ¬Honest.Chain.fails mask i →
      ¬Helpers.singular μ (helpers e) i → Minors (d i) G)
    (air : Relation M F) (c : Computation d air) (v : ValidTrace air)
    (slope : V M 8250 → ∀ r : Rest, (Concrete.blocks (pointsOf e node r)).balanced
      Concrete.balance →ₗ[F] V F 270)
    (offset : ∀ x (i : Pool), (d i).ready → ¬Helpers.singular μ (helpers e) i →
      c.batch v i x ∈ range (d i).joint.whole ∧ Concrete.balance (c.batch v i x) = 0)
    (affine : ∀ x (i : Pool), (d i).ready → ¬Helpers.singular μ (helpers e) i →
      c.linear v i x = maskPart (Concrete.blocks (pointsOf e node (Trial.remaining i))) Concrete.balance +
        value e 21 i.2 • slope x (Trial.remaining i))
    (encode : List Reason → Pool → Decode M F Z) (error : List Reason → Bool → PMF Z)
    (failure : List Reason → PMF Z)
    (s : Z → Session K S View radix n q)
    (hn : n ≤ m) (limit : m ≤ internal) (budget : a + q ≤ Q+1)
    (prover : Circuit K S View B Z radix n m q)
    (shared : prover.publicView = s) (wiring : ∀ b, Wiring prover b)
    (observe : (uniformOfFintype B).map prover.observe =
      digests d (trialProjection e node) air c μ encode error e failure v) :
    9387089/10000000 < chance μ (fun i => guard d i = .inr (some i)) ∧
    yes (retry μ (guard d) noPublication 8 []) < 1992/10^13 ∧
    Close (experiment (execute h prover)) (simulator h d μ encode error s)
      (min 1 (charge Q radix orderF)) := by
  have same : trial e d = d := by
    funext w
    simp only [Trial.trial,Trial.model,Concrete.attempt]
  have bound := Trial.publication e d lines trace helper mask hl ht hh hm (helpers e)
  rw [same] at bound
  obtain ⟨pub,abort⟩ := bound minors
  obtain ⟨L,dirs⟩ := pencils e node air c v slope offset affine
  exact ⟨pub,abort,stoppedPrivacy h e node air encode error failure s c v L dirs
    hn limit budget prover shared wiring observe⟩

#print axioms jointV2
end V2.ZK.Hybrid.Lazy
