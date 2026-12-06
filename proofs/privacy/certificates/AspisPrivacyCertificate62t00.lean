import AspisPrivacyCertificate62r1
import AspisPrivacyCertificate62s0

noncomputable section
open Classical
namespace PTOP.AspisPrivacyCertificate62
open PTOP.ComposeTerminal31P PTOP.ComposeFactor38P PTOP.ComposeFactor33P
open PTOP.AspisPrivacyCertificate50P PTOP.AspisPrivacyCertificate57cP PTOP.AspisPrivacyCertificate58cP
open PVSim PVSim.Causal PVSim.Prelude
open PrivacyGame PrivacyGame.Chain
open AspisV8R19.DuplexFrames AspisV8R19.SourceDuplexStep
attribute [local instance] Classical.propDecidable Classical.decEq
set_option autoImplicit false
set_option maxRecDepth 4096
set_option synthInstance.maxSize 4096
set_option maxHeartbeats 800000

/-- The finite set of leaves of a bounded query tree, independent of any law. -/
def treeLeaves62 {A O : Type} : {n : Nat} → Tree A State O n → Finset O
  | _,.done o => {o}
  | _,.skip t => treeLeaves62 t
  | _,.ask _ _ k => Finset.univ.biUnion (fun b => treeLeaves62 (k b))

/-- Pure remapping changes only the public output fields. -/
def mapTree62 {A O P : Type} (f : O → P) : {n : Nat} → Tree A State O n → Tree A State P n
  | _,.done o => .done (f o)
  | _,.skip t => .skip (mapTree62 f t)
  | _,.ask m a k => .ask m a (fun b => mapTree62 f (k b))

theorem fresh_map62 {A O P : Type} [Fintype A] (S : Finset A) (f : O → P) :
    ∀ {n : Nat} (t : Tree A State O n) (c : Cache A State) (u : Fin n → State) (sigma : ↥S → State),
    fresh S (mapTree62 f t) c u sigma =
      let r := fresh S t c u sigma
      ⟨f r.output,r.cache,r.reads,r.aliased⟩ := by
  intro n t
  induction t with
  | done o => intro c u sigma; rfl
  | skip t ih => intro c u sigma; exact ih c (Fin.tail u) sigma
  | ask m a k ih =>
    intro c u sigma
    simp only [mapTree62,fresh,ih]

theorem real_map62 {A O P : Type} [Fintype A] (f : O → P) :
    ∀ {n : Nat} (t : Tree A State O n) (h : A → State), real (mapTree62 f t) h = f (real t h) := by
  intro n t
  induction t with
  | done o => intro h; rfl
  | skip t ih => exact ih
  | ask m a k ih => intro h; exact ih (h a) h

theorem fresh_leaf_mem62 {A O : Type} [Fintype A] (S : Finset A) :
    ∀ {n : Nat} (t : Tree A State O n) (c : Cache A State) (u : Fin n → State) (sigma : ↥S → State),
    (fresh S t c u sigma).output ∈ treeLeaves62 t := by
  intro n t
  induction t with
  | done o => intro c u sigma; exact Finset.mem_singleton_self _
  | skip t ih => intro c u sigma; exact ih c (Fin.tail u) sigma
  | ask m a k ih =>
    intro c u sigma
    let b := if ha : a ∈ S then sigma ⟨a,ha⟩ else
      if m = .renew then u 0 else (c a).getD (u 0)
    exact Finset.mem_biUnion.mpr ⟨b,Finset.mem_univ _,ih b (Function.update c a (some b)) (Fin.tail u) sigma⟩

theorem real_leaf_mem62 {A O : Type} [Fintype A] :
    ∀ {n : Nat} (t : Tree A State O n) (h : A → State), real t h ∈ treeLeaves62 t := by
  intro n t
  induction t with
  | done o => intro h; exact Finset.mem_singleton_self _
  | skip t ih => exact ih
  | ask m a k ih => intro h; exact Finset.mem_biUnion.mpr ⟨h a,Finset.mem_univ _,ih (h a) h⟩

#print axioms fresh_map62
#print axioms real_map62
#print axioms fresh_leaf_mem62
#print axioms real_leaf_mem62
end PTOP.AspisPrivacyCertificate62
