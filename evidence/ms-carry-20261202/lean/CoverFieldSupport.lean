import CoverFibreCore
import TypedSpecPivot
import PublicSamplerCore

/-! Support, not statistical closeness: each ideal typed field record can be
realized by a pair of native field masks under the existing specification
hypotheses. This stops short of native call/address realization. -/
noncomputable section
open Classical
namespace ManySpend.Cover
open PTOP PTOP.ProtocolRecords PTOP.FoldCoset PTOP.EndRecord PTOP.EarlyRows
open PTOP.LateRowsPivot PTOP.SpecAttemptPivot PTOP.TypedSpecPivot
open PTOP.SpecAttempt (Public)
set_option autoImplicit false
set_option maxHeartbeats 500000
set_option synthInstance.maxSize 4096
attribute [local irreducible] valueT supportT sMT offsetT sE sL sN VPT rhsT

variable {F E A B Ch : Type} [Field F] [Field E]
  [AddCommGroup A] [AddCommGroup B] [Fintype F] [Fintype E]
  {n m nq : Nat}

/-- The ideal support equation has an actual pair of field-mask preimages.
All hypotheses are the original typed-support hypotheses, explicitly listed. -/
theorem field_support_realized (pivot : Fin n → Bool) (base : Subfield F)
    (aSource : A →+ Columns F n) (bSource : B →+ Columns F n)
    (terminal : (Fin 3 → Fin 17 → F) → List F → Ch → F)
    (c : Public F E Ch n m nq) (bTyped : ∀ b, bSource b ∈ typedColumns base)
    (aTyped : ∀ a, aSource a ∈ typedColumns base)
    (degree : terminalDegree terminal c) (T : Columns F n) (hT : T ∈ typedColumns base)
    (valid : boundaryValid pivot aSource bSource terminal c T)
    (pass : specPassT pivot base aSource bSource c bTyped)
    (y : UT pivot base c × V F E n m nq) (hy : y ∈ supportT pivot base terminal c) :
    ∃ masks : A × B, valueT pivot base aSource bSource terminal c bTyped T hT masks = y := by
  have eq := (mem_supportT pivot base terminal c y).mp hy
  obtain ⟨a,b,hu,hv⟩ := supported_pair_preimage
    (sMT pivot base bSource c bTyped) (offsetT pivot base c T hT)
    (fun a b => (sE pivot aSource c).prod (sL pivot aSource c) a + sN pivot bSource terminal c T b)
    (fun u v => VPT pivot base c v = rhsT pivot base terminal c u)
    pass.2.1
    (typed_support pivot base aSource bSource terminal c bTyped aTyped degree T hT valid pass)
    y.1 y.2 eq
  refine ⟨(a,b),?_⟩
  unfold valueT
  exact Prod.ext hu hv

/-- The actual successful public field draw admits field-mask preimages.
The public rank/geometry gate is obtained from the draw, not assumed anew. -/
theorem fieldDraw_realized [Fintype A] [Fintype B]
    (pivot : Fin n → Bool) (base : Subfield F)
    (aSource : A →+ Columns F n) (bSource : B →+ Columns F n)
    (terminal : (Fin 3 → Fin 17 → F) → List F → Ch → F)
    (c : Public F E Ch n m nq) (bTyped : ∀ b, bSource b ∈ typedColumns base)
    (aTyped : ∀ a, aSource a ∈ typedColumns base)
    (T : Columns F n) (hT : T ∈ typedColumns base)
    (degree : specPassT pivot base aSource bSource c bTyped → terminalDegree terminal c)
    (valid : specPassT pivot base aSource bSource c bTyped →
      boundaryValid pivot aSource bSource terminal c T)
    (seed : ↥(supportT pivot base terminal c))
    (out : URecord F nq × V F E n m nq)
    (draw : ManySpend.PublicSampler.fieldDraw pivot base aSource bSource terminal bTyped c seed = some out) :
    ∃ masks : A × B,
      let y := valueT pivot base aSource bSource terminal c bTyped T hT masks
      (y.1.val,y.2) = out := by
  unfold ManySpend.PublicSampler.fieldDraw at draw
  split at draw
  · rename_i pass
    obtain ⟨masks,hm⟩ := field_support_realized pivot base aSource bSource terminal c bTyped
      aTyped (degree pass) T hT (valid pass) pass seed.val seed.property
    refine ⟨masks,?_⟩
    exact (congrArg (fun y : UT pivot base c × V F E n m nq => (y.1.val,y.2)) hm).trans
      (Option.some.inj draw)
  · cases draw

open V1Close PTOP.ComposeFactor33P PTOP.ComposeInstance42P PTOP.ComposeInstance43P
open PTOP.ComposeInstance44P PTOP.ComposeArithmetic18P PTOP.ComposeArithmetic23P
open PTOP.ComposeArithmetic22P PTOP.LinkModelPivot
open PTOP.T1AssemblyPivot PVSim.Prelude PVSim.PreludeJoin
open AspisV8R19.SourceDuplexStep

/-- One successful public joint-sampler tape makes EVERY field-mask pair
reachable on the native joint slice. This uses balanced successful fibres,
not a replacement or conditioning of the original sampler law. -/
theorem native_joint_of_public_success {C D : Type}
    (pivot : Fin 10 → Bool)
    (g : Public F E (SemanticChallenges22 F) 10 64 22) (base : Subfield F)
    (words : CanonicalWords18 base)
    (layout : TraceLayoutObligation23 pivot g (TraceModelP.elig pivot g) (TraceModelP.depR pivot g))
    (tower : LinkModel.TowerBasis base) (s : PVSim.Causal.CallInputs21 C D) (store : Store)
    (hpre : PVSim.Causal.publicPrecheck21 s = true) (entry : EntersMaterial44 s store)
    (u : ReceivedTape18 42690 8192)
    (success : publicJoint pivot g base words layout tower u ≠ none)
    (masks : ConcreteSources.A base 10 × BIndependent pivot g base (TraceModelP.elig pivot g)) :
    ∃ j : JIndex33 (guarded33 s store) → State,
      joint42 pivot g base words layout tower s store j = some masks := by
  obtain ⟨old,hold⟩ := Option.ne_none_iff_exists'.mp success
  have bij := jTape_bijective43 s store (cover_lower44 s store hpre entry) (cover_upper44 s store)
  obtain ⟨j,hj⟩ := bij.2 u
  have hs : joint42 pivot g base words layout tower s store j = some old := by
    change publicJoint pivot g base words layout tower (jTape42 s store j) = some old
    rw [hj]
    exact hold
  exact balanced_some_surjective (joint42 pivot g base words layout tower s store)
    (joint42_balanced44 pivot s store g base words layout tower hpre entry) j old hs masks

end ManySpend.Cover
end
#print axioms ManySpend.Cover.field_support_realized

#print axioms ManySpend.Cover.fieldDraw_realized

#print axioms ManySpend.Cover.native_joint_of_public_success
