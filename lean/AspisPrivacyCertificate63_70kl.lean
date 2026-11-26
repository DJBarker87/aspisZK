import AspisPrivacyCertificate63_70ki
import AspisPrivacyCertificate63_70kj
import ComposeReadback50bP
import ComposeReadback50aP
import AspisPrivacyCertificate63_70jn

noncomputable section
namespace PTOP.AspisPrivacyCertificate62
open PTOP.ComposeReplayX PTOP.ComposeFactor33P PTOP.ComposeSeparation36sP
open PTOP.ComposeReadback47P
open PTOP.ComposeReadback50P PTOP.ComposeArithmetic27P PTOP.ComposeArithmetic23P PTOP.ComposeWidths35P
open PTOP.AspisPrivacyCertificate50P PTOP.AspisPrivacyCertificate57cP PTOP.AspisPrivacyCertificate57fP
open PVSim PVSim.Causal PVSim.Prelude
open AspisV8R19.DuplexFrames AspisV8R19.SourceDuplexStep AspisV8R19.MemoizedProgramLaw
attribute [local instance] Classical.propDecidable Classical.decEq
set_option autoImplicit false
attribute [local irreducible] sim62 guarded33

theorem native_publishing_publication_iff_openings70 {C D Pi : Type}
    (s0 : CallInputs21 C D) (store : Store) (publish0 : Publication → Pi)
    (guard_added : sourcePublicCheck s0.publicInput = true)
    (c2width_added : ∀ (r : Ready) (hs : List Semantic.Q) (j : Nat),
      ((backbone21 s0).encodeC2 r hs j).length = 128)
    (x : ↥(AD57 s0 store) → State) (u v : J57 → State)
    (gu : Good65 s0 store publish0 Dc67 x u) (gv : Good65 s0 store publish0 Dc67 x v)
    (cl : classMap62 s0 store x u = classMap62 s0 store x v)
    (overlap : ∀ j, j ∉ commonInventory69 s0 store publish0 x u →
      j ∉ commonInventory69 s0 store publish0 x v → u j = v j)
    (k : Fin 8) (pu pv : Publication)
    (hu : (eval (nativeLabelHash36s (nativeHash68 s0 store x u))
      (guarded33 (withCoins50 s0 (jointCoins62 u)) store)).2.outcome = .published k.val pu)
    (hv : (eval (nativeLabelHash36s (nativeHash68 s0 store x v))
      (guarded33 (withCoins50 s0 (jointCoins62 v)) store)).2.outcome = .published k.val pv) :
    pu.roots = pv.roots ∧ pu.records = pv.records ∧ pu.queries = pv.queries ∧
      (pu = pv ↔ pu.openings = pv.openings) := by
  have fields := native_publishing_record_fields70 s0 store publish0 guard_added c2width_added x u v gu gv cl overlap k pu pv hu hv
  have folded := native_publishing_folded_root70 s0 store publish0 guard_added c2width_added x u v gu gv cl overlap k pu pv hu hv
  have roots : pu.roots = pv.roots := Prod.ext fields.1 (Prod.ext fields.2.1 folded)
  have queries := native_publishing_queries70 s0 store publish0 guard_added c2width_added x u v gu gv cl overlap k pu pv hu hv
  refine ⟨roots,fields.2.2.1,queries,?_⟩
  constructor
  · exact congrArg Publication.openings
  · exact pub_ext50 pu pv roots fields.2.2.1 queries

#print axioms native_publishing_publication_iff_openings70
end PTOP.AspisPrivacyCertificate62
