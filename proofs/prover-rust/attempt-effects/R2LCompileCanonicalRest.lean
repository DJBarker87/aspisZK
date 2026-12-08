import R2LCompileNextFrontier
import R2LCompileBankCanonical
import R2LCompileCanonicalSource
import R2LCompileSerializePublic

noncomputable section
namespace PTOP.R2L.Compile
open Aeneas Aeneas.Std Result ProverAspis
open aspis_statement.pool_v1.pair_forest_semantic_terminal
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

theorem compile_public_canonical (platform : I1.PlatformWord64)
    (p : I3.Payment32) (c : I1.Compilation) (returned : I3.CompileReturn32 p c) :
    PublicCanonical (semanticView (I3.publicOf32 p c)) := by
  obtain ⟨ha,hn,hr,hc,ht⟩ := compile_five_canonical platform p c returned
  obtain ⟨hasset,hlive,hfee⟩ := compile_asset_live_canonical platform p c returned
  refine ⟨ha,hn,hasset,hr,hc,compile_amount_canonical platform p c returned,hlive,ht,?_,hfee⟩
  cases p <;> exact compile_next_frontier_canonical platform _ c returned

theorem compile_public_bytes_returns (platform : I1.PlatformWord64)
    (p : I3.Payment32) (c : I1.Compilation) (returned : I3.CompileReturn32 p c) :
    ∃ bytes : alloc.vec.Vec U8, r0.Public.public_bytes (I3.publicOf32 p c) = ok (.Ok bytes) :=
  public_bytes_success platform (I3.publicOf32 p c)
    (compile_public_canonical platform p c returned)

end PTOP.R2L.Compile
end
