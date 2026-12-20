import LinkTranscript
import LinkTrees

noncomputable section
namespace V2.Campaign.Links
open Aeneas Aeneas.Std AspisV2 V2.Refine V2.Refine.OnlineProof V2.Refine.Fwd8
open AspisV2.aspis_r1_cost_probe aspis_core.field.quintic aspis_core.field.decic
open f5w24_one_tx f5w24_verify f5w24_format aspis_statement.pool_v1.f5w24_types
open V2.Sound V2.Sound.IOP V2.Sound.RO V2.Sound.RO.Exchange
open V2.Sound.RO.Exchange.Strict V2.Sound.RO.Exchange.Strict.Sequential
open V2.Sound.RO.Exchange.Strict.Run V2.Redirect
open scoped Classical V2.Sound.Concrete
set_option autoImplicit false
set_option maxRecDepth 4096
set_option maxHeartbeats 2000000
local notation "B" => V2.Refine.Block
variable {H : Bytes → B} {z : Exchange.Trace} {pub : Bytes} {a b c : B} {ks ls : List Bytes}


/-- The keys needed by the forward refinement are all linked, including
the retry digests and every node of each authentication path. -/
theorem logged {c : Call} {ps : List Parts}
    (inputs : PublicMatch c.pub c.slices (publicBytes c.pay c.env))
    (run : LogsWith H (Explicit.verify_unobserved_with_slices c.pub c.slices c.proof c.digest)
      ps (.ok (.Ok ()))) (sub : TraceContains z (value ∘ H) (ps.map keyBytes)) :
    All z (publicBytes c.pay c.env) (ps.map keyBytes) := by
  rw [← param_explicit H, Fwd8Param.V2.Refine.Explicit.exact_verify_unobserved_with_slices] at run
  have exec := (Fwd8Param.V2.Refine.Fwd8.executes_iff_logsWith H (param_sha H)).mpr run
  obtain ⟨ok,_,_⟩ := (Fwd8Param.V2.Refine.verifier_execution H H (param_sha H)
    c.pub c.slices c.proof c.digest (ps.map keyBytes) _).mp ⟨ps,exec,rfl⟩
  have valid := Fwd8Param.V2.Refine.verifier_format H _ _ _ _ ok
  have len := valid.1.1
  rw [bytes_length] at len
  obtain ⟨p,g,msg,claim,rhs,geo,cert,w,root,lines,pre,mid,order,prep,sampled,rel,tree,_,fin⟩ :=
    Fwd8Param.V2.Refine.accepted_log H H (param_sha H) _ _ _ _ ps exec
  have phases := Fwd8Param.V2.Refine.prep_phases H H (param_sha H) _ _ _ _ _ _ _ _ len prep
  have coins := Fwd8Param.V2.Refine.prepared_coins H (param_sha H) phases len
  have cp := Fwd8Param.V2.Refine.prepared_canonical H H (param_sha H) _ _ _ _ _ _ _ _ valid coins.1 prep
  obtain ⟨_,_,_,_,final⟩ := fin cp coins.2.2.1 (relation_canonical coins rel)
  obtain ⟨_,first⟩ := Fwd8Param.V2.Refine.OnlineProof.initial_match H (param_sha H) inputs len prep
  rw [order] at sub ⊢
  obtain ⟨both,_⟩ := append sub
  obtain ⟨init,last⟩ := append both
  obtain ⟨hpre,known⟩ := prepare valid phases first init
  rw [Fwd8Param.V2.Refine.Observed.back_merged_merkle_f5] at tree
  exact join (join hpre (finalPart final known last))
    (trees (by omega) lines sampled.1 tree)

theorem linked {c : Call} (ok : returned z c) : linkedCall z c := by
  intro ps run
  obtain ⟨qs,ev,sub⟩ := recorded_acceptance ok.2.2.2
  have eq := (logsWith_det run ev).1
  subst qs
  exact logged (c := c) ok.2.1 run sub

#print axioms linked
end V2.Campaign.Links
