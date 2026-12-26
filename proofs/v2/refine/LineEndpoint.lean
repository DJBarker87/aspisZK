import ProductEndpoint

namespace V2.Refine.OnlineProof
open V2.Sound V2.Sound.RO V2.Sound.RO.Exchange
open V2.Sound.RO.Exchange.Strict V2.Sound.RO.Exchange.Strict.Sequential
open V2.Sound.RO.Exchange.Strict.Run
open scoped Classical V2.Sound.Concrete
noncomputable section
set_option autoImplicit false
variable {Q : ℕ} {e : Fin orderF ≃ F} {t : Trace} {l : List (Fin Q)}

open Aeneas Aeneas.Std AspisV2
open AspisV2.aspis_r1_cost_probe aspis_core.field.quintic aspis_core.field.decic
open f5w24_one_tx f5w24_verify f5w24_format aspis_statement.pool_v1.f5w24_types
set_option maxRecDepth 4096

open V2.Sound.IOP
variable {D : Geometry M F G} {layout : Layout M F G Bytes}
    {pay : Payment.Public} {att : Attempt D Q}
    {H : Bytes → Block} {pub : PairForestTerminalStatement24} {o : Option CanonicalPublicSlices}
    {b : Slice U8} {s : SolanaDigest} {ks : List Bytes} {r : Values}
local notation "m" => Record.excluded

def cubicAt (x : G) (c : ℕ → G) := c 0 + c 1*x + c 2*x^2 + c 3*x^3

def LineInputs (D : Geometry M F G) (layout : Layout M F G Bytes)
    (a : Packet D) (b : Slice U8) (r : Values) :=
  ∀ openings proj joint lo hi,
    sectionAt b 12952#usize 32440#usize = Result.ok openings →
    projected_f5 r.w r.geo = Result.ok (.Ok proj) →
    joint_base_g openings r.g proj.circle = Result.ok (.Ok joint) →
    line_sums_half_g openings r.p.queries r.geo r.w (alloc.vec.Vec.deref proj.line)
      0#usize = Result.ok lo →
    line_sums_half_g openings r.p.queries r.geo r.w (alloc.vec.Vec.deref proj.line)
      1#usize = Result.ok hi →
    ∃ c₀ c₁ c₂ c₃, joint = Array.make 4#usize [c₀,c₁,c₂,c₃] ∧
      CanonG c₀ ∧ CanonG c₁ ∧ CanonG c₂ ∧ CanonG c₃ ∧
      (residual D m a.w (left D m (messages D layout a) a.w)).eval (rho D m a.w) =
        absG c₀ + absG c₁*absG r.u + absG c₂*absG r.u^2 + absG c₃*absG r.u^3 -
        absG (joinHalf lo hi 4) ∧
      queryClaim D m (messages D layout a) a.w =
        cubicAt (absG r.v) (fun i => absG (joinHalf lo hi i))

theorem line_endpoint (src : Source H pub o b s ks r) {a : Packet D}
    (inputs : LineInputs D layout a b r) :
    (residual D m a.w (left D m (messages D layout a) a.w)).eval (rho D m a.w) = 0 ∧
    readG r.claims 1 = queryClaim D m (messages D layout a) a.w := by
  obtain ⟨_,openings,proj,joint,lhs,_,_,_,_,_,_,_,_,_,_,op,pr,jo,run,_⟩ := src.rel
  obtain ⟨_,_,x,y,lo,hi,ex,ey,el,eh,cx,eq,cy⟩ := line_cubic src.coins.2.2.1 run
  have eu : x = r.u := by simp [Array.index_usize,src.pair] at ex; exact ex.symm
  have ev : y = r.v := by simp [Array.index_usize,src.pair] at ey; exact ey.symm
  rw [eu] at cx
  rw [ev] at cy
  have cu := src.coins.2.2.1 r.u (by simp [src.pair])
  obtain ⟨c₀,c₁,c₂,c₃,rfl,h₀,h₁,h₂,h₃,L,R⟩ := inputs _ _ _ _ _ op pr jo el eh
  obtain ⟨u,eval,_,val⟩ := cubic r.u c₀ c₁ c₂ c₃ cu h₀ h₁ h₂ h₃
  rw [cx,Result.ok.injEq] at eval
  rw [L,← val,← eval,eq,sub_self,src.claims₁,R]
  exact ⟨rfl,cy⟩

#print axioms line_endpoint
end
end V2.Refine.OnlineProof
